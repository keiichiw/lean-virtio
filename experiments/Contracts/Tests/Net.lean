/-
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Contracts.Proofs.NetRuntime
public import LeanVirtio.Proofs.Witnesses.Device.Console

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device.Net
open LeanVirtio LeanVirtio.Transport

open Witnesses

namespace Walk

def mmio : MmioDeviceConfig :=
  { deviceId := 1
    offeredFeatures := featureBit VIRTIO_F_VERSION_1
    queueMaxSizes := [8, 8]
    ram := witnessRam
    configSpaceSize := 0 }

/-- Two 60-byte Ethernet frames with a local experimental EtherType. -/
def incoming : Frame :=
  [2,0,0,0,0,1, 2,0,0,0,0,2, 0x88,0xb5] ++ List.replicate 46 0x41

def outgoing : Frame :=
  [2,0,0,0,0,2, 2,0,0,0,0,1, 0x88,0xb5] ++ List.replicate 46 0x42

/-- The two candidate TX headers and their shared payload are all resident
at reset. The first asks for checksum offload without negotiating it. -/
def mem : ByteMem := fun a =>
  if a == 0x100040000 then 1
  else if 0x100040000 ≤ a && a < 0x100040018 then 0
  else if 0x100050000 ≤ a && a < 0x10005003C then outgoing.getD (a - 0x100050000) 0
  else 0xEE

def rxAddr : Nat := 0x100060000

def receive (s : MmioDeviceState State) :=
  stepMmio mmio witnessPol s
    (.device (.queue (.serveSplit 0 1 0 [(0, ⟨rxAddr, 1526, VIRTQ_DESC_F_WRITE, 0⟩)] [] 0 0)))

def transmit (s : MmioDeviceState State) (idx : UInt16) (headerAddr : Nat) :=
  stepMmio mmio witnessPol s (.device (.queue (.serveSplit 1 idx 0 [
    (0, ⟨headerAddr, 12, VIRTQ_DESC_F_NEXT, 1⟩), (1, ⟨0x100050000, 60, 0, 0⟩)] [] 0 0)))

def served (r : Option (Notice MmioDeviceStepResult)) (n : Nat) : Bool :=
  match r with
  | some (.device (.queueStep (.servedSplit e k _))) => e.id == 0 && e.len.toNat == n && k == n
  | _ => false

/-- Negotiate VERSION_1 and enable both Split queues. An empty RX queue
defers the first service attempt. TX can proceed while RX is waiting. The
identical RX head and index are retried after the host supplies a frame.
The same TX head is reused after rejection of the first header. -/
def roundtrip : Bool :=
  let (s0, _) := runMmioDeviceTrace protocol mmio witnessPol
    (initMmioDeviceState protocol mmio mem) (consoleMmioInitActs 0 1 [0, 1])
  let (s1, wait) := receive s0
  let (s2, bad) := transmit s1 1 0x100040000
  let (s3, tx) := transmit s2 2 0x10004000C
  let (s4, ack) := stepMmio mmio witnessPol s3 (.arrive incoming)
  let (s5, rx) := receive s4
  profile.mmioConfigValid mmio && isDeviceLive s0.bridged.transport.status &&
    wait.isNone && s1.mem rxAddr == 0xEE &&
    served bad 0 && s2.devState.tx.isEmpty &&
    served tx 0 && s3.devState.tx == [outgoing] &&
    ack == some (.ingress true) && s4.devState.rx == [incoming] &&
    served rx 72 && s5.devState.rx.isEmpty && s5.devState.tx == [outgoing] &&
    readByteStream s5.mem [⟨rxAddr, 72⟩] == rxBytes incoming &&
    s5.mem (rxAddr + 72) == 0xEE && s5.mem (rxAddr + 1526) == 0xEE &&
    isDeviceLive s5.bridged.transport.status

/-- Two packed buffers can be in flight while the backend holds just one
frame. Once the first buffer has consumed it, the second completion must
wait in place for the next arrival. -/
def packedWait : Bool :=
  let features := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_RING_PACKED
  let cfg := { mmio with offeredFeatures := features }
  let (s0, _) := runMmioDeviceTrace protocol cfg witnessPol
    (initMmioDeviceState protocol cfg mem) (consoleMmioInitActs 0 (featureWord features 1) [0, 1])
  let (initialRx, firstAck) := stepMmio cfg witnessPol s0 (.arrive incoming)
  let desc (addr id : Nat) : PackedDesc :=
    { addr, len := 1526, id, flags := VIRTQ_DESC_F_WRITE ||| VIRTQ_DESC_F_AVAIL }
  let second := rxAddr + 0x1000
  let step := fun s (a : MmioDeviceAction) => stepMmio cfg witnessPol s (.device a)
  let (s1, _) := step initialRx (.queue (.popPacked 0 [(0, desc rxAddr 4)] []))
  let (s2, _) := step s1 (.queue (.popPacked 0 [(1, desc second 5)] []))
  let (s3, r3) := step s2 (.queue (.completePacked 0 4))
  let (s4, r4) := step s3 (.queue (.completePacked 0 5))
  let (reloaded, secondAck) := stepMmio cfg witnessPol s4 (.arrive outgoing)
  let (s5, r5) := step reloaded (.queue (.completePacked 0 5))
  firstAck == some (.ingress true) && secondAck == some (.ingress true) &&
    activeQueueInFlightCount s2.bridged.activeQueues 0 == 2 &&
    r3 == some (.device (.queueStep (.completedPacked 4 72 ⟨0, true⟩))) &&
    readByteStream s3.mem [⟨rxAddr, 72⟩] == rxBytes incoming &&
    r4.isNone && activeQueueInFlightCount s4.bridged.activeQueues 0 == 1 &&
    s4.mem second == 0xEE && r5 == some (.device (.queueStep (.completedPacked 5 72 ⟨1, true⟩))) &&
    activeQueueInFlightCount s5.bridged.activeQueues 0 == 0 &&
    readByteStream s5.mem [⟨second, 72⟩] == rxBytes outgoing && s5.devState.rx.isEmpty

end Walk

/-- The header spans two descriptors. Overlapping regions with the same
capacity fail the request check. The gap between valid regions is untouched. -/
theorem net_rx_fragments :
    let post := fun base => (⟨Walk.mem, 0, [], [⟨0x1000, 8⟩, ⟨base, 64⟩]⟩ : ChainRequest)
    let r := post 0x2000
    checkRequest (post 0x1007) = false ∧ checkRequest r = true ∧
      ∃ m, model.poll (arrive initial Walk.incoming) r = some (.completed initial m 72) ∧
        r.observed m 72 = rxBytes Walk.incoming ∧ m 0x1008 = r.mem 0x1008 := by
  intro post r
  have hv : checkRequest r = true := by decide
  obtain ⟨_, m, run, obs, unchanged⟩ := wait_arrive_retry initial r Walk.incoming rfl rfl
    ((request_iff r).mp hv) (by simp [FrameOK, Walk.incoming]) (by decide)
  exact ⟨by decide, hv, m, run, obs, unchanged _ (by decide)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem net_mmio_roundtrip : Walk.roundtrip = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem net_mmio_packed_wait : Walk.packedWait = true := by decide +kernel

end LeanVirtio.Device.Net
end
