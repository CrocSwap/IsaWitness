/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.LaneSplitReach
import all IsaWitness.Chip.GB10.LaneSplitReach
import all IsaWitness.Chip.GB10.LaneSplitStart
import all IsaWitness.Chip.GB10.LaneSplitFetch
import all IsaWitness.Chip.GB10.LaneSplitImage
import all IsaWitness.Chip.GB10.LaneSplitBase
import all IsaWitness.Chip.GB10.LaneSplitLow
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.LaneSplit
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1800000
private def exactPA0 (v : Option (Nat × Option LeafUpdate)) (n : Nat) : Bool :=
  match v with
  | some (p, none) => p == n
  | _ => false
private theorem exact_ok0 {v : Option (Nat × Option LeafUpdate)} {n : Nat}
    (h : exactPA0 v n = true) : v = some (n,none) := by
  cases v with
  | none => contradiction
  | some v =>
    obtain ⟨p,u⟩ := v
    cases u with
    | none =>
      have eq : p = n := eq_of_beq h
      rw [eq]
    | some => contradiction
private theorem low0 (i : Nat) (hi : i < 4) :
    el0ReadByte? image (BitVec.ofNat 64 (0xff8 + i)) = some 0#8 := by
  have range : (BitVec.ofNat 64 (0xff8 + i)).getLsbD 55 = (0#64).getLsbD 55 := by
    match i, hi with
    | 0,_ | 1,_ | 2,_ | 3,_ => decide
  have cfg : cfgAt image (BitVec.ofNat 64 (0xff8 + i)) = some wCfg :=
    (cfgAt_sameVARange image _ 0#64 range).trans inScopeRW.cfg
  let acc : Translate.Access := { fetch := false, read := true, write := false, aligned := true }
  have trans : okResult (translate wCfg (memOf image) acc (BitVec.ofNat 64 (0xff8 + i))) = some (0x20ff8 + i,none) := by
    apply exact_ok0
    rw [imageMem]
    unfold acc
    match i, hi with
    | 0,_ | 1,_ | 2,_ | 3,_ => decide +kernel
  unfold el0ReadByte?
  rw [cfg]
  change (okResult (translate wCfg (memOf image) acc (BitVec.ofNat 64 (0xff8 + i))) >>= fun (p,u) =>
    need (!isMMIO p) >>= fun _ => (applyUpdate wCfg.ee image.mem u).get? p) = _
  rw [trans]
  have ram : isMMIO (0x20ff8 + i) = false := (backed _ (.inr (by omega))).2
  change (need (!isMMIO (0x20ff8 + i)) >>= fun _ => image.mem.get? (0x20ff8 + i)) = _
  rw [ram]
  change image.mem.get? (0x20ff8 + i) = _
  rw [imageGet]
  match i, hi with
  | 0,_ | 1,_ | 2,_ | 3,_ => decide +kernel

end IsaWitness.Chip.GB10.LaneSplit
