/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CacheTagReturn
public import IsaWitness.Chip.GB10.ReleaseWalkControls
public import IsaWitness.Std.Arch.Translate.Internal.Wf
import all IsaWitness.Std.Arch.Translate.Internal.L4.MA
import all IsaWitness.Chip.GB10.CacheDataNoME
import all IsaWitness.Std.Model.Closure.Core

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Chip.GB10.CacheMaintenance
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 2400000

private theorem readMairSlot (i : Fin 8) (mair2 : BitVec 64) :
    AArch64_MAIRAttr (i.val : Int) mair2 vheMair = (pure (Translate.mairByte vheMair i) : SailM (BitVec 8)) := by
  have hi := i.isLt
  rcases i with ⟨n, hn⟩
  dsimp only
  iterate 8
    rcases n with rfl | n
    · rfl
  omega

private theorem decodeVheSlot (w : S1TTWParams) (mtx : w.mtx = 0#1) (i : Fin 8) (sh : BitVec 2) :
    OkAll (S1DecodeMemAttrs (Translate.mairByte vheMair i) sh true w)
      (fun attrs => attrs.tags ≠ .MemTag_AllocationTagged) := by
  intro s attrs t actual
  have good := List.all_eq_true.mp (gb10_release_mair_queries s) (i : Nat) (List.mem_range.mpr i.isLt)
  have observed : runVal (S1ConstrainUnpredictableRESMAIR (Translate.mairByte vheMair i) true) s =
      some false := beq_iff_eq.mp good
  have eval := EvalTo.ofDetH (reserved_det _ s) observed rfl
  obtain ⟨given, finish, ran, _, rel⟩ := memAttr_source s w _ sh mtx eval s rfl
  rw [ran] at actual
  have eq := (EStateM.Result.ok.inj actual).1
  exact eq ▸ vheMemAttrsUntagged i sh given rel

/-- Every successful 64-bit GB10 host leaf uses a measured MAIR slot without allocation tagging. -/
theorem nextLeaf64_untagged (ws : TTWState) (mro : Bool)
    (security : SecurityState) (w : S1TTWParams) (d : BitVec 64)
    (aie : w.aie = 0#1) (d128 : w.d128 = 0#1) (ds : w.ds = 0#1) (mtx : w.mtx = 0#1)
    (mair : w.mair = vheMair) :
    OkAll (AArch64_S1NextWalkStateLeaf ws mro .Regime_EL20 security w d)
      (fun out => out.memattrs.tags ≠ .MemTag_AllocationTagged) := by
  let i : Fin 8 := ⟨(Sail.BitVec.extractLsb d 4 2).toNat, (Sail.BitVec.extractLsb d 4 2).isLt⟩
  have idx : ((0#1 : BitVec 1) +++ Sail.BitVec.extractLsb d 4 2).toNat = i.val := by
    change (BitVec.append 0#1 (Sail.BitVec.extractLsb d 4 2)).toNat = _
    simp only [i, BitVec.append_eq, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  unfold AArch64_S1NextWalkStateLeaf
  simp only [aie, d128, ds, mair, idx, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    Sail.BitVec.length, Nat.reduceLT, decide_true, ArmFull.assert, PreSail.assert, pure_bind]
  simp only [bind_assoc]
  refine OkAll.bind fun _ => ?_ -- label for the initial walk state
  refine OkAll.bind fun _ => ?_ -- initial walk state
  refine OkAll.bind fun _ => ?_ -- label for the base address
  refine OkAll.bind fun _ => ?_ -- initial base address
  refine OkAll.bind fun _ => ?_ -- leaf base
  refine OkAll.bind fun _ => ?_ -- selected physical address space
  refine OkAll.bind fun _ => ?_ -- label for the attribute index
  refine OkAll.bind fun _ => ?_ -- initial attribute index
  refine OkAll.bind fun _ => ?_ -- label for shareability
  refine OkAll.bind fun _ => ?_ -- initial shareability
  rw [readMairSlot i, pure_bind]
  refine OkAll.bind' (decodeVheSlot w mtx i _) fun attrs untagged => ?_
  refine OkAll.bind fun _ => ?_ -- permissions
  refine OkAll.bind fun _ => ?_ -- label for the protected bit
  refine OkAll.bind fun _ => ?_ -- initial protected bit
  refine OkAll.bind fun _ => ?_ -- selected protected bit
  let P : TTWState → Prop := fun st => st.memattrs.tags ≠ .MemTag_AllocationTagged
  refine OkAll.bind' (Q := P) ?_ fun contiguous hc => ?_
  · apply OkAll.ite
    · apply OkAll.pure
      dsimp [P]
      split <;> exact untagged
    · refine OkAll.bind fun _ => OkAll.pure ?_
      dsimp [P]
      split <;> exact untagged
  · refine OkAll.bind' (Q := P) ?_ fun global hg => ?_
    · apply OkAll.ite
      · exact OkAll.pure hc
      · apply OkAll.ite <;> exact OkAll.pure hc
    · exact OkAll.pure hg

end IsaWitness.Chip.GB10
end
