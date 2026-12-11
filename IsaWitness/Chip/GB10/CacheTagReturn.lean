/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CacheTaggedMaintenancePhase
public import IsaWitness.Std.Arch.Translate.Internal.L4.MA
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.CacheTaggedMaintenancePhase
import all IsaWitness.Chip.GB10.CacheTagZeroPhase
import all IsaWitness.Chip.GB10.CacheMaintenancePhase
import all IsaWitness.Chip.GB10.InstructionCacheMaintenancePhase
import all IsaWitness.Std.UserView.Decode.Forms.Internal.CacheTranslateAddress
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkStartInfo
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkPost
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkDebugQuery
import all IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkFrame
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkQueries
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.UserView.Decode.CacheWalk IsaWitness.Std.Translate.Proof IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option Elab.async false

/-- The tag-zero branch only needs ordinary, non-allocation-tagged descriptors. -/
def NormalUntagged (ad : AddressDescriptor) : Prop :=
  IsFault ad = false → ad.memattrs.tags ≠ .MemTag_AllocationTagged

/-- No attribute slot in the measured host MAIR selects allocation-tagged memory. -/
theorem vheMemAttrsUntagged (i : Fin 8) (sh : BitVec 2) (attrs : MemoryAttributes)
    (decoded : maRel (IsaWitness.Std.Translate.mairByte vheMair i) sh attrs) :
    attrs.tags ≠ .MemTag_AllocationTagged := by
  have noSlot : ∀ j : Fin 8, IsaWitness.Std.Translate.mairByte vheMair j ≠ 0xf0#8 := by
    decide +kernel
  have tags := decoded.2.2.1
  simp only [noSlot i, ↓reduceIte] at tags
  rw [tags]
  intro impossible
  cases impossible

private theorem fullSteadyTags (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (s : State)
    (ok : ∀ ad t, AArch64_FullTranslate va acc aligned s = .ok ad t → NormalUntagged ad) :
    Steady s (AArch64_FullTranslate va acc aligned) NormalUntagged := by
  refine ⟨fullTranslate_snapshot va acc aligned s, ?_⟩
  cases h : AArch64_FullTranslate va acc aligned s with
  | ok ad t => exact ok ad t h
  | error e t => cases e <;> first | trivial | exact fullTranslate_noUser va acc aligned s _ t h

private theorem postDebugTags (va : BitVec 64) (acc : AccessDescriptor) (size : Int) (s : State)
    (ph : CycleExecReady s) (nv : (acc.acctype == .AccessType_NV2) = false)
    (ad : AddressDescriptor) (had : NormalUntagged ad) :
    Steady s (if ((!IsFault ad) && (acc.acctype != .AccessType_IFETCH)) = true then do
      let f ← AArch64_CheckDebug va acc size
      pure {ad with fault := f}
      else pure ad) NormalUntagged := by
  split
  · rename_i ordinary
    have input : IsFault ad = false := by
      have notFault := (Bool.and_eq_true_iff.mp ordinary).1
      cases actual : IsFault ad <;> simp_all
    refine steadyBind (steadyOfReads (CacheQuery.checkDebug_off s ((cycleExecReady_iff s).1 ph).1.off _ _ _ nv))
      (fun f t _ _ => steadyPure _ (fun _ => had input))
  · exact steadyPure _ had

private theorem translateSteadyTags (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
    (s : State) (phase : CycleExecReady s)
    (nv : (acc.acctype == .AccessType_NV2) = false)
    (noFetch : (acc.acctype == .AccessType_IFETCH) = false)
    (ok : ∀ u, walkSnapshot u = walkSnapshot s → ∀ ad t,
      AArch64_FullTranslate va acc aligned u = .ok ad t → NormalUntagged ad) :
    Steady s (AArch64_TranslateAddress va acc aligned size) NormalUntagged := by
  unfold AArch64_TranslateAddress
  refine steadyBind (steadySpe s _ phase) (fun b t ht hb => ?_)
  subst b
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine steadyBind (steadyOfReads (s := t) (CacheQuery.fromFrame (regime_regs acc.el) (regime_clean acc.el)))
    (fun regime u hu _ => ?_)
  refine steadyBind (steadyOfReads (s := u) (CacheQuery.fromFrame (startInfo_regs regime acc.ss acc va size)
      (startInfo_clean regime acc.ss acc va size))) (fun tsi w hw _ => ?_)
  have logged : Steady w (start_translation tsi) (fun _ => True) := ⟨rfl, trivial⟩
  refine steadyBind logged (fun _ initial hinit _ => ?_)
  have initialFrame := hinit.trans (hw.trans (hu.trans ht))
  refine steadyBind (fullSteadyTags va acc aligned initial (ok initial initialFrame))
    (fun ad done hdone had => ?_)
  have phDone := execReady_of_snapshot phase (hdone.trans initialFrame)
  refine steadyBind (postDebugTags va acc size done phDone nv ad had) (fun desc checked hchecked hdesc => ?_)
  have phChecked := execReady_of_snapshot phDone hchecked
  refine steadyBind (rmeGuard checked desc acc phChecked) (fun b t1 h1 hz => ?_)
  subst b
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, noFetch, Bool.and_false]
  refine steadyBind (steadySpe t1 _ (execReady_of_snapshot phChecked h1)) (fun b t2 h2 hz => ?_)
  subst b
  simp only [Bool.false_eq_true, ↓reduceIte]
  let result := {desc with vaddress := Sail.BitVec.zeroExtend va 64}
  have event : Steady t2 (end_translation result) (fun _ => True) := ⟨rfl, trivial⟩
  refine steadyBind event (fun _ t3 _ _ => steadyPure _ ?_)
  exact hdesc



/-- Lift the ordinary FullTranslate descriptor's tag property through the actual
DCZero address translation, including the debug check and translation events. -/
theorem tagZeroTranslation_of_full (base : State) (phase : CycleExecReady base) (faults : ReturnedCacheFaults base)
    (tags : ∀ va acc aligned, acc.acctype = .AccessType_DCZero → acc.el = EL0 → acc.ss = .SS_NonSecure →
      acc.ls64 = false → ∀ t, walkSnapshot t = walkSnapshot base → ∀ ad u,
        AArch64_FullTranslate va acc aligned t = .ok ad u → NormalUntagged ad) :
    TagZeroTranslation base := by
  intro va size acc access el security ls64 _ _ s same
  have nv : (acc.acctype == .AccessType_NV2) = false := by rw [access]; rfl
  have fetch : (acc.acctype == .AccessType_IFETCH) = false := by rw [access]; rfl
  let aligned := IsAligned__1 va TAG_GRANULE
  obtain ⟨out, proof⟩ := translateCache base phase faults va acc aligned size (.inr (.inr access)) el security ls64 s same
  refine ⟨out, ?_⟩
  intro ad t ran
  obtain ⟨frame, safe⟩ := proof ad t ran
  have normal := (translateSteadyTags va acc aligned size s (execReady_of_snapshot phase same) nv fetch
    (fun u frame => tags va acc aligned access el security ls64 u (frame.trans same))).2
  change AArch64_TranslateAddress va acc aligned size s = .ok ad t at ran
  exact ⟨frame, safe, by simpa only [ran, NormalUntagged] using normal⟩

end IsaWitness.Chip.GB10.CacheMaintenance
end
