/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.DecodeEL0.CacheWalkStartInfo
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkPost
public import IsaWitness.Std.UserView.DecodeEL0.CacheWalkDebugQuery
import all IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkFrame
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkQueries
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemPhaseFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option Elab.async false

private theorem fullSteady (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (s : State)
    (P : FaultRecord → Prop)
    (ok : ∀ ad t, AArch64_FullTranslate va acc aligned s = .ok ad t → IsFault ad = true → P ad.fault) :
    Steady s (AArch64_FullTranslate va acc aligned) (fun ad => IsFault ad = true → P ad.fault) := by
  refine ⟨fullTranslate_snapshot va acc aligned s, ?_⟩
  cases h : AArch64_FullTranslate va acc aligned s with
  | ok ad t => exact ok ad t h
  | error e t => cases e <;> first | trivial | exact fullTranslate_noUser va acc aligned s _ t h

private theorem postDebug (va : BitVec 64) (acc : AccessDescriptor) (size : Int) (s : State)
    (ph : CycleExecReady s) (nv : (acc.acctype == .AccessType_NV2) = false)
    (ad : AddressDescriptor)
    (P : FaultRecord → Prop) (had : IsFault ad = true → P ad.fault) :
    Steady s (if ((!IsFault ad) && (acc.acctype != .AccessType_IFETCH)) = true then do
      let f ← AArch64_CheckDebug va acc size
      pure {ad with fault := f}
      else pure ad) (fun r => IsFault r = true → P r.fault) := by
  split
  · refine steadyBind (steadyOfReads (CacheQuery.checkDebug_off s ((cycleExecReady_iff s).1 ph).1.off _ _ _ nv))
      (fun f t _ good => steadyPure _ ?_)
    intro fault
    simp only [IsFault, good.1] at fault
    contradiction
  · exact steadyPure _ had

private theorem rmeGuard (s : State) (ad : AddressDescriptor) (acc : AccessDescriptor) (ph : CycleExecReady s) :
    Steady s (do
      if ← (do pure ((← HaveRME ()) && !IsFault ad)) then
        if acc.acctype != .AccessType_DC then pure true else __IMPDEF_boolean "GPC Fault on DC operations"
      else pure false : SailM Bool) (· = false) := by
  have h : HaveRME () s = .ok false s := by
    rw [HaveRME, Exception.isFeatureImplemented_run, ((cycleExecReady_iff s).1 ph).2.1]
  simp only [Steady, Bind.bind, EStateM.bind, h, pure, EStateM.pure, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, stateOf, and_self]

theorem translateSteady (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
    (s : State) (phase : CycleExecReady s)
    (nv : (acc.acctype == .AccessType_NV2) = false)
    (noFetch : (acc.acctype == .AccessType_IFETCH) = false) (P : FaultRecord → Prop)
    (ok : ∀ u, walkSnapshot u = walkSnapshot s → ∀ ad t,
      AArch64_FullTranslate va acc aligned u = .ok ad t → IsFault ad = true → P ad.fault) :
    Steady s (AArch64_TranslateAddress va acc aligned size) (fun ad => IsFault ad = true → P ad.fault) := by
  unfold AArch64_TranslateAddress
  refine steadyBind (steadySpe s _ phase) (fun b t ht hb => ?_)
  subst b
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine steadyBind (steadyOfReads (s := t) (CacheQuery.fromFrame (regime_regs acc.el) (regime_clean acc.el)))
    (fun regime u hu _ => ?_)
  refine steadyBind (steadyOfReads (s := u) (CacheQuery.fromFrame (startInfo_regs regime acc.ss acc va size)
      (startInfo_clean regime acc.ss acc va size))) (fun tsi w hw _ => ?_)
  have logged : Steady w (start_translation tsi) (fun _ => True) := ⟨rfl, trivial⟩
  refine steadyBind logged (fun _ initial hinit _ => ?_)
  have initialFrame := hinit.trans (hw.trans (hu.trans ht))
  refine steadyBind (fullSteady va acc aligned initial P (ok initial initialFrame))
    (fun ad done hdone had => ?_)
  have phDone := execReady_of_snapshot phase (hdone.trans initialFrame)
  refine steadyBind (postDebug va acc size done phDone nv ad P had) (fun desc checked hchecked hdesc => ?_)
  have phChecked := execReady_of_snapshot phDone hchecked
  refine steadyBind (rmeGuard checked desc acc phChecked) (fun b t1 h1 hz => ?_)
  subst b
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, noFetch, Bool.and_false]
  refine steadyBind (steadySpe t1 _ (execReady_of_snapshot phChecked h1)) (fun b t2 h2 hz => ?_)
  subst b
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  let result := {desc with vaddress := Sail.BitVec.zeroExtend va 64}
  have event : Steady t2 (end_translation result) (fun _ => True) := ⟨rfl, trivial⟩
  refine steadyBind event (fun _ t3 _ _ => steadyPure _ ?_)
  exact hdesc


/-- The outer address translator retains the incoming cycle phase and preserves every
register outside the seven-location walk footprint, even on a raw memory error. -/
theorem translateAddress_outcome (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
    (s : State) (phase : CycleExecReady s) (nv : (acc.acctype == .AccessType_NV2) = false)
    (noFetch : (acc.acctype == .AccessType_IFETCH) = false) :
    DecoderOutcome (AArch64_TranslateAddress va acc aligned size) s ∧
      walkSnapshot (stateOf (AArch64_TranslateAddress va acc aligned size s)) = walkSnapshot s := by
  let a := AArch64_TranslateAddress va acc aligned size
  obtain ⟨frame, clean⟩ := translateSteady va acc aligned size s phase nv noFetch (fun _ => True)
    (fun _ _ _ _ _ _ => trivial)
  change walkSnapshot (stateOf (a s)) = walkSnapshot s at frame
  have ready := execReady_of_snapshot phase frame
  refine ⟨⟨?_, ?_, ?_⟩, frame⟩
  · intro b t h
    simpa only [a, h] using clean
  · cases h : AArch64_TranslateAddress va acc aligned size s with
    | ok => trivial
    | error e t => cases e <;> first | trivial | exact False.elim (by simpa only [h] using clean)
  · cases h : AArch64_TranslateAddress va acc aligned size s with
    | ok v t => exact cycleOutcomeReady_ok_iff.2 (by simpa only [a, h, stateOf] using ready)
    | error e t =>
      have valid : CycleExecReady t := by simpa only [a, h, stateOf] using ready
      cases e <;> first | exact valid | exact False.elim (by simpa only [h] using clean)


end IsaWitness.Std.UserView.Decode.CacheWalk
end
