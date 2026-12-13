/-
SPDX-FileCopyrightText: 2026 Crocodile Labs Inc.
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Choice.Defs.SelectorBounds
public import IsaWitness.ModelIface.Arch.Choice.Defs.SelectorBounds
public import IsaWitness.ModelIface.Arch.Census.C27bSelect
public import IsaWitness.ModelIface.Arch.Translate.Internal.Run
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Arch.Exception.Internal.FieldRun

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.Std.Census
set_option autoImplicit false

private theorem update_own (mask : BitVec 256) (witness : Nat) (inside : witness < 256) :
    (Sail.BitVec.update mask witness 1#1).getLsbD witness = true := by
  simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', inside]

private theorem validMask (allow : Int → SailM Bool) (n witness : Nat)
    (inRange : witness < n) (inMask : witness < 256)
    (valid : ∀ s t b, allow witness s = .ok b t → b = true)
    (mask result : BitVec 256) (s t : State)
    (h : (forIn (m := SailM) (RangeFold.bounds n) mask (setAllowed allow)) s = .ok result t) :
    result.getLsbD witness = true := by
  have loop (remaining start : Nat) (indexEq : start + remaining = n)
      (mask : BitVec 256) (s : State)
      (modular : ((start : Int) - (RangeFold.bounds n).start) % (RangeFold.bounds n).step = 0)
      (history : witness < start → mask.getLsbD witness = true)
      (run : IntRange.forIn'.loop (RangeFold.bounds n) (fun i _ x => setAllowed allow i x)
        mask (start : Int) modular s = .ok result t) :
      result.getLsbD witness = true := by
    induction remaining generalizing start s mask with
    | zero =>
      have outside : ¬ (start : Int) ∈ RangeFold.bounds n := by rw [RangeFold.mem_bounds]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right outside] at run
      change EStateM.Result.ok mask s = .ok result t at run
      have same := (EStateM.Result.ok.inj run).1
      rw [← same]
      exact history (by omega)
    | succ left ih =>
      have inside : (start : Int) ∈ RangeFold.bounds n := RangeFold.mem_bounds.mpr ⟨by omega, by
          omega⟩
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left inside] at run
      obtain ⟨step, u, hstep, hrest⟩ := Exception.bind_ok run
      unfold setAllowed at hstep
      obtain ⟨allowed, state, hallowed, hstep⟩ := Exception.bind_ok hstep
      let next := if allowed then BitVec.update mask start 1#1 else mask
      have checked : Sail.Int.toNatChecked (start : Int) = start := by simp [Sail.Int.toNatChecked]
      have hr : step = .yield next ∧ u = state := by
        simpa [checked, next, pure, EStateM.pure, eq_comm, and_comm] using hstep
      obtain ⟨hs, hu⟩ := hr
      rw [hs, hu] at hrest
      change IntRange.forIn'.loop (RangeFold.bounds n) (fun i _ x => setAllowed allow i x)
        next ((start + 1 : Nat) : Int) _ state = .ok result t at hrest
      apply ih (start + 1) (by omega) next state (by simp [RangeFold.bounds]) _ hrest
      intro passed
      by_cases same : witness = start
      · subst start
        have yes := valid s state allowed hallowed
        simp only [next, yes, ite_true, update_own mask witness inMask]
      · have past : witness < start := by omega
        cases allowed
        · exact history past
        · simp only [next, ite_true, IsaWitness.Std.Kit.BitFieldSummary.getLsbD_update_other _ _ _ _
            same]
          exact history past
  exact loop n 0 (Nat.zero_add n) mask s (by simp [RangeFold.bounds]) (by omega) h


private theorem mairZero (isA64 : Bool) (s : State) : mairAllows isA64 0 s = .ok true s := by
  cases isA64 <;> rfl

private theorem mairMask_nonempty (isA64 : Bool) (mask : BitVec 256) (s t : State)
    (run : (forIn (m := SailM) (RangeFold.bounds 256) 0#256 (setAllowed (mairAllows isA64))) s = .ok
        mask t) :
    mask.getLsbD 0 = true := by
  apply validMask (mairAllows isA64) 256 0 (by decide) (by decide) _ 0#256 mask s t run
  intro u v b hb
  change mairAllows isA64 (0 : Int) u = _ at hb
  rw [mairZero] at hb
  exact (EStateM.Result.ok.inj hb).1.symm

private theorem bp32Zero (context : Bool) (s : State) :
    C27bReservedBP32 0#4 context s = .ok false s := by
  cases context <;> rfl

private theorem bp64Zero (context : Bool) (s : State) :
    C27bReservedBP64 0#1 0#4 context s = .ok false s := by
  cases context <;> rfl

private theorem bpAllows_zero (isA64 context : Bool) (s : State) :
    bpAllows isA64 context 0 s = .ok true s := by
  cases isA64 <;> cases context <;> rfl

private theorem bpMask_nonempty (isA64 context : Bool) (mask : BitVec 256) (s t : State)
    (run : (forIn (m := SailM) (RangeFold.bounds 32) 0#256 (setAllowed (bpAllows isA64 context))) s
      = .ok mask t) :
    mask.getLsbD 0 = true := by
  apply validMask (bpAllows isA64 context) 32 0 (by decide) (by decide) _ 0#256 mask s t run
  intro u v b hb
  change bpAllows isA64 context (0 : Int) u = _ at hb
  rw [bpAllows_zero] at hb
  exact (EStateM.Result.ok.inj hb).1.symm


private theorem run_lift_bool {m : SailM Bool} {s : State} {v : Bool}
    (h : m s = .ok v s) : (liftM m : SailME Bool Bool) s = .ok (.ok v) s := by
  change ExceptT.run (ExceptT.lift m : SailME Bool Bool) s = _
  rw [ExceptT.run_lift]
  simp [Functor.map, EStateM.map, h]

private theorem controlOne (isBreakpoint : Bool) (s : State) :
    C27bReservedControl 0#2 0#1 0#1 1#2 isBreakpoint s = .ok false s := by
  unfold C27bReservedControl
  have hrme : HaveRME () s = .ok (featureAt s.regs .FEAT_RME) s := feature_run _ _
  have hsecure : HaveSecureEL2Ext () s = .ok (featureAt s.regs .FEAT_SEL2) s := feature_run _ _
  simp (config := {decide := true}) only [bind_assoc, pure_bind, Bool.and_false, Bool.false_and,
    Bool.true_and, Bool.and_true, Bool.or_true, Bool.false_or, Bool.or_false, Bool.not_true,
    Bool.not_false, ite_self, ↓reduceIte]
  unfold SailME.run PreSail.PreSailME.run
  simp only [ExceptT.run_bind, ExceptT.run_pure, run_lift_bool hrme, run_lift_bool hsecure,
    run_lift_bool (Regime.haveAArch32EL_run EL1 s), run_lift_bool (Regime.haveEL_run EL3 s),
    run_lift_bool (Regime.haveEL_run EL2 s), run_lift_bool (Regime.haveAArch64_run s)]
  cases isBreakpoint <;> cases e3 : Regime.haveEL s.regs EL3 <;>
    cases rme : featureAt s.regs .FEAT_RME <;>
     simp (config := {decide := true}) [ExceptT.run_bind, ExceptT.run_pure, run_lift_bool hrme,
      run_lift_bool hsecure, run_lift_bool (Regime.haveAArch32EL_run EL1 s),
      run_lift_bool (Regime.haveEL_run EL3 s), run_lift_bool (Regime.haveEL_run EL2 s),
      run_lift_bool (Regime.haveAArch64_run s), EStateM.bind, e3, rme]
  all_goals simp [bind, EStateM.bind, hrme, hsecure, Regime.haveAArch32EL_run, Regime.haveEL_run,
    Regime.haveAArch64_run, ExceptT.pure, ExceptT.map, ExceptT.run_map, ExceptT.run_lift,
        ExceptT.run_pure, Except.map,
    Functor.map, EStateM.map, pure, EStateM.pure, e3, rme,
    run_lift_bool (Regime.haveEL_run EL2 s), run_lift_bool (Regime.haveAArch64_run s),
    run_lift_bool (Regime.haveAArch32EL_run EL1 s)]

theorem mair_loop (isA64 : Bool) :
    C27bMAIR isA64 = (do
      let mask ← forIn (m := SailM) (RangeFold.bounds 256) 0#256 (setAllowed (mairAllows isA64))
      let selected ← C27bSelect mask
      pure (integer_subrange selected 7 0)) := by
  simp only [C27bMAIR, pure_bind, bind_pure]
  congr 2
  funext i mask
  simp only [setAllowed, mairAllows, bind_assoc, pure_bind]

theorem bp_loop (isA64 context : Bool) :
    C27bConstrainBP isA64 context = (do
      let disabled ← undefined_bool_at (← occLabel 1363) ()
      if disabled then
        let value ← undefined_bitvector_at (← occLabel 1364) 5
        pure (.Constraint_DISABLED, value)
      else
        let mask ← forIn (m := SailM) (RangeFold.bounds 32) 0#256 (setAllowed (bpAllows isA64
            context))
        let selected ← C27bSelect mask
        pure (.Constraint_UNKNOWN, integer_subrange selected 4 0)) := by
  unfold setAllowed bpAllows
  cases isA64 <;>
    simp [C27bConstrainBP, bind_assoc, pure_bind, bind_pure, RangeFold.bounds]
  all_goals first | rfl | congr 3


private theorem control_valid (isBreakpoint : Bool) (s : State) :
    controlAllows isBreakpoint 1 s = .ok true s := by
  change (C27bReservedControl 0#2 0#1 0#1 1#2 isBreakpoint >>= fun res => pure !res) s = _
  rw [Regime.bind_okS (controlOne isBreakpoint s)]
  rfl

theorem control_loop (isBreakpoint : Bool) :
    C27bConstrainControl isBreakpoint = (do
      let label ← occLabel 1378
      let disabled ← undefined_bool_at label ()
      if disabled then
        let value ← undefined_bitvector_at (← occLabel 1379) 6
        pure (.Constraint_DISABLED, value)
      else
        let mask ← forIn (m := SailM) (RangeFold.bounds 64) 0#256 (setAllowed (controlAllows
            isBreakpoint))
        let selected ← C27bSelect mask
        pure (.Constraint_UNKNOWN, integer_subrange selected 5 0)) := by
  unfold setAllowed controlAllows
  simp only [C27bConstrainControl, bind_assoc, pure_bind, bind_pure]
  rfl

private theorem simple_nsxb (s : State) :
    C27bSimpleAllowed .Unpredictable_RESERVEDNSxB 2 s = .ok true s := by
  change (HaveSecureEL2Ext () >>= fun b => pure (b || true)) s = _
  have h : HaveSecureEL2Ext () s = .ok (featureAt s.regs .FEAT_SEL2) s := feature_run _ _
  rw [Regime.bind_okS h]
  simp [pure, EStateM.pure]

omit hMF in
private def simpleWitness : Unpredictable → Nat
  | .Unpredictable_EL1TIMESTAMP => 1
  | .Unpredictable_RESERVEDNSxB => 2
  | _ => 0

private theorem simpleWitness_bound (which : Unpredictable) : simpleWitness which ≤ 2 := by
  cases which <;> decide

private theorem simpleWitness_allowed (which : Unpredictable) (s : State) :
    C27bSimpleAllowed which (simpleWitness which) s = .ok true s := by
  cases which <;> first | rfl | exact simple_nsxb s

private theorem simpleMask_nonempty (which : Unpredictable) (width : Nat) (widthBound : 2 ≤ width)
    (mask : BitVec 256) (s t : State)
    (run : (forIn (m := SailM) (RangeFold.bounds 256) 0#256 (setAllowed (simpleAllows which width)))
        s
      = .ok mask t) :
    mask.getLsbD (simpleWitness which) = true := by
  have bound := simpleWitness_bound which
  have powBound : (4 : Nat) ≤ 2 ^ width := Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide)
      widthBound
  have allowed : (simpleWitness which : Int) < (2 : Int) ^ width := by
    have powEq : (2 : Int) ^ width = ((2 ^ width : Nat) : Int) := by norm_cast
    omega
  apply validMask (simpleAllows which width) 256 (simpleWitness which) (by omega) (by omega) _
    0#256 mask s t run
  intro u v b hb
  simp only [simpleAllows, allowed, ↓reduceIte, simpleWitness_allowed] at hb
  exact (EStateM.Result.ok.inj hb).1.symm

theorem simple_loop (which : Unpredictable) (width : Nat) :
    ConstrainUnpredictableBits which width = (do
      if simpleBounded which then
        ArmFull.assert (width ≤b 8) "sail-inputs/27-armcert_c27b.sail:632.25-632.26"
        let mask ← forIn (m := SailM) (RangeFold.bounds 256) 0#256 (setAllowed (simpleAllows which
            width))
        let selected ← C27bSelect mask
        let c ← undefined_Constraint (← occLabel 544) ()
        pure (c, Sail.BitVec.castWidth (get_slice_int width selected 0))
      else
        let c ← undefined_Constraint (← occLabel 542) ()
        let value ← Sail.BitVec.castWidth <$> undefined_bitvector_at (← occLabel 543)
            (Sail.Int.toNatChecked width)
        pure (c, value)) := by
  unfold setAllowed simpleAllows simpleBounded
  simp [ConstrainUnpredictableBits, bind_assoc, Bool.or_assoc, RangeFold.bounds]
  rfl

theorem mairMask_selects (isA64 : Bool) (mask : BitVec 256) (s t : State)
    (run : (forIn (m := SailM) (RangeFold.bounds 256) 0#256 (setAllowed (mairAllows isA64))) s = .ok
        mask t) :
    ∃ i u, C27bSelect mask t = .ok i u :=
  c27bSelect_ok_of_allowed mask 0 (by decide) (mairMask_nonempty isA64 mask s t run) t

theorem bpMask_selects (isA64 context : Bool) (mask : BitVec 256) (s t : State)
    (run : (forIn (m := SailM) (RangeFold.bounds 32) 0#256 (setAllowed (bpAllows isA64 context))) s
      = .ok mask t) : ∃ i u, C27bSelect mask t = .ok i u :=
  c27bSelect_ok_of_allowed mask 0 (by decide) (bpMask_nonempty isA64 context mask s t run) t

theorem controlMask_selects (isBreakpoint : Bool) (mask : BitVec 256) (s t : State)
    (run : (forIn (m := SailM) (RangeFold.bounds 64) 0#256 (setAllowed (controlAllows
        isBreakpoint))) s
      = .ok mask t) : ∃ i u, C27bSelect mask t = .ok i u := by
  apply c27bSelect_ok_of_allowed mask 1 (by decide) _ t
  apply validMask (controlAllows isBreakpoint) 64 1 (by decide) (by decide) _
    0#256 mask s t run
  intro u v b hb
  change controlAllows isBreakpoint (1 : Int) u = _ at hb
  rw [control_valid] at hb
  exact (EStateM.Result.ok.inj hb).1.symm

theorem simpleMask_selects (which : Unpredictable) (width : Nat) (widthBound : 2 ≤ width)
    (mask : BitVec 256) (s t : State)
    (run : (forIn (m := SailM) (RangeFold.bounds 256) 0#256 (setAllowed (simpleAllows which width)))
        s
      = .ok mask t) : ∃ i u, C27bSelect mask t = .ok i u :=
  c27bSelect_ok_of_allowed mask (simpleWitness which)
    (Nat.lt_of_le_of_lt (simpleWitness_bound which) (by decide)) (simpleMask_nonempty which width
        widthBound mask s t run) t

open IsaWitness.Std.Translate.Proof in
/-- The bounded C27b selector used for the reserved tag-check mode always
has a valid choice. -/
theorem restcf_selector_runs (s : State) :
    Runs (ConstrainUnpredictableBits .Unpredictable_RESTCF 2) s (fun _ _ => True) := by
  rw [simple_loop]
  change Runs (do
    ArmFull.assert (2 ≤b 8) _
    let mask ← forIn (m := SailM) (RangeFold.bounds 256) 0#256
      (setAllowed (simpleAllows .Unpredictable_RESTCF 2))
    let selected ← C27bSelect mask
    let c ← undefined_Constraint (← occLabel 544) ()
    pure (c, Sail.BitVec.castWidth (get_slice_int 2 selected 0))) s _
  refine Runs.bind (Runs.assert rfl ?_)
  let step (mask : BitVec 256) (i : Nat) :=
    if i < 4 ∧ (i ≠ 3 ∨ featureAt s.regs .FEAT_MTE4 = true) then
      BitVec.update mask i 1#1 else mask
  have hStep (i : Nat) (_ : i < 256) (mask : BitVec 256) :
      setAllowed (simpleAllows .Unpredictable_RESTCF 2) (i : Int) mask s =
        .ok (.yield (step mask i)) s := by
    have allow : C27bSimpleAllowed .Unpredictable_RESTCF (i : Int) s =
        .ok ((i != 3) || featureAt s.regs .FEAT_MTE4) s := by
      unfold C27bSimpleAllowed
      simp only [show (Unpredictable.Unpredictable_RESTCF == .Unpredictable_EL2TIMESTAMP) = false
          from rfl,
        show (Unpredictable.Unpredictable_RESTCF == .Unpredictable_EL1TIMESTAMP) = false from rfl,
        show (Unpredictable.Unpredictable_RESTCF == .Unpredictable_RESERVEDNSxB) = false from rfl,
        show (Unpredictable.Unpredictable_RESTCF == .Unpredictable_RESTCF) = true from rfl,
        Bool.false_eq_true, ↓reduceIte]
      by_cases third : i = 3
      · subst i
        change HaveMTEAsymFaultExt () s = .ok (featureAt s.regs .FEAT_MTE4) s
        rw [HaveMTEAsymFaultExt, feature_run]
      · have other : ((i : Int) != 3) = true := bne_iff_ne.mpr (by omega)
        have nOther : (i != 3) = true := bne_iff_ne.mpr third
        simp only [other, nOther, Bool.true_or, ↓reduceIte]
        rfl
    unfold setAllowed simpleAllows step
    by_cases bound : i < 4
    · have range : (i : Int) < (2 : Int) ^ (2 : Nat) := by omega
      simp only [range, ↓reduceIte, bind, EStateM.bind, allow, Bool.or_eq_true, bne_iff_ne, bound,
          true_and,
        pure, EStateM.pure, Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg,
            Int.toNat_natCast]
    · have range : ¬ (i : Int) < (2 : Int) ^ (2 : Nat) := by omega
      simp only [range, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, Bool.false_eq_true,
          bound, false_and]
  have stepRun := RangeFold.runIndexed 256 (setAllowed (simpleAllows .Unpredictable_RESTCF 2))
    step (fun _ mask => mask) 0#256 s hStep
  refine Runs.bind ⟨_, _, stepRun, ?_⟩
  obtain ⟨v, t, chosen⟩ := simpleMask_selects .Unpredictable_RESTCF 2 (by decide) _ s s stepRun
  refine Runs.bind ⟨_, _, chosen, ?_⟩
  refine Runs.bind (Runs.occLabel _ fun label u _ => ?_)
  have draw : FrameOk (undefined_Constraint label ()) := by
    unfold undefined_Constraint
    frame_tac
  exact Runs.bind (Runs.frameOk draw fun _ _ _ => Runs.pure trivial)


end IsaWitness.Std.Census
end
