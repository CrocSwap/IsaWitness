/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public meta import Lean.Elab.Tactic
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacAddressQueries
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacCompute
public import IsaWitness.Std.Kit.LoadStore.Align
public import IsaWitness.Std.Kit.ReadyBtiStep
public import IsaWitness.Std.Base.Draw
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemControlNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

public section

/-! Actual pointer stripping and signing under the signed GB10 VHE address controls. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.SimdAccess

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Lean Elab Tactic Meta in
local elab "split_pac_mask" guard:ident : tactic => withMainContext do
  let expected ← instantiateMVars (← (← getMainGoal).getType)
  let some maskTest := expected.find? (fun e => e.isAppOf ``IsZero)
    | throwError "missing PAC mask test"
  let some conditional := expected.find? (fun e =>
    e.isAppOfArity ``ite 5 && ((e.getArg! 1).find? (· == maskTest)).isSome)
    | throwError "missing PAC conditional"
  let condition ← Term.exprToSyntax (conditional.getArg! 1)
  evalTactic (← `(tactic| by_cases $guard : $condition))

def RegsBottom48 (r : Regs) : Prop :=
  ∀ top t, t.regs = r → ∃ u, CalculateBottomPACBit top t = .ok 48 u ∧ u.regs = r

def RegsVheRegime (r : Regs) : Prop :=
  ∀ t : State, t.regs = r → ∃ u, TranslationRegime EL0 t = .ok .Regime_EL20 u ∧ u.regs = r

private theorem addPACPrefix_run (s : State) :
    ∃ x y z, (do
      let x ← undefined_bitvector_at (← occLabel 1296) 64
      let y ← undefined_bitvector_at (← occLabel 1297) 64
      let z ← undefined_bitvector_at (← occLabel 1298) 1
      pure (x, y, z) : SailM (BitVec 64 × BitVec 64 × BitVec 1)) s =
      .ok (x, y, z) (skipState [1296,1297,1298] s) := ⟨_, _, _, rfl⟩

theorem addPACInstr_returns_frame (ptr modifier : BitVec 64) (key : BitVec 128) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (host : hostAt s.regs = true)
    (regime : RegsVheRegime s.regs) (bottom : RegsBottom48 s.regs)
    (pauth2 : featureAt s.regs .FEAT_PAuth2 = true)
    (constant : featureAt s.regs .FEAT_CONSTPACFIELD = true)
    (noEpac : featureAt s.regs .FEAT_EPAC = false)
    (noImp : featureAt s.regs .FEAT_PACIMP = false)
    (qarma3 : featureAt s.regs .FEAT_PACQARMA3 = true) :
    ∃ out t, AddPAC ptr modifier key false s = .ok out t ∧ Register.RC.set (Register.RC.get s.regs) t.regs = s.regs := by
  let a1 := bumpState 1296 s
  let a2 := bumpState 1297 a1
  let a := bumpState 1298 a2
  have take1 : ∃ x, undefined_bitvector_at (nextLabel 1296 s) 64 a1 = .ok x a1 := ⟨_, rfl⟩
  have take2 : ∃ x, undefined_bitvector_at (nextLabel 1297 a1) 64 a2 = .ok x a2 := ⟨_, rfl⟩
  have take3 : ∃ x, undefined_bitvector_at (nextLabel 1298 a2) 1 a = .ok x a := ⟨_, rfl⟩
  obtain ⟨_, draw1⟩ := take1
  obtain ⟨_, draw2⟩ := take2
  obtain ⟨_, draw3⟩ := take3
  obtain ⟨tbi, b, tb, bRegs⟩ := effectiveTBI_el0_returns ptr a cfg.noAArch32Above
  obtain ⟨c, mt, cRegs⟩ := effectiveMTX_instr_el0 ptr b (bRegs.symm ▸ cfg.noAArch32Above)
  have cStable : c.regs = s.regs := cRegs.trans bRegs
  obtain ⟨d, dRegime, dStable⟩ := regime c cStable
  have range : PtrHasUpperAndLowerAddRanges () c = .ok true d := by
    have elC : (Register.PSTATE.get c.regs).EL = EL0 := cStable.symm ▸ cfg.el0
    simp only [PtrHasUpperAndLowerAddRanges, Bind.bind, EStateM.bind, PreSail.readReg_apply,
      elC, dRegime, pure, EStateM.pure]
    rfl
  let r1 := skipState (LdstKit.regime0Sites s.regs) d
  let r2 := skipState (LdstKit.regime0Sites s.regs) r1
  let r3 := skipState (LdstKit.regime0Sites s.regs) r2
  have state1 : r1.regs = s.regs := (skipState_regs _ _).trans dStable
  have state2 : r2.regs = s.regs := (skipState_regs _ _).trans state1
  have state3 : r3.regs = s.regs := (skipState_regs _ _).trans state2
  have s1 (t : State) (same : t.regs = s.regs) :
      S1TranslationRegime__1 () t = .ok EL2 (skipState (LdstKit.regime0Sites s.regs) t) := by
    have el : (Register.PSTATE.get t.regs).EL = EL0 := same.symm ▸ cfg.el0
    have exactRegime := LdstKit.s1Regime0_run' t (same.symm ▸ cfg.noAArch32Above) (same.symm ▸ cfg.aa64el0)
    simp only [S1TranslationRegime__1, Bind.bind, EStateM.bind, PreSail.readReg_apply, el, exactRegime,
      LdstKit.regime0, pstate_get, cfg.el0, same, host, ↓reduceIte]
    change S1TranslationRegime EL0 t = _
    rw [exactRegime]
    simp only [same, LdstKit.regime0, host, ↓reduceIte]
  have region1 : S1TranslationRegime__1 () d = .ok EL2 r1 := s1 d dStable
  have region2 : S1TranslationRegime__1 () r1 = .ok EL2 r2 := s1 r1 state1
  have region3 : S1TranslationRegime__1 () r2 = .ok EL2 r3 := s1 r2 state2
  have everyBottom (top : BitVec 1) :
      ∃ u, CalculateBottomPACBit top r3 = .ok 48 u ∧ u.regs = s.regs := bottom top r3 state3
  have addPrefix1 : bumpState 1296 s = a1 := rfl
  have addPrefix2 : bumpState 1297 a1 = a2 := rfl
  have addPrefix3 : bumpState 1298 a2 = a := rfl
  have sourceEl : (Register.PSTATE.get a.regs).EL = EL0 := cfg.el0
  have bEl : (Register.PSTATE.get b.regs).EL = EL0 := bRegs.symm ▸ cfg.el0
  have pauth2_R3 : featureAt r3.regs .FEAT_PAuth2 = true := state3.symm ▸ pauth2
  have const_R3 : featureAt r3.regs .FEAT_CONSTPACFIELD = true := state3.symm ▸ constant
  let c0 := Register.TCR_EL2.get s.regs
  have state3Tcr : Register.TCR_EL2.get r3.regs = c0 := congrArg _ state3
  simp (config := {decide := true}) only [AddPAC, Bind.bind, EStateM.bind, occLabel_run,
    addPrefix1, addPrefix2, addPrefix3, draw1, draw2, draw3, PreSail.readReg_apply,
    sourceEl, bEl, tb, mt, range, region1, region2, region3, state3Tcr, pauth2_R3,
    HaveEnhancedPAC2, feature_run, ConstPACField, pure, EStateM.pure, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, ArmFull.assert, PreSail.assert]
  cases hi : (_get_TCR_EL2_Type_TBI1 c0 == 1#1) <;>
    cases lo : (_get_TCR_EL2_Type_TBI0 c0 == 1#1) <;>
    cases hDisable : (_get_TCR_EL2_Type_TBID1 c0 == 0#1) <;>
    cases lDisable : (_get_TCR_EL2_Type_TBID0 c0 == 0#1) <;>
    simp only [hi, lo, hDisable, lDisable, pauth2_R3, const_R3, ↓reduceIte, Bool.false_eq_true,
      EStateM.bind, PreSail.readReg_apply, state3Tcr, EStateM.pure, feature_run]
  all_goals
    obtain ⟨u, position, regs⟩ := everyBottom
      (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access ptr 55)]))
    rw [position]
    cases tagging : (tbi == 1#1) <;>
      simp (config := {decide := true}) only [tagging, Bind.bind, EStateM.bind, EStateM.pure,
        pure, BitVec.reduceBEq, Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte,
        ArmFull.assert, PreSail.assert]
    all_goals
      have imp : featureAt u.regs .FEAT_PACIMP = false := regs.symm ▸ noImp
      have algo : featureAt u.regs .FEAT_PACQARMA3 = true := regs.symm ▸ qarma3
      simp only [computePAC_auth_qarma3 _ _ _ _ u imp algo]
      let sel := BitVec.setWidth 1 (BitVec.join1 [(BitVec.access ptr 55)])
      let extfield := BitVec.replicateBits sel 64
      let ext : BitVec 64 := if (tbi == 1#1) then
        Sail.BitVec.castWidth (((Sail.BitVec.extractLsb ptr 63 56) +++
          (Sail.BitVec.extractLsb extfield (Sail.Int.toNatChecked ((56 -i (48 : Int)) -i 1)) 0)) +++
          (Sail.BitVec.extractLsb ptr (Sail.Int.toNatChecked ((48 : Int) -i 1)) 0))
        else Sail.BitVec.castWidth ((Sail.BitVec.extractLsb extfield
          (Sail.Int.toNatChecked ((64 -i (48 : Int)) -i 1)) 0) +++
          (Sail.BitVec.extractLsb ptr (Sail.Int.toNatChecked ((48 : Int) -i 1)) 0))
      obtain ⟨code, v, computed⟩ := computePACQARMA3_returns ext modifier
        (Sail.BitVec.extractLsb key 127 64) (Sail.BitVec.extractLsb key 63 0) u
      have frame := (computePACQARMA3_frame _ _ _ _ code u v computed).1
      have unchanged (f : Feature) : featureAt v.regs f = featureAt s.regs f := by
        change featureAt (Register.RC.set (Register.RC.get u.regs) v.regs) f = _
        rw [frame, regs]
      have enhanced : featureAt v.regs .FEAT_PAuth2 = true := (unchanged _).trans pauth2
      have epac : featureAt v.regs .FEAT_EPAC = false := (unchanged _).trans noEpac
      dsimp only [ext, extfield, sel] at computed
      simp only [tagging, Bool.false_eq_true, ↓reduceIte] at computed
      rw [computed]
      dsimp only
      split_pac_mask signExt <;> simp only [signExt, HaveEnhancedPAC, feature_run, epac, enhanced, Bind.bind, EStateM.bind,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, EStateM.pure]
      all_goals exact ⟨_, _, rfl, by simpa only [regs] using frame.trans regs⟩

theorem addPACInstr_returns (ptr modifier : BitVec 64) (key : BitVec 128) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (host : hostAt s.regs = true)
    (regime : RegsVheRegime s.regs) (bottom : RegsBottom48 s.regs)
    (pauth2 : featureAt s.regs .FEAT_PAuth2 = true)
    (constant : featureAt s.regs .FEAT_CONSTPACFIELD = true)
    (noEpac : featureAt s.regs .FEAT_EPAC = false)
    (noImp : featureAt s.regs .FEAT_PACIMP = false)
    (qarma3 : featureAt s.regs .FEAT_PACQARMA3 = true) :
    ∃ out t, AddPAC ptr modifier key false s = .ok out t := by
  obtain ⟨out, t, ran, _⟩ := addPACInstr_returns_frame ptr modifier key s cfg host regime bottom
    pauth2 constant noEpac noImp qarma3
  exact ⟨out, t, ran⟩



theorem stripInstr_returns (ptr : BitVec 64) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (bottom : RegsBottom48 s.regs) :
    ∃ out t, Strip ptr false s = .ok out t ∧ t.regs = s.regs := by
  let a := bumpState 1292 s
  obtain ⟨junk, took⟩ := undef_pure (.bits 64) trivial (nextLabel 1292 s) a
  have draw : undefined_bitvector_at (nextLabel 1292 s) 64 a = .ok junk a := took
  have aDef : bumpState 1292 s = a := rfl
  obtain ⟨tbi, b, tb, bRegs⟩ := effectiveTBI_el0_returns ptr a cfg.noAArch32Above
  obtain ⟨c, mt, cRegs⟩ := effectiveMTX_instr_el0 ptr b (bRegs.symm ▸ cfg.noAArch32Above)
  let top := (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access ptr 55)]))
  obtain ⟨d, bottomRun, dRegs⟩ := bottom top c (cRegs.trans bRegs)
  have elA : (Register.PSTATE.get a.regs).EL = EL0 := cfg.el0
  have elB : (Register.PSTATE.get b.regs).EL = EL0 := bRegs.symm ▸ cfg.el0
  cases tbOn : (tbi == 1#1) <;>
    simp (config := {decide := true}) only [Strip, Bind.bind, EStateM.bind, occLabel_run, aDef, draw,
      PreSail.readReg_apply, elA, elB, tb, mt, show BitVec.setWidth 1 (BitVec.join1 [BitVec.access ptr 55]) = top from rfl,
      bottomRun, tbOn, Bool.not_false, Bool.and_false, Bool.false_and, BitVec.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, ArmFull.assert, PreSail.assert, pure, EStateM.pure]
  all_goals exact ⟨_, _, rfl, dRegs⟩

theorem stripHintExecute_noME (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (bottom : RegsBottom48 s.regs) :
    NoME (execute_aarch64_instrs_integer_pac_strip_dp_1src 30 false) s ∧
      NoSee (execute_aarch64_instrs_integer_pac_strip_dp_1src 30 false s) := by
  let x := s.regs.gpr[30]!
  have rd : X_read ((30 : Nat) : Int) 64 s = .ok x s := Regs.x_read64_total_spec 30 s (by decide)
  cases enabled : featureAt s.regs .FEAT_PAuth
  · exact outcomes_of_eq (show execute_aarch64_instrs_integer_pac_strip_dp_1src 30 false s =
        (pure () : SailM Unit) s by
      simp only [execute_aarch64_instrs_integer_pac_strip_dp_1src, HavePACExt, feature_run, enabled,
        Bind.bind, EStateM.bind, Bool.false_eq_true, ↓reduceIte])
      ⟨noME_pure () s, trivial⟩
  · obtain ⟨value, t, out, _⟩ := stripInstr_returns x s cfg bottom
    have wr := Regs.x_write64_total_spec 30 value t (by decide)
    let final := if (30 : Nat) = 31 then t else {t with regs := {t.regs with gpr := t.regs.gpr.setIfInBounds 30 value}}
    have actual : execute_aarch64_instrs_integer_pac_strip_dp_1src 30 false s = .ok () final := by
      simp only [execute_aarch64_instrs_integer_pac_strip_dp_1src, HavePACExt, feature_run, enabled,
        Bind.bind, EStateM.bind, ↓reduceIte]
      rw [rd]
      dsimp only
      rw [out]
      dsimp only
      exact wr
    exact ⟨noME_of_ok actual, by rw [actual]; trivial⟩


end IsaWitness.Chip.GB10
end
