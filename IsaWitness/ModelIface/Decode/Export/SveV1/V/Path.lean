/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.BodyPath

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1
open SimdAccess SimdLength UserView BtiStep
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
variable [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
variable [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
variable [hRun : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
variable [hSimd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hBti : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hTrap : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts]
variable [hLen : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
variable [hGprRes : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]

variable [hProg : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

open IsaWitness.ModelIface

private theorem sameBumps (ks : List Nat) (s : State) : Same s (bumpsState ks s) := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

private theorem chain {s t u : State} (a : Same s t) (b : Same t u) : Same s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

/-- On a fault the exact input to the exception call preserves the complete
memory and event log, even when the length and host queries consumed draws. -/
inductive EventPath (s : State) (result : EStateM.Result (Sail.Error exception) State Unit) : Prop
  | normal (t : State) (ran : result = .ok () t)
  | undef (t : State) (same : Same s t) (ran : result = .error (.User (.Error_Undefined ())) t)
  | vector (t : State) (same : Same s t) (el : BitVec 2) (support : SupportsEl t el)
      (ran : result = (sveTrap el).run t)
  | fp (t : State) (same : Same s t) (el : BitVec 2) (support : SupportsEl t el)
      (ran : result = (fpTrap el).run t)
  | bti (t : State) (same : Same s t)
      (ran : result = AArch64_BranchTargetException (pcBits t) t)

private theorem eventEl3 (x : Prog) (s t : State) (same : Same s t)
    (ok : ∀ u, Finish.Returns x u) :
    EventPath s ((checkVectorEL3 false x).run t) := by
  simp only [checkVectorEL3, checkEL3, testRegs, hProg.run_test, vectorTrap,
    hProg.run_raise, Bool.false_eq_true, ite_false]
  split
  · split
    · exact .undef t same rfl
    · exact .vector t same EL3 (.inr (.inr rfl)) rfl
  · split
    · split
      · exact .undef t same rfl
      · exact .fp t same EL3 (.inr (.inr rfl)) rfl
    · obtain ⟨v, ran, _⟩ := ok t
      exact .normal v ran

private theorem eventEl2 (x : Prog) (r s : State) (start : Same r s)
    (ok : ∀ u, Finish.Returns x u) :
    EventPath r ((checkVectorEL2 false x).run s) := by
  let t := bumpsState (el2Sites s.regs) s
  have same := chain start (sameBumps (el2Sites s.regs) s)
  have tail := eventEl3 x r t same ok
  simp only [checkVectorEL2, hSimd.askEL2_run, testRegs, vectorTrap,
    Bool.false_eq_true, ite_false]
  split
  · rename_i on
    simp only [hProg.run_test]
    have enabled : el2At t.regs = true := by unfold t; rw [hBti.bumpsState_regs]; exact on
    have support : SupportsEl t EL2 := .inr (.inl ⟨rfl, enabled⟩)
    split
    · exact .vector t same EL2 (.inr (.inl ⟨rfl, enabled⟩)) rfl
    · split <;> split <;> first | exact tail | exact .fp t same EL2 support rfl
  · exact tail

private theorem eventCheck (x : Prog) (r s : State) (start : Same r s)
    (off : featureAt r.regs .FEAT_SME = false) (ok : ∀ u, Finish.Returns x u) :
    EventPath r ((checkSVE x).run s) := by
  let t := bumpsState (hostSites s.regs) (bumpState 1710 s)
  have mid : Same s t := sameBumps _ (bumpState 1710 s)
  have same := chain start mid
  have tail := eventEl2 x r t same ok
  have noSme : featureAt s.regs .FEAT_SME = false := start.1 ▸ off
  simp only [checkSVE, streaming, noSme, Bool.false_and, checkVectorMode, testRegs,
    hProg.run_test, hProg.run_bump, hSimd.askHost_run, hReg.bump_regs,
    vectorTrap, Bool.false_eq_true, ite_false]
  split
  · exact tail
  · simp only [hProg.run_test]
    split
    · exact .vector t same EL1 (.inl rfl) rfl
    · split
      · exact .fp t same EL1 (.inl rfl) rfl
      · exact tail

theorem eventGate (s t : State) (same : Same s t) (p : Prog) (b : Bool)
    (on : featureAt s.regs .FEAT_SVE = true)
    (off : featureAt s.regs .FEAT_SME = false) (normal : ∀ u, Finish.Returns p u) :
    EventPath s ((gate b (EodCases.eodW b (checkSVE p))).run t) := by
  have ht : enabled t.regs = true := by simp [enabled, same.1, on]
  have tail := eventCheck p s t same off normal
  simp only [gate, testRegs, hProg.run_test, ht, ite_true, EodCases.eodW]
  split
  · rw [hProg.run_test]
    split
    · refine .bti t same ?_
      obtain ⟨e, u, eq⟩ := (hAe.ae_bte (pcBits t)).err t
      unfold EodCases.bteCall
      rw [hProg.run_call]
      have err : (Call.exc (.branchTargetException (pcBits t))).run t = .error e u := eq
      rw [err, eq]
    · exact tail
  · exact tail

theorem eventLength (k : Nat → Prog) (b : Bool) (s : State)
    (on : featureAt s.regs .FEAT_SVE = true) (off : featureAt s.regs .FEAT_SME = false)
    (normal : ∀ vl u, Finish.Returns (k vl) u) :
    EventPath s ((withVL fun vl => gate b (EodCases.eodW b (checkSVE (k vl)))).run s) := by
  cases hs : streaming s.regs <;>
    simp only [withVL, testRegs, hProg.run_test, hs, Bool.false_eq_true, ite_false, ite_true,
      hLen.lengthSetup_run, hProg.run_peek] <;>
    exact eventGate s _ (sameBumps _ _) _ b on off (normal _)

open SveAccess

private theorem syndromeSame (s : State) : Same s (syndrome s).2 := by
  dsimp only [syndrome]
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private def LogEntry (s : State) (result : EStateM.Result (Sail.Error exception) State Unit) :=
  ∃ (t : State) (el : BitVec 2) (rec : ExceptionRecord), Same s t ∧ SupportsEl t el ∧
    rec.exceptype = .Exception_SVEAccessTrap ∧ rec.pavalid = false ∧
    result = AArch64_TakeException el rec t.regs._PC 0 t

private theorem vectorLog (s t : State) (same : Same s t)
    (el : BitVec 2) (support : SupportsEl t el) :
    LogEntry s ((enterTrap .Exception_SVEAccessTrap 0#25 el).run t) := by
  rw [hTrap.enterTrap_run]
  simp only [Bind.bind, EStateM.bind, hSimd.exceptionSyndrome_run, hEnd.thisInstrAddr_run]
  refine ⟨(syndrome t).2, el, _, chain same (syndromeSame t), ?_, ?_, ?_, rfl⟩
  · unfold SupportsEl at *
    rw [hSimd.syndrome_regs]
    exact support
  · rfl
  · rfl

theorem vectorEventEntry (s : State) (el : BitVec 2) (support : SupportsEl s el) :
    ∃ (t : State) (target : BitVec 2) (rec : ExceptionRecord), Same s t ∧ SupportsEl t target ∧
    rec.exceptype = .Exception_SVEAccessTrap ∧ rec.pavalid = false ∧
    (sveTrap el).run s = AArch64_TakeException target rec t.regs._PC 0 t := by
  change LogEntry s ((sveTrap el).run s)
  unfold sveTrap routeTrap
  split
  · subst el
    let t := BtiStep.bumpsState (el2Sites s.regs) s
    have same : Same s t := sameBumps _ _
    rw [hSimd.askEL2_run]
    by_cases h : el2At s.regs = true
    · simp only [h, ite_true, testRegs, hProg.run_test]
      split
      · exact vectorLog s t same EL2 (.inr (.inl ⟨rfl, same.1 ▸ h⟩))
      · exact vectorLog s t same EL1 (.inl rfl)
    · simp only [h]
      exact vectorLog s t same EL1 (.inl rfl)
  · exact vectorLog s s ⟨rfl, rfl, rfl, rfl⟩ el support

end IsaWitness.Std.SveV1
