/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.Memory.Defs.MemFeatureGate
import IsaWitness.ModelIface.Step.Kit.Memory.Defs.MemFeatureGate
public import IsaWitness.ModelIface.Step.Kit.Memory.Internal.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# LOAD/STORE kit: Feature-gated memory step helpers (`MemFeatureGate`)

Provides:
* `featGuardProg` / `featGuardProg_reads` / `featGuard_run` + `MemFeatureGate.spec_step` for
    feature-gated
  memory forms without pre-EOD draws (`CAS*`, `SWP*`).
* `lseBumpEodProg` / `lseBumpEodProg_reads` / `lseBumpEod_run` for `FEAT_LSE`-gated memory forms
    that
  draw a dead site (`4368`) before `__ArmCertEndOfDecode ()` on the enabled path
      (`LDADD*`..`LDUMIN*`),
  consuming `EodCases.spec` directly.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.MemStep IsaWitness.Std.FeatureGate
    IsaWitness.Std.EodCases
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.MemFeatureGate

variable {F : Type}

theorem featGuardProg_reads (feat : Feature) {p : Prog} (hp : p.Reads ldstReads) :
    (featGuardProg feat p).Reads ldstReads :=
  .test (fun _ _ h => IsaWitness.Std.FeatureGate.feature_agree feat h
    (List.mem_append_right _ (by decide))) hp (.raise fun _ _ _ => rfl)

theorem featGuard_run (feat : Feature) (m : SailM Unit) (p : Prog) (s : State)
    (hm : m s = p.run s) :
    FeatureGate.guard feat m (sailThrow (.Error_Undefined ())) s =
      (featGuardProg feat p).run s := by
  unfold FeatureGate.guard featGuardProg
  rw [Prog.run_test]
  cases h : featureAt s.regs feat
  · simp only
      [Bool.false_eq_true, ↓reduceIte, Prog.run_raise, sailThrow, throw, MonadExceptOf.throw, EStateM.throw]; rfl
  · simp only [↓reduceIte, hm]

theorem lseBumpEodProg_reads (bti : Bool) (site : Nat) {p : Prog} (hp : p.Reads ldstReads) :
    (lseBumpEodProg bti site p).Reads ldstReads :=
  .test (fun _ _ h => IsaWitness.Std.FeatureGate.feature_agree .FEAT_LSE h
    (List.mem_append_right _ (by decide)))
    (.bump (eodW_reads btiReads_sub_ldstReads bti hp))
    (eodW_reads btiReads_sub_ldstReads bti (.raise fun _ _ _ => rfl))

theorem lseBumpEod_run (bti : Bool) (site : Nat) (deadDraw : SailM MemAtomicOp)
    (m : SailM Unit) (p : Prog) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hdead : ∃ a, deadDraw s = .ok a (bumpState site s))
    (hm : m (bumpState site s) = p.run (bumpState site s)) :
    ((do
      let w ← HaveAtomicExt ()
      if (!w : Bool) then do
        __ArmCertEndOfDecode ()
        sailThrow (.Error_Undefined ())
      else do
        let _ ← deadDraw
        __ArmCertEndOfDecode ()
        m) : SailM Unit) s = (lseBumpEodProg bti site p).run s := by
  unfold HaveAtomicExt lseBumpEodProg
  rw [Prog.run_test]
  refine (bind_okS (feature_run .FEAT_LSE s)).trans ?_
  cases hf : featureAt s.regs .FEAT_LSE
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    exact eod_bind bti _ _ s hb nrw aa64 rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bump]
    obtain ⟨a, ha⟩ := hdead
    refine (bind_okS ha).trans ?_
    exact eod_bind bti m p (bumpState site s) hb nrw aa64 hm

theorem step_off {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F}
    {ks : List Nat}
    (hdec : RangedBtiStep.DecodeEq enc body f ks) (hexec : ExecEqM body E) (real : Type)
        [SailReal real]
    (x : F) (pc : Int) (s : State) (ready : UserReady f s)
        (h : (caseOff E f.seeIndex ks).ctx.Holds s.regs) :
    __DecodeA64 (real := real) pc (enc x) s = ((caseOff E f.seeIndex ks).prog real x).run s := by
  have hbti : featureAt s.regs .FEAT_BTI = false := by
    have := h _ (List.Mem.head _); simpa [Atom.holds] using this
  rw [hdec real x pc s ready]
  simp only [caseOff, decodePrefix, Prog.run_setRegs, run_bumps]
  have hm := memReady_decode f.seeIndex ks (memReady_of ready)
  generalize hs2 : bumpsState ks { s with regs := Register.SEE.set f.seeIndex s.regs } = s2 at hm
  have hb2 : featureAt s2.regs .FEAT_BTI = false := by rw [← hs2, bumpsState_regs]; exact hbti
  simp only [EStateM.bind, eod_off s2 hb2]
  exact hexec x _ hm

theorem step_on {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F}
    {ks : List Nat}
    (hdec : RangedBtiStep.DecodeEq enc body f ks) (hexec : ExecEqM body E) (real : Type)
        [SailReal real]
    (x : F) (pc : Int) (s : State) (ready : UserReady f s)
        (h : (caseOn E f.seeIndex ks).ctx.Holds s.regs) :
    __DecodeA64 (real := real) pc (enc x) s = ((caseOn E f.seeIndex ks).prog real x).run s := by
  have hbti : featureAt s.regs .FEAT_BTI = true := by
    have := h _ (List.Mem.head _); simpa [Atom.holds] using this
  rw [hdec real x pc s ready]
  simp only [caseOn, decodePrefix, Prog.run_setRegs, run_bumps, Prog.run_test]
  have hm := memReady_decode f.seeIndex ks (memReady_of ready)
  generalize hs2 : bumpsState ks { s with regs := Register.SEE.set f.seeIndex s.regs } = s2 at hm
  have hb2 : featureAt s2.regs .FEAT_BTI = true := by rw [← hs2, bumpsState_regs]; exact hbti
  simp only [EStateM.bind, eod_on_btc s2 hb2 hm.nRW hm.aa64el0, btc_run s2 hb2 hm.nRW hm.aa64el0]
  cases hb : btiFault s2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hexec x _ hm
  · simp only [↓reduceIte, Prog.run_call, Call.run, Exc.run, bteAt_run]
    obtain ⟨e, s', he⟩ := (ae_bte (pcBits s2)).err s2
    rw [he]

/-- Step theorem for a feature-gated memory form (`RangedBtiStep.DecodeEq` + `MemStep.ExecEqM`). -/
theorem spec_step {f : Form} {E : ExecSpec F} {ks : List Nat} {enc : F → BitVec 32}
    {em ei eo hidx hfl}
    {body : F → SailM Unit} (hdec : RangedBtiStep.DecodeEq enc body f ks) (hexec : ExecEqM body E) :
    StepTheorem (BtiStep.spec (f := f) E ks enc em ei eo hidx hfl) := by
  intro c hc real _ x pc s ready hctx
  rcases List.mem_cons.1 hc with rfl | hc
  · exact step_off hdec hexec real x pc s ready hctx
  rcases List.mem_cons.1 hc with rfl | hc
  · exact step_on hdec hexec real x pc s ready hctx
  cases hc


end IsaWitness.Std.LdstKit.MemFeatureGate
