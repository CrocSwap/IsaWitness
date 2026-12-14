/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit IsaWitness.Std.EodCases
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomicKit

variable
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Atomic.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]

open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Atomic.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts

def featGuard (feat : Feature) (m : SailM Unit) (fallback : SailM Unit) : SailM Unit :=
  fun s => if featureAt s.regs feat then m s else fallback s

def featGuardProg (feat : Feature) (p : Prog) : Prog :=
  .test (fun s => featureAt s.regs feat) p (.raise fun _ => .Error_Undefined ())

def lseBumpEodProg (bti : Bool) (site : Nat) (p : Prog) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_LSE)
    (.bump site (eodW bti p))
    (eodW bti (.raise fun _ => .Error_Undefined ()))

abbrev RangedDecodeEq {F : Type} (encode : F → BitVec 32) (execBody : F → SailM Unit)
    (form : Form) (occs : List Nat) : Prop :=
  ∀ (real : Type) [Sail.SailReal real] (x : F) (pc : Int) (s : State),
    UserReady form s →
    (__DecodeA64 (real := real) pc (encode x)) s =
      (EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x))
        (BtiStep.bumpsState occs { s with regs := Register.SEE.set form.seeIndex s.regs })

theorem featGuard_run (feat : Feature) (m : SailM Unit) (p : Prog) (s : State)
    (hm : m s = p.run s) :
    featGuard feat m (sailThrow (.Error_Undefined ())) s = (featGuardProg feat p).run s := by
  unfold featGuard featGuardProg
  rw [run_test]
  cases h : featureAt s.regs feat
  · simp only [Bool.false_eq_true, ↓reduceIte, run_raise, sailThrow, throw,
      MonadExceptOf.throw, EStateM.throw]; rfl
  · simp only [↓reduceIte, hm]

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
  rw [run_test]
  refine (bind_okS (feature_run .FEAT_LSE s)).trans ?_
  cases hf : featureAt s.regs .FEAT_LSE
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    exact eod_bind bti _ _ s hb nrw aa64 rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_bump]
    obtain ⟨a, ha⟩ := hdead
    refine (bind_okS ha).trans ?_
    exact eod_bind bti m p (bumpState site s) hb nrw aa64 hm

theorem state_of_end_ok (s t : State) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (h : __ArmCertEndOfDecode () s = .ok () t) : s = t := by
  cases hb : featureAt s.regs .FEAT_BTI
  · simpa only [eod_off s hb, EStateM.Result.ok.injEq, true_and] using h
  · rw [eod_on_btc s hb nrw aa64, btc_run s hb nrw aa64] at h
    cases fault : btiFault s
    · simpa only [fault, Bool.false_eq_true, ↓reduceIte, EStateM.Result.ok.injEq, true_and] using h
    · simp only [fault, ↓reduceIte, bteAt_run] at h
      obtain ⟨e, t', he⟩ := (ae_bte (pcBits s)).err s
      rw [he] at h
      contradiction

theorem move_after_end (f : Feature) (s : State) (yes no : SailM Unit)
    (nrw : s.regs.PSTATE.nRW = 0#1) (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => if featureAt s.regs f then yes else no) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => featGuard f yes no) s := by
  simp only [EStateM.bind]
  cases he : __ArmCertEndOfDecode () s
  · rename_i a t
    cases a
    have ht := state_of_end_ok s t nrw aa64 he
    subst t
    exact sail_ite_apply _ _ _ _
  · rfl

theorem ranged_bti_eod_run {F : Type} {form : Form} {encode : F → BitVec 32}
    {execBody : F → SailM Unit} {execSpec : F → Prog} {occs : List Nat}
    (hdec : RangedDecodeEq encode execBody form occs)
    (hexec : ExecEqM execBody execSpec) :
    EodDecodeEq form encode (fun b x => btiProg b (execSpec x)) occs := by
  intro b real _ x pc s ready hb
  rw [hdec real x pc s ready]
  have hm := memReady_decode form.seeIndex occs (memReady_of ready)
  simp only [BtiStep.decodePrefix, run_setRegs, run_bumps, btiProg]
  have hb' : featureAt (BtiStep.bumpsState occs
      { s with regs := Register.SEE.set form.seeIndex s.regs }).regs .FEAT_BTI = b := by
    simpa [bumpsState_regs, featureAt] using hb
  exact eod_bind b (execBody x) (execSpec x) _ hb' hm.nRW hm.aa64el0 (hexec x _ hm)

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreAtomicKit
