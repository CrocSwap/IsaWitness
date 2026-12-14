/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveCntd
public import IsaWitness.ModelIface.Step.Interface.SveV1.P
public import IsaWitness.ModelIface.Decode.Interface.SveV1.R

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep.IntKit
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck


open IsaWitness.Std.SveV1 IsaWitness.ModelIface.Decode.SveV1
namespace IsaWitness.ModelIface.Decode.FormsStep.SveCntb

/-- At byte granularity the legal lengths include 64, 128 and 256 elements. -/
def elementsFor (n : Int) (pattern : BitVec 5) : Int :=
  match pattern.toNat with
  | 11 => if n ≥ 64 then 64 else 0
  | 12 => if n ≥ 128 then 128 else 0
  | 13 => if n ≥ 256 then 256 else 0
  | _ => SveCntd.elementsFor n pattern

def countValue (imm4 : BitVec 4) (pattern : BitVec 5) (r : Regs) : BitVec 64 :=
  integer_subrange
    (elementsFor (lengthAt r / 8) pattern * ((imm4.toNat : Int) + 1)) 63 0

def finish (imm4 : BitVec 4) (pattern rd : BitVec 5) : Prog :=
  let result := GprResult.prog [1743] rd (countValue imm4 pattern)
  testRegs streaming (lengthSetup true result) (lengthSetup false result)

open SveCntd (available undef)

def body (bti : Bool) (imm4 : BitVec 4) (pattern rd : BitVec 5) : Prog :=
  testRegs available
    (EodCases.eodW bti (checkSVE (finish imm4 pattern rd)))
    (EodCases.eodW bti undef)

private theorem imm4_nat (imm4 : BitVec 4) :
    ((Sail.Int.toNatChecked ((imm4.toNat : Int) + 1) : Nat) : Int) = (imm4.toNat : Int) + 1 := by
  revert imm4; decide

section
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

private theorem prog_test_run (p : State → Bool) (y n : Prog) (s : State) :
    (Prog.test p y n).run s = if p s then y.run s else n.run s := by
  cases h : p s <;> simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get, pure, EStateM.pure, h] <;> rfl

private theorem decodePredCount_run (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (pattern : BitVec 5) :
    DecodePredCount pattern 8 s =
      .ok (elementsFor (lengthAt s.regs / 8) pattern)
        (bumpState 1743 (BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s)) := by
  have vlRun := hLen.currentLength_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0
    cfg.implementationParameters
  have valid : ValidImplementedVectorLength (lengthAt s.regs) := hLen.roundedLength_valid _ _
  unfold DecodePredCount
  simp only [bind, EStateM.bind, vlRun]
  generalize lengthAt s.regs = vl at ⊢ valid
  simp only [ValidImplementedVectorLength, List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl | rfl <;>
    cases pattern with
    | ofFin i =>
      obtain ⟨n, bound⟩ := i
      iterate 32
        rcases n with _ | n
        · rfl
      omega

private theorem xSetSpec64 (rd : BitVec 5) (v : BitVec 64) (s : State) :
    X_set (rd.toNat : Int) 64 v s =
      .ok () { s with regs := IsaWitness.Std.Forms.AddSubShift.writeX64 rd v s.regs } := by
  rw [hGpr.x_write64_total_spec rd.toNat v s rd.isLt]
  unfold IsaWitness.Std.Forms.AddSubShift.writeX64
  split <;> rfl

private theorem finish_run (imm4 : BitVec 4) (pattern rd : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (finish imm4 pattern rd).run s =
      (do
        let count ← DecodePredCount pattern 8
        X_set (rd.toNat : Int) 64
          (integer_subrange (count *i ((imm4.toNat : Int) + 1)) 63 0) : SailM Unit) s := by
  have count := decodePredCount_run s cfg pattern
  have lengthRegs (stream : Bool) :
      (BtiStep.bumpsState (lengthSites stream s.regs) s).regs = s.regs :=
    hBti.bumpsState_regs _ _
  have one (t : State) : BtiStep.bumpsState [1743] t = bumpState 1743 t := rfl
  cases mode : streaming s.regs <;>
    simp only [finish, testRegs, prog_test_run, count, mode, Bool.false_eq_true,
      ite_false, ite_true,
      hLen.lengthSetup_run, hGprRes.run, countValue, lengthRegs, one, bind, EStateM.bind] <;>
    simpa only [hReg.bump_regs, lengthRegs, countValue] using
      (xSetSpec64 rd (countValue imm4 pattern s.regs)
        (bumpState 1743 (BtiStep.bumpsState (lengthSites _ s.regs) s))).symm

private theorem execBody_eq (imm4 : BitVec 4) (pattern rd : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (avail : available s.regs = true) :
    (do
      CheckSVEEnabled ()
      let count ← DecodePredCount pattern 8
      X_set (rd.toNat : Int) 64
        (integer_subrange (count *i ((imm4.toNat : Int) + 1)) 63 0) : SailM Unit) s =
      (checkSVE (finish imm4 pattern rd)).run s := by
  have hDone : (CheckSVEEnabled () >>= fun _ => Prog.done.run) s = (checkSVE .done).run s :=
    checkSVE_run .done s cfg avail
  have hCheck : CheckSVEEnabled () s = (checkSVE .done).run s := by
    simpa only [Bind.bind, EStateM.bind, Prog.run, pure, EStateM.pure] using
      (show CheckSVEEnabled () s = (CheckSVEEnabled () >>= fun _ => Prog.done.run) s by
        simp only [Bind.bind, EStateM.bind, Prog.run, pure, EStateM.pure]
        cases CheckSVEEnabled () s <;> rfl).trans hDone
  have hFull := checkSVE_run (finish imm4 pattern rd) s cfg avail
  rw [← hFull]
  simp only [bind, Bind.bind, EStateM.bind]
  cases hc : CheckSVEEnabled () s with
  | error e t => rfl
  | ok u t =>
    have hregs : t.regs = s.regs := checkSVE_preserves s t (hCheck.symm.trans hc)
    have cfg' : ReadyBtiStep.ExecutionConfig t.regs := by rw [hregs]; exact cfg
    exact (finish_run imm4 pattern rd t cfg').symm

theorem step_cntb {real : Type} [Sail.SailReal real]
    (route : Routes .cntb) (w : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : Ready .cntb s) (btiOn : featureAt s.regs .FEAT_BTI = bti)
    (pinned : w &&& 0xfff0fc00#32 = 0x0420e000#32) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      (BtiStep.decodePrefix 1346 []
        (body bti (fld w 16 4) (fld w 5 5) (fld w 0 5))).run s := by
  rw [(route w pinned).dispatch real pc s (decide_eq_true ready.seeLt)]
  let imm4 := fld w 16 4
  let pattern := fld w 5 5
  let rd := fld w 0 5
  let t : State := { s with regs := Register.SEE.set 1346 s.regs }
  change decode_CNTB_R_S__ (fld w 22 2) imm4 pattern rd t = (body bti imm4 pattern rd).run t
  have cfg : ReadyBtiStep.ExecutionConfig t.regs :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
      ready.implementationParameters⟩
  have readyBti : featureAt t.regs .FEAT_BTI = bti := btiOn
  cases hs : featureAt t.regs .FEAT_SVE <;> cases hm : featureAt t.regs .FEAT_SME
  · simp only [decode_CNTB_R_S__, HaveSVE, HaveSME, hEnd.feature_run, hs, hm, Bool.not_false,
      Bool.false_or, Bool.false_eq_true, ite_false, ite_true, bind, EStateM.bind, hReg.pure_apply,
      body, testRegs, prog_test_run, available]
    exact hEod.eod_bind bti (sailThrow (.Error_Undefined ())) undef t readyBti cfg.aarch64
      cfg.aa64el0 rfl
  all_goals
    have avail : available t.regs = true := by simp [available, hs, hm]
    have lifted := hEod.eod_bind bti
      (do
        CheckSVEEnabled ()
        let count ← DecodePredCount pattern 8
        X_set (rd.toNat : Int) 64
          (integer_subrange (count *i ((imm4.toNat : Int) + 1)) 63 0) : SailM Unit)
      (checkSVE (finish imm4 pattern rd)) t readyBti cfg.aarch64 cfg.aa64el0
      (execBody_eq imm4 pattern rd t cfg avail)
    have hRdNat : Sail.Int.toNatChecked (rd.toNat : Int) = rd.toNat := by simp
    have hImmNat := imm4_nat imm4
    simpa only [decode_CNTB_R_S__, execute_CNTB_R_S__, hRdNat, hImmNat,
      show ((8 : Nat) : Int) = 8 from rfl, HaveSVE, HaveSME,
      hEnd.feature_run, hs, hm, Bool.not_false,
      Bool.not_true, Bool.false_or, Bool.true_or, Bool.false_eq_true, ite_false, ite_true,
      bind, EStateM.bind, hReg.pure_apply, body, testRegs, prog_test_run, avail] using lifted

end
end IsaWitness.ModelIface.Decode.FormsStep.SveCntb
