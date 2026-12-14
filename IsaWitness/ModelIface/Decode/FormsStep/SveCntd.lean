/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
public import IsaWitness.ModelIface.Decode.FormsStep.IntKit
public import IsaWitness.ModelIface.Decode.Groups.SVE
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases

/-!
# `ModelIface.Decode.FormsStep.SveCntd`: Step lemma for `CNTD_R_S__` (D1078)

Proves the `__DecodeA64` step equation for SVE `CNTD` (scalar) via certified routing
through `Groups.SVE` (`S07`, SEE 1349) and `SveAccessCheck.checkSVE_run`.
-/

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

namespace IsaWitness.ModelIface.Decode.FormsStep.SveCntd

def elementsFor (elements : Int) (pattern : BitVec 5) : Int :=
  match pattern.toNat with
  | 0 => elements
  | 1 => if elements ≥ 1 then 1 else 0
  | 2 => if elements ≥ 2 then 2 else 0
  | 3 => if elements ≥ 3 then 3 else 0
  | 4 => if elements ≥ 4 then 4 else 0
  | 5 => if elements ≥ 5 then 5 else 0
  | 6 => if elements ≥ 6 then 6 else 0
  | 7 => if elements ≥ 7 then 7 else 0
  | 8 => if elements ≥ 8 then 8 else 0
  | 9 => if elements ≥ 16 then 16 else 0
  | 10 => if elements ≥ 32 then 32 else 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 29 => elements - elements % 4
  | 30 => elements - elements % 3
  | 31 => elements
  | _ => 0

def countValue (imm4 : BitVec 4) (pattern : BitVec 5) (r : Regs) : BitVec 64 :=
  integer_subrange
    (elementsFor (lengthAt r / 64) pattern * ((imm4.toNat : Int) + 1)) 63 0

def finish (imm4 : BitVec 4) (pattern rd : BitVec 5) : Prog :=
  let result := GprResult.prog [1743] rd (countValue imm4 pattern)
  testRegs streaming (lengthSetup true result) (lengthSetup false result)

def available (r : Regs) : Bool :=
  featureAt r .FEAT_SVE || featureAt r .FEAT_SME

def undef : Prog :=
  Prog.raise fun _ => .Error_Undefined ()

def body (bti : Bool) (imm4 : BitVec 4) (pattern rd : BitVec 5) : Prog :=
  testRegs available
    (EodCases.eodW bti (checkSVE (finish imm4 pattern rd)))
    (EodCases.eodW bti undef)

private theorem cntd_cert :
    certifiedSegment Groups.SVE.catalog 7 0xfff0fc00#32 0x04e0e000#32 none 1349 [] = true := by
  decide +kernel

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

private theorem decodeTop_sve {real : Type} [Sail.SailReal real] (pc : Int) {word : BitVec 32}
    (htop : word &&& 0x1E000000#32 = 0x04000000#32) :
    (__DecodeA64 (real := real) pc word : SailM Unit) =
      __DecodeA64_SVE (real := real) pc word := by
  have z : (word.extractLsb' 25 4 == 0#4) = false :=
    Guard.determine_sound (.slice 25 4 0#4) htop (by decide +kernel)
  have one : (word.extractLsb' 25 4 == 1#4) = false :=
    Guard.determine_sound (.slice 25 4 1#4) htop (by decide +kernel)
  have two : (word.extractLsb' 25 4 == 2#4) = true :=
    Guard.determine_sound (.slice 25 4 2#4) htop (by decide +kernel)
  simp only [__DecodeA64, Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq,
    Nat.reduceSub, Nat.reduceAdd, z, one, two, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem field_size (imm4 : BitVec 4) (pattern rd : BitVec 5) :
    fld (78#12 +++ imm4 +++ 56#6 +++ pattern +++ rd) 22 2 = 3#2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, Sail.BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_imm4 (imm4 : BitVec 4) (pattern rd : BitVec 5) :
    fld (78#12 +++ imm4 +++ 56#6 +++ pattern +++ rd) 16 4 = imm4 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, Sail.BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_pattern (imm4 : BitVec 4) (pattern rd : BitVec 5) :
    fld (78#12 +++ imm4 +++ 56#6 +++ pattern +++ rd) 5 5 = pattern := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, Sail.BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rd (imm4 : BitVec 4) (pattern rd : BitVec 5) :
    fld (78#12 +++ imm4 +++ 56#6 +++ pattern +++ rd) 0 5 = rd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, Sail.BitVec.slice, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decode_cntd_dispatch {real : Type} [Sail.SailReal real]
    (pc : Int) (imm4 : BitVec 4) (pattern rd : BitVec 5) (s : State)
    (pinned : (78#12 +++ imm4 +++ 56#6 +++ pattern +++ rd) &&& 0xfff0fc00#32 = 0x04e0e000#32)
    (ready : Register.SEE.get s.regs < 1349) :
    (__DecodeA64 (real := real) pc (78#12 +++ imm4 +++ 56#6 +++ pattern +++ rd) : SailM Unit) s =
      decode_CNTD_R_S__ 3#2 imm4 pattern rd { s with regs := Register.SEE.set 1349 s.regs } := by
  let w : BitVec 32 := 78#12 +++ imm4 +++ 56#6 +++ pattern +++ rd
  have htop : w &&& 0x1E000000#32 = 0x04000000#32 :=
    top_of_mask pinned (by decide) (by decide)
  rw [decodeTop_sve pc htop, Groups.SVE.decodeSegments]
  simp only [Groups.SVE.S00.exactSegment, Groups.SVE.S01.exactSegment,
    Groups.SVE.S02.exactSegment, Groups.SVE.S03.exactSegment, Groups.SVE.S04.exactSegment,
    Groups.SVE.S05.exactSegment, Groups.SVE.S06.exactSegment, Groups.SVE.S07.exactSegment,
    Groups.SVE.S08.exactSegment, Groups.SVE.S09.exactSegment, Groups.SVE.S10.exactSegment,
    Groups.SVE.S11.exactSegment, Groups.SVE.S12.exactSegment, Groups.SVE.S13.exactSegment,
    Groups.SVE.S14.exactSegment, Groups.SVE.S15.exactSegment, Groups.SVE.S16.exactSegment,
    Groups.SVE.S17.exactSegment, Groups.SVE.S18.exactSegment, Groups.SVE.S19.exactSegment,
    Groups.SVE.S20.exactSegment, Groups.SVE.S21.exactSegment, Groups.SVE.S22.exactSegment,
    Groups.SVE.S23.exactSegment, Groups.SVE.S24.exactSegment, Groups.SVE.S25.exactSegment,
    Groups.SVE.S26.exactSegment, Groups.SVE.S27.exactSegment]
  let arm : Arm :=
    ⟨⟨.both (.slice 20 12 78#12) (.slice 10 6 56#6), 1349⟩,
      decode_CNTD_R_S__ (fld w 22 2) (fld w 16 4) (fld w 5 5) (fld w 0 5)⟩
  have hseg :
      runSegments (__DecodeA64_SVE__seg28 pc w)
        ((Groups.SVE.blocks (real := real) pc w).map (runSegment w)) s =
        arm.execute { s with regs := Register.SEE.set arm.route.see s.regs } :=
    findCertifiedSegment (Groups.SVE.blocks (real := real) pc w) 7 (by simp [Groups.SVE.blocks])
      (__DecodeA64_SVE__seg28 pc w) s none 1349 arm pinned (fun _ h => by cases h) ready
      [] (fun _ h => by cases h)
      (by rw [Groups.SVE.blocks_routes]; exact cntd_cert)
      (by rfl)
  change runSegments (__DecodeA64_SVE__seg28 pc w)
    ((Groups.SVE.blocks (real := real) pc w).map (runSegment w)) s = _
  rw [hseg]
  simp only [arm, w, field_size, field_imm4, field_pattern, field_rd]

private theorem decodePredCount_run (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (pattern : BitVec 5) :
    DecodePredCount pattern 64 s =
      .ok (elementsFor (lengthAt s.regs / 64) pattern)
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
        let count ← DecodePredCount pattern 64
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
      let count ← DecodePredCount pattern 64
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

theorem step_cntd {real : Type} [Sail.SailReal real]
    (imm4 : BitVec 4) (pattern rd : BitVec 5) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.CNTD_R_S__ s)
    (btiOn : featureAt s.regs .FEAT_BTI = bti)
    (pinned : (78#12 +++ imm4 +++ 56#6 +++ pattern +++ rd) &&& 0xfff0fc00#32 =
      0x04e0e000#32) :
    (__DecodeA64 (real := real) pc (78#12 +++ imm4 +++ 56#6 +++ pattern +++ rd) : SailM Unit) s =
      (BtiStep.decodePrefix 1349 [] (body bti imm4 pattern rd)).run s := by
  have hSee : Register.SEE.get s.regs < 1349 :=
    of_decide_eq_true (hBti.ready_see Form.CNTD_R_S__ s ready)
  rw [decode_cntd_dispatch pc imm4 pattern rd s pinned hSee]
  let t : State := { s with regs := Register.SEE.set 1349 s.regs }
  change decode_CNTD_R_S__ 3#2 imm4 pattern rd t = (body bti imm4 pattern rd).run t
  have cfg : ReadyBtiStep.ExecutionConfig t.regs :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
      ready.implementationParameters⟩
  have readyBti : featureAt t.regs .FEAT_BTI = bti := btiOn
  cases hs : featureAt t.regs .FEAT_SVE <;> cases hm : featureAt t.regs .FEAT_SME
  · simp only [decode_CNTD_R_S__, HaveSVE, HaveSME, hEnd.feature_run, hs, hm, Bool.not_false,
      Bool.false_or, Bool.false_eq_true, ite_false, ite_true, bind, EStateM.bind, hReg.pure_apply,
      body, testRegs, prog_test_run, available]
    exact hEod.eod_bind bti (sailThrow (.Error_Undefined ())) undef t readyBti cfg.aarch64
      cfg.aa64el0 rfl
  all_goals
    have avail : available t.regs = true := by simp [available, hs, hm]
    have lifted := hEod.eod_bind bti
      (do
        CheckSVEEnabled ()
        let count ← DecodePredCount pattern 64
        X_set (rd.toNat : Int) 64
          (integer_subrange (count *i ((imm4.toNat : Int) + 1)) 63 0) : SailM Unit)
      (checkSVE (finish imm4 pattern rd)) t readyBti cfg.aarch64 cfg.aa64el0
      (execBody_eq imm4 pattern rd t cfg avail)
    have hRdNat : Sail.Int.toNatChecked (rd.toNat : Int) = rd.toNat := by simp
    have hImmNat := imm4_nat imm4
    simpa only [decode_CNTD_R_S__, execute_CNTD_R_S__, hRdNat, hImmNat,
      show ((64 : Nat) : Int) = 64 from rfl, HaveSVE, HaveSME,
      hEnd.feature_run, hs, hm, Bool.not_false,
      Bool.not_true, Bool.false_or, Bool.true_or, Bool.false_eq_true, ite_false, ite_true,
      bind, EStateM.bind, hReg.pure_apply, body, testRegs, prog_test_run, avail] using lifted

end
end IsaWitness.ModelIface.Decode.FormsStep.SveCntd
