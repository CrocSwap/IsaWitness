/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Kit.Reads
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.IntegerPac.Table0
public import IsaWitness.Forms.SimdFpPair.Table0
public import IsaWitness.Forms.Sve.Table0
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.VectorArithmetic.Table0
public import IsaWitness.Forms.VectorArithmetic.Table1
public import IsaWitness.Forms.VectorArithmetic.Table2
public import IsaWitness.Forms.VectorLogical.Table0
import IsaWitness.Forms.Branch.Data
import IsaWitness.Forms.IntegerPac.Data
import IsaWitness.Forms.SimdFpPair.Data
import IsaWitness.Forms.System.Data
import IsaWitness.Forms.VectorLogical.Data
import IsaWitness.Forms.VectorArithmetic.Data7
import IsaWitness.Forms.VectorArithmetic.Data8
import IsaWitness.Forms.VectorArithmetic.Data9
import IsaWitness.Forms.Sve.Data

set_option autoImplicit false
namespace IsaWitness.Forms.Table.ReadsMisc
open IsaWitness.Std IsaWitness.ModelIface IsaWitness.Forms.Impl IsaWitness.Forms.Kit.Reads

private theorem bti_self : ∀ l ∈ BtiStep.btiReads, l ∈ BtiStep.btiReads := fun _ h => h
private theorem sfp_bti : ∀ l ∈ BtiStep.btiReads, l ∈ Forms.ScalarFP.reads := list_sub_of_all rfl
private theorem sfp_feat : Loc.field RField.FeatureImpl ∈ Forms.ScalarFP.reads := by decide
private theorem vr_bti : ∀ l ∈ BtiStep.btiReads, l ∈ VectorResult.reads := list_sub_of_all rfl
private theorem vr_feat : Loc.field RField.FeatureImpl ∈ VectorResult.reads := by decide
private theorem pac_bti : ∀ l ∈ BtiStep.btiReads, l ∈ Forms.System.PacHint.reads :=
  list_sub_of_all rfl
private theorem pac_feat : Loc.field RField.FeatureImpl ∈ Forms.System.PacHint.reads := by decide
private theorem ldst_bti : ∀ l ∈ BtiStep.btiReads, l ∈ LdstKit.ldstReads := list_sub_of_all rfl
private theorem ldst_feat : Loc.field RField.FeatureImpl ∈ LdstKit.ldstReads := by decide
private theorem cond_bti : ∀ l ∈ BtiStep.btiReads, l ∈ Forms.Branch.Cond.reads :=
  list_sub_of_all rfl
private theorem cond_feat : Loc.field RField.FeatureImpl ∈ Forms.Branch.Cond.reads := by decide
private theorem gcsb_bti : ∀ l ∈ BtiStep.btiReads, l ∈ Forms.Branch.GCSB.reads :=
  list_sub_of_all rfl
private theorem gcsb_feat : Loc.field RField.FeatureImpl ∈ Forms.Branch.GCSB.reads := by decide
private theorem pauth_feat : Loc.field RField.FeatureImpl ∈ Forms.Branch.PAuth.reads := by decide
private theorem halt_bti : ∀ l ∈ BtiStep.btiReads, l ∈ Forms.System.HaltControl.reads :=
  list_sub_of_all rfl
private theorem dsb_bti : ∀ l ∈ BtiStep.btiReads, l ∈ Forms.System.DsbBody.reads :=
  list_sub_of_all rfl
private theorem dsb_feat : Loc.field RField.FeatureImpl ∈ Forms.System.DsbBody.reads := by decide
private theorem hint_bti : ∀ l ∈ BtiStep.btiReads, l ∈ Forms.System.Hint.reads :=
  list_sub_of_all rfl
private theorem hint_feat : Loc.field RField.FeatureImpl ∈ Forms.System.Hint.reads := by decide
private theorem cntd_bti : ∀ l ∈ BtiStep.btiReads, l ∈ Forms.Sve.Cntd.reads := list_sub_of_all rfl
private theorem cntd_feat : Loc.field RField.FeatureImpl ∈ Forms.Sve.Cntd.reads := by decide
private theorem vmem_bti : ∀ l ∈ BtiStep.btiReads, l ∈ LdstKit.vectorMemoryReads :=
  list_sub_of_all rfl
private theorem vmem_feat : Loc.field RField.FeatureImpl ∈ LdstKit.vectorMemoryReads := by decide

rd_side bti_self
rd_side sfp_bti
rd_side sfp_feat
rd_side vr_bti
rd_side vr_feat
rd_side pac_bti
rd_side pac_feat
rd_side ldst_bti
rd_side ldst_feat
rd_side cond_bti
rd_side cond_feat
rd_side gcsb_bti
rd_side gcsb_feat
rd_side Forms.Branch.PAuth.bti_reads
rd_side pauth_feat
rd_side halt_bti
rd_side dsb_bti
rd_side dsb_feat
rd_side hint_bti
rd_side hint_feat
rd_side cntd_bti
rd_side cntd_feat
rd_side vmem_bti
rd_side vmem_feat

rd_rule EodCases.eodW EodCases.eodW_reads
rd_rule BtiStep.bumps BtiStep.bumps_reads
rd_rule BtiStep.decodePrefix BtiStep.prefix_reads
rd_rule Forms.Branch.Cond.program Forms.Branch.Cond.program_reads
rd_rule Forms.Branch.PAuth.program Forms.Branch.PAuth.program_reads
rd_rule Forms.IntegerPac.Pacga.program Forms.IntegerPac.Pacga.program_reads
rd_rule Forms.IntegerPac.RegisterPac.program Forms.IntegerPac.RegisterPac.program_reads
rd_rule Forms.IntegerPac.Xpac.program Forms.IntegerPac.Xpac.program_reads
rd_rule Forms.SimdFpPair.Ldnp.program Forms.SimdFpPair.Ldnp.program_reads
rd_rule Forms.SimdFpPair.LdpOffset.program Forms.SimdFpPair.LdpOffset.program_reads
rd_rule Forms.SimdFpPair.LdpPost.program Forms.SimdFpPair.LdpPost.program_reads
rd_rule Forms.SimdFpPair.LdpPre.program Forms.SimdFpPair.LdpPre.program_reads
rd_rule Forms.System.DsbBody.prog Forms.System.DsbBody.prog_reads
rd_rule Forms.System.HaltControl.prog Forms.System.HaltControl.prog_reads
rd_rule Forms.System.PacAddHint.program Forms.System.PacAddHint.program_reads

private theorem sfp_access : ∀ l ∈ SimdAccess.accessReads, l ∈ Forms.ScalarFP.reads :=
  list_sub_of_all rfl
private theorem sfp_len : ∀ l ∈ SimdReg.lengthReads, l ∈ Forms.ScalarFP.reads :=
  list_sub_of_all rfl
private theorem sfp_state : ∀ l ∈ VectorEnable.stateReads, l ∈ Forms.ScalarFP.reads :=
  list_sub_of_all rfl
private theorem sfp_z (d : Fin 32) : Loc.z d ∈ Forms.ScalarFP.reads :=
  of_decide_eq_true (List.all_eq_true.mp (by decide :
    (List.finRange 32).all (fun i => decide (Loc.z i ∈ Forms.ScalarFP.reads)) = true)
    d (List.mem_finRange d))
private theorem sfp_feat_regs (f : Model.Feature) :
    SimdAccess.ReadsRegs Forms.ScalarFP.reads (fun r => featureAt r f) :=
  fun _ _ h => FeatureGate.feature_agree f h sfp_feat

private theorem writeImm_reads (wide : Bool) (d : Fin 32)
    (bits : BitVec (Forms.VectorLogical.dataSize wide)) :
    (Forms.VectorLogical.writeImm wide d bits).Reads Forms.ScalarFP.reads := by
  unfold Forms.VectorLogical.writeImm
  exact SimdAccess.checkAdvSimd_reads sfp_access
    (SimdReg.writeV_reads d _ sfp_access sfp_len sfp_state (sfp_z d) (fun _ _ _ => rfl))

private theorem dotProduct_reads (source : Forms.VectorArithmetic.DotProduct.Source)
    (wide signed : Bool) (d n m : Fin 32) :
    (Forms.VectorArithmetic.DotProduct.program source wide signed d n m).Reads
      Forms.ScalarFP.reads := by
  unfold Forms.VectorArithmetic.DotProduct.program Forms.VectorArithmetic.DotProduct.laneProgram
  refine SimdAccess.checkAdvSimd_reads sfp_access
    (.peek (Forms.ScalarFP.readV_agree n _) fun a =>
     .peek (Forms.ScalarFP.readV_agree m _) fun b =>
     .peek (Forms.ScalarFP.readV_agree d _) fun seed => ?_)
  refine RangeTransfer.program_property (fun p => p.Reads Forms.ScalarFP.reads) _ _ seed _ ?_ ?_
  · intro i acc k hk
    unfold Forms.VectorArithmetic.DotProduct.laneProg
    exact .bump (.bump (hk _))
  · intro v
    exact SimdReg.writeV_reads d _ sfp_access sfp_len sfp_state (sfp_z d) (fun _ _ _ => rfl)

private theorem bti_reads_ok :
    Forms.Branch.BTI.data.AllProgs (·.Reads Forms.Branch.BTI.data.reads) := by
  refine eodCases_reads _ _ _ rfl fun b x => ?_
  unfold Forms.Branch.BTI.body
  refine .setRegs (fun s s' _ _ hs _ l hl => ?_)
    (EodCases.eodW_reads bti_self b (.setRegs (fun _ _ _ _ _ _ l hl => ?_) .done))
  · simp only [List.mem_singleton] at hl; subst hl
    have hb : s.regs.PSTATE.BTYPE = s'.regs.PSTATE.BTYPE := by
      have h := congrArg (fun q : Model.Regs => q.PSTATE.BTYPE)
        (hs (Loc.pstate .BTYPE) (by decide))
      simpa [Loc.copy, PField.set, PField.get] using h
    have hc : Forms.Branch.BTI.compatible x.hint s.regs =
        Forms.Branch.BTI.compatible x.hint s'.regs := by
      unfold Forms.Branch.BTI.compatible; rw [hb]
    rw [hc]; rfl
  · simp only [List.mem_singleton] at hl; subst hl; rfl

private theorem brk_reads_ok :
    Forms.System.Brk.data.AllProgs (·.Reads Forms.System.Brk.data.reads) := by
  refine eodCases_reads _ _ _ rfl fun b x => ?_
  unfold Forms.System.Brk.body
  cases b
  · exact (Forms.System.callBody Forms.System.Brk.operation).prog_reads x
  · exact Forms.System.markCompatible_reads _
      ((Forms.System.callBody Forms.System.Brk.operation).prog_reads x)

private theorem exec_reads_mono {F : Type} {ls : List Loc} (E : BtiStep.ExecSpec F)
    (hsub : ∀ l ∈ E.reads, l ∈ ls) (x : F) : (E.prog x).Reads ls :=
  reads_mono hsub (E.prog_reads x)

open SimdAccess in
/-- Shared access gate. The continuation may read additional predicate or vector locations. -/
public theorem sveBody_reads {ls : List Loc} (b : Bool) (p : Prog)
    (incl : ∀ l ∈ Forms.Sve.Cntd.reads, l ∈ ls) (hfin : p.Reads ls) :
    (SimdAccess.testRegs Forms.Sve.Cntd.available
      (EodCases.eodW b (SveAccess.checkSVE p)) (EodCases.eodW b Forms.Sve.Cntd.undef)).Reads
        ls := by
  have hacc : ∀ l ∈ SimdAccess.accessReads, l ∈ ls :=
    by
      have sub : ∀ l ∈ SimdAccess.accessReads, l ∈ Forms.Sve.Cntd.reads := list_sub_of_all rfl
      exact fun l h => incl l (sub l h)
  have hbti : ∀ l ∈ BtiStep.btiReads, l ∈ ls := fun l h => incl l (cntd_bti l h)
  have pc : Loc.field RField._PC ∈ ls := incl _ (by decide)
  have hfeat : ∀ f r r', Agree ls r r' → featureAt r f = featureAt r' f :=
    fun f _ _ h => FeatureGate.feature_agree f h (incl _ cntd_feat)
  have hcheckEL3 : ∀ {p : Prog}, p.Reads ls →
      (SimdAccess.checkEL3 p).Reads ls := by
    intro p hp
    unfold SimdAccess.checkEL3
    exact SimdAccess.testRegs_reads (by simd_reads hacc)
      (SimdAccess.testRegs_reads (by simd_reads hacc) (.raise fun _ _ _ => rfl)
        (.call (fun _ _ _ => rfl) fun _ => .done)) hp
  have henter : ∀ ec code el, (SveAccess.enterTrap ec code el).Reads ls := by
    intro ec code el
    unfold SveAccess.enterTrap
    refine .choose fun _ => .choose fun _ => .choose fun _ => ?_
    refine .call (fun s s' h => ?_) fun _ => .done
    have hp := congrArg (fun q : Model.Regs => q._PC) (h (Loc.field RField._PC) pc)
    simp only [Loc.copy] at hp; rw [hp]
  have hroute : ∀ ec code target, (SveAccess.routeTrap ec code target).Reads ls
      := by
    intro ec code target
    unfold SveAccess.routeTrap
    split
    · refine SimdAccess.askEL2_reads hacc fun en => ?_
      cases en
      · exact henter _ _ _
      · exact SimdAccess.testRegs_reads (by simd_reads hacc) (henter _ _ _) (henter _ _ _)
    · exact henter _ _ _
  have hvt : ∀ stream target, (SveAccess.vectorTrap stream target).Reads ls := by
    intro stream target; unfold SveAccess.vectorTrap SveAccess.smeTrap SveAccess.sveTrap
    split <;> exact hroute _ _ _
  have hfp : ∀ el, (SimdAccess.fpTrap el).Reads ls :=
    fun el => .call (fun _ _ _ => rfl) fun _ => .done
  have hcheck : ∀ stream {p : Prog}, p.Reads ls →
      (SveAccess.checkVectorMode stream p).Reads ls := by
    intro stream p hp
    unfold SveAccess.checkVectorMode SveAccess.checkVectorEL2 SveAccess.checkVectorEL3
    refine .bump (SimdAccess.askHost_reads hacc fun host => ?_)
    have hel2 : (SimdAccess.askEL2 fun enabled =>
        let rest := SimdAccess.testRegs (fun r => SimdAccess.hasEL3 r && VectorEnable.el3Blocked
            stream r)
          (if stream then SveAccess.vectorTrap true Model.EL3
           else SimdAccess.testRegs SimdAccess.el3TrapUndefined (.raise fun _ => .Error_Undefined
               ())
             (SveAccess.vectorTrap false Model.EL3))
          (if stream then SimdAccess.testRegs (fun r => SimdAccess.hasEL3 r &&
              SimdAccess.el3TrapEnabled r)
             (SimdAccess.fpTrap Model.EL3) p
           else SimdAccess.checkEL3 p)
        if enabled then
          let fp := SimdAccess.testRegs SimdAccess.el2TrapUsesFpen
            (SimdAccess.testRegs SimdAccess.el2TrapFpenDisabled (SimdAccess.fpTrap Model.EL2) rest)
            (SimdAccess.testRegs SimdAccess.el2TrapTfp (SimdAccess.fpTrap Model.EL2) rest)
          SimdAccess.testRegs (VectorEnable.el2Blocked stream) (SveAccess.vectorTrap stream
              Model.EL2) fp
        else rest).Reads ls := by
      refine SimdAccess.askEL2_reads hacc fun enabled => ?_
      have hrest : (SimdAccess.testRegs (fun r => SimdAccess.hasEL3 r && VectorEnable.el3Blocked
          stream r)
          (if stream then SveAccess.vectorTrap true Model.EL3
           else SimdAccess.testRegs SimdAccess.el3TrapUndefined (.raise fun _ => .Error_Undefined
               ())
             (SveAccess.vectorTrap false Model.EL3))
          (if stream then SimdAccess.testRegs (fun r => SimdAccess.hasEL3 r &&
              SimdAccess.el3TrapEnabled r)
             (SimdAccess.fpTrap Model.EL3) p
           else SimdAccess.checkEL3 p)).Reads ls := by
        refine SimdAccess.testRegs_reads (by cases stream <;> unfold VectorEnable.el3Blocked <;>
            simd_reads hacc) ?_ ?_
        · cases stream
          · exact SimdAccess.testRegs_reads (by simd_reads hacc)
              (.raise fun _ _ _ => rfl) (hvt false Model.EL3)
          · exact hvt true Model.EL3
        · cases stream
          · exact hcheckEL3 hp
          · exact SimdAccess.testRegs_reads (c := fun r => SimdAccess.hasEL3 r &&
              SimdAccess.el3TrapEnabled r) (by simd_reads hacc) (hfp Model.EL3) hp
      cases enabled
      · exact hrest
      · exact SimdAccess.testRegs_reads
          (by cases stream <;> unfold VectorEnable.el2Blocked <;> (try simd_reads hacc) <;> rfl)
          (hvt stream Model.EL2)
          (SimdAccess.testRegs_reads (by simd_reads hacc)
            (SimdAccess.testRegs_reads (by simd_reads hacc) (hfp Model.EL2) hrest)
            (SimdAccess.testRegs_reads (by simd_reads hacc) (hfp Model.EL2) hrest))
    cases host
    · exact SimdAccess.testRegs_reads
        (by cases stream <;> unfold VectorEnable.el1Blocked <;> simd_reads hacc)
        (hvt stream Model.EL1)
        (SimdAccess.testRegs_reads (by simd_reads hacc) (hfp Model.EL1) hel2)
    · exact hel2
  refine SimdAccess.testRegs_reads (fun r r' h => by
    unfold Forms.Sve.Cntd.available
    rw [hfeat .FEAT_SVE r r' h, hfeat .FEAT_SME r r' h])
    (EodCases.eodW_reads hbti b ?_)
    (EodCases.eodW_reads hbti b (.raise fun _ _ _ => rfl))
  unfold SveAccess.checkSVE
  exact SimdAccess.testRegs_reads (by simd_reads hacc)
    (hcheck true hfin)
    (SimdAccess.testRegs_reads (fun r r' h => by
      rw [hfeat .FEAT_SME r r' h, hfeat .FEAT_SVE r r' h])
      (hcheck true (hroute _ _ _)) (hcheck false hfin))

open SimdAccess in
public theorem sveCount_reads (rd : BitVec 5) (value : Model.Regs → BitVec 64)
    (respects : ∀ r r', SimdLength.lengthAt r = SimdLength.lengthAt r' → value r = value r') :
    (let result := GprResult.prog [1743] rd value
     SimdAccess.testRegs SimdAccess.streaming
       (SimdLength.lengthSetup true result) (SimdLength.lengthSetup false result)).Reads
         Forms.Sve.Cntd.reads := by
  have hacc : ∀ l ∈ SimdAccess.accessReads, l ∈ Forms.Sve.Cntd.reads := list_sub_of_all rfl
  have hlen : ∀ l ∈ SimdReg.lengthReads, l ∈ Forms.Sve.Cntd.reads := list_sub_of_all rfl
  have hres : (GprResult.prog [1743] rd value).Reads Forms.Sve.Cntd.reads := by
    unfold GprResult.prog
    refine BtiStep.bumps_reads _ _ (.setRegs (fun _ _ r r' _ hr l hl => ?_) .done)
    have hlen_eq : SimdLength.lengthAt r = SimdLength.lengthAt r' :=
      SimdReg.lengthAt_reads hacc hlen r r' hr
    have hval : value r = value r' := respects r r' hlen_eq
    rw [hval]
    unfold GprResult.footprint at hl
    split at hl
    · rename_i hrange
      have hne : rd.toNat ≠ 31 := by omega
      simp only [List.mem_singleton] at hl
      subst l
      simp [Forms.AddSubShift.writeX64, hne, Loc.copy, Forms.AddSubShift.set_after]
    · simp at hl
  exact SimdAccess.testRegs_reads (by simd_reads hacc)
    (SimdReg.lengthSetup_reads hacc true hres)
    (SimdReg.lengthSetup_reads hacc false hres)

private theorem cntd_reads_ok :
    Forms.Sve.Cntd.data.AllProgs (·.Reads Forms.Sve.Cntd.data.reads) := by
  refine eodCases_reads _ _ _ rfl fun b x => ?_
  apply sveBody_reads b (SveCount.finish x.imm4 x.pattern x.rd) (fun _ h => h)
  exact sveCount_reads x.rd (SveCount.countValue x.imm4 x.pattern)
    (fun _ _ eq => by unfold SveCount.countValue; rw [eq])

rd_side sfp_feat_regs
rd_rule SimdAccess.testRegs SimdAccess.testRegs_reads
rd_rule Forms.System.PacHint.program Forms.System.PacHint.program_reads
rd_rule Forms.VectorLogical.writeImm writeImm_reads
rd_rule Forms.VectorArithmetic.DotProduct.program dotProduct_reads
rd_rule BtiStep.ExecSpec.prog BtiStep.ExecSpec.prog_reads

public section
theorem rm_0 : Forms.Branch.ERETA.data.AllProgs (·.Reads Forms.Branch.ERETA.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_1 : Forms.Branch.RETA.data.AllProgs (·.Reads Forms.Branch.RETA.data.reads) :=
  eodCases_reads _ _ _ rfl fun b _ => test_featureAt_and_reads _ _ pauth_feat
    (EodCases.eodW_reads Forms.Branch.PAuth.bti_reads b (Forms.Branch.PAuth.program_reads _ _ _ _ _
        _))
    (EodCases.eodW_reads Forms.Branch.PAuth.bti_reads b (.raise fun _ _ _ => rfl))
theorem rm_2 : Forms.Branch.BLRA.data.AllProgs (·.Reads Forms.Branch.BLRA.data.reads) :=
  eodCases_reads _ _ _ rfl fun b _ => test_featureAt_and_reads _ _ pauth_feat
    (EodCases.eodW_reads Forms.Branch.PAuth.bti_reads b (Forms.Branch.PAuth.program_reads _ _ _ _ _
        _))
    (EodCases.eodW_reads Forms.Branch.PAuth.bti_reads b (.raise fun _ _ _ => rfl))
theorem rm_3 : Forms.Branch.ERET.data.AllProgs (·.Reads Forms.Branch.ERET.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_4 : Forms.Branch.GCSB.data.AllProgs (·.Reads Forms.Branch.GCSB.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_5 : Forms.Branch.BRA.data.AllProgs (·.Reads Forms.Branch.BRA.data.reads) :=
  eodCases_reads _ _ _ rfl fun b _ => test_featureAt_and_reads _ _ pauth_feat
    (EodCases.eodW_reads Forms.Branch.PAuth.bti_reads b (Forms.Branch.PAuth.program_reads _ _ _ _ _
        _))
    (EodCases.eodW_reads Forms.Branch.PAuth.bti_reads b (.raise fun _ _ _ => rfl))
theorem rm_6 : Forms.Branch.BTI.data.AllProgs (·.Reads Forms.Branch.BTI.data.reads) :=
  bti_reads_ok
theorem rm_7 : Forms.Branch.BCCond.data.AllProgs (·.Reads Forms.Branch.BCCond.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_8 : Forms.Branch.DRPS.data.AllProgs (·.Reads Forms.Branch.DRPS.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_9 : Forms.IntegerPac.Pacga.data.AllProgs (·.Reads Forms.IntegerPac.Pacga.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_10 : Forms.IntegerPac.Pacib.data.AllProgs (·.Reads Forms.IntegerPac.Pacib.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_11 : Forms.IntegerPac.Xpac.data.AllProgs (·.Reads Forms.IntegerPac.Xpac.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_12 : Forms.IntegerPac.Autia.data.AllProgs (·.Reads Forms.IntegerPac.Autia.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_13 : Forms.IntegerPac.Pacda.data.AllProgs (·.Reads Forms.IntegerPac.Pacda.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_14 : Forms.IntegerPac.Autda.data.AllProgs (·.Reads Forms.IntegerPac.Autda.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_15 : Forms.IntegerPac.Autdb.data.AllProgs (·.Reads Forms.IntegerPac.Autdb.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_16 : Forms.IntegerPac.Pacia.data.AllProgs (·.Reads Forms.IntegerPac.Pacia.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_17 : Forms.IntegerPac.Pacdb.data.AllProgs (·.Reads Forms.IntegerPac.Pacdb.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_18 : Forms.IntegerPac.Autib.data.AllProgs (·.Reads Forms.IntegerPac.Autib.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_19 : Forms.SimdFpPair.LdpPost.data.AllProgs
    (·.Reads Forms.SimdFpPair.LdpPost.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_20 : Forms.SimdFpPair.LdpOffset.data.AllProgs
    (·.Reads Forms.SimdFpPair.LdpOffset.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_21 : Forms.SimdFpPair.LdpPre.data.AllProgs
    (·.Reads Forms.SimdFpPair.LdpPre.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_22 : Forms.SimdFpPair.Ldnp.data.AllProgs (·.Reads Forms.SimdFpPair.Ldnp.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_23 : Forms.Sve.Cntd.data.AllProgs (·.Reads Forms.Sve.Cntd.data.reads) :=
  cntd_reads_ok
theorem rm_24 : Forms.System.PacibHint.data.AllProgs (·.Reads Forms.System.PacibHint.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_25 : Forms.System.Autib.data.AllProgs (·.Reads Forms.System.Autib.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_26 : Forms.System.Udf.data.AllProgs (·.Reads Forms.System.Udf.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_27 : Forms.System.Brk.data.AllProgs (·.Reads Forms.System.Brk.data.reads) :=
  brk_reads_ok
theorem rm_28 : Forms.System.PaciaHint.data.AllProgs (·.Reads Forms.System.PaciaHint.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_29 : Forms.System.Hlt.data.AllProgs (·.Reads Forms.System.Hlt.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_30 : Forms.System.Autia.data.AllProgs (·.Reads Forms.System.Autia.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_31 : Forms.System.Hint.data.AllProgs (·.Reads Forms.System.Hint.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_32 : Forms.System.DsbNxs.data.AllProgs (·.Reads Forms.System.DsbNxs.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_33 : Forms.VectorArithmetic.SqrdmlahElementVector.data.AllProgs
    (·.Reads Forms.VectorArithmetic.SqrdmlahElementVector.data.reads) :=
  eodCases_reads _ _ _ rfl fun b x => test_featureAt_reads _ (by decide)
    (BtiStep.bumps_reads _ _ (EodCases.eodW_reads (list_sub_of_all rfl) b
      (reads_mono (list_sub_of_all rfl)
          (Forms.VectorArithmetic.SqrdmlahElementVector.exec.prog_reads x))))
    (EodCases.eodW_reads (list_sub_of_all rfl) b (.raise fun _ _ _ => rfl))
theorem rm_34 : Forms.VectorArithmetic.SqshluImmediateScalar.data.AllProgs
    (·.Reads Forms.VectorArithmetic.SqshluImmediateScalar.data.reads) :=
  eodCases_reads _ _ _ rfl fun b x => by
    unfold Forms.VectorArithmetic.SqshluImmediateScalar.body
    exact BtiStep.bumps_reads _ _ (EodCases.eodW_reads
        Forms.VectorArithmetic.SqshluImmediateScalar.exec.bti_reads b
      (Forms.VectorArithmetic.SqshluImmediateScalar.exec.prog_reads x))
theorem rm_35 : Forms.VectorArithmetic.SqrshrnVector.data.AllProgs
    (·.Reads Forms.VectorArithmetic.SqrshrnVector.data.reads) :=
  eodCases_reads _ _ _ rfl fun b x => by
    unfold Forms.VectorArithmetic.SqrshrnVector.body
    try apply BtiStep.bumps_reads
    split
    · first
      | exact .raise fun _ _ _ => rfl
      | exact EodCases.eodW_reads Forms.VectorArithmetic.SqrshrnVector.exec.bti_reads b
          (.raise fun _ _ _ => rfl)
    · exact EodCases.eodW_reads Forms.VectorArithmetic.SqrshrnVector.exec.bti_reads b
        (Forms.VectorArithmetic.SqrshrnVector.exec.prog_reads x)
theorem rm_36 : Forms.VectorArithmetic.Ummla.data.AllProgs
    (·.Reads Forms.VectorArithmetic.Ummla.data.reads) :=
  eodCases_reads _ _ _ rfl fun b x => test_featureAt_reads _ (List.Mem.head _)
    (BtiStep.bumps_reads _ _ (EodCases.eodW_reads (fun l hl => List.Mem.tail _
        (Forms.VectorArithmetic.Ummla.exec.bti_reads l hl)) b
      (reads_mono (fun _ h => List.Mem.tail _ h) (Forms.VectorArithmetic.Ummla.exec.prog_reads x))))
    (EodCases.eodW_reads (fun l hl => List.Mem.tail _ (Forms.VectorArithmetic.Ummla.exec.bti_reads
        l hl)) b
      (.raise fun _ _ _ => rfl))
theorem rm_37 : Forms.VectorArithmetic.SdotElement.data.AllProgs
    (·.Reads Forms.VectorArithmetic.SdotElement.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_38 : Forms.VectorArithmetic.UqshlImmediateScalar.data.AllProgs
    (·.Reads Forms.VectorArithmetic.UqshlImmediateScalar.data.reads) :=
  eodCases_reads _ _ _ rfl fun b x => by
    unfold Forms.VectorArithmetic.UqshlImmediateScalar.body
    exact BtiStep.bumps_reads _ _ (EodCases.eodW_reads
        Forms.VectorArithmetic.UqshlImmediateScalar.exec.bti_reads b
      (Forms.VectorArithmetic.UqshlImmediateScalar.exec.prog_reads x))
theorem rm_39 : Forms.VectorArithmetic.Rshrn.data.AllProgs
    (·.Reads Forms.VectorArithmetic.Rshrn.data.reads) :=
  eodCases_reads _ _ _ rfl fun b x => by
    unfold Forms.VectorArithmetic.Rshrn.body
    split
    · exact .raise fun _ _ _ => rfl
    · exact EodCases.eodW_reads vr_bti b (Forms.VectorArithmetic.Rshrn.exec.prog_reads x)
theorem rm_40 : Forms.VectorArithmetic.SqrdmlahElementScalar.data.AllProgs
    (·.Reads Forms.VectorArithmetic.SqrdmlahElementScalar.data.reads) :=
  eodCases_reads _ _ _ rfl fun b x => test_featureAt_reads _ (by decide)
    (BtiStep.bumps_reads _ _ (EodCases.eodW_reads (list_sub_of_all rfl) b
      (reads_mono (list_sub_of_all rfl)
          (Forms.VectorArithmetic.SqrdmlahElementScalar.exec.prog_reads x))))
    (EodCases.eodW_reads (list_sub_of_all rfl) b (.raise fun _ _ _ => rfl))
theorem rm_41 : Forms.VectorArithmetic.SqrdmlshElementScalar.data.AllProgs
    (·.Reads Forms.VectorArithmetic.SqrdmlshElementScalar.data.reads) :=
  eodCases_reads _ _ _ rfl fun b x => test_featureAt_reads _ (by decide)
    (BtiStep.bumps_reads _ _ (EodCases.eodW_reads (list_sub_of_all rfl) b
      (reads_mono (list_sub_of_all rfl)
          (Forms.VectorArithmetic.SqrdmlshElementScalar.exec.prog_reads x))))
    (EodCases.eodW_reads (list_sub_of_all rfl) b (.raise fun _ _ _ => rfl))
theorem rm_42 : Forms.VectorArithmetic.SqshlImmediateVector.data.AllProgs
    (·.Reads Forms.VectorArithmetic.SqshlImmediateVector.data.reads) :=
  eodCases_reads _ _ _ rfl fun b x => by
    unfold Forms.VectorArithmetic.SqshlImmediateVector.body
    exact BtiStep.bumps_reads _ _ (EodCases.eodW_reads
        Forms.VectorArithmetic.SqshlImmediateVector.exec.bti_reads b
      (Forms.VectorArithmetic.SqshlImmediateVector.exec.prog_reads x))
theorem rm_43 : Forms.VectorArithmetic.Usmmla.data.AllProgs
    (·.Reads Forms.VectorArithmetic.Usmmla.data.reads) :=
  eodCases_reads _ _ _ rfl fun b x => test_featureAt_reads _ (List.Mem.head _)
    (BtiStep.bumps_reads _ _ (EodCases.eodW_reads (fun l hl => List.Mem.tail _
        (Forms.VectorArithmetic.Usmmla.exec.bti_reads l hl)) b
      (reads_mono (fun _ h => List.Mem.tail _ h) (Forms.VectorArithmetic.Usmmla.exec.prog_reads
          x))))
    (EodCases.eodW_reads (fun l hl => List.Mem.tail _ (Forms.VectorArithmetic.Usmmla.exec.bti_reads
        l hl)) b
      (.raise fun _ _ _ => rfl))
theorem rm_44 : Forms.VectorArithmetic.UdotElement.data.AllProgs
    (·.Reads Forms.VectorArithmetic.UdotElement.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_45 : Forms.VectorArithmetic.SqrshrunVector.data.AllProgs
    (·.Reads Forms.VectorArithmetic.SqrshrunVector.data.reads) :=
  eodCases_reads _ _ _ rfl fun b x => by
    unfold Forms.VectorArithmetic.SqrshrunVector.body
    try apply BtiStep.bumps_reads
    split
    · first
      | exact .raise fun _ _ _ => rfl
      | exact EodCases.eodW_reads Forms.VectorArithmetic.SqrshrunVector.exec.bti_reads b
          (.raise fun _ _ _ => rfl)
    · exact EodCases.eodW_reads Forms.VectorArithmetic.SqrshrunVector.exec.bti_reads b
        (Forms.VectorArithmetic.SqrshrunVector.exec.prog_reads x)
theorem rm_46 : Forms.VectorArithmetic.SqrdmlshElementVector.data.AllProgs
    (·.Reads Forms.VectorArithmetic.SqrdmlshElementVector.data.reads) :=
  eodCases_reads _ _ _ rfl fun b x => test_featureAt_reads _ (by decide)
    (BtiStep.bumps_reads _ _ (EodCases.eodW_reads (list_sub_of_all rfl) b
      (reads_mono (list_sub_of_all rfl)
          (Forms.VectorArithmetic.SqrdmlshElementVector.exec.prog_reads x))))
    (EodCases.eodW_reads (list_sub_of_all rfl) b (.raise fun _ _ _ => rfl))
theorem rm_47 : Forms.VectorArithmetic.UdotVector.data.AllProgs
    (·.Reads Forms.VectorArithmetic.UdotVector.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_48 : Forms.VectorArithmetic.SqshlImmediateScalar.data.AllProgs
    (·.Reads Forms.VectorArithmetic.SqshlImmediateScalar.data.reads) :=
  eodCases_reads _ _ _ rfl fun b x => by
    unfold Forms.VectorArithmetic.SqshlImmediateScalar.body
    exact BtiStep.bumps_reads _ _ (EodCases.eodW_reads
        Forms.VectorArithmetic.SqshlImmediateScalar.exec.bti_reads b
      (Forms.VectorArithmetic.SqshlImmediateScalar.exec.prog_reads x))
theorem rm_49 : Forms.VectorArithmetic.UqshlImmediateVector.data.AllProgs
    (·.Reads Forms.VectorArithmetic.UqshlImmediateVector.data.reads) :=
  eodCases_reads _ _ _ rfl fun b x => by
    unfold Forms.VectorArithmetic.UqshlImmediateVector.body
    exact BtiStep.bumps_reads _ _ (EodCases.eodW_reads
        Forms.VectorArithmetic.UqshlImmediateVector.exec.bti_reads b
      (Forms.VectorArithmetic.UqshlImmediateVector.exec.prog_reads x))
theorem rm_50 : Forms.VectorArithmetic.Smmla.data.AllProgs
    (·.Reads Forms.VectorArithmetic.Smmla.data.reads) :=
  eodCases_reads _ _ _ rfl fun b x => test_featureAt_reads _ (List.Mem.head _)
    (BtiStep.bumps_reads _ _ (EodCases.eodW_reads (fun l hl => List.Mem.tail _
        (Forms.VectorArithmetic.Smmla.exec.bti_reads l hl)) b
      (reads_mono (fun _ h => List.Mem.tail _ h) (Forms.VectorArithmetic.Smmla.exec.prog_reads x))))
    (EodCases.eodW_reads (fun l hl => List.Mem.tail _ (Forms.VectorArithmetic.Smmla.exec.bti_reads
        l hl)) b
      (.raise fun _ _ _ => rfl))
theorem rm_51 : Forms.VectorArithmetic.SqshluImmediateVector.data.AllProgs
    (·.Reads Forms.VectorArithmetic.SqshluImmediateVector.data.reads) :=
  eodCases_reads _ _ _ rfl fun b x => by
    unfold Forms.VectorArithmetic.SqshluImmediateVector.body
    exact BtiStep.bumps_reads _ _ (EodCases.eodW_reads
        Forms.VectorArithmetic.SqshluImmediateVector.exec.bti_reads b
      (Forms.VectorArithmetic.SqshluImmediateVector.exec.prog_reads x))
theorem rm_52 : Forms.VectorArithmetic.SdotVector.data.AllProgs
    (·.Reads Forms.VectorArithmetic.SdotVector.data.reads) :=
  eodCases_reads _ _ _ rfl (by rd_walk)
theorem rm_53 : Forms.VectorArithmetic.UqrshrnVector.data.AllProgs
    (·.Reads Forms.VectorArithmetic.UqrshrnVector.data.reads) :=
  eodCases_reads _ _ _ rfl fun b x => by
    unfold Forms.VectorArithmetic.UqrshrnVector.body
    try apply BtiStep.bumps_reads
    split
    · first
      | exact .raise fun _ _ _ => rfl
      | exact EodCases.eodW_reads Forms.VectorArithmetic.UqrshrnVector.exec.bti_reads b
          (.raise fun _ _ _ => rfl)
    · exact EodCases.eodW_reads Forms.VectorArithmetic.UqrshrnVector.exec.bti_reads b
        (Forms.VectorArithmetic.UqrshrnVector.exec.prog_reads x)
theorem rm_54 : Forms.VectorLogical.FmovImmediate.data.AllProgs
    (·.Reads Forms.VectorLogical.FmovImmediate.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
theorem rm_55 : Forms.VectorLogical.FmovHalfImmediate.data.AllProgs
    (·.Reads Forms.VectorLogical.FmovHalfImmediate.data.reads) :=
  realEndOfDecode_reads _ _ rfl (by rd_walk)
end
end IsaWitness.Forms.Table.ReadsMisc
