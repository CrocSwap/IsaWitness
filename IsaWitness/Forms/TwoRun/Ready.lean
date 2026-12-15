/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun

/-!
# `Forms.TwoRun.Ready`: `UserReady` is decided by its configuration registers (D1634)

`readyLocs` lists every register location `UserReady` reads: the exception level and register
width, the feature bits, the decode latch `SEE`, the implemented vector lengths, `SCR_EL3`, the
debug and PMU resource counts, the physical address size, `DCZID_EL0`, `BRBIDR0_EL1`, the MAIRs
and `GPCCR_EL3`. When they are all public, whether a state is `UserReady` is public
(`readyPub`): this discharges the `ReadyPub` premise of the rules' progress clause. No GPR, SIMD
register, flag or memory byte is among them.
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- The register locations `UserReady` reads. -/
@[expose] def readyLocs : List Loc :=
  [.pstate .EL, .pstate .nRW, .field .FeatureImpl, .bInt .SEE,
    .bInt .__max_implemented_sveveclen, .bInt .__max_implemented_smeveclen,
    .bBitVec_64 .SCR_EL3, .bInt .NUM_BREAKPOINTS, .bInt .NUM_WATCHPOINTS,
    .bInt .__num_ctx_breakpoints, .bInt .NUM_PMU_COUNTERS, .bInt .__supported_pa_size,
    .bBitVec_64 .DCZID_EL0, .bBitVec_64 .BRBIDR0_EL1, .bBitVec_64 .MAIR_EL1,
    .bBitVec_64 .MAIR_EL2, .bBitVec_64 .MAIR_EL3, .bBitVec_64 .GPCCR_EL3]

theorem featureAt_eq {r r' : Regs} (h : r.FeatureImpl = r'.FeatureImpl) (f : Feature) :
    featureAt r f = featureAt r' f := by
  unfold featureAt; rw [h]

/-- A register getter that copying `l` sets agrees on `l`-agreeing register files. -/
theorem get_eq_of_agree {pub : List Loc} {r r' : Regs} (h : Agree pub r r') {l : Loc}
    (hl : l ∈ pub) {α : Type} (g : Regs → α) (hg : ∀ a b, g (l.copy a b) = g a) : g r' = g r := by
  rw [← h l hl, hg]

/-- `UserReady` transported along equal configuration registers. -/
theorem userReady_transport {f : Form} {s t : State}
    (eEL : t.regs.PSTATE.EL = s.regs.PSTATE.EL) (eRW : t.regs.PSTATE.nRW = s.regs.PSTATE.nRW)
    (eF : t.regs.FeatureImpl = s.regs.FeatureImpl)
    (eSEE : Register.SEE.get t.regs = Register.SEE.get s.regs)
    (eSVE : Register.__max_implemented_sveveclen.get t.regs =
      Register.__max_implemented_sveveclen.get s.regs)
    (eSME : Register.__max_implemented_smeveclen.get t.regs =
      Register.__max_implemented_smeveclen.get s.regs)
    (eSCR : Register.SCR_EL3.get t.regs = Register.SCR_EL3.get s.regs)
    (eNB : Register.NUM_BREAKPOINTS.get t.regs = Register.NUM_BREAKPOINTS.get s.regs)
    (eNW : Register.NUM_WATCHPOINTS.get t.regs = Register.NUM_WATCHPOINTS.get s.regs)
    (eNC : Register.__num_ctx_breakpoints.get t.regs = Register.__num_ctx_breakpoints.get s.regs)
    (ePMU : Register.NUM_PMU_COUNTERS.get t.regs = Register.NUM_PMU_COUNTERS.get s.regs)
    (ePA : Register.__supported_pa_size.get t.regs = Register.__supported_pa_size.get s.regs)
    (eDCZ : Register.DCZID_EL0.get t.regs = Register.DCZID_EL0.get s.regs)
    (eBRB : Register.BRBIDR0_EL1.get t.regs = Register.BRBIDR0_EL1.get s.regs)
    (eM1 : Register.MAIR_EL1.get t.regs = Register.MAIR_EL1.get s.regs)
    (eM2 : Register.MAIR_EL2.get t.regs = Register.MAIR_EL2.get s.regs)
    (eM3 : Register.MAIR_EL3.get t.regs = Register.MAIR_EL3.get s.regs)
    (eGPC : Register.GPCCR_EL3.get t.regs = Register.GPCCR_EL3.get s.regs)
    (h : UserReady f s) : UserReady f t := by
  have hf : featureAt t.regs = featureAt s.regs := funext (featureAt_eq eF)
  obtain ⟨el0, aarch64, aa64, seeLt, seeGe, noA32, impl, sec, census⟩ := h
  obtain ⟨dbg, pmu, pa, zb, brbe, rme, enc⟩ := census
  obtain ⟨res0, mair, gpt, realm⟩ := enc
  refine ⟨by rw [eEL]; exact el0, by rw [eRW]; exact aarch64, by rw [hf]; exact aa64,
    by rw [eSEE]; exact seeLt, by rw [eSEE]; exact seeGe, by rw [hf]; exact noA32, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · simpa only [ImplementationParametersWellFormed, maximumNonStreamingVectorLength, hf, eSVE,
      eSME] using impl
  · unfold SecurityEncodingValid effectiveSCR_EL3_NS rmeEL3 at *
    rw [hf, eSCR]
    exact sec
  · simpa only [DebugResourcesWellFormed, debugCountLimit, hf, eNB, eNW, eNC] using dbg
  · simpa only [PmuCountersWellFormed, ePMU] using pmu
  · simpa only [PAMaxWellFormed, ePA] using pa
  · simpa only [ZeroBlockWellFormed, hf, eDCZ] using zb
  · simpa only [BrbeRecordsWellFormed, hf, eBRB] using brbe
  · simpa only [RmeDependencies, hf] using rme
  · simpa only [Res0WalkWellFormed, hf] using res0
  · simpa only [MairEncodingsWellFormed, MairByteOk, hf, eM1, eM2, eM3] using mair
  · simpa only [GptConfigWellFormed, hf, eGPC] using gpt
  · simpa only [RealmEL2, hf] using realm

/-- Whether a state is `UserReady` is decided by `readyLocs`. -/
theorem readyPub (f : Form) {pub : List Loc} (hsub : ∀ l ∈ readyLocs, l ∈ pub) :
    ReadyPub pub (UserReady f) := by
  intro s s' h
  have eEL := get_eq_of_agree h (hsub (Loc.pstate .EL) (by decide))
    (fun r => r.PSTATE.EL) (fun _ _ => rfl)
  have eRW := get_eq_of_agree h (hsub (Loc.pstate .nRW) (by decide))
    (fun r => r.PSTATE.nRW) (fun _ _ => rfl)
  have eF := get_eq_of_agree h (hsub (Loc.field .FeatureImpl) (by decide))
    (fun r => r.FeatureImpl) (fun _ _ => rfl)
  have eSEE := get_eq_of_agree h (hsub (Loc.bInt .SEE) (by decide))
    (Register.SEE.get) (fun _ _ => rfl)
  have eSVE := get_eq_of_agree h (hsub (Loc.bInt .__max_implemented_sveveclen) (by decide))
    (Register.__max_implemented_sveveclen.get) (fun _ _ => rfl)
  have eSME := get_eq_of_agree h (hsub (Loc.bInt .__max_implemented_smeveclen) (by decide))
    (Register.__max_implemented_smeveclen.get) (fun _ _ => rfl)
  have eSCR := get_eq_of_agree h (hsub (Loc.bBitVec_64 .SCR_EL3) (by decide))
    (Register.SCR_EL3.get) (fun _ _ => rfl)
  have eNB := get_eq_of_agree h (hsub (Loc.bInt .NUM_BREAKPOINTS) (by decide))
    (Register.NUM_BREAKPOINTS.get) (fun _ _ => rfl)
  have eNW := get_eq_of_agree h (hsub (Loc.bInt .NUM_WATCHPOINTS) (by decide))
    (Register.NUM_WATCHPOINTS.get) (fun _ _ => rfl)
  have eNC := get_eq_of_agree h (hsub (Loc.bInt .__num_ctx_breakpoints) (by decide))
    (Register.__num_ctx_breakpoints.get) (fun _ _ => rfl)
  have ePMU := get_eq_of_agree h (hsub (Loc.bInt .NUM_PMU_COUNTERS) (by decide))
    (Register.NUM_PMU_COUNTERS.get) (fun _ _ => rfl)
  have ePA := get_eq_of_agree h (hsub (Loc.bInt .__supported_pa_size) (by decide))
    (Register.__supported_pa_size.get) (fun _ _ => rfl)
  have eDCZ := get_eq_of_agree h (hsub (Loc.bBitVec_64 .DCZID_EL0) (by decide))
    (Register.DCZID_EL0.get) (fun _ _ => rfl)
  have eBRB := get_eq_of_agree h (hsub (Loc.bBitVec_64 .BRBIDR0_EL1) (by decide))
    (Register.BRBIDR0_EL1.get) (fun _ _ => rfl)
  have eM1 := get_eq_of_agree h (hsub (Loc.bBitVec_64 .MAIR_EL1) (by decide))
    (Register.MAIR_EL1.get) (fun _ _ => rfl)
  have eM2 := get_eq_of_agree h (hsub (Loc.bBitVec_64 .MAIR_EL2) (by decide))
    (Register.MAIR_EL2.get) (fun _ _ => rfl)
  have eM3 := get_eq_of_agree h (hsub (Loc.bBitVec_64 .MAIR_EL3) (by decide))
    (Register.MAIR_EL3.get) (fun _ _ => rfl)
  have eGPC := get_eq_of_agree h (hsub (Loc.bBitVec_64 .GPCCR_EL3) (by decide))
    (Register.GPCCR_EL3.get) (fun _ _ => rfl)
  exact ⟨userReady_transport eEL eRW eF eSEE eSVE eSME eSCR eNB eNW eNC ePMU ePA eDCZ eBRB eM1
    eM2 eM3 eGPC,
    userReady_transport eEL.symm eRW.symm eF.symm eSEE.symm eSVE.symm eSME.symm eSCR.symm
    eNB.symm eNW.symm eNC.symm ePMU.symm ePA.symm eDCZ.symm eBRB.symm eM1.symm eM2.symm eM3.symm
    eGPC.symm⟩

end IsaWitness.Forms.TwoRun
