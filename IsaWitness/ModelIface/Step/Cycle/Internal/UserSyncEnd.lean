/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.UserSyncEnd
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePost
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBttCuts
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEndRoute
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

public noncomputable section

/-! # User Lane L1 Step Proof: `projRegs_of_syncEnd` (v10 `EntrySyncProjection`) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.SimdAccess IsaWitness.Std.UserView.StepInt

namespace IsaWitness.ModelIface.Step.Cycle.Internal.UserSyncEnd
set_option autoImplicit false
set_option maxRecDepth 24000

private def savedView (s : State) :=
  (s.regs.SP_EL0, s.regs.gpr, s.regs._Z, s.regs.FPCR, s.regs.FPSR,
   s.regs.bank_BitVec_64, s.regs.bank_BitVec_32, s.regs.FeatureImpl,
   s.regs.ShouldAdvanceSS)

private def elView (s : State) := s.regs.PSTATE.EL

source_projection_frame savedView_core : (userEndCore : SailM Unit) using savedView
source_projection_frame ssAdvance_el : (SSAdvance () : SailM Unit) using elView

theorem facts_inst
    [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts] :
    IsaWitness.ModelIface.Step.UserSyncEnd.Facts where
  projRegs_of_syncEnd := by
    intro s t h hIdle hStep hel
    have ht := h.2.1.elPreserved
    have he := h.1
    change StepInt.userEnd s = .ok () t at he
    rw [userEnd_eq_core] at he
    simp only [bind, EStateM.bind, Debug.Off.spePost_idle_run s hIdle] at he
    rcases core : userEndCore s with ⟨v, u⟩ | ⟨e, u⟩
    · cases v
      have hkeep := savedView_core s
      simp only [core, IsaWitness.Std.Kit.Core.ObservationFrame.stateOf] at hkeep
      simp only [savedView, Prod.mk.injEq] at hkeep
      obtain ⟨sp, gp, vz, fc, fs, bank64, bank32, feat, ssEq⟩ := hkeep
      have read : (readReg Register.ShouldAdvanceSS : SailM Bool) u =
          .ok u.regs.ShouldAdvanceSS u := rfl
      simp only [core, read] at he
      have htu : t.regs = u.regs := by
        split at he
        · rename_i enabled
          have hSSel := ssAdvance_el u
          simp only [he, IsaWitness.Std.Kit.Core.ObservationFrame.stateOf, elView] at hSSel
          have elEq : u.regs.PSTATE.EL = s.regs.PSTATE.EL := hSSel.symm.trans ht
          obtain ⟨nr, h3, ns, a32, a64, h2, off⟩ := hStep (ssEq.symm.trans enabled)
          have hfeat : ∀ f, featureAt u.regs f = featureAt s.regs f := fun f => by
            unfold featureAt; rw [feat]
          have hnr' : featureAt u.regs .FEAT_RME = false := by rw [hfeat]; exact nr
          have hh3' : haveEL u.regs EL3 = true := by
            unfold haveEL; simp only [hfeat]; exact h3
          have hns' : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get u.regs) = 1#1 := by
            change _get_SCR_EL3_Type_NS (u.regs.bank_BitVec_64 .SCR_EL3) = 1#1
            rw [bank64]; exact ns
          have ha32' : noAArch32Above u.regs := by
            unfold noAArch32Above; simp only [hfeat]; exact a32
          have ha64' : featureAt u.regs .FEAT_AA64EL0 = true := by rw [hfeat]; exact a64
          have hh2' : u.regs.PSTATE.EL = EL2 → el2At u.regs = true := fun hEl2 => by
            have h0 := h2 (elEq.symm.trans hEl2)
            have hscr : Register.SCR_EL3.get u.regs = Register.SCR_EL3.get s.regs := by
              change u.regs.bank_BitVec_64 .SCR_EL3 = s.regs.bank_BitVec_64 .SCR_EL3; rw [bank64]
            simpa only [el2At, hasEL2, hasEL3, nonSecure, secureEL2,
              secureEL2Allowed, hfeat, hscr] using h0
          have hoff' : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get u.regs) = 0#1 := by
            change _get_MDSCR_EL1_Type_SS (u.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1
            rw [bank64]; exact off
          obtain ⟨_, z, hz, eq⟩ :=
            CycleEndRoute.ssAdvance_off_at u hnr' hh3' hns' ha32' ha64' hh2' hoff'
          cases hz.symm.trans he
          exact eq
        · cases he
          rfl
      have sp' : t.regs.SP_EL0 = s.regs.SP_EL0 := by rw [htu]; exact sp
      have gp' : t.regs.gpr = s.regs.gpr := by rw [htu]; exact gp
      have vz' : t.regs._Z = s.regs._Z := by rw [htu]; exact vz
      have fc' : t.regs.FPCR = s.regs.FPCR := by rw [htu]; exact fc
      have fs' : t.regs.FPSR = s.regs.FPSR := by rw [htu]; exact fs
      have b64' : t.regs.bank_BitVec_64 = s.regs.bank_BitVec_64 := by rw [htu]; exact bank64
      exact ⟨by simp [projRegs, elrAt, spsrAt, ht, hel, sp', gp', vz', fc', fs', b64'], b64'⟩
    · simp only [core] at he; cases he

end IsaWitness.ModelIface.Step.Cycle.Internal.UserSyncEnd
