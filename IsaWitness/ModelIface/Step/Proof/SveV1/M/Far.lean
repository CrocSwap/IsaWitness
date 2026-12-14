/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEpilogueLevel
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Syndrome
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.BtiEntryCtx
public import IsaWitness.ModelIface.Step.Interface.S3DataAbort
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.Internal.Receipt.Transport

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open UserView UserView.CycleExecuteFrames Exception Regime
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
variable [IsaWitness.ModelIface.Step.StepFacts]

source_success_projection_frame tailBank : (userEndTail : SailM Unit)
    using (fun s : State => s.regs.bank_BitVec_64)

theorem endBank {s t : State} (idle : Register.SPESampleInFlight.get s.regs = false)
    (done : userEnd s = .ok () t) :
    t.regs.PSTATE.EL = s.regs.PSTATE.EL ∧ t.regs.bank_BitVec_64 = s.regs.bank_BitVec_64 := by
  change StepInt.userEnd s = .ok () t at done
  have level := userEnd_preservesEL s
  rw [done] at level
  rw [userEnd_split] at done
  simp only [bind, EStateM.bind, Debug.Off.spePost_idle_run s idle] at done
  exact ⟨level, tailBank s () t done⟩

theorem farAtEntry [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    [da : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [rt : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    {s before z : State} {rec : ExceptionRecord} (ready : CycleExecReady s)
    (noTme : featureAt s.regs .FEAT_TME = false) (regs : before.regs = s.regs)
    (kind : rec.exceptype = .Exception_DataAbort)
    (run : AArch64_TakeException (abortTarget (el2Enabled s).1
      ((Register.HCR_EL2.get s.regs).getLsbD 27) false) rec s.regs._PC 0 before =
      .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.bank_BitVec_64 (Exception.farOf z.regs.PSTATE.EL) = rec.vaddress ∧
    AArch64_TakeException z.regs.PSTATE.EL rec s.regs._PC 0 before =
      .error (.User (.Error_ExceptionTaken ())) z ∧
    Iesb.Receipt Iesb.entrySub z.regs.PSTATE.EL rec s.regs._PC 0 before z := by
  let el := abortTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27) false
  have phase := da.cycleExecReady_sameRegs regs ready
  have same : Drive.Same before before := ⟨rfl, rfl, rfl, rfl⟩
  have ctx : Iesb.EntryCtx el before := by
    have target : el = undefTarget (el2Enabled before).1
        ((Register.HCR_EL2.get before.regs).getLsbD 27) := by
      unfold el abortTarget undefTarget
      rw [el2Enabled_congr s before regs ready.1.user.noAArch32Above.2.2, regs, Bool.or_false]
      rfl
    rw [target]
    exact Decode.branchTargetEntry_ctx before before same phase.1.user phase.1.off phase.2.1
      (regs.symm ▸ noTme)
  have quiet := Decode.catchQuiet_of_off before before phase.1.off same
  have levels : el = 1#2 ∨ el = 2#2 := by unfold el abortTarget; split <;> decide
  have receipt := ((Iesb.takeException_observed el rec s.regs._PC 0 before ctx quiet).2
    (.Error_ExceptionTaken ()) z run).2
  have target : z.regs.PSTATE.EL = el := by
    obtain ⟨_, _, _, _, _, ps, _⟩ := receipt
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
  rw [target]
  exact ⟨(rt.s6_exceptionEntry_far el levels rec _ _ before ctx quiet _ z run).1
    (by simp only [reports, kind]; rfl) (by rw [kind]; rfl), run, receipt⟩

end IsaWitness.Std.SveV1
