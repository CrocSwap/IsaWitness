/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrWritePhase
public import IsaWitness.Chip.GB10.ReleaseSystemDecoderOutcome
public import IsaWitness.Std.UserView.Decode.Forms.Internal.SysInstructionKeys
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.UnallocatedSystemWrite
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.Kit.SysTableCore
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.SysRctxOutcome
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.SysTable
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

private theorem sysReserved (op1 op2 : BitVec 3) (crn crm : BitVec 4)
    (t : Int) (s : State) (user : Debug.UserCtx s) (shape : VheWitnessShape s)
    (reserved : crn = 11#4 ∨ crn = 15#4) :
    AArch64_UnallocatedSysRegAccess 1#2 op1 crn op2 crm false t s =
      .error (.User (.Error_ImplementationDefined "")) (BtiStep.bumpsState (el2Sites s.regs) (bumpState 2888 s)) := by
  let u := bumpState 2888 s
  obtain ⟨b, hb⟩ := undef_pure .bool trivial (nextLabel 2888 s) u
  simp only [Undef.run] at hb
  have el2 := el2Query_run u user.noAArch32Above user.aa64el0
  have lvl : (Register.PSTATE.get u.regs).EL = 0#2 := user.el0
  have noTidcp : featureAt u.regs .FEAT_TIDCP1 = false :=
    featureAt_of_commonFeature (matchesChip_of_full shape.hardware.full) (by decide)
  have hcr : Register.HCR_EL2.get (BtiStep.bumpsState (el2Sites u.regs) u).regs = vheHcr := by
    rw [BtiStep.bumpsState_regs]
    exact shape.hcr
  dsimp only [u] at hb el2 lvl hcr noTidcp
  rcases reserved with rfl | rfl <;> cases enabled : el2At u.regs <;> dsimp only [u] at enabled <;>
    simp only [AArch64_UnallocatedSysRegAccess, ArmFull.SailME.run, PreSail.PreSailME.run,
      liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.bind, ExceptT.bindCont,
      ExceptT.run, ExceptT.mk, bind, EStateM.bind, Functor.map, EStateM.map, pure,
      EStateM.pure, ExceptT.pure, PreSail.readReg_apply, occLabel_run, hb, lvl, EL0, EL1, EL2, EL3,
      HaveIDSExt, HaveFeatTIDCP1, feature_run, noTidcp, enabled, el2, hcr,
      show (_get_HCR_EL2_Type_TIDCP vheHcr == 1#1) = false by decide, BitVec.reduceBEq,
      Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.or_true, Bool.true_or,
      Bool.or_false, Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  all_goals rfl

/-- All unallocated SYS selectors, including both implementation-defined CRn banks on the release VHE state. -/
theorem gb10_sysUnallocated_selected {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (miss : (x.op1, x.crn, x.crm, x.op2) ∉ sysAllocatedKeys)
    (ready : UserReady Sys.form s) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  apply gb10_sys_decoderOutcome_of_execute x s ready phase latch shape.hardware.full
  let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  have live : CycleExecReady after := cycleExecReady_see s Sys.form.seeIndex phase
  have user := ((cycleExecReady_iff after).1 live).1.user
  have dispatch := sysExecute_unallocated x after miss
  have finish : CycleExecReady (BtiStep.bumpsState (el2Sites after.regs) (bumpState 2888 after)) :=
    Decode.cycleExecReady_sameRegs (s := after) ((BtiStep.bumpsState_regs _ _).trans rfl) live
  by_cases reserved : x.crn = 11#4 ∨ x.crn = 15#4
  · have afterShape : VheWitnessShape after := by
      obtain ⟨hw, hc, tc, sc, ma, scr⟩ := shape
      obtain ⟨core, m, imp, pa, pmu, dbg, zero⟩ := hw
      exact ⟨⟨core, m, imp, pa, pmu, dbg, zero⟩, hc, tc, sc, ma, scr⟩
    have ran := dispatch.trans (sysReserved _ _ _ _ _ after user afterShape reserved)
    refine ⟨?_, ?_⟩
    · intro b t h
      rw [ran] at h
      cases h
    · rw [ran]
      exact ⟨rfl, finish⟩
  · have ran := dispatch.trans (unallocatedSysRegWrite_el0 _ _ _ _ _ _ after user
      (fun h => reserved (.inl h)) (fun h => reserved (.inr h)))
    exact cycleDecodeOutcome_of_undefined ran finish

end IsaWitness.Chip.GB10
end
