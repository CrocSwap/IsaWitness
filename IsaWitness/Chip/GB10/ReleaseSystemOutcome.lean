/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.VectorDecodeOutcome
public import IsaWitness.Std.UserView.Decode.Forms.Internal.SystemBarrierNoME
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemControlNoME
import all IsaWitness.Std.Forms.Branch.BTI
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Chip.GB10.FpEntryLiveness
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.NonMemoryExceptionHandoff
import all IsaWitness.Std.Forms.System.Brk
import IsaWitness.Chip.GB10.ReleaseBtiOutcome
import all IsaWitness.Chip.Discharge

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Branch IsaWitness.Std.Forms.System
open IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Chip IsaWitness.Std.SimdAccess

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

theorem gb10_dmb_outcome {real : Type} [SailReal real] (x : Dmb.Fields) (s : State)
    (ready : UserReady Dmb.form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Dmb.encode x)) s := by
  refine gb10_decoderOutcome_atPrefix (sites := [4096,4097])
    (model := fun fields => execute_aarch64_instrs_system_barriers_dmb
      (dmbParts fields.crm).1 (dmbParts fields.crm).2)
    x s ready phase latch matched
    (Dmb.decode_eq real x s.regs._PC.toNat s (BtiStep.ready_see Dmb.form s ready)) ?_
  intro _ _
  let t := BtiStep.bumpsState [4096,4097] {s with regs := Register.SEE.set Dmb.form.seeIndex s.regs}
  let op := execute_aarch64_instrs_system_barriers_dmb (dmbParts x.crm).1 (dmbParts x.crm).2
  have emitted : ∃ u, op t = .ok () u ∧ u.regs = t.regs := ⟨_, rfl, rfl⟩
  obtain ⟨u, actual, regs⟩ := emitted
  exact cycleDecodeOutcome_of_ok actual
    (IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs (regs.trans (BtiStep.bumpsState_regs _ _))
      (cycleExecReady_see s Dmb.form.seeIndex phase))

private theorem cycleExecReady_btypeCompatible (s : State) (value : Bool) (phase : CycleExecReady s) :
    CycleExecReady {s with regs := Register.BTypeCompatible.set value s.regs} := by
  let r := Register.BTypeCompatible.set value s.regs
  have patch : W CycleExecuteFrames.bookkeepingReg r s = {s with regs := r} := by
    simp [W, CycleExecuteFrames.bookkeepingReg, r, LocAlg.regmap_set_self]
  obtain ⟨step, ns⟩ := (cycleExecReady_iff s).1 phase
  exact (cycleExecReady_iff _).2 ⟨patch ▸ CycleExecuteFrames.stepReady_bookkeeping s r step, ns⟩

theorem gb10_eodProgram_outcome (enabled : Bool) (body : Prog) (s : State) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ordinary : enabled = false ∨ btiFault s = false → DecoderOutcome body.run s) :
    DecoderOutcome (EodCases.eodW enabled body).run s := by
  cases enabled
  · exact ordinary (.inl rfl)
  · cases fault : btiFault s
    · have actual : (EodCases.eodW true body).run s = body.run s := by
        simp only [EodCases.eodW, ↓reduceIte, Prog.run_test, fault, Bool.false_eq_true]
      exact decoderOutcome_of_eq actual (ordinary (.inr fault))
    · obtain ⟨u, taken, epi⟩ := gb10_branchTargetException_outcome (pcBits s) s phase latch matched
      apply cycleDecodeOutcome_of_taken (t := u) _ epi
      simp only [EodCases.eodW, ↓reduceIte, Prog.run_test, fault, EodCases.bteCall,
        Prog.run_call, Call.run, Exc.run, taken]

theorem gb10_bti_outcome {real : Type} [SailReal real] (x : BTI.Fields) (s : State)
    (ready : UserReady BTI.form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (BTI.encode x)) s := by
  let enabled := featureAt s.regs .FEAT_BTI
  let t := bumpState 4011 {s with regs := Register.SEE.set BTI.form.seeIndex s.regs}
  let u := {t with regs := Register.BTypeCompatible.set (BTI.compatible x.hint t.regs) t.regs}
  have routed := BTI.decode_eq enabled real x s.regs._PC.toNat s ready rfl
  have actual : __DecodeA64 (real := real) s.regs._PC.toNat (BTI.encode x) s =
      (EodCases.eodW enabled BTI.clearNext).run u := by
    simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run_setRegs, Prog.run_bump, BTI.body] at routed
    exact routed
  have checked := cycleExecReady_btypeCompatible t (BTI.compatible x.hint t.regs)
    (IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs (s := {s with regs := Register.SEE.set BTI.form.seeIndex s.regs}) (t := t)
      rfl (cycleExecReady_see s BTI.form.seeIndex phase))
  have uLatch : ThisInstrA64 u.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have body : DecoderOutcome (EodCases.eodW enabled BTI.clearNext).run u := by
    apply gb10_eodProgram_outcome _ _ _ checked uLatch matched
    intro _
    exact cycleDecodeOutcome_of_ok (show BTI.clearNext.run u = .ok () {u with regs := Register.BTypeNext.set 0#2 u.regs} from rfl)
      (cycleExecReady_branchTypeNext u 0#2 checked)
  have noSee : NoSee (__DecodeA64 (real := real) s.regs._PC.toNat (BTI.encode x) s) := actual.symm ▸ body.2.1
  exact decoderOutcome_of_eq ((decodeExecute_eq_of_noSee _ s ((cycleExecReady_iff s).1 phase).1.off noSee).trans actual) body

private theorem gb10_breakpoint_outcome (immediate : BitVec 16) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (AArch64_SoftwareBreakpoint immediate) s := by
  obtain ⟨_, before, ⟨record, kind, _, noPa, rfl⟩, same, routed⟩ :=
    softwareBreakpoint_handoff immediate s cfg
  have supported := target_supported s cfg
    (hcrTge s.regs || (_get_MDCR_EL2_Type_TDE (Register.MDCR_EL2.get s.regs) == 1#1))
  obtain ⟨finish, taken, epilogue⟩ := gb10_routedEntry_outcome _ record s before same phase latch matched
    supported.1 supported.2 ((entryLivenessKind_iff _).2 (by simp [kind])) noPa
  exact cycleDecodeOutcome_of_taken (routed.trans taken) epilogue

theorem gb10_brk_outcome {real : Type} [SailReal real] (x : Brk.Fields) (s : State)
    (ready : UserReady Brk.form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Brk.encode x)) s := by
  let bti := featureAt s.regs .FEAT_BTI
  let t : State := {s with regs := Register.SEE.set Brk.form.seeIndex s.regs}
  let u := {t with regs := Register.BTypeCompatible.set true t.regs}
  have source := Brk.decode_eq bti real x s.regs._PC.toNat s ready rfl
  have effect (w : State) : ((callBody Brk.operation).prog x).run w = AArch64_SoftwareBreakpoint x.imm16 w :=
    callBody_run Brk.operation x w
  have actual : (Brk.body bti x).run t = AArch64_SoftwareBreakpoint x.imm16 (if bti then u else t) := by
    cases bti
    · exact effect t
    · exact effect u
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have latchT : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have phaseT := cycleExecReady_see s Brk.form.seeIndex phase
  have checked : DecoderOutcome (AArch64_SoftwareBreakpoint x.imm16) (if bti then u else t) := by
    cases bti
    · exact gb10_breakpoint_outcome _ _ cfg phaseT latchT matched
    · have cfgU : ReadyBtiStep.ExecutionConfig u.regs :=
        ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩
      exact gb10_breakpoint_outcome _ u cfgU (cycleExecReady_btypeCompatible t true phaseT)
        (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)) matched
  have routed := source.trans actual
  have noSee : NoSee (__DecodeA64 (real := real) s.regs._PC.toNat (Brk.encode x) s) := routed.symm ▸ checked.2.1
  exact decoderOutcome_of_eq ((decodeExecute_eq_of_noSee _ s ((cycleExecReady_iff s).1 phase).1.off noSee).trans routed) checked

end IsaWitness.Chip.GB10
end
