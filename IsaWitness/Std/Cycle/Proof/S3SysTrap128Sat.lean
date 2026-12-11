/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SysTrap128
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.S3SysTrap128
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx

/-!
# Non-vacuous satisfiability witnesses for `S3SysTrap128`

The call-obligation hypotheses (`systemAccessTrap128_runOK2`, `ps_systemAccessTrap128`) hold on Pilot C1's EL0
witness `witStateLdr`; the transported-receipt and handoff hypotheses (`systemAccessTrap128_call_from_s`,
`systemTrap128_handoff`) and the entry-liveness hypotheses (`takeException_el0_taken_sysReg128`, at an
`Exception_SystemRegister128Trap` record without PA) on `S3ExcCallsTransport`'s witness, with target EL1.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Exception IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The hypotheses of `systemAccessTrap128_runOK2` and `ps_systemAccessTrap128` (target EL1). -/
theorem systemAccessTrap128_runOK2_sat :
    ∃ (W : Footprint) (sX u : State), WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX u ∧
      (∀ v, ExecInvW W sX v → (1#2 : BitVec 2) = 1#2 ∨ ((1#2 : BitVec 2) = 2#2 ∧ (el2Enabled v).1 = true)) :=
  ⟨[], witStateLdr, witStateLdr, witFp, rfl, witInv, fun _ _ => Or.inl rfl⟩

/-- The hypotheses of `systemAccessTrap128_call_from_s`, `systemTrap128_handoff` and
`takeException_el0_taken_sysReg128` (target EL1, a class-0x14 record without PA). -/
theorem systemAccessTrap128_call_from_s_sat :
    ∃ (s : State) (rec : ExceptionRecord),
      CycleExecReady s ∧ CycleSynchronousEntryConfig s.regs ∧ s.regs.__ThisInstrEnc ≠ .__T16 ∧
      s.regs.PSTATE.EL = EL0 ∧ (1#2 : BitVec 2) ≠ EL0 ∧ haveEL s.regs 1#2 = true ∧
      Iesb.EntryCtx 1#2 s ∧ CatchQuiet s ∧ EntryLivenessConfig s.regs ∧
      rec.exceptype = .Exception_SystemRegister128Trap ∧ rec.pavalid = false := by
  obtain ⟨s, hExec, hSync, _, hEnc⟩ := s3_excCallsTransport_sat
  refine ⟨s, { (default : ExceptionRecord) with exceptype := .Exception_SystemRegister128Trap, pavalid := false },
    hExec, hSync, hEnc, hExec.1.user.el0, by decide, rfl, ?_, catchQuiet_of_off s s hExec.1.off (same_refl' s),
    hSync.1, rfl, rfl⟩
  exact exceptionEntry_ctx_of_halted s s (same_refl' s) hExec.1.user (haltedAt_of_off hExec.1.off)
    hSync.1.2.2.2.2.1 hSync.2.1 1#2 (Or.inl rfl) (fun h => by cases h)

/-- The witnesses are genuine instances of the four public theorems. -/
example : True := by
  obtain ⟨W, sX, u, hW, ha, hI, hT⟩ := systemAccessTrap128_runOK2_sat
  have _ := systemAccessTrap128_runOK2 hW ha hI 1#2 (hT u hI)
  have _ := ps_systemAccessTrap128 hW ha 1#2 hT
  obtain ⟨s, rec, hExec, hSync, hEnc, el0, up, avail, ctx, quiet, cfg, kind, noPa⟩ :=
    systemAccessTrap128_call_from_s_sat
  have _ := systemAccessTrap128_call_from_s 1#2 s hExec hSync hEnc (Or.inl rfl)
  have _ := systemTrap128_handoff 1#2 s el0 up avail
  have _ := takeException_el0_taken_sysReg128 1#2 rec 0#64 0 s ctx quiet el0 cfg hEnc kind noPa
  trivial

end


end IsaWitness.Std.Cycle.Proof
