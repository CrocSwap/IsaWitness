/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SystemDecodeLiveness
public import IsaWitness.Std.Forms.System.Registers
public import IsaWitness.Std.UserView.Decode.Forms.Internal.ResetSelectors
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BtiNoSError
import all IsaWitness.Chip.GB10.SystemDecodeLiveness
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleSError

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- The architectural MSR access precheck is a no-op on GB10, which lacks TME. -/
theorem gb10_msr_access_run (x : Msr.Fields) (s : State) (matched : MatchesChipFull gb10 s.regs) :
    Msr.access x s = .ok () s :=
  checkSystemAccess_run_noTme _ _ _ _ _ _ _ s (gb10_no_tme matched)

/-- Compose an actual MSR execute result with the GB10 access precheck and BTI dispatch. -/
theorem gb10_msr_decodeOutcomes_of_execute {real : Type} [SailReal real] (x : Msr.Fields) (s : State)
    (ready : UserReady Msr.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (execute : let after : State := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
      NoME (Msr.execute x) after ∧ NoSee (Msr.execute x after) ∧ AvoidsSErrorAt (Msr.execute x) after) :
    let action := (__DecodeExecute (real := real) .__A64 (Msr.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  let after : State := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
  let body := fun y : Msr.Fields => (do Msr.access y; Msr.execute y : SailM Unit)
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Msr.encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x) after := Msr.decode_eq real x _ s ready
  have result : body x after = Msr.execute x after := Regime.bind_okS (gb10_msr_access_run x after matched)
  have checked := outcomes_of_eq result ⟨execute.1, execute.2.1⟩
  have safe : AvoidsSErrorAt (body x) after := fun i t failed => execute.2.2 i t (result.symm.trans failed)
  have bti := (takenBtiEdge_iff after).1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched)
  exact ⟨noME_a64_bti_at (body := body) (sites := []) x s ready off dispatch checked bti,
    fun btt => noSError_a64_bti_at (body := body) (sites := []) x s ready off btt dispatch (fun _ => ⟨safe, checked.2⟩)⟩

/-- The three source selectors that can request reset return Undefined at EL0. -/
theorem gb10_msrReset_decodeOutcomes {real : Type} [SailReal real] (x : Msr.Fields) (s : State)
    (selector : x.o0 = 1#1 ∧ x.crn = 12#4 ∧ x.crm = 0#4 ∧ x.op2 = 2#3 ∧
      (x.op1 = 0#3 ∨ x.op1 = 4#3 ∨ x.op1 = 6#3))
    (ready : UserReady Msr.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Msr.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  let after : State := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
  have user : Debug.UserCtx after := by
    obtain ⟨el0, a64, no32, security, aa64, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64, pmu⟩
  refine gb10_msr_decodeOutcomes_of_execute x s ready off encoding matched ?_
  change NoME (Msr.execute x) after ∧ NoSee (Msr.execute x after) ∧ AvoidsSErrorAt (Msr.execute x) after
  obtain ⟨op0, crn, crm, op2, op1⟩ := selector
  have selected : (x.op1.toNat : Int) = 0 ∨ (x.op1.toNat : Int) = 4 ∨ (x.op1.toNat : Int) = 6 := by
    rcases op1 with h | h | h <;> rw [h] <;> decide
  have ran : Msr.execute x after = .error (.User (.Error_Undefined ()))
      (skipState ([2897] ++ SysTable.pmuMaskSites after.regs ++ [2898, 2899]) after) := by
    simp only [Msr.execute, execute_aarch64_instrs_system_register_system, op0, crn, crm, op2,
      Bool.false_eq_true, ↓reduceIte]
    exact sysRegWrite_resetSelectors_el0 (x.op1.toNat : Int) x.rt after user selected
  refine ⟨noME_iff.2 ?_, by rw [ran]; rfl, ?_⟩
  · intro err t failed
    rw [ran] at failed
    cases failed
    exact ⟨_, rfl⟩
  · intro iesb t failed
    rw [ran] at failed
    cases failed

end IsaWitness.Chip.GB10
end
