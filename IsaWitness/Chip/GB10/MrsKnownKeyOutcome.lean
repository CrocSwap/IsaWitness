/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrRegisterOutcome
public import IsaWitness.Chip.GB10.VectorDecodeOutcome
import all IsaWitness.Chip.GB10.MsrRegisterOutcome
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Arch.Memory.Internal.UserSysFootprintEL0
import all IsaWitness.Std.Arch.SysTableFgt
import all IsaWitness.Std.Arch.SysTableRows

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.SimdAccess
open IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SysTable
open IsaWitness.Std.Forms.System
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 14000

private theorem readEffect_ready (row : SysRow) (rt : BitVec 5) (s : State) (phase : CycleExecReady s) :
    CycleExecReady (readEffect row rt s) :=
  Decode.cycleExecReady_sameRegs (s := {s with regs := Forms.AddSubShift.writeX64 rt (row.get s.regs) s.regs}) rfl (cycleExecReady_writeX64 s phase rt (row.get s.regs))

private theorem fgtRead_ready (row : SysRow) (bit : BitVec 1) (rt : BitVec 5) (s : State)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    MemoryDecodeOutcome CycleExecReady
      (if fgtAt s.regs bit then (trapProg (fgtReadSites s.regs) EL2 24).run s
       else .ok () (readEffect row rt s)) := by
  cases gate : fgtAt s.regs bit with
  | false => exact .inl (.inl ⟨(), _, rfl, readEffect_ready row rt s phase⟩)
  | true =>
    have enabled : el2At s.regs = true := by
      unfold fgtAt at gate
      simp only [Bool.and_eq_true] at gate
      exact gate.1.1.1.1
    exact .inl (.inr (selectedTrap_ready (fgtReadSites s.regs) EL2 24 s phase encoding matched
      (Or.inr (Or.inl rfl)) (fun _ => enabled) (Or.inr (Or.inr rfl))))

private theorem selectedRead_ready (reg : UserSysReg) (rt : BitVec 5) (s : State)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    MemoryDecodeOutcome CycleExecReady (reg.access rt true s) := by
  have user := ((cycleExecReady_iff s).1 phase).1.user
  have enabled : accessReady s.regs = true := by
    obtain ⟨el0, a64, ⟨el1, el2, el3⟩, _, aa64, _⟩ := user
    simp only [accessReady, el0, show ((0#2 : BitVec 2) == EL0) = true from rfl,
      a64, BitVec.reduceBEq, aa64, el1, el2, el3, gb10_no_tme matched,
      Bool.not_false, Bool.and_self]
  cases reg
  · rw [UserSysFootprintEL0.rowOf_run .tpidr_el0 true tpidrReadRow rfl, tpidrRead_cases rt s enabled]
    exact fgtRead_ready _ _ _ _ phase encoding matched
  · rw [UserSysFootprintEL0.rowOf_run .tpidrro_el0 true tpidrroReadRow rfl, tpidrroRead_cases rt s enabled]
    exact fgtRead_ready _ _ _ _ phase encoding matched
  · rw [UserSysFootprintEL0.rowOf_run .nzcv true nzcvRead rfl, nzcvRead_sound rt s enabled,
        UserSysFootprintEL0.readExact nzcvRead rfl rt s enabled]
    exact .inl (.inl ⟨(), _, rfl, readEffect_ready _ _ _ phase⟩)
  · rw [UserSysFootprintEL0.rowOf_run .fpcr true fpcrReadRow rfl, fpcrRead_cases rt s enabled]
    exact fpResolved_ready _ _ _ phase (readEffect_ready _ _ _ phase) encoding matched
  · rw [UserSysFootprintEL0.rowOf_run .fpsr true fpsrReadRow rfl, fpsrRead_cases rt s enabled]
    exact fpResolved_ready _ _ _ phase (readEffect_ready _ _ _ phase) encoding matched
  · rw [UserSysFootprintEL0.rowOf_run .dczid_el0 true dczidReadRow rfl, dczidRead_cases rt s enabled]
    exact fgtRead_ready _ _ _ _ phase encoding matched

/-- Read any of the six EL0 register keys, including the architectural access traps. -/
theorem gb10_mrsKnownKey_selected {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (reg : UserSysReg) (selected : Mrs.selector x = reg.key)
    (ready : UserReady Mrs.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Mrs.encode x)) s := by
  let after : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Mrs.encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => reg.access x.rt true) after := by
    rw [Mrs.decode_eq real x _ s ready]
    exact congrArg (fun k : SailM Unit => EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => k) after)
      (Mrs.keyed_access reg x selected)
  apply gb10_decoderOutcome_atPrefix (model := fun _ => reg.access x.rt true) (sites := []) x s ready phase encoding matched dispatch
  intro _ _
  exact (selectedRead_ready reg x.rt after (cycleExecReady_see s Mrs.form.seeIndex phase)
    (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)) matched).checked

end IsaWitness.Chip.GB10
end
