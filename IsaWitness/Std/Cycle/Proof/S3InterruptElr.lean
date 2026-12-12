/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Interrupt

/-!
# ELR at the interrupt entry (pipeline D367 entry subpiece, burn-5)

`takePendingInterrupts_taken_elr`: when `TakePendingInterrupts` takes an interrupt from `s`, the entry sets
`ELR_ELx = s.regs._PC`. The value comes from `takePendingInterrupts_part_outcome`, whose receipt is at `ret = s.regs._PC`.
New file; nothing changed.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Regime
open IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem takePendingInterrupts_taken_elr (s : State) (req : InterruptReq)
    (hExec : CycleExecReady s)
    (hInt : CycleInterruptEntryConfig s.regs)
    (hEdscr : (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)))
    (t : State) (hrun : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.bank_BitVec_64 (Exception.elrOf t.regs.PSTATE.EL) = s.regs._PC := by
  rcases takePendingInterrupts_part_outcome s req hExec hInt hEdscr with ⟨t', h, -⟩ | ⟨t', entry, el, rec, off, cls, h, -, -, -, hEL, hR, -⟩
  · rw [hrun] at h; cases h
  · rw [hrun] at h
    cases h
    obtain ⟨q, d, _, helr, _⟩ := hR
    rw [hEL]; exact helr

end

end IsaWitness.Std.Cycle.Proof
