/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SysUnalloc
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken

/-!
# Non-vacuous satisfiability witnesses for `S3SysUnalloc`

The hypotheses (`WriteFpOK`, AArch64 at `sX`, the strong invariant at the start, and the IMPDEF scope fact) hold on
Pilot C1's EL0 witness `witStateLdr`. They hold for the encodings of each path:
- the ID-space read trap (op0 11, CRn 0);
- the TIDCP1 block (op0 10, CRn 11 and 15);
- the ordinary Undefined end (op0 10, CRn 1);
- the MRRS / MSRR / SYSP encodings (op0 3 / 3 / 1, CRn 0 / 7 / 7).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysOpsW
set_option autoImplicit false

public section

/-- The hypotheses of `unallocA_ps` / `unallocC_ps` / `unallocAny_ps` and the closed 128-bit wrappers. -/
theorem s3_sysUnalloc_sat :
    ∃ (W : Footprint) (sX : State), WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ ExecInvW W sX sX ∧
      -- ID-space read (case C, the trap path)
      (((0b11#2 : BitVec 2) == 0b01#2 || (0b11#2 : BitVec 2) == 0b11#2) && ((0#4 : BitVec 4) == 0b1011#4 || (0#4 : BitVec 4) == 0b1111#4)) = false ∧
      -- TIDCP1 block (case A)
      (((0b10#2 : BitVec 2) == 0b01#2 || (0b10#2 : BitVec 2) == 0b11#2) && ((11#4 : BitVec 4) == 0b1011#4 || (11#4 : BitVec 4) == 0b1111#4)) = false ∧
      -- ordinary Undefined
      (((0b10#2 : BitVec 2) == 0b01#2 || (0b10#2 : BitVec 2) == 0b11#2) && ((1#4 : BitVec 4) == 0b1011#4 || (1#4 : BitVec 4) == 0b1111#4)) = false ∧
      -- MRRS / MSRR (op0 3, CRn 0 / 7) and SYSP (op0 1, CRn 7)
      ((integer_subrange (3 : Int) 1 0 == 0b01#2 || integer_subrange (3 : Int) 1 0 == 0b11#2) &&
        (integer_subrange (0 : Int) 3 0 == 0b1011#4 || integer_subrange (0 : Int) 3 0 == 0b1111#4)) = false ∧
      ((integer_subrange (3 : Int) 1 0 == 0b01#2 || integer_subrange (3 : Int) 1 0 == 0b11#2) &&
        (integer_subrange (7 : Int) 3 0 == 0b1011#4 || integer_subrange (7 : Int) 3 0 == 0b1111#4)) = false ∧
      ((integer_subrange (1 : Int) 1 0 == 0b01#2 || integer_subrange (1 : Int) 1 0 == 0b11#2) &&
        (integer_subrange (7 : Int) 3 0 == 0b1011#4 || integer_subrange (7 : Int) 3 0 == 0b1111#4)) = false :=
  ⟨[], witStateLdr, witFp, rfl, witInv, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The witnesses are genuine instances of the public theorems, on every path. -/
example : True := by
  obtain ⟨W, sX, hW, ha, hI, hC, hA, hO, hR, hWr, hS⟩ := s3_sysUnalloc_sat
  have _ := unallocC_ps hW ha 0b11#2 0#3 0#4 0#3 0#4 0 rfl rfl sX hI
  have _ := unallocA_ps hW ha 0b10#2 0#3 11#4 0#3 0#4 true 0 (Or.inl rfl) (Or.inr rfl) sX hI
  have _ := unallocA_ps hW ha 0b10#2 0#3 15#4 0#3 0#4 false 0 (Or.inr rfl) (Or.inr rfl) sX hI
  have _ := unallocAny_ps hW ha 0b11#2 0#3 0#4 0#3 0#4 true 0 hC sX hI
  have _ := unallocAny_ps hW ha 0b10#2 0#3 11#4 0#3 0#4 false 0 hA sX hI
  have _ := unallocAny_ps hW ha 0b10#2 0#3 1#4 0#3 0#4 true 0 hO sX hI
  have _ := sysRegRead128_closed hW ha 3 0 0 0 0 0 0 hR sX hI
  have _ := sysRegWrite128_closed hW ha 3 0 7 4 0 0 0 hWr sX hI
  have _ := sysInstr128_closed hW ha 1 0 7 4 0 0 0 hS sX hI
  trivial

end

end IsaWitness.Std.Cycle.Proof.SysOpsW

