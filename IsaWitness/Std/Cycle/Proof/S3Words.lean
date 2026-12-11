/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Cycle.DataMemory
public import IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME

/-!
# S3 (classified variant): the decomposition into named parts — STATEMENTS ONLY (draft for sign-off)

The cycle as the model runs it (proved: `cycleSplit`, `userStep`, `decodeExecuteA64`):

  `__TopLevel` = draws; catch[ TakePendingInterrupts; (not taken) RESET check; `__InstructionExecute` ] topHandler
  `__InstructionExecute` = userPrefix; catch[ userFetchAddr; `__FetchInstr`; userMid; `__DecodeExecute`;
                            PMU RETIRED ] execHandler; userEnd

Real-run states: `s` →draws→ `s0` →TPI(false)→ `s1` →RESET check→ `s2` →userPrefix→ `s3` →userFetchAddr→ `s4`
→fetch→ `sF` →userMid→ `sX` →program→ `sR` →PMU RETIRED→ `sP` →userEnd→ `t`.

Every part below is stated against the real-run segment equations from the cycle-start state `s` (no invented
intermediate relations), so each is independently provable and the implication only chains them.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-! ## Shared vocabulary -/

/-- A 128-bit LDXP/LDAXP word with `Rt = Rt2`: the trigger of `ModelDefect.ldxpOverlap128` (the model resolves
`Unpredictable_LDPOVERLAP` to `Constraint_UNKNOWN` and then fails `assert (datasize == 32 || datasize == 64)` with
`datasize = 128`). The mask `0xFFFF0000` fixes LDXP/LDAXP (`o0`, bit 15, free) with `sz = 1` (bit 30); `Rt` is bits
4..0 and `Rt2` bits 14..10. -/
def LdxpOverlap128Word (w : BitVec 32) : Bool :=
  (w &&& 0xFFFF0000#32 == 0xC87F0000#32) && (w.extractLsb' 0 5 == w.extractLsb' 10 5)

/-- AMENDMENT (signed by Doug 2026-12-10): a system-instruction word (`MRS`/`MSR`/`SYS`/`SYSL`, bits 31:22 =
`1101010100`, or the 128-bit `MRRS`/`MSRR`/`SYSP`, bits 31:22 = `1101010101`) whose `op0` (bits 20:19) is `01` or `11`
and whose `CRn` (bits 15:12) is `1011` or `1111`: the IMPLEMENTATION DEFINED system register / operation space. -/
def ImpDefSysWord (w : BitVec 32) : Bool :=
  ((w &&& 0xFFC00000#32 == 0xD5000000#32) || (w &&& 0xFFC00000#32 == 0xD5400000#32)) &&
    (w.extractLsb' 19 1 == 1#1) &&
    (w.extractLsb' 12 4 == 0b1011#4 || w.extractLsb' 12 4 == 0b1111#4)

/-- AMENDMENT (signed by Doug 2026-12-10): the `ESB` hint word (`HINT #16`). -/
def EsbWord (w : BitVec 32) : Bool := w == 0xD503221F#32

/-- AMENDMENT (signed by Doug 2026-12-10): the `vESB` branch of `ESB` is active: EL2 enabled, `HCR_EL2.TGE = 0`,
`HCR_EL2.AMO = 1` and `HCR_EL2.VSE = 1` (the model's `vSEI_pending` in `AArch64_vESBOperation`). -/
def VEsbActive (r : Regs) : Bool :=
  SimdAccess.el2At r && _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) == 0#1 &&
    _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get r) == 1#1 && _get_HCR_EL2_Type_VSE (Register.HCR_EL2.get r) == 1#1

/-- The LS64 forms (64-byte single-copy-atomic accesses, outside L1's translation scope). -/
@[expose] def ls64Forms : List Form :=
  [.«ld64b_aarch64_instrs_memory_atomicops_ld_acc», .«st64b_aarch64_instrs_memory_atomicops_st_acc_st64b»,
   .«st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv», .«st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0»]

/-! ## The parts -/

/-! ## Bundle and target -/

/-! ## The implication -/

end

end IsaWitness.Std.Cycle.Proof
