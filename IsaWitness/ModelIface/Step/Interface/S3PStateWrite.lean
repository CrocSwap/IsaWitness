/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Debug IsaWitness.Std.Translate

namespace IsaWitness.ModelIface.Step.S3PStateWrite
set_option autoImplicit false

/-- [F] (D899): `Debug.Off`, `Translate.cfgAt`, and the five EL0 `MSR (immediate)` PSTATE
writes (`SSBS`, `DIT`, `TCO`, `DAIFSet`, `DAIFClr`). -/
class Facts : Prop where
  pstate_data_keeps_debugOff : ∀ (s : State) (f : ProcState → ProcState),
    (f s.regs.PSTATE).EL = s.regs.PSTATE.EL →
    (f s.regs.PSTATE).nRW = s.regs.PSTATE.nRW →
    Debug.Off s → Debug.Off { s with regs := { s.regs with PSTATE := f s.regs.PSTATE } }
  pstate_data_keeps_cfgAt : ∀ (s : State) (f : ProcState → ProcState) (va : BitVec 64),
    (f s.regs.PSTATE).EL = s.regs.PSTATE.EL →
    (f s.regs.PSTATE).nRW = s.regs.PSTATE.nRW →
    cfgAt { s with regs := { s.regs with PSTATE := f s.regs.PSTATE } } va = cfgAt s va
  cpsr_allowed_run : ∀ (field : PSTATEField) (operand : BitVec 4) (s : State),
    field ∈ [.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO,
      .PSTATEField_DAIFSet, .PSTATEField_DAIFClr] →
    ∃ f : ProcState → ProcState,
      (f s.regs.PSTATE).EL = s.regs.PSTATE.EL ∧
      (f s.regs.PSTATE).nRW = s.regs.PSTATE.nRW ∧
      execute_aarch64_instrs_system_register_cpsr field operand s =
        .ok () { s with regs := { s.regs with PSTATE := f s.regs.PSTATE } }

end IsaWitness.ModelIface.Step.S3PStateWrite
