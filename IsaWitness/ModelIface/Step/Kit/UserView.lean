/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# `IsaWitness.Std.Kit.UserView` — The ONE EL0 User-View Projection (L1, v2.1 FROZEN)

Shared by L4 (`CertiFFI.Contract.OS.*`), IM v5 (`FlatState`), and L6 (`simulate_visit_generic`).
Imports ONLY L0 (`ArmFull` / `IsaWitness.Std.State`) + `IsaWitness.Std.Kit.Translate.Internal.View`
    (`wmm-1`).
Zero OS, chip, TBI, IM-step, or recording imports.

## Settled PC Convention (`boss fef1`, `USERVIEW-STATEMENT-V2.1.md` `a03fc8da`)
- `FlatState.regs.pc` is the architectural next-instruction address.
- At EL0 (`PSTATE.EL = 0`), `projRegs` reads `_PC` and `PSTATE.{N,Z,C,V}`.
- At EL1/EL2/EL3 (`PSTATE.EL ≠ 0`, e.g. kernel entry/exit), `projRegs` reads the resume address
  from `ELR_ELx` and `n/z/c/v` from `SPSR_ELx[31:28]` (for `SVC`, `ELR_ELx` is already `SVC + 4`).
- `projMem m va := IsaWitness.Std.Translate.el0ReadByte? m va` passes RAW `va` (no `untag` or TBI
  premise in L1; `Translate` applies `Cfg.addrTop` from registers).
-/

namespace IsaWitness.Std.UserView

open ArmFull
open IsaWitness.Std (State)
open IsaWitness.Std.Translate (el0ReadByte?)

set_option autoImplicit false

/-! ## Basic projection lemmas (for L1/L6 consumers) -/

theorem projRegs_congr {m1 m2 : State} (h : m1.regs = m2.regs) :
    projRegs m1 = projRegs m2 := by
  unfold projRegs elrAt spsrAt
  rw [h]

theorem projRegs_pc_el0 {m : State} (h : m.regs.PSTATE.EL = 0#2) :
    (projRegs m).pc = m.regs._PC := by
  simp [projRegs, h]

theorem projRegs_pc_el2 {m : State} (h : m.regs.PSTATE.EL = 2#2) :
    (projRegs m).pc = m.regs.bank_BitVec_64 .ELR_EL2 := by
  simp [projRegs, elrAt, h]

theorem projRegs_nzcv_el0 {m : State} (h : m.regs.PSTATE.EL = 0#2) :
    (projRegs m).n = m.regs.PSTATE.N ∧ (projRegs m).z = m.regs.PSTATE.Z ∧
    (projRegs m).c = m.regs.PSTATE.C ∧ (projRegs m).v = m.regs.PSTATE.V := by
  simp [projRegs, h]

theorem projRegs_nzcv_el2 {m : State} (h : m.regs.PSTATE.EL = 2#2) :
    let spsr := m.regs.bank_BitVec_64 .SPSR_EL2
    (projRegs m).n = spsr.extractLsb' 31 1 ∧ (projRegs m).z = spsr.extractLsb' 30 1 ∧
    (projRegs m).c = spsr.extractLsb' 29 1 ∧ (projRegs m).v = spsr.extractLsb' 28 1 := by
  simp [projRegs, spsrAt, h]

theorem proj_regs (m : State) : (proj m).regs = projRegs m := rfl

theorem proj_mem (m : State) (va : BitVec 64) : (proj m).mem va = el0ReadByte? m va := rfl

end IsaWitness.Std.UserView
