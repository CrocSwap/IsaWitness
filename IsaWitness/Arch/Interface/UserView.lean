/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public section
noncomputable section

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

open IsaWitness.ModelIface.Model
open IsaWitness.Std (State)
open IsaWitness.Std.Translate (el0ReadByte?)

set_option autoImplicit false

/-- Architectural EL0 user registers (chip- and OS-free).
    Static profile invariants (`EL=0`, `nRW=0`, `M=EL0t`, `IL=0`, `SS=0`, `SA0=1`, `E0E=0`)
    are NOT fields here. `BTYPE` is erased under the L2/L4 `GP=0` premise. -/
structure UserRegs where
  pc        : BitVec 64
  sp        : BitVec 64                  -- SP_EL0
  gpr       : Fin 31 → BitVec 64         -- X0..X30
  vlow      : Fin 32 → BitVec 128        -- low 128 bits of V0..V31 (NEON/FP user state)
  fpControl : BitVec 64                  -- FPCR
  fpStatus  : BitVec 64                  -- FPSR
  tlsRW     : BitVec 64                  -- TPIDR_EL0
  tlsRO     : BitVec 64                  -- TPIDRRO_EL0
  n         : BitVec 1                   -- PSTATE.N (or SPSR_ELx[31] at EL ≠ 0)
  z         : BitVec 1                   -- PSTATE.Z (or SPSR_ELx[30] at EL ≠ 0)
  c         : BitVec 1                   -- PSTATE.C (or SPSR_ELx[29] at EL ≠ 0)
  v         : BitVec 1                   -- PSTATE.V (or SPSR_ELx[28] at EL ≠ 0)

/-- The ONE EL0 user-view projection target shared by L4, IM v5, and L6.
    `mem va = none` iff `IsaWitness.Std.Translate.el0ReadByte? m va = none`
    (covering faults, out-of-v1-scope configs, MMIO pages, and PAs outside model memory). -/
structure UserView where
  regs : UserRegs
  mem  : BitVec 64 → Option (BitVec 8)

/-- Flat logical EL0 state (boss-placed in L1 leaf so `CertiFFI.Contract.Interface` and IM v5
    share it without circular imports). -/
structure FlatState where
  regs : UserRegs
  mem  : BitVec 64 → BitVec 8

/-- Saved return address `ELR_ELx` for a non-EL0 handling level `el ∈ {1, 2, 3}`. -/
def elrAt (r : Regs) : BitVec 64 :=
  if r.PSTATE.EL = 1#2 then r.bank_BitVec_64 .ELR_EL1
  else if r.PSTATE.EL = 2#2 then r.bank_BitVec_64 .ELR_EL2
  else r.bank_BitVec_64 .ELR_EL3

/-- Saved program status `SPSR_ELx` for a non-EL0 handling level `el ∈ {1, 2, 3}`. -/
def spsrAt (r : Regs) : BitVec 64 :=
  if r.PSTATE.EL = 1#2 then r.bank_BitVec_64 .SPSR_EL1
  else if r.PSTATE.EL = 2#2 then r.bank_BitVec_64 .SPSR_EL2
  else r.bank_BitVec_64 .SPSR_EL3

/-- Register projection from L0 Sail `State`, implementing the settled PC/NZCV convention. -/
def projRegs (m : State) : UserRegs :=
  let r := m.regs
  let atEL0 := r.PSTATE.EL == 0#2
  let spsr := spsrAt r
  { pc        := if atEL0 then r._PC else elrAt r
    sp        := r.SP_EL0
    gpr       := fun i => r.gpr[i]
    vlow      := fun i => (r._Z[i]).extractLsb' 0 128
    fpControl := r.FPCR
    fpStatus  := r.FPSR
    tlsRW     := r.bank_BitVec_64 .TPIDR_EL0
    tlsRO     := r.bank_BitVec_64 .TPIDRRO_EL0
    n         := if atEL0 then r.PSTATE.N else spsr.extractLsb' 31 1
    z         := if atEL0 then r.PSTATE.Z else spsr.extractLsb' 30 1
    c         := if atEL0 then r.PSTATE.C else spsr.extractLsb' 29 1
    v         := if atEL0 then r.PSTATE.V else spsr.extractLsb' 28 1 }

/-- EL0 byte view obtained ONLY through `wmm-1`'s `IsaWitness.Std.Translate.el0ReadByte?`.
    Passes RAW `va` (no `untag` or TBI premise in L1). -/
noncomputable def projMem (m : State) (va : BitVec 64) : Option (BitVec 8) :=
  el0ReadByte? m va

/-- THE ONE projection shared by L4, IM v5, and L6. -/
noncomputable def proj (m : State) : UserView :=
  ⟨projRegs m, projMem m⟩

/-- Agreement between `UserView` and a flat logical memory `flat` on `region` (raw VAs). -/
def AgreesWithFlat (region : BitVec 64 → Prop) (u : UserView) (flat : BitVec 64 → BitVec 8) : Prop
    :=
  ∀ va, region va → ∀ b, u.mem va = some b → flat va = b

end IsaWitness.Std.UserView
