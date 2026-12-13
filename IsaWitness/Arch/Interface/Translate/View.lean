/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public section
noncomputable section

/-!
# EL0 views through translation (statement draft 2)

Pure functions of the model state that higher layers use instead of handling translation themselves
(`cfgAt`, the
configuration a state selects, is in `Translate.Equiv`):
* `el0ReadPA? s va`, `el0FetchPA? s va`: the physical address an EL0 data read / instruction fetch
of `va` reaches;
* `el0Write? s va`: the physical address an EL0 write reaches, with the leaf update (AF / dirty) it
performs;
* `el0ReadByte? s va`: the byte an EL0 read of `va` returns.
`none` covers translation faults, UNPREDICTABLE outcomes, configurations outside v1, physical
addresses outside the
model's memory, and the model's MMIO pages.

The statements at the end are what a consumer needs so as never to unfold the model: `cfgAt` depends
only on
registers and is unchanged by general-purpose register, PC, stack pointer and condition-flag writes;
and
`el0ReadByte?` is what the model's EL0 load returns.
-/

namespace IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model

/-- A physical address in one of the model's MMIO pages (`GIC_BASE`, `UART_BASE` are 64 KiB page
numbers; reads
there have side effects). -/
def isMMIO (pa : Nat) : Bool := pa >>> 16 == GIC_BASE.toNat || pa >>> 16 == UART_BASE.toNat

/-- The single allowed successful result of an access, if there is exactly one allowed result and it
  succeeds. -/
def okResult (r : Result) : Option (Nat × Option LeafUpdate) :=
  match r.alts with
  | [{ outcome := .ok pa _ _ _, update := u }] => some (pa, u)
  | _ => none

/-- The physical address an EL0 data read of `va` reaches. (A read may also set AF; views do not
  perform it.) -/
noncomputable def el0ReadPA? (s : State) (va : BitVec 64) : Option Nat := do
  let c ← cfgAt s va
  let (pa, _) ← okResult (translate c (memOf s)
      { fetch := false, read := true, write := false, aligned := true } va)
  pure pa

/-- The physical address an EL0 instruction fetch of `va` reaches. -/
noncomputable def el0FetchPA? (s : State) (va : BitVec 64) : Option Nat := do
  let c ← cfgAt s va
  let (pa, _) ← okResult (translate c (memOf s)
      { fetch := true, read := false, write := false, aligned := true } va)
  pure pa

/-- The physical address an aligned EL0 data write of `va` reaches, and the leaf update (AF set,
dirty state) the
translation performs. -/
noncomputable def el0Write? (s : State) (va : BitVec 64) : Option (Nat × Option LeafUpdate) := do
  let c ← cfgAt s va
  okResult (translate c (memOf s) { fetch := false, read := false, write := true, aligned := true }
      va)

/-- The byte an EL0 read of `va` sees: the model performs the read's leaf update (AF) before the
data read, so the
byte is read from memory after that update (it differs only for a page that maps its own leaf
descriptor). -/
noncomputable def el0ReadByte? (s : State) (va : BitVec 64) : Option (BitVec 8) := do
  let c ← cfgAt s va
  let (pa, u) ← okResult (translate c (memOf s)
      { fetch := false, read := true, write := false, aligned := true } va)
  need (!isMMIO pa)
  (applyUpdate c.ee s.mem u).get? pa

/-! ## Statements for consumers -/

/-- The general-purpose registers, PC and EL0 stack pointer: what an EL0 instruction writes besides
memory and the
condition flags. -/
def userRegs : List (RegisterRef Regs (BitVec 64)) :=
  [Register.R0, Register.R1, Register.R2, Register.R3, Register.R4, Register.R5, Register.R6,
      Register.R7,
   Register.R8, Register.R9, Register.R10, Register.R11, Register.R12, Register.R13, Register.R14,
       Register.R15,
   Register.R16, Register.R17, Register.R18, Register.R19, Register.R20, Register.R21, Register.R22,
       Register.R23,
   Register.R24, Register.R25, Register.R26, Register.R27, Register.R28, Register.R29, Register.R30,
   Register._PC, Register.SP_EL0]

/-- V1 (registers only): `cfgAt` reads only registers, so memory, events and the oracle do not
  affect it. -/
def CfgAtRegsOnly : Prop :=
  ∀ (s s' : State) (va : BitVec 64), s'.regs = s.regs → cfgAt s' va = cfgAt s va

/-- V2 (user writes): writing a general-purpose register, the PC or SP_EL0 leaves `cfgAt` unchanged.
  -/
def CfgAtUserRegFrame : Prop :=
  ∀ (s : State) (va : BitVec 64) (r : RegisterRef Regs (BitVec 64)) (v : BitVec 64), r ∈ userRegs →
    cfgAt { s with regs := r.set v s.regs } va = cfgAt s va

/-- V3 (flag writes): changing only the condition flags N, Z, C, V leaves `cfgAt` unchanged. -/
def CfgAtFlagFrame : Prop :=
  ∀ (s : State) (va : BitVec 64) (n z c v : BitVec 1),
    let p := Register.PSTATE.get s.regs
    cfgAt { s with regs := Register.PSTATE.set { p with N := n, Z := z, C := c, V := v } s.regs } va
        = cfgAt s va

/-- V4 (views are the model): when the view gives a byte, the model's EL0 single-byte load of `va`
from `s` (scope
as for `TranslateEquiv`, and not tag-checked) returns exactly that byte. -/
def ReadByteIsLoad : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) (b : BitVec 8),
    InScope s va acc c → acc.acctype = AccessType.AccessType_GPR → acc.read = true → acc.write =
        false →
    acc.tagchecked = false →
    el0ReadByte? s va = some b →
    ∃ s', AArch64_MemSingle_read va 1 acc true s = .ok b s'

end IsaWitness.Std.Translate
