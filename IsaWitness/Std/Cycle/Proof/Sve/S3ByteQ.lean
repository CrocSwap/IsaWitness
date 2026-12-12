/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3CensusDefectScope
public import IsaWitness.Std.Cycle.Proof.S3TakenQ
public import IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false

public section
/-- The SVE byte read clause: `PartTakenQ`'s `.read` clause with the data kind `SVE`, one byte, plain and unordered. -/
@[expose] def SveByteReadQ (u : IsaWitness.Std.State) (n : Nat) (acc : AccessDescriptor) : Prop :=
  n = 1 ∧ acc.acctype = .AccessType_SVE ∧ acc.write = false ∧ acc.read = true ∧
  acc.atomicop = false ∧ acc.rcw = false ∧ acc.exclusive = false ∧ (acc.acqsc || acc.acqpc || acc.relsc) = false ∧
  (acc.el = u.regs.PSTATE.EL ∨ acc.el = EL0) ∧ (acc.ss = Mem.security0 u.regs ∨ acc.ss = SecurityState.SS_NonSecure) ∧
  (acc.transactional = Mem.tmeFlag u.regs ∨ acc.transactional = false) ∧
  acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false

/-- The SVE byte write clause: `PartTakenQ`'s `.write` clause with the data kind `SVE`, one byte, plain. -/
@[expose] def SveByteWriteQ (u : IsaWitness.Std.State) (n : Nat) (acc : AccessDescriptor) : Prop :=
  n = 1 ∧ acc.acctype = .AccessType_SVE ∧ acc.write = true ∧ acc.read = false ∧
  acc.atomicop = false ∧ acc.rcw = false ∧ acc.exclusive = false ∧
  acc.acqsc = false ∧ acc.acqpc = false ∧ acc.relsc = false ∧
  (acc.el = u.regs.PSTATE.EL ∨ acc.el = EL0) ∧ (acc.ss = Mem.security0 u.regs ∨ acc.ss = SecurityState.SS_NonSecure) ∧
  (acc.transactional = Mem.tmeFlag u.regs ∨ acc.transactional = false) ∧
  acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false

/-- `PartTakenQ` with the SVE byte clauses (decision 280): a `.read` meets `PartTakenQ`'s clause or `SveByteReadQ`,
a `.write` meets `PartTakenQ`'s clause or `SveByteWriteQ`; every other call meets `PartTakenQ`. -/
@[expose] def PartTakenQV3 {α : Type} (u : IsaWitness.Std.State) : Call α → Prop
  | .mem (.read va n acc) => PartTakenQ u (Call.mem (.read va n acc)) ∨ SveByteReadQ u n acc
  | .mem (.write va n acc v) => PartTakenQ u (Call.mem (.write va n acc v)) ∨ SveByteWriteQ u n acc
  | c => PartTakenQ u c
/-- The census call condition over `PartTakenQV3`. -/
@[expose] def CensusQV3 {α : Type} (u : IsaWitness.Std.State) (c : Call α) : Prop :=
  NoDefectQ u c → PartTakenQV3 u c
end
end IsaWitness.Std.Cycle.Proof
