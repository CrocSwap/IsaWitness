/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormSchema

/-! EL0 system-register operations supported by the keyed user handler. -/
@[expose] public section
namespace IsaWitness.Release.KeyedSys
open IsaWitness.Std
set_option autoImplicit false

def registers : List UserSysReg :=
  [.tpidr_el0, .tpidrro_el0, .nzcv, .fpcr, .fpsr, .dczid_el0]

def operation (dir : SysDir) (u : UserSysReg) (rt : BitVec 5) : UserSysOp :=
  match dir with
  | .read => .read u rt
  | .write => .write u rt

/-- Select only the six reads and four writes certified by SysKeyEl0. -/
def select (dir : SysDir) (key : BitVec 16) (rt : BitVec 5) : Option UserSysOp :=
  let allowed := fun u : UserSysReg => u.key == key && (decide (dir = .read) || u.writable)
  (registers.find? allowed).map fun u => operation dir u rt

/-- Check the instruction prefix before interpreting the packed selector and Rt. -/
def classifyWord (w : BitVec 32) : Option UserSysOp :=
  let opcode := w.extractLsb' 21 11
  let key := w.extractLsb' 5 16
  let rt := w.extractLsb' 0 5
  if opcode = 1705#11 then select .read key rt
  else if opcode = 1704#11 then select .write key rt
  else none

end IsaWitness.Release.KeyedSys
