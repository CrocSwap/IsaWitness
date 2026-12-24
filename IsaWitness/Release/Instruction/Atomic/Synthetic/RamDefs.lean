/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.MappedWitness

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std
open IsaWitness.ModelIface.Step.Export.MappedWitness
namespace IsaWitness.Release.Instruction.Atomic.Synthetic
set_option autoImplicit false

/-- Four table pages and a writable zero page for byte CAS. -/
def tbM (l : Nat) : Nat := l * 4096

def word (p : Nat) : BitVec 64 :=
  if p = 0 then 0x1003 else if p = 1 then 0x2003 else if p = 2 then 0x3003
  else if p = 3 then 0x20743 else 0

def byte (x : Nat) : BitVec 8 :=
  if x % 4096 < 8 then (word (x / 4096)).extractLsb' (x % 4096 * 8) 8 else 0

def ram : List Nat := List.range 0x4000 ++ (List.range 4096).map (0x20000 + ·)

/-- A state built by hand from the GB10 host setup `vheWitness`. MAIR_EL1, which belongs to guests
here, is set to 0xF0 on purpose: a code that needs FEAT_MTE2, which GB10 does not have
(`Synthetic.reservedGuestMair`). -/
def st : State :=
  let s := vheWitness (-1)
  { s with
    regs := { s.regs with
      «__ThisInstrEnc» := .__A64
      Branchtypetaken := .BranchType_DIR
      bank_BitVec_64 := (s.regs.bank_BitVec_64.set .MDSCR_EL1 0x1000#64).set .MAIR_EL1 0xF0#64 }
    mem := ram.foldl (fun m x => m.insert x (byte x)) ∅ }

end IsaWitness.Release.Instruction.Atomic.Synthetic
