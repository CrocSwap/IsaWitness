/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Step.Export.InstructionData.MappedState

@[expose] public noncomputable section
open Sail
open ArmFull
open IsaWitness.Std
open IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace IsaWitness.Release.Instruction.Lanes.Split.Base
set_option autoImplicit false

/-- Present zero data at the end of page zero and an invalid next leaf. -/
def cells := image ++ pageBytes 0x20ff8 0 ++ pageBytes 0x3008 0

def initial : State :=
  { start with regs := SimdReg.updateZ 0 1#2048 start.regs
               mem := cells.foldl (fun m w => m.insert w.1 w.2) ∅ }

def simd : AccessDescriptor :=
  { storeAcc with
    acctype := .AccessType_ASIMD, read := true, write := false,
    exclusive := false, atomicop := false, rcw := false,
    acqsc := false, acqpc := false, relsc := false }

def peekByte (x : Nat) : Option (BitVec 8) :=
  cells.foldl (fun v p => if p.1 = x then some p.2 else v) none

def cfg (va : BitVec 64) : Cfg := (cfgAt initial va).getD config

def path (va : BitVec 64) :=
  translate (cfg va) (fun a => (peekByte a).getD 0) (accessOf simd true) va

def safe (va : BitVec 64) : Bool :=
  (path va).reads.all (fun a => (List.range 8).all fun i =>
    (peekByte (a + i)).isSome && !isMMIO (a + i))

end IsaWitness.Release.Instruction.Lanes.Split.Base
