/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Memory.Atomic.OrderedCutRunDefs
public import IsaWitness.Release.Export.OutOfRangeDefs
public import IsaWitness.ModelIface.Step.Export.InstructionData.Handler
public import IsaWitness.ModelIface.Step.Export.InstructionData.MappedState

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open IsaWitness.Std
open IsaWitness.Std.UserView
open IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace IsaWitness.Release.Export.Memory.Atomic.OutOfRange
set_option autoImplicit false

/-- The ordinary flat load, with absent bytes read as zero. -/
def readImage (s : State) (va : BitVec 64) (n : Nat) : BitVec (n * 8) :=
  BitVec.ofNat (n * 8)
    ((List.range n).foldr (fun i acc => (imageByte s (va + BitVec.ofNat 64 i)).toNat + 256 * acc) 0)

noncomputable def readHandler : Handler
  | _, .mem (.read va n _), s => .ok (readImage s va n) s
  | _, c, s => c.run s

def readProg (a : AccessDescriptor) : Prog :=
  .call (fun _ => .mem (.read (B + BitVec.ofNat 64 0) 8 a)) (fun _ => .done)

abbrev s0 := start

end IsaWitness.Release.Export.Memory.Atomic.OutOfRange
