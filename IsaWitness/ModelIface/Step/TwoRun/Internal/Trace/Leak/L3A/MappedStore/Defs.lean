/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedCore
public import IsaWitness.Arch.Interface.Fetch
public import IsaWitness.Arch.Interface.Translate.Equiv

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option autoImplicit false

def pageBytes (a : Nat) (d : BitVec 64) : List (Nat × BitVec 8) :=
  (List.range 8).map fun i => (a + i, d.extractLsb' (8 * i) 8)

/-- Four table levels, VA zero mapped to a writable, AF-set zero word at PA 0x20000. -/
def image : List (Nat × BitVec 8) :=
  pageBytes 0 0x1003 ++ pageBytes 0x1000 0x2003 ++ pageBytes 0x2000 0x3003 ++
  pageBytes 0x3000 0x20743 ++ pageBytes 0x20000 0

def start : State :=
  { vheWitness (-1) with mem := image.foldl (fun m w => m.insert w.1 w.2) ∅ }

def storeAcc : AccessDescriptor :=
  { (ifetchAcc start).get (by decide +kernel) with
    acctype := .AccessType_GPR, read := false, write := true }

def lookup (x : Nat) : Option (BitVec 8) :=
  image.foldl (fun v p => if p.1 = x then some p.2 else v) none

def config := (cfgAt start 0#64).get (by decide +kernel)

def walk := translate config (fun a => (lookup a).getD 0) (accessOf storeAcc true) 0#64

def okAt (alt : Alt) : Bool :=
  match alt.outcome with
  | .ok pa _ _ _ => pa == 0x20000 && alt.update.isNone
  | _ => false

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
