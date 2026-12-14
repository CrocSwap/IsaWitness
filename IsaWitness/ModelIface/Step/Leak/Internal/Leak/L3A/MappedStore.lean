/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.L3A.MappedCore

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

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

theorem start_get (x : Nat) : start.mem.get? x = lookup x := by
  suffices ∀ (l : List (Nat × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8)),
      (l.foldl (fun a p => a.insert p.1 p.2) m).get? x =
        l.foldl (fun v p => if p.1 = x then some p.2 else v) (m.get? x) from
    (this image ∅).trans (by rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]
                             rfl)
  intro l
  induction l with
  | nil => intro m; rfl
  | cons p l ih =>
    intro m
    simp only [List.foldl_cons, ih (m.insert p.1 p.2)]
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq]

theorem start_mem : memOf start = fun a => (lookup a).getD 0 := by
  funext a
  rw [← start_get]
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.get?_eq_getElem?]

def config := (cfgAt start 0#64).get (by decide +kernel)

def walk := translate config (fun a => (lookup a).getD 0) (accessOf storeAcc true) 0#64

theorem walk_reads : walk.reads.all (fun a => (List.range 8).all fun i =>
    (lookup (a + i)).isSome && !isMMIO (a + i)) = true := by decide +kernel

def okAt (alt : Alt) : Bool :=
  match alt.outcome with
  | .ok pa _ _ _ => pa == 0x20000 && alt.update.isNone
  | _ => false

theorem walk_ok : walk.alts.all okAt = true := by decide +kernel

end IsaWitness.ModelIface.Step.Leak.L3A.Mapped
