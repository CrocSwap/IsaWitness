/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.L6MappedPage
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadRead2

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.L6.L5A.Split
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
namespace Base
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped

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

theorem initial_get (x : Nat) : initial.mem.get? x = peekByte x := by
  suffices ∀ (l : List (Nat × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8)),
      (l.foldl (fun a p => a.insert p.1 p.2) m).get? x =
        l.foldl (fun v p => if p.1 = x then some p.2 else v) (m.get? x) from
    (this cells ∅).trans (by rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]
                             rfl)
  intro l
  induction l with
  | nil => intro m; rfl
  | cons p l ih =>
    intro m
    simp only [List.foldl_cons, ih (m.insert p.1 p.2)]
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq]

theorem initial_mem : memOf initial = fun a => (peekByte a).getD 0 := by
  funext a
  rw [← initial_get]
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.get?_eq_getElem?]

def cfg (va : BitVec 64) : Cfg := (cfgAt initial va).getD config
def path (va : BitVec 64) :=
  translate (cfg va) (fun a => (peekByte a).getD 0) (accessOf simd true) va
def safe (va : BitVec 64) : Bool :=
  (path va).reads.all (fun a => (List.range 8).all fun i =>
    (peekByte (a + i)).isSome && !isMMIO (a + i))

theorem scope (va : BitVec 64) (valid : (cfgAt initial va).isSome) (reads : safe va)
    (on : runVal (AArch64_S1Enabled (cfg va).regime simd.acctype) initial = some true) :
    InScope initial va simd (cfg va) where
  cfg := by unfold cfg; cases e : cfgAt initial va <;> simp_all
  el0 := store_scope.el0
  nonsecure := store_scope.nonsecure
  kind := .inr (.inr rfl)
  plain := store_scope.plain
  s1on := on
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := by decide +kernel
  noA32 := by decide +kernel
  curSS := store_scope.curSS
  noSPE := rfl
  debugQuiet := store_scope.debugQuiet
  descMem := by
    intro a ha i hi
    rw [initial_mem] at ha
    have h := List.all_eq_true.mp (List.all_eq_true.mp reads a ha) i (List.mem_range.mpr hi)
    rw [initial_get]
    simpa [isMMIO, Bool.or_eq_true] using h

theorem mem : MemPremises initial := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
end Base
end IsaWitness.Release.L6.L5A.Split
