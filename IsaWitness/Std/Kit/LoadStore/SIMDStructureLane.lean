/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPairLoad

@[expose] public section

/-! Register lane reads and writes for SIMD structure transfers. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.UserView
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

inductive StructureLaneSize where
  | byte | half | word | double

def StructureLaneSize.bytes : StructureLaneSize → Nat
  | .byte => 1
  | .half => 2
  | .word => 4
  | .double => 8

def StructureLaneSize.bits (lane : StructureLaneSize) : Nat := lane.bytes * 8

structure StructureSize where
  quad : Bool
  lane : StructureLaneSize

def StructureSize.bits (sz : StructureSize) : Nat := if sz.quad then 128 else 64

def StructureSize.elements (sz : StructureSize) : Nat := sz.bits / sz.lane.bits

theorem StructureSize.valid (sz : StructureSize) : SimdReg.Width sz.bits := by
  obtain ⟨q, lane⟩ := sz
  cases q <;> simp [StructureSize.bits, SimdReg.Width]

theorem StructureSize.hasElements (sz : StructureSize) : 0 < sz.elements := by
  obtain ⟨q, lane⟩ := sz
  cases q <;> cases lane <;> decide

theorem StructureSize.inBounds (sz : StructureSize) (e : Nat) (he : e < sz.elements) :
    (e + 1) * sz.lane.bits ≤ sz.bits :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt he)) (Nat.div_mul_le_self _ _)

def structureElemRead (sz : StructureSize) (e : Nat) (v : BitVec sz.bits) : BitVec sz.lane.bits :=
  Sail.BitVec.castWidth (Sail.BitVec.extractLsb v
    (Sail.Int.toNatChecked ((e : Int) * sz.lane.bits + sz.lane.bits - 1))
    (Sail.Int.toNatChecked ((e : Int) * sz.lane.bits)))

def structureElemPut (sz : StructureSize) (e : Nat) (v : BitVec sz.bits) (lane : BitVec sz.lane.bits) :
    BitVec sz.bits :=
  Sail.BitVec.castWidth (Sail.BitVec.updateSubrange v
    (Sail.Int.toNatChecked (((e : Int) + 1) * sz.lane.bits - 1))
    (Sail.Int.toNatChecked ((e : Int) * sz.lane.bits)) (Sail.BitVec.castWidth lane))

private theorem structureLane_guard (sz : StructureSize) (e : Nat) (he : e < sz.elements) (v : BitVec sz.bits) :
    ((0 ≤b (e : Int)) && (((e : Int) + 1) * sz.lane.bits ≤b Sail.BitVec.length v)) = true := by
  have h := sz.inBounds e he
  simp only [Sail.BitVec.length, decide_eq_true_iff, Bool.and_eq_true]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast h⟩

theorem structureElemRead_model (sz : StructureSize) (e : Nat) (he : e < sz.elements) (v : BitVec sz.bits) :
    Elem_read v e sz.lane.bits = pure (structureElemRead sz e v) := by
  unfold Elem_read structureElemRead
  rw [structureLane_guard sz e he v]
  rfl

theorem structureElemPut_model (sz : StructureSize) (e : Nat) (he : e < sz.elements)
    (v : BitVec sz.bits) (lane : BitVec sz.lane.bits) :
    Elem_set v e sz.lane.bits lane = pure (structureElemPut sz e v lane) := by
  unfold Elem_set structureElemPut
  rw [structureLane_guard sz e he v]
  rfl

/-- An element load reads the current register before the access, and commits it before the next lane. -/
def loadStructureLane (sz : StructureSize) (e : Nat) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) (next : Prog) : Prog :=
  .peek (SimdReg.readV rt sz.bits) fun current =>
  .call (fun _ => .mem (.read addr sz.lane.bytes acc)) fun lane =>
    (SimdReg.writeV rt (fun _ => structureElemPut sz e current lane)).thenProg next

def storeStructureLane (sz : StructureSize) (e : Nat) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) (next : Prog) : Prog :=
  .peek (SimdReg.readV rt sz.bits) fun current =>
  .call (fun _ => .mem (.write addr sz.lane.bytes acc (structureElemRead sz e current))) fun _ => next

noncomputable def loadStructureLaneModel (sz : StructureSize) (e : Int) (rt : Int) (addr : BitVec 64)
    (acc : AccessDescriptor) : SailM (BitVec sz.bits) := do
  let current ← V_read rt sz.bits
  let lane ← Mem_read addr sz.lane.bytes acc
  let updated ← Elem_set current e sz.lane.bits lane
  V_set rt sz.bits updated
  pure updated

noncomputable def storeStructureLaneModel (sz : StructureSize) (e : Int) (rt : Int) (addr : BitVec 64)
    (acc : AccessDescriptor) : SailM (BitVec sz.bits) := do
  let current ← V_read rt sz.bits
  let lane ← Elem_read current e sz.lane.bits
  Mem_set addr sz.lane.bytes acc lane
  pure current

theorem loadStructureLane_run (sz : StructureSize) (e : Nat) (he : e < sz.elements) (rt : Fin 32)
    (addr : BitVec 64) (acc : AccessDescriptor) (m : BitVec sz.bits → SailM Unit) (k : Prog)
    (s : State) (hs : ReadyBtiStep.ExecutionConfig s.regs)
    (next : ∀ v t, ReadyBtiStep.ExecutionConfig t.regs → m v t = k.run t) :
    EStateM.bind (loadStructureLaneModel sz e rt.val addr acc) m s = (loadStructureLane sz e rt addr acc k).run s := by
  simp only [loadStructureLaneModel, loadStructureLane, Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run,
    Bind.bind, EStateM.bind, SimdReg.readV_run rt sz.bits sz.valid]
  cases read : Mem_read addr sz.lane.bytes acc s with
  | error err t => simp only [read]
  | ok lane t =>
    have ht := read_ok_execConfig (.mem (.read addr sz.lane.bytes acc)) (Or.inl rfl) s lane t read hs
    simp only [read, Prog.thenProg_run]
    have put := congrFun (structureElemPut_model sz e he (SimdReg.readV rt sz.bits s.regs) lane) t
    rw [put]
    simp only [Pure.pure, EStateM.pure, Bind.bind, EStateM.bind]
    let v := structureElemPut sz e (SimdReg.readV rt sz.bits s.regs) lane
    have write := SimdReg.writeV_run rt sz.valid (fun _ => v) t ht
    rw [← write]
    cases saved : V_set rt.val sz.bits v t with
    | error err out => simp only [v] at saved; simp only [saved]
    | ok _ out =>
      have ho := vectorSet_ok_execConfig rt.val sz.bits v t out saved ht
      simp only [v] at saved
      simpa only [saved] using next v out ho

theorem storeStructureLane_run (sz : StructureSize) (e : Nat) (he : e < sz.elements) (rt : Fin 32)
    (addr : BitVec 64) (acc : AccessDescriptor) (m : BitVec sz.bits → SailM Unit) (k : Prog)
    (s : State) (next : ∀ v t, m v t = k.run t) :
    EStateM.bind (storeStructureLaneModel sz e rt.val addr acc) m s = (storeStructureLane sz e rt addr acc k).run s := by
  simp only [storeStructureLaneModel, storeStructureLane, Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run,
    Bind.bind, EStateM.bind, SimdReg.readV_run rt sz.bits sz.valid, structureElemRead_model sz e he,
    Pure.pure, EStateM.pure]
  cases saved : Mem_set addr sz.lane.bytes acc (structureElemRead sz e (SimdReg.readV rt sz.bits s.regs)) s with
  | error err t => simp only [saved]
  | ok _ t => simpa only [saved] using next (SimdReg.readV rt sz.bits s.regs) t


end IsaWitness.Std.LdstKit
