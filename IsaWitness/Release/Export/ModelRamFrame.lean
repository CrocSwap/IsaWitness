/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.ModelRam
public import IsaWitness.Release.Export.Gb10Ram
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt

/-! A scoped RAM domain across the memory changes of a cycle. `ModelRam s ram` says the bytes of
`ram` are present in `s.mem`, below the modeled width and off the device frames. It carries to a
smaller domain, to any state whose memory keeps every present byte, and so across leaf updates
and byte stores. Its two address bounds follow for any domain inside the captured GB10 RAM. That a
byte is present in the first place is not shown here. -/

@[expose] public section
namespace IsaWitness.Release.Export.ModelRamFrame
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
set_option autoImplicit false

variable {s t : State} {ram small : Nat → Prop}

/-- A smaller domain. -/
theorem mono (h : ModelRam s ram) (sub : ∀ a, small a → ram a) : ModelRam s small :=
  ⟨fun a m => h.below a (sub a m), fun a m => h.ordinary a (sub a m),
    fun a m => h.present a (sub a m)⟩

/-- A state that keeps every byte of the domain. -/
theorem keep (h : ModelRam s ram) (present : ∀ a, ram a → a ∈ s.mem → a ∈ t.mem) :
    ModelRam t ram :=
  ⟨h.below, h.ordinary, fun a m => present a m (h.present a m)⟩

/-- A leaf update removes no byte. -/
theorem mem_applyUpdate (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) (u : Option LeafUpdate)
    {x : Nat} (h : x ∈ m) : x ∈ applyUpdate ee m u := by
  cases u with
  | none => exact h
  | some u =>
    unfold applyUpdate
    generalize List.range 8 = l
    induction l generalizing m with
    | nil => exact h
    | cons i l ih =>
      apply ih
      exact Std.ExtHashMap.mem_insert.mpr (.inr h)

/-- A byte store removes no byte. -/
theorem mem_storeBytes {n : Nat} (m : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat)
    (x : BitVec (8 * n)) {a : Nat} (h : a ∈ m) : a ∈ storeBytes m pa x := by
  unfold storeBytes
  generalize (List.ofFn fun i : Fin n => (pa + i.val, x.extractLsb' (8 * i.val) 8)) = l
  induction l generalizing m with
  | nil => exact h
  | cons p l ih =>
    apply ih
    exact Std.ExtHashMap.mem_insert.mpr (.inr h)

/-- Across a leaf update. -/
theorem update (h : ModelRam s ram) (ee : Bool) (u : Option LeafUpdate)
    (mem : t.mem = applyUpdate ee s.mem u) : ModelRam t ram :=
  keep h fun _ _ p => mem ▸ mem_applyUpdate ee s.mem u p

/-- Across a leaf update followed by a byte store. -/
theorem store (h : ModelRam s ram) (ee : Bool) (u : Option LeafUpdate) {n : Nat} (pa : Nat)
    (x : BitVec (8 * n)) (mem : t.mem = storeBytes (applyUpdate ee s.mem u) pa x) :
    ModelRam t ram :=
  keep h fun _ _ p => mem ▸ mem_storeBytes _ pa x (mem_applyUpdate ee s.mem u p)

/-- For a domain inside the captured GB10 RAM only presence has to be supplied. -/
theorem ofGb10 (inside : ∀ a, ram a → Gb10Ram.InRam a) (present : ∀ a, ram a → a ∈ s.mem) :
    ModelRam s ram :=
  ⟨fun a m => by have := (inside a m).small; omega, fun a m => (inside a m).notDevice, present⟩

/-- Presence cannot be dropped: a domain with an absent byte is not a model RAM domain. -/
theorem absent {a : Nat} (member : ram a) (missing : a ∉ s.mem) : ¬ ModelRam s ram :=
  fun h => missing (h.present a member)

end IsaWitness.Release.Export.ModelRamFrame
end
