/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Fetch.FetchStmt
public import IsaWitness.Std.Arch.Translate.Internal.PropsWalk

@[expose] public section

-- CORE: physical-byte locality of a leaf update and the projected byte read.
namespace IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- A physical byte is outside the eight-byte store of the successful translation. -/
def OutsideLeafWrite (update : Option LeafUpdate) (pa : Nat) : Prop :=
  ∀ u, update = some u → ∀ i < 8, u.addr + i ≠ pa

theorem applyUpdate_get?_outside (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8))
    (update : Option LeafUpdate) (pa : Nat) (outside : OutsideLeafWrite update pa) :
    (applyUpdate ee m update)[pa]? = m[pa]? := by
  cases update with
  | none => rfl
  | some u =>
    unfold applyUpdate
    generalize lEq : List.range 8 = l
    have hl : ∀ i ∈ l, i < 8 := by rw [← lEq]; exact fun i hi => List.mem_range.mp hi
    clear lEq
    induction l generalizing m with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun j h => hl j (List.mem_cons_of_mem _ h)), Std.ExtHashMap.getElem?_insert]
      simp [outside u rfl i (hl i List.mem_cons_self)]

/-- The read translation at `va` does not consult the fetch's leaf store, and its data byte
also lies outside that store. This is a pointwise witness and can be quantified over a virtual region. -/
def FetchReadLocal (s : State) (va : BitVec 64) (update : Option LeafUpdate) : Prop :=
  ∀ c, cfgAt s va = some c →
    let r := translate c (memOf s) { fetch := false, read := true, write := false, aligned := true } va
    (∀ a ∈ r.reads, ∀ i < 8, OutsideLeafWrite update (a + i)) ∧
    (∀ pa u, okResult r = some (pa, u) → OutsideLeafWrite update pa)

private theorem applyUpdate_get?_congr (ee : Bool) (a b : Std.ExtHashMap Nat (BitVec 8))
    (update : Option LeafUpdate) (pa : Nat) (agree : a[pa]? = b[pa]?) :
    (applyUpdate ee a update)[pa]? = (applyUpdate ee b update)[pa]? := by
  cases update with
  | none => exact agree
  | some u =>
    unfold applyUpdate
    generalize List.range 8 = l
    induction l generalizing a b with
    | nil => exact agree
    | cons i l ih =>
      simp only [List.foldl_cons]
      apply ih
      simp only [Std.ExtHashMap.getElem?_insert]
      split
      · rfl
      · exact agree

private theorem projMem_eq_bind (s : State) (va : BitVec 64) :
    projMem s va = (cfgAt s va).bind (fun c =>
      (okResult (translate c (memOf s) { fetch := false, read := true, write := false, aligned := true } va)).bind
        (fun (pa, u) => (need (!isMMIO pa)).bind fun _ => (applyUpdate c.ee s.mem u)[pa]?)) := rfl

/-- The raw IFETCH leaf update preserves the data projection wherever the read is local to
bytes outside that update and the fetch keeps the translation configuration. -/
theorem projMem_fetch_update {s t : State} {va : BitVec 64} {ee : Bool} {update : Option LeafUpdate}
    (config : cfgAt t va = cfgAt s va) (memory : t.mem = applyUpdate ee s.mem update)
    (locality : FetchReadLocal s va update) : projMem t va = projMem s va := by
  rw [projMem_eq_bind, projMem_eq_bind, config]
  generalize hc : cfgAt s va = o
  cases o with
  | none => simp only [Option.bind_none]
  | some c =>
    simp only [Option.bind_some]
    have localAt := locality c hc
    dsimp only at localAt
    obtain ⟨walkLocal, dataLocal⟩ := localAt
    let acc : Access := { fetch := false, read := true, write := false, aligned := true }
    let r := translate c (memOf s) acc va
    have walk : translate c (memOf t) acc va = r := by
      apply readSetLocal
      intro a ha i hi
      unfold memOf
      rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?]
      have eq : t.mem[a + i]? = s.mem[a + i]? := by
        rw [memory]
        exact applyUpdate_get?_outside ee s.mem update (a + i) (walkLocal a ha i hi)
      rw [eq.symm]
    change (okResult (translate c (memOf t) acc va)).bind _ = (okResult r).bind _
    rw [walk]
    generalize ho : okResult r = selected
    cases selected with
    | none => simp only [Option.bind_none]
    | some value =>
      obtain ⟨pa, u⟩ := value
      have agree : t.mem[pa]? = s.mem[pa]? := by
        rw [memory]
        exact applyUpdate_get?_outside ee s.mem update pa (dataLocal pa u ho)
      simp only [Option.bind_some]
      congr 1
      funext _
      exact applyUpdate_get?_congr c.ee t.mem s.mem u pa agree

end IsaWitness.Std.UserView
