/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.FlatV1
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatDefs
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CallEventsV1Mem
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatCore
public import IsaWitness.ModelIface.Step.Shims

/-!
# A48 option (b): the written VAs of a ready store call are EL0-write-translatable

Decision 287 restricts `El0PAInjOn` to owned writable VAs whose EL0 *write* translation succeeds
    (`el0WritePA?`,
the write twin of `el0ReadPA?`). `memCallFlatV1` asks for `El0PAInjOn s (fun va => va.toNat ∈ accVAs
    true c)`;
`el0WritePA_of_ready` shows every VA in that set has a successful EL0 write translation, so the
    restricted premise
covers it once the VA is also owned writable (an L4/L6 fact).
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.Leak
open IsaWitness.Std IsaWitness.Std.Translate ArmFull
set_option autoImplicit false

public section

/-- The physical address an EL0 data write of `va` reaches (the write twin of `el0ReadPA?`; A48). -/
@[expose] noncomputable def el0WritePA? (s : State) (va : BitVec 64) : Option Nat := do
  let c ← cfgAt s va
  let (pa, _) ← okResult
      (translate c (memOf s) { fetch := false, read := false, write := true, aligned := true } va)
  pure pa

end

private theorem mapM_some_mem {β : Type} (f : Nat → Option β) :
    ∀ (l : List Nat) (r : List β), l.mapM f = some r → ∀ i ∈ l, (f i).isSome
  | [], _, _, i, hi => by cases hi
  | a :: l, r, h, i, hi => by
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hfa, hl] at h
      | some r' =>
        rcases List.mem_cons.mp hi with rfl | hi
        · simp [hfa]
        · exact mapM_some_mem f l r' hl i hi

public section

/-- A byte's write plan entry (at either alignment flag) gives its EL0 write translation. -/
theorem el0WritePA_of_writeAt {s : State} {va : BitVec 64} {b : Bool} {x : Nat × Option LeafUpdate}
    (h : Mem.Store.writeAt? s va b = some x) : el0WritePA? s va = some x.1 := by
  unfold Mem.Store.writeAt? at h
  unfold el0WritePA?
  cases hc : cfgAt s va with
  | none => simp [hc] at h
  | some c =>
    simp only [hc, Option.bind_eq_bind, Option.bind_some] at h ⊢
    have h' : okResult
        (translate c (memOf s) { fetch := false, read := false, write := true, aligned := true } va)
            =
        some x := by
      cases b
      · exact FlatCore.okResult_aligned c (memOf s)
          { fetch := false, read := false, write := true, aligned := false }
          va x rfl h
      · exact h
    rw [h']
    rfl

/-- Every byte of an `n`-byte write plan has a successful EL0 write translation. -/
theorem el0WritePA_of_writePlan {s : State} {va : BitVec 64} {n : Nat}
    {plan : List (Nat × Option LeafUpdate)}
    (h : Mem.Store.writePlan s va n = some plan) :
    ∀ i < n, (el0WritePA? s (va + BitVec.ofNat 64 i)).isSome := by
  intro i hi
  have hs := mapM_some_mem _ (List.range n) plan h i (List.mem_range.mpr hi)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  rw [el0WritePA_of_writeAt hx]
  rfl

/-- **A48 (b), store side.** Every written VA of a call whose plan side conditions hold
    (`MemCallReady`) has a
successful EL0 write translation. -/
theorem el0WritePA_of_ready {α : Type} {c : Mem.Call α} {s : State} (h : MemCallReady c s) :
    ∀ y : BitVec 64, y.toNat ∈ accVAs true c → (el0WritePA? s y).isSome := by
  have of_wr : ∀ {va : BitVec 64} {acc : AccessDescriptor} {n : Nat} {pair hi : Bool},
      WriteReady s va acc n pair hi → ∀ y : BitVec 64, y.toNat ∈ (List.range n).map (va.toNat + ·) →
        (el0WritePA? s y).isSome := by
    intro va acc n pair hi hw y hy
    obtain ⟨C, plan, -, -, -, -, -, -, hplan, -, -, -, hfit, -⟩ := hw
    obtain ⟨i, hi, hyi⟩ := List.mem_map.mp hy
    have hi' := List.mem_range.mp hi
    have hyeq : y = va + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, ← hyi]
      rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hyeq]
    exact el0WritePA_of_writePlan hplan i hi'
  intro y hy
  cases c with
  | write va n acc v => exact of_wr h y (by simpa [accVAs, memAccs] using hy)
  | writeP va n acc pair v => exact of_wr h y (by simpa [accVAs, memAccs] using hy)
  | writePO va n acc pair hi v => exact of_wr h y (by simpa [accVAs, memAccs] using hy)
  | _ => simp [accVAs, memAccs] at hy

end

end IsaWitness.Std.Leak
