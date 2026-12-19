/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.LastPhysical
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreLocal

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Leak
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
    [pw : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [sl : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]


/-- Exact virtual projection of physical writes. A missing translation or an MMIO
address leaves the view undefined. Repeated writes use the final value. -/
theorem async_projection_exact {s t : State} {ws : List (Nat × BitVec 8)}
    (x : BitVec 64) (cfg : cfgAt t x = cfgAt s x)
    (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (away : ∀ w ∈ ws, ∀ c, cfgAt s x = some c →
      ∀ a ∈ (translate c (memOf s) readAccess x).reads, ∀ i < 8, w.1 ≠ a + i) :
    el0ReadByte? t x =
      ((el0ReadPA? s x).bind fun p => if isMMIO p then none else lastPhysical ws p).or
        (el0ReadByte? s x) := by
  cases hc : cfgAt s x with
  | none => simp [el0ReadByte?, el0ReadPA?, cfg, hc]
  | some c =>
    have tr : translate c (memOf t) readAccess x = translate c (memOf s) readAccess x := by
      apply pw.readSetLocal
      intro a ha i hi
      have eq : t.mem.get? (a + i) = s.mem.get? (a + i) := by
        rw [mem]
        exact fold_bytes_outside ws s.mem (fun w hw => away w hw c hc a ha i hi)
      simp only [Std.ExtHashMap.get?_eq_getElem?] at eq
      simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, eq]
    unfold el0ReadByte? el0ReadPA?
    rw [cfg, hc]
    simp only [Option.bind_eq_bind, Option.bind_some]
    unfold readAccess at *
    rw [tr]
    cases ok : okResult (translate c (memOf s) ⟨false, true, false, true⟩ x) with
    | none => rfl
    | some z =>
      obtain ⟨p, u⟩ := z
      cases mm : isMMIO p
      · simp only [Option.bind_some, Option.map_some, mm, need, Bool.not_false, ite_true,
          Bool.false_eq_true, ite_false]
        cases hit : lastPhysical ws p with
        | none =>
          have same : t.mem.get? p = s.mem.get? p := by
            rw [mem, fold_lastPhysical, hit]
            rfl
          exact applyUpdate_get?_congr _ _ _ _ _ same
        | some b =>
          have value : t.mem.get? p = some b := by
            rw [mem, fold_lastPhysical, hit]
            rfl
          cases u with
          | none => exact value
          | some u =>
            rw [applyUpdate_outside c.ee t.mem u p
              (away (p, b) (lastPhysical_mem hit) c hc _ (read_update_mem ok))]
            exact value
      · simp [mm, need]

end IsaWitness.Cycle.Proof.User.Translation
