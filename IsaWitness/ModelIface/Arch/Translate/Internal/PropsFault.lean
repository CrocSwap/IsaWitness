/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsWalk

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open ArmFull IsaWitness.Std.Translate

namespace IsaWitness.Std.Translate.Proof

set_option autoImplicit false

omit hMF in
def walkResultLevel : Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms) → Nat
  | .error (_, level) => level
  | .ok (level, _, _, _) => level

theorem walkFrom_level_bound (c : Cfg) (m : PhysMem) (va : BitVec 64) :
    ∀ (fuel level base : Nat) (table : TablePerms), level ≤ 3 →
      walkResultLevel (c.walkFrom m va fuel level base table).2 ≤ 3
  | 0, level, base, table, bound => by simpa only [Cfg.walkFrom, walkResultLevel] using bound
  | fuel + 1, level, base, table, bound => by
    rw [Cfg.walkFrom]
    by_cases outOfRange : c.oaOutOfRange (c.descAddr level base va) = true
    · simp only [if_pos outOfRange, walkResultLevel]
      split <;> omega
    · simp only [if_neg outOfRange]
      generalize readDesc m c.ee (c.descAddr level base va) = d
      by_cases invalid : (!d.toNat.testBit 0) = true
      · simp only [if_pos invalid, walkResultLevel]
        exact bound
      · by_cases next : (d.toNat.testBit 1 && level != 3) = true
        · simp only [if_neg invalid, if_pos next]
          have ne : level ≠ 3 := by intro eq; subst level; simp at next
          exact walkFrom_level_bound c m va fuel (level + 1) _ _ (by omega)
        · simp only [if_neg invalid, if_neg next]
          by_cases leaf : (d.toNat.testBit 1 || c.blockOK level) = true
          · simp only [if_pos leaf]
            by_cases contiguous : (c.contiguous level d.toNat &&
                (granuleBits c.tgx + stride c.tgx * (3 - level) + contiguousLog c.tgx level >
                    c.iaBits) &&
                c.contigFault) = true
            · simp only [if_pos contiguous, walkResultLevel]
              exact bound
            · simp only [if_neg contiguous]
              by_cases nonTransient : (level < 3 && d.toNat.testBit 16 && c.nTFault) = true
              · simp only [if_pos nonTransient, walkResultLevel]
                exact bound
              · simp only [if_neg nonTransient]
                by_cases output : c.oaOutOfRange (c.outputAddr level (c.leafBase level d.toNat)
                    d.toNat va) = true
                · simp only [if_pos output, walkResultLevel]
                  exact bound
                · simp only [if_neg output]
                  by_cases accessFlag : (!d.toNat.testBit 10 && !c.ha) = true <;>
                    simp only [accessFlag, ↓reduceIte, walkResultLevel] <;> exact bound
          · simp only [if_neg leaf, walkResultLevel]
            exact bound

theorem translate_fault_level_bound (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64)
    (alt : Alt) (kind : FaultKind) (level : Nat)
    (member : alt ∈ (translate c m acc va).alts) (outcome : alt.outcome = .fault kind level) :
    level ≤ 3 := by
  have walkBound := walkFrom_level_bound c m va 4 c.startLevel c.tableBase0 {} (startLevel_le c)
  rcases translate_cases c m acc va with before | ⟨before, reads, k, l, walk⟩ |
    ⟨before, reads, l, a, d, t, walk⟩
  · rw [translate_noleaf c m acc va before, List.mem_singleton] at member
    subst alt
    cases outcome
    decide
  · rw [translate_walkErr c m acc va before walk, List.mem_singleton] at member
    subst alt
    cases outcome
    rw [walk] at walkBound
    exact walkBound
  · rw [walk] at walkBound
    obtain ⟨align, perm, device, af, db, _, _, _, _, _, shape⟩ :=
      translate_ok_shape c m acc va before walk
    rw [shape] at member
    have faultPool {k : FaultKind} (h : alt ∈ fAlts l a d af db k) : level ≤ 3 := by
      rw [fAlts_outcome h] at outcome
      cases outcome
      exact walkBound
    have success (h : alt = okAltOf c acc va l a d db) : level ≤ 3 := by
      subst alt
      cases outcome
    cases align <;> cases device <;> cases perm <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at member <;>
      first | exact faultPool member | exact member.elim faultPool success | exact success member


end IsaWitness.Std.Translate.Proof
