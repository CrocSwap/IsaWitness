/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.ChainBacked
public import IsaWitness.ModelIface.Arch.Fetch.FetchWordCfg

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
namespace IsaWitness.ModelIface.Arch.L3A.Chain
set_option autoImplicit false
set_option maxHeartbeats 1600000

open IsaWitness.Std.Leak IsaWitness.Std.UserView
variable [IsaWitness.ModelIface.ModelFacts.ForArch]

theorem halves (s : State) (va : BitVec 64) :
    cfgAt s va = cfgAt s 0#64 ∨ cfgAt s va = cfgAt s 0xFFFF000000000000#64 := by
  cases h : va.getLsbD 55
  · exact Or.inl (cfgAt_sameVARange _ _ _ (by rw [h]; decide))
  · exact Or.inr (cfgAt_sameVARange _ _ _ (by rw [h]; decide))

theorem readOnly {s : State} {tb ent : Nat → Nat} {page : Nat}
    (layout : ∀ va c, cfgAt s va = some c → ChainLayout c (memOf s) tb ent page)
    (ro : ∀ va c, cfgAt s va = some c →
      (c.el0Perms {} (readDesc (memOf s) c.ee (ent 3)).toNat).w = false)
    (va : BitVec 64) : el0WritePA? s va = none := by
  unfold el0WritePA? el0Write?
  cases hc : cfgAt s va with
  | none => rfl
  | some c =>
    let ac : Access := ⟨false, false, true, true⟩
    change (okResult (translate c (memOf s) ac va)).map Prod.fst = none
    unfold okResult
    split
    · rename_i pa attrs ng gp upd he
      have mem : (⟨.ok pa attrs ng gp, upd⟩ : Alt) ∈ (translate c (memOf s) ac va).alts := by
        rw [he]; exact List.mem_singleton_self _
      obtain ⟨r, l, a, d, t, safe, hw, _⟩ := ok_alt_src mem rfl
      obtain ⟨rfl, rfl, rfl⟩ :=
        (walk_good (layout va c hc) va).2 l a d t (by rw [hw])
      have deny := ro va c hc
      have no : (c.el0Perms t (readDesc (memOf s) c.ee (ent 3)).toNat).w = false := by
        simp only [Cfg.el0Perms, Bool.and_eq_false_iff] at deny ⊢
        simp at deny
        simp [deny]
      obtain ⟨al, pf, idv, afw, dbw, rfl, rfl, rfl, _, _, eq⟩ :=
        translate_ok_shape c _ ac va safe hw
      rw [eq] at mem
      simp only [ac, no, Bool.not_true, Bool.and_false, Bool.false_and, Bool.not_false,
        Bool.true_and, Bool.false_or, Bool.false_eq_true, ite_false, ite_true] at mem
      have bad := fAlts_outcome mem
      cases bad
    · rfl

end IsaWitness.ModelIface.Arch.L3A.Chain
