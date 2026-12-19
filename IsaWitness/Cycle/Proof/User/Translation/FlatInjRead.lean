/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.FetchReadAgree
public import IsaWitness.Cycle.Proof.S3V2.MemState
public import IsaWitness.Cycle.Interface.UserMemFetch

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Leak IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]

private theorem dataTranslation_cases (c : Cfg) (mem : PhysMem) (acc : Access) (va : BitVec 64)
    (data : acc.fetch = false) :
    (∃ alt pa attrs ng gp, (translate c mem acc va).alts = [alt] ∧
      alt.outcome = .ok pa attrs ng gp) ∨
    (∀ alt ∈ (translate c mem acc va).alts, ∃ kind level, alt.outcome = .fault kind level) := by
  obtain noLeaf | ⟨fresh, reads, kind, level, failed⟩ | ⟨fresh, reads, level, ptr, desc, perms,
                                                         leaf⟩ :=
    hPW.translate_cases c mem acc va
  · right
    rw [hPW.translate_noleaf c mem acc va noLeaf]
    intro alt member
    rw [List.mem_singleton] at member
    subst alt
    exact ⟨_, _, rfl⟩
  · right
    rw [hPW.translate_walkErr c mem acc va fresh failed]
    intro alt member
    rw [List.mem_singleton] at member
    subst alt
    exact ⟨kind, level, rfl⟩
  · obtain ⟨badAlign, badPerm, device, af, db, _, _, dev, _, _, shape⟩ :=
      hPW.translate_ok_shape c mem acc va fresh leaf
    have noIFetch : device = false := by simp [dev, data]
    have faultAlts (kind : FaultKind) : ∀ alt ∈ fAlts level ptr desc af db kind,
        ∃ reason atLevel, alt.outcome = .fault reason atLevel := by
      intro alt member
      unfold fAlts at member
      obtain ⟨flag, _, inner⟩ := List.mem_flatMap.mp member
      obtain ⟨writeback, _, rfl⟩ := List.mem_map.mp inner
      exact ⟨kind, level, rfl⟩
    rw [shape]
    by_cases alignment : badAlign = true
    · simpa only [alignment, ite_true] using
        (Or.inr (faultAlts .alignment) :
          (∃ alt pa attrs ng gp, fAlts level ptr desc af db .alignment = [alt] ∧
            alt.outcome = .ok pa attrs ng gp) ∨ _)
    by_cases denied : badPerm = true
    · simp only [alignment, noIFetch, Bool.false_eq_true, ite_false, denied, ite_true]
      exact Or.inr (faultAlts .permission)
    · simp only [alignment, noIFetch, Bool.false_eq_true, ite_false, denied]
      exact Or.inl ⟨_, _, _, _, _, rfl, rfl⟩

theorem before_data {s t : State} (inv : TakenInv s t)
    (ac : Translate.Access) (nf : ac.fetch = false) {q : BitVec 64} {c : Cfg}
    (cfg : cfgAt s q = some c) {pa : Nat} {u : Option LeafUpdate}
    (ok : okResult (translate c (memOf t) ac q) = some (pa, u)) :
    ∃ v, okResult (translate c (memOf s) ac q) = some (pa, v) := by
  obtain ⟨x, y, z, one⟩ := okResult_some ok
  obtain ⟨a, ha, eq⟩ := (takenInv_translate' inv cfg ac).2
    ⟨.ok pa x y z, u⟩ (by rw [one]; exact List.mem_singleton_self _) pa x y z rfl
  rcases dataTranslation_cases c (memOf s) ac q nf with ⟨b, _, _, _, _, one', _⟩ | bad
  · rw [one', List.mem_singleton] at ha
    subst b
    obtain ⟨out, upd⟩ := a
    change out = _ at eq
    subst out
    exact ⟨upd, by unfold okResult; rw [one']⟩
  · obtain ⟨_, _, fail⟩ := bad a ha
    rw [fail] at eq
    cases eq


theorem el0WritePA_before {s t : State} (inv : TakenInv s t) {q : BitVec 64}
    (same : cfgAt t q = cfgAt s q) {pa : Nat} (hp : el0WritePA? t q = some pa) :
    el0WritePA? s q = some pa := by
  cases cfg : cfgAt s q with
  | none => simp [el0WritePA?, el0Write?, same, cfg] at hp
  | some c =>
    let ac : Translate.Access := { fetch := false, read := false, write := true, aligned := true }
    cases ok : okResult (translate c (memOf t) ac q) with
    | none =>
      unfold ac at ok
      simp [el0WritePA?, el0Write?, same, cfg, ok] at hp
    | some result =>
      obtain ⟨p, u⟩ := result
      obtain ⟨v, old⟩ := before_data inv ac rfl cfg ok
      unfold ac at ok old
      simpa [el0WritePA?, el0Write?, same, cfg, ok, old] using hp

theorem inj_of_taken {s t : State} {P : BitVec 64 → Prop} (h : El0PAInjOn s P)
    (inv : TakenInv s t) (same : ∀ x, cfgAt t x = cfgAt s x) : El0PAInjOn t P :=
  fun x y p hx hy a b =>
    h x y p hx hy (el0WritePA_before inv (same x) a) (el0WritePA_before inv (same y) b)

theorem inj_at_call {W : Footprint} {s t : State} {P : BitVec 64 → Prop}
    (h : El0PAInjOn s P) (inv : ExecInvW W s t) : El0PAInjOn t P :=
  inj_of_taken h inv.1.1.2.2.2.2.2 inv.1.1.2.2.2.2.1

end IsaWitness.Cycle.Proof.User.Translation
