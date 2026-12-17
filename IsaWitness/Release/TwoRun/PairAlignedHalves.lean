/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.PairReadScopeAF
public import IsaWitness.Release.TwoRun.MemReadPProofW

/-!
# `Release.TwoRun.PairAlignedHalves`: the LDP read domain from in-quantity reads

`pairAligned_of_aligned`: `PairAlignedInScopeAtP va 16 tag s` (`MemReadProofP`, the LDP X-pair read
domain) from `AlignedInScopeAtP` facts for single in-quantity reads at `s`: the 16-byte read at
`va` when `va..va+15` is one aligned quantity, otherwise the two 8-byte halves `va` and `va + 8`.
The split branch asks for the second half after the first half's leaf update; that step is taken
here (`second_half`): a read walk's update is `none` or, with `HA = 1`, one descriptor's access
flag (`PairReadScopeAF.translate_read_update_spec`), which keeps an in-scope translation and its
backed normal outcomes (`afStep_self_leaf`, `scope_transfer`); `HA` and the walk endianness are
shared by the two halves' configurations (`cfgAtSharedWalkControls`). So a source of the read
domain (a per-byte view, `XView` / `ReadReady`) needs only single in-quantity reads at one state.
-/

public section
namespace IsaWitness.Release.TwoRun.PairAlignedHalves
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Release.TwoRun IsaWitness.Std.Mem.Store IsaWitness.Release.TwoRun.PairReadScopeAF
set_option autoImplicit false

/-- One in-scope read with backed normal outcomes at `s` survives the leaf update of a read walk
at `s` (any configured VA). -/
theorem second_half {s : State} {va₀ : BitVec 64} {c₀ : Cfg} {acc₀ : Access} {alt₀ : Alt}
    (hc₀ : cfgAt s va₀ = some c₀) (hw₀ : acc₀.write = false)
    (halt₀ : alt₀ ∈ (translate c₀ (memOf s) acc₀ va₀).alts)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n' : Nat}
    (hw : (accessOf acc true).write = false) (hsc : InScope s va acc c)
    (hback : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n', isMMIO (pa + i) = false) ∧ pa + n' ≤ 2 ^ 56 ∧
        (∀ i < n', ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)) :
    let t : State := { s with mem := applyUpdate c₀.ee s.mem alt₀.update }
    InScope t va acc c ∧
      ∀ alt ∈ (translate c (memOf t) (accessOf acc true) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ i < n', isMMIO (pa + i) = false) ∧ pa + n' ≤ 2 ^ 56 ∧
          (∀ i < n', ((applyUpdate c.ee t.mem alt.update).get? (pa + i)).isSome) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  intro t
  cases hu₀ : alt₀.update with
  | none =>
    have e : t = s := by simp only [t, hu₀, applyUpdate]
    rw [e]
    exact ⟨hsc, hback⟩
  | some u₀ =>
    obtain ⟨a, ha8, hha0, hform⟩ :=
      translate_read_update_spec c₀ (memOf s) acc₀ va₀ hw₀ halt₀ hu₀
    have e : t = { s with
        mem := applyUpdate c₀.ee s.mem (leafUpdate a (readDesc (memOf s) c₀.ee a) true false) } :=
      by
      simp only [t, hform]
    rw [e]
    have hsh := IsaWitness.Export.C3.cfgAtSharedWalkControls s va va₀ c c₀ hsc.cfg hc₀
    exact scope_transfer (afStep_self_leaf c₀.ee s ha8) hsh.2.1 (hsh.2.2.1.trans hha0) hw hsc
      hback

/-- **The LDP X-pair read domain from in-quantity reads.** -/
theorem pairAligned_of_aligned {s : State} {va : BitVec 64} {tag : Bool}
    (hal : isAligned va 8 = true)
    (hq : inQuantity16 va 16 → AlignedInScopeAtP va 16 tag s)
    (hs : ¬ inQuantity16 va 16 → AlignedInScopeAtP va 8 tag s ∧
      AlignedInScopeAtP (Sail.BitVec.addInt va ((16 / 2 : Nat) : Int)) 8 tag s) :
    PairAlignedInScopeAtP va 16 tag s := by
  refine ⟨hal, fun D r hr => ⟨fun hq' => (hq hq').2 D r hr, fun hq' => ?_⟩⟩
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := hs hq'
  obtain ⟨c₁, hsc₁, hb₁⟩ := h1 D r hr
  obtain ⟨c₂, hsc₂, hb₂⟩ := h2 D r hr
  have hw := accessOf_load_write tag D r
  exact ⟨c₁, c₂, hsc₁, hb₁, fun alt₁ halt₁ =>
    second_half hsc₁.cfg hw halt₁ hw hsc₂ hb₂⟩

end IsaWitness.Release.TwoRun.PairAlignedHalves
