/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.OriginsSupply
public import IsaWitness.ModelIface.Arch.Origins.SveNfTranslate
public import IsaWitness.ModelIface.Arch.Origins.DcTagTranslate
public import IsaWitness.ModelIface.Arch.Origins.GprTagTranslate
public import IsaWitness.ModelIface.Arch.Origins.CacheWalkLogged
public import IsaWitness.ModelIface.Arch.Proof.SveV1.L.Access
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd

@[expose] public noncomputable section
/-!
# D2758 (`ModelIface/Arch/Export/OriginsSupply.lean`): Instantiation of `OriginsSupply`

Proves `originsSupply : OriginsSupply` inside `modeliface-arch` by wiring:
* `SveV1.L.Access.translateEquivV2` (`SupplyTranslateEquiv`),
* `ModelIface.Arch.Origins.SveNf.translateAddress_nf` (`SupplySveNfTranslate`),
* `ModelIface.Arch.Origins.DcTag.cache_walk_update_logged_tag` (`SupplyDcTagTranslate`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
open IsaWitness.ModelIface.Arch.Interface.OriginsSupply

namespace IsaWitness.ModelIface.Arch.Export.OriginsSupply
set_option autoImplicit false

private theorem toTranslateKind {k : AccessType} (h : SupplyTranslateKind k) : TranslateKind k := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private theorem leafBase_mem (acc : AccessDescriptor) (R : Result) (s : State) :
    (leafBase acc R s).mem = s.mem := by
  unfold leafBase
  cases R.leaf with
  | none => rfl
  | some v => simp [regsAt, igp]; split <;> rfl

private theorem leafBase_events (acc : AccessDescriptor) (R : Result) (s : State) :
    (leafBase acc R s).events = s.events := by
  unfold leafBase
  cases R.leaf with
  | none => rfl
  | some v => simp [regsAt, igp]; split <;> rfl

private theorem leafBase_regsAfter (acc : AccessDescriptor) (R : Result) (s u : State)
    (h : u.regs = (leafBase acc R s).regs) : RegsAfter acc R s u := by
  unfold RegsAfter
  rw [h]
  unfold leafBase
  cases hL : R.leaf with
  | none => cases hf : (accessOf acc true).fetch <;> simp [hf]
  | some v =>
    rcases v with ⟨_, _, d, _⟩
    have hfeq : (accessOf acc true).fetch = (acc.acctype == AccessType.AccessType_IFETCH) := rfl
    cases hf : (acc.acctype == AccessType.AccessType_IFETCH) <;>
      simp [hfeq, hf, regsAt, igp, Register.InGuardedPage]

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

private theorem supplyTranslateEquiv : SupplyTranslateEquiv := by
  intro s va acc aligned size c hS hnf hff
  have hV2 : InScopeV2 s va acc c := {
    cfg := hS.cfg, el0 := hS.el0, nonsecure := hS.nonsecure,
    kind := toTranslateKind hS.kind,
    plain := ⟨hS.plain.1, hnf, hff, hS.plain.2.1, hS.plain.2.2.1, hS.plain.2.2.2⟩,
    s1on := hS.s1on, execEL0 := hS.execEL0, aarch64 := hS.aarch64,
    aa64el0 := hS.aa64el0, noA32 := hS.noA32, curSS := hS.curSS,
    noSPE := hS.noSPE, debugQuiet := hS.debugQuiet, descMem := hS.descMem
  }
  have h := IsaWitness.Std.Translate.Proof.translateEquivV2 s va acc aligned size c hV2
  cases hrun : AArch64_TranslateAddress va acc aligned size s with
  | error e s' => simp [hrun] at h
  | ok ad s' =>
    simp [hrun] at h
    rcases h with ⟨alt, halt, hAg, hregs, hmem, hdrop, htake, hcs, hcc, hso⟩
    refine ⟨ad, s', rfl, alt, halt, hAg, hregs, hmem,
      List.drop s.events.size s'.events.toList, ?_, hdrop, hcs, hcc, hso⟩
    rw [← htake, List.take_append_drop]

private theorem supplySveNfTranslate : SupplySveNfTranslate := by
  intro s va acc aligned size c hS
  have hNF : IsaWitness.ModelIface.Arch.Origins.SveNf.InScopeV2NF s va acc c := {
    cfg := hS.cfg, el0 := hS.el0, nonsecure := hS.nonsecure,
    kind := toTranslateKind hS.kind, plain := hS.plain,
    s1on := hS.s1on, execEL0 := hS.execEL0, aarch64 := hS.aarch64,
    aa64el0 := hS.aa64el0, noA32 := hS.noA32, curSS := hS.curSS,
    noSPE := hS.noSPE, debugQuiet := hS.debugQuiet, descMem := hS.descMem
  }
  obtain ⟨ad, u, hrun, hpost⟩ :=
    IsaWitness.ModelIface.Arch.Origins.SveNf.translateAddress_nf hNF (toTranslateKind hS.kind) aligned size
  refine ⟨ad, u, hrun, ?_⟩
  rcases hpost with hflt | ⟨alt, halt, evs, hAg, hfu, hma⟩
  · exact Or.inl hflt
  · refine Or.inr ⟨alt, halt, hAg, leafBase_regsAfter _ _ _ _ hfu.1, ?_, evs, ?_, hma⟩
    · rw [hfu.2.1, leafBase_mem]
    · rw [hfu.2.2.1, leafBase_events]

private theorem supplyDcTagTranslate : SupplyDcTagTranslate := by
  intro s va acc size c hS
  have hDc : IsaWitness.ModelIface.Arch.Origins.DcTag.DcScopeTag s va acc c := {
    cfg := hS.cfg, el0 := hS.el0, nonsecure := hS.nonsecure,
    kind := hS.kind, plain := hS.plain,
    s1on := hS.s1on, execEL0 := hS.execEL0, aarch64 := hS.aarch64,
    aa64el0 := hS.aa64el0, noA32 := hS.noA32, curSS := hS.curSS,
    noSPE := hS.noSPE, debugQuiet := hS.debugQuiet, descMem := hS.descMem
  }
  obtain ⟨ad, u, hrun, o, up, evs, hAg, hregs, hmem, _, hevs, _, hma, hEv, hlu⟩ :=
    IsaWitness.ModelIface.Arch.Origins.DcTag.cache_walk_update_logged_tag hDc size
  exact ⟨ad, u, hrun, o, up, evs, hAg, hregs, hmem, hevs, hma, hEv, fun lu h => (hlu lu h).1⟩

private theorem supplyDcTranslate : SupplyDcTranslate := by
  intro s va acc size c hS htag
  have hDc : IsaWitness.Std.Translate.Proof.DcScope s va acc c := {
    cfg := hS.cfg, el0 := hS.el0, nonsecure := hS.nonsecure,
    kind := hS.kind,
    plain := ⟨hS.plain.1, hS.plain.2.1, hS.plain.2.2.1, hS.plain.2.2.2.1, htag, hS.plain.2.2.2.2⟩,
    s1on := hS.s1on, execEL0 := hS.execEL0, aarch64 := hS.aarch64,
    aa64el0 := hS.aa64el0, noA32 := hS.noA32, curSS := hS.curSS,
    noSPE := hS.noSPE, debugQuiet := hS.debugQuiet, descMem := hS.descMem
  }
  obtain ⟨ad, u, hrun, o, up, evs, hAg, hregs, hmem, _, hevs, _, hma, hEv, hlu⟩ :=
    IsaWitness.ModelIface.Arch.Origins.CacheWalkLogged.cache_walk_update_logged hDc size
  exact ⟨ad, u, hrun, o, up, evs, hAg, hregs, hmem, hevs, hma, hEv, fun lu h => (hlu lu h).1⟩

private theorem supplyGprTagTranslate : SupplyGprTagTranslate := by
  intro s va acc size c hS
  have hGpr : IsaWitness.ModelIface.Arch.Origins.GprTag.GprTagScope s va acc c := {
    cfg := hS.cfg, el0 := hS.el0, nonsecure := hS.nonsecure,
    kind := hS.kind, plain := hS.plain,
    s1on := hS.s1on, execEL0 := hS.execEL0, aarch64 := hS.aarch64,
    aa64el0 := hS.aa64el0, noA32 := hS.noA32, curSS := hS.curSS,
    noSPE := hS.noSPE, debugQuiet := hS.debugQuiet, descMem := hS.descMem
  }
  obtain ⟨ad, u, hrun, o, up, evs, hAg, hregs, hmem, _, hevs, _, hma, hEv, hlu⟩ :=
    IsaWitness.ModelIface.Arch.Origins.GprTag.gpr_tag_translate_logged hGpr size
  exact ⟨ad, u, hrun, o, up, evs, hAg, hregs, hmem, hevs, hma, hEv, fun lu h => (hlu lu h).1⟩

/-- Full `OriginsSupply` proof in `modeliface-arch` (0 `sorry`, 0 `noMTE`, standard axioms). -/
theorem originsSupply : OriginsSupply :=
  ⟨supplyTranslateEquiv, supplySveNfTranslate, supplyDcTagTranslate, supplyDcTranslate,
    supplyGprTagTranslate⟩

end IsaWitness.ModelIface.Arch.Export.OriginsSupply
