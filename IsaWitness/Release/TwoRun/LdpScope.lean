/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.PairReadScopeAF
public import IsaWitness.Release.TwoRun.MemReadPProofW
public import IsaWitness.ModelIface.Step.Export.GprsScope

/-!
# `Release.TwoRun.LdpScope`: the LDP read scope of one word, and its frames within the step

`LdpScope pubMem va s`: the facts an EL0 `LDP` (64-bit pair, 16 bytes, tag-checked) of `va` needs
at `s` for `ldp_decodeExecute_spairW`: the per-state `LoadReady pubMem`, `AccRegsOk` of the
registers, and the read domain `PairAlignedInScopeAtP va 16 true` (one quantity or two halves).

It survives every state change inside the LDP step:
* `ldpScope_regs_mem`: a state with the same registers and memory (so `ldpScope_occ`, an oracle
  occupancy change);
* `ldpScope_see`: the decode's `SEE` write;
* `ldpScope_writeX64`: a destination register write (any GPR; `GprsScope`);
* `ldpScope_applyUpdate`: the leaf update of any non-write walk (the read's or the fetch's
  access-flag write; `pairReadScope_applyUpdate`, `tablesPublic_applyUpdate`, with the walk
  endianness shared by all configurations, `cfgAtSharedWalkControls`).
The EL2&0 regime moves with the configuration (`regime_of_cfgAt`, `el20_of_cfgAt`). This is the
`I`-part conjunct CT0 adds at the LDP words' step start (`ltbS k`, words 0, 1, 12, 15).
-/

public section
namespace IsaWitness.Release.TwoRun.LdpScope
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Release.TwoRun IsaWitness.Std.Mem.Store IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.ModelIface.Step.Export.GprsScope
set_option autoImplicit false

/-- The LDP read scope of `va` at `s`. -/
@[expose] def LdpScope (pubMem : Nat → Prop) (va : BitVec 64) (s : State) : Prop :=
  LoadReady pubMem s ∧ AccRegsOk s.regs ∧ PairAlignedInScopeAtP va 16 true s

/-- The configuration's regime is the EL0 regime. -/
theorem regime_of_cfgAt {s : State} {x : BitVec 64} {c : Cfg} (hc : cfgAt s x = some c)
    (he : runVal (TranslationRegime EL0) s = some .Regime_EL20) :
    c.regime = .Regime_EL20 := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨_, hF⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts hc
  have h1 := hF.regime
  rw [he] at h1
  exact Option.some.inj h1.symm

/-- A configuration of the LDP's `va`. -/
theorem cfg_of_ldpScope {pubMem : Nat → Prop} {va : BitVec 64} {s : State}
    (h : LdpScope pubMem va s) : ∃ c, cfgAt s va = some c := by
  obtain ⟨_, hr, _, hall⟩ := h
  obtain ⟨h1, h2⟩ := hall default s.regs hr
  by_cases hq : inQuantity16 va 16
  · obtain ⟨c, hI, _⟩ := h1 hq
    exact ⟨c, hI.cfg⟩
  · obtain ⟨c, _, hI, _⟩ := h2 hq
    exact ⟨c, hI.cfg⟩

/-- The EL2&0 regime moves to a state with the same configuration at one VA. -/
theorem el20_transfer {s t : State} {x : BitVec 64} {c : Cfg} (hc : cfgAt s x = some c)
    (hct : cfgAt t x = cfgAt s x)
    (he : runVal (TranslationRegime EL0) s = some .Regime_EL20) :
    runVal (TranslationRegime EL0) t = some .Regime_EL20 := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  exact el20_of_cfgAt (hct.trans hc) (regime_of_cfgAt hc he)

/-- `PairAlignedInScopeAtP` moves to a state with the same memory whose `InScope` facts (at the
state and after any memory change) follow from the original's. -/
theorem pairAligned_transfer {s t : State} {va : BitVec 64} {n : Nat} {tag : Bool}
    (hmem : t.mem = s.mem)
    (hIn0 : ∀ x acc c, InScope s x acc c → InScope t x acc c)
    (hIn : ∀ (m : Std.ExtHashMap Nat (BitVec 8)) x acc c,
      InScope { s with mem := m } x acc c → InScope { t with mem := m } x acc c)
    (h : PairAlignedInScopeAtP va n tag s) : PairAlignedInScopeAtP va n tag t := by
  have hm : memOf t = memOf s := by unfold memOf; rw [hmem]
  obtain ⟨hal, hall⟩ := h
  refine ⟨hal, fun D r hr => ?_⟩
  obtain ⟨h1, h2⟩ := hall D r hr
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨c, hI, hb⟩ := h1 hq
    refine ⟨c, hIn0 _ _ _ hI, ?_⟩
    rw [hm, hmem]
    exact hb
  · obtain ⟨c₁, c₂, hI, hb1, hsec⟩ := h2 hq
    refine ⟨c₁, c₂, hIn0 _ _ _ hI, by rw [hm, hmem]; exact hb1, fun alt₁ halt₁ => ?_⟩
    rw [hm] at halt₁
    obtain ⟨hI2, hb2⟩ := hsec alt₁ halt₁
    dsimp only
    rw [hmem]
    exact ⟨hIn _ _ _ _ hI2, hb2⟩

/-- `LdpScope` moves to a state with the same registers and memory. -/
theorem ldpScope_regs_mem {pubMem : Nat → Prop} {va : BitVec 64} {s t : State}
    (hr : t.regs = s.regs) (hm : t.mem = s.mem) (h : LdpScope pubMem va s) :
    LdpScope pubMem va t := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨c, hc⟩ := cfg_of_ldpScope h
  obtain ⟨hL, hacc, hp⟩ := h
  have hmo : memOf t = memOf s := by unfold memOf; rw [hm]
  refine ⟨LoadReady.mk ?_ (el20_transfer hc (cfgAt_eq_of_regs_eq hr va) hL.el20)
    (hr ▸ hL.mde) (hr ▸ hL.hde) (hr ▸ hL.tlbOff) (hr ▸ hL.rmeOff)
    (memPremises_sameRegs hL.memPrem hL.abortReady.phase.1.user.el0 hr)
    (dataAbortReady_of_regs_eq hr hL.abortReady), hr ▸ hacc, ?_⟩
  · intro x c' acc hc'
    rw [hmo]
    exact hL.tables x c' acc ((cfgAt_eq_of_regs_eq hr x).symm.trans hc')
  · refine pairAligned_transfer hm (fun x acc c hI => ?_) (fun m x acc c hI => ?_) hp
    · exact IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.inScope_same_regs_mem
        hI hr hm
    · exact IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.inScope_same_regs_mem
        hI hr rfl

/-- `LdpScope` survives an oracle occupancy change. -/
theorem ldpScope_occ (pubMem : Nat → Prop) (va : BitVec 64) : SInvOccIndep (LdpScope pubMem va) :=
  fun s _ h => ldpScope_regs_mem (s := s) rfl rfl h

/-- `LdpScope` survives a `SEE` write. -/
theorem ldpScope_see {pubMem : Nat → Prop} {va : BitVec 64} {s : State} (see : Int)
    (h : LdpScope pubMem va s) :
    LdpScope pubMem va { s with regs := Register.SEE.set see s.regs } := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨c, hc⟩ := cfg_of_ldpScope h
  obtain ⟨hL, hacc, hp⟩ := h
  refine ⟨LoadReady.mk ?_ (el20_transfer hc (cfgAt_set_see s see va) hL.el20)
    hL.mde hL.hde hL.tlbOff hL.rmeOff
    (IsaWitness.Std.UserView.SeeScope.memPremises_See see hL.memPrem)
    (dataAbortReady_See see hL.abortReady), hacc, ?_⟩
  · intro x c' acc hc'
    exact hL.tables x c' acc ((cfgAt_set_see s see x).symm.trans hc')
  · refine pairAligned_transfer (s := s) rfl (fun x acc c hI => ?_) (fun m x acc c hI => ?_) hp
    · exact IsaWitness.Std.UserView.SeeScope.inScope_See see hI
    · exact IsaWitness.Std.UserView.SeeScope.inScope_See (s := { s with mem := m }) see hI

/-- `LdpScope` survives a GPR write. -/
theorem ldpScope_writeX64 {pubMem : Nat → Prop} {va : BitVec 64} {s : State} (d : BitVec 5)
    (v : BitVec 64) (h : LdpScope pubMem va s) :
    LdpScope pubMem va { s with regs := Forms.AddSubShift.writeX64 d v s.regs } := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨c, hc⟩ := cfg_of_ldpScope h
  obtain ⟨hL, hacc, hp⟩ := h
  refine ⟨LoadReady.mk ?_ (el20_transfer hc (cfgAt_writeX64 s d v va) hL.el20)
    ?_ ?_ ?_ ?_ (by rw [writeX64_W]; exact memPremises_gprs _ hL.memPrem)
    (by rw [writeX64_W]; exact dataAbortReady_gprs _ hL.abortReady), ?_, ?_⟩
  · intro x c' acc hc'
    exact hL.tables x c' acc ((cfgAt_writeX64 s d v x).symm.trans hc')
  · unfold Forms.AddSubShift.writeX64; split <;> exact hL.mde
  · unfold Forms.AddSubShift.writeX64; split <;> exact hL.hde
  · unfold Forms.AddSubShift.writeX64; split <;> exact hL.tlbOff
  · unfold Forms.AddSubShift.writeX64; split <;> exact hL.rmeOff
  · unfold Forms.AddSubShift.writeX64; split <;> exact hacc
  · refine pairAligned_transfer (s := s) rfl (fun x acc c hI => ?_) (fun m x acc c hI => ?_) hp
    · rw [writeX64_W]
      exact inScope_gprs _ (by rw [← writeX64_W]; exact cfgAt_writeX64 s d v x) hI
    · have e : ({ { s with regs := Forms.AddSubShift.writeX64 d v s.regs } with mem := m } :
          State) = { { s with mem := m } with
            regs := Forms.AddSubShift.writeX64 d v { s with mem := m }.regs } := rfl
      rw [e, writeX64_W]
      exact inScope_gprs _ (by rw [← writeX64_W]; exact cfgAt_writeX64 _ d v x) hI

/-- `LdpScope` survives the leaf update of a non-write walk at a configured VA (the read's or the
fetch's access-flag write). -/
theorem ldpScope_applyUpdate {pubMem : Nat → Prop} {va : BitVec 64} {s : State}
    {va₀ : BitVec 64} {c₀ : Cfg} {acc₀ : Access} {alt₀ : Alt}
    (hc₀ : cfgAt s va₀ = some c₀) (hw₀ : acc₀.write = false)
    (halt₀ : alt₀ ∈ (translate c₀ (memOf s) acc₀ va₀).alts) (h : LdpScope pubMem va s) :
    LdpScope pubMem va { s with mem := applyUpdate c₀.ee s.mem alt₀.update } := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨c, hc⟩ := cfg_of_ldpScope h
  obtain ⟨hL, hacc, hp⟩ := h
  refine ⟨LoadReady.mk (tablesPublic_applyUpdate halt₀ (fun x c' hc' =>
      (IsaWitness.Export.C3.cfgAtSharedWalkControls s x va₀ c' c₀ hc' hc₀).2.1) hL.tables)
    (el20_transfer hc (cfgAt_with_mem s _ va) hL.el20)
    hL.mde hL.hde hL.tlbOff hL.rmeOff
    (memPremises_sameRegs (s := s) (t := { s with mem := applyUpdate c₀.ee s.mem alt₀.update })
      hL.memPrem hL.abortReady.phase.1.user.el0 rfl)
    (dataAbortReady_of_regs_eq (s := s) (t := { s with mem := applyUpdate c₀.ee s.mem alt₀.update })
      rfl hL.abortReady), hacc,
    PairReadScopeAF.pairReadScope_applyUpdate hc₀ hw₀ halt₀ hp⟩

end IsaWitness.Release.TwoRun.LdpScope
