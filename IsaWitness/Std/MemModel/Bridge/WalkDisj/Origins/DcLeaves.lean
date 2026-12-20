/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.MemOps


@[expose] public noncomputable section
/-!
# D2731 / D2739: `Orig` proofs for cache-maintenance (`DC`, `IC`, `DC ZVA`) translation & `DataMemZero`

Uses the existing `UserCacheWalkUpdate.cache_walk_update_logged` theorem (already proved in IW for
`SupplyDcScopeTag`, covering `AccessType_DC`, `AccessType_IC`, and `AccessType_DCZero`), deriving `SupplyDcScopeTag`
directly from `OriginControls.inScope` with zero new fields in `OriginControls`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.ModelIface.Arch.Interface.OriginsSupply

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

/-- Decidable predicate for EL0 cache-maintenance & `DC ZVA` descriptors (`SupplyDcKind`). -/
def accDcB (acc : AccessDescriptor) : Bool :=
  (acc.el == EL0) && (acc.ss == SecurityState.SS_NonSecure) &&
  !acc.read &&
  (((acc.acctype == .AccessType_DC) && !acc.write) ||
   ((acc.acctype == .AccessType_IC) && !acc.write) ||
   ((acc.acctype == .AccessType_DCZero) && acc.write)) &&
  !acc.transactional && !acc.nonfault && !acc.firstfault &&
  !acc.ls64 && !acc.tagaccess && !acc.a32lsmd

private theorem ss_eq_of_beq' {a : SecurityState} (h : (a == SecurityState.SS_NonSecure) = true) :
    a = SecurityState.SS_NonSecure := by
  cases a <;> first | rfl | cases h

private theorem acctype_eq_of_beq {a b : AccessType} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem dcKind_of_b {acc : AccessDescriptor} (h : accDcB acc = true) :
    acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧ SupplyDcKind acc ∧
    (acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false) := by
  simp only [accDcB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine ⟨beq_iff_eq.mp h1, ss_eq_of_beq' h2, ⟨h3, ?_⟩, h5, h6, h7, h8, h9, h10⟩
  rcases h4 with (⟨ht, hw⟩ | ⟨ht, hw⟩) | ⟨ht, hw⟩
  · exact Or.inl ⟨acctype_eq_of_beq ht, hw⟩
  · exact Or.inr (Or.inl ⟨acctype_eq_of_beq ht, hw⟩)
  · exact Or.inr (Or.inr ⟨acctype_eq_of_beq ht, hw⟩)

private theorem s1Enabled_cache_eq' {s : State} {r : Regime} {a : AccessDescriptor}
    (hv1 : isV1Regime r = true) (hk : SupplyDcKind a) :
    runVal (AArch64_S1Enabled r a.acctype) s =
      runVal (AArch64_S1Enabled r .AccessType_GPR) s := by
  cases r <;> simp only [isV1Regime] at hv1
  all_goals try cases hv1
  all_goals rcases hk.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> rfl

theorem isV1Regime_of_cfgAt {s : State} {va : BitVec 64} {c : Cfg}
    (h : cfgAt s va = some c) : isV1Regime c.regime = true := by
  unfold cfgAt at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, need, Option.pure_def] at h
  rcases h with ⟨r, _, _, h1, hrest⟩
  split at h1
  · rename_i hv1
    have hreg : c.regime = r := by
      repeat (rcases hrest with ⟨_, _, hrest⟩)
      split at hrest <;> (
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at hrest
        repeat (rcases hrest with ⟨_, _, hrest⟩)
        rfl)
    rw [hreg, hv1]
  · cases h1

/-- Derive `SupplyDcScopeTag {u with mem := m_ref} va acc c` directly from `OEL0 s m_ref u`. -/
theorem dcScope_of_oel0 {s u : State} {m_ref : Mem} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg}
    (hu : OEL0 s m_ref u) (hcfg : cfgAt s va = some c)
    (hel : acc.el = EL0) (hns : acc.ss = SecurityState.SS_NonSecure)
    (hk : SupplyDcKind acc)
    (hplain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false) :
    SupplyDcScopeTag {u with mem := m_ref} va acc c := by
  let g : AccessDescriptor := { acc with acctype := .AccessType_GPR }
  have I : OriginInScope {u with mem := m_ref} va g c :=
    hu.1.inScope u m_ref va g c hu.2.2.1 hu.2.2.2 hcfg hel hns (Or.inl rfl) hplain
  have hv1 : isV1Regime c.regime = true := isV1Regime_of_cfgAt I.cfg
  have same : accessOf acc true = accessOf g true := by
    unfold accessOf
    rcases hk.2 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> rfl
  refine ⟨I.cfg, hel, hns, hk, ⟨hplain.1, hplain.2.1, hplain.2.2.1, hplain.2.2.2.1, hplain.2.2.2.2.2⟩,
    ?_, I.execEL0, I.aarch64, I.aa64el0, I.noA32, I.curSS, I.noSPE, I.debugQuiet, ?_⟩
  · exact (s1Enabled_cache_eq' hv1 hk).trans I.s1on
  · rw [same]; exact I.descMem

private theorem memAccesses_memRead_mem' {es : List Sail.ConcurrencyInterfaceV1.Event} {pa n : Nat}
    {va : Option Nat} {kd : Access_kind ArmFull.arm_acc_type} {tag : Bool}
    (he : Sail.ConcurrencyInterfaceV1.Event.memRead pa n va kd tag ∈ es) :
    (false, pa, n) ∈ memAccesses es := by
  unfold memAccesses
  rw [List.mem_filterMap]
  exact ⟨Sail.ConcurrencyInterfaceV1.Event.memRead pa n va kd tag, he, rfl⟩

private theorem memAccesses_memWrite_mem' {es : List Sail.ConcurrencyInterfaceV1.Event} {pa n : Nat}
    {va : Option Nat} {kd : Access_kind ArmFull.arm_acc_type}
    {v : Option (BitVec (8 * n))} {tag : Option Bool}
    (he : Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va kd v tag ∈ es) :
    (true, pa, n) ∈ memAccesses es := by
  unfold memAccesses
  rw [List.mem_filterMap]
  exact ⟨Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va kd v tag, he, rfl⟩

/-- `Side`-transported `AArch64_TranslateAddress` theorem for `SupplyDcScopeTag` (`DC`, `IC`, `DC ZVA`). -/
theorem translateAddress_dc_side_origins (hDC : SupplyDcTranslate)
    {s u : State} {m_ref : Mem} {va : BitVec 64} {acc : AccessDescriptor}
    {size : Int} {c : Cfg}
    (hDc : SupplyDcScopeTag {u with mem := m_ref} va acc c) (htag : acc.tagaccess = false)
    (hside : Side armCls u.mem m_ref (newEvents u (AArch64_TranslateAddress va acc true size u))) :
    ∃ (ad : AddressDescriptor) (t_ref : State) (o : Translate.Outcome) (up : Option LeafUpdate),
      AArch64_TranslateAddress va acc true size {u with mem := m_ref} = .ok ad t_ref ∧
      AArch64_TranslateAddress va acc true size u =
        withMem (replayWrites
          (newEvents {u with mem := m_ref}
            (AArch64_TranslateAddress va acc true size {u with mem := m_ref})) u.mem)
          (.ok ad t_ref) ∧
      newEvents u (AArch64_TranslateAddress va acc true size u) =
        newEvents {u with mem := m_ref}
          (AArch64_TranslateAddress va acc true size {u with mem := m_ref}) ∧
      t_ref.mem = replayWrites
        (newEvents u (AArch64_TranslateAddress va acc true size u)) m_ref ∧
      Agrees {u with mem := m_ref} va acc c o ad ∧
      t_ref.regs = u.regs ∧
      t_ref.mem = applyUpdate c.ee m_ref up ∧
      SupplyDcEvidence c (memOf {u with mem := m_ref}) acc va o up ∧
      ClsTouchesEl0 s (newEvents u (AArch64_TranslateAddress va acc true size u)) ∧
      TTWWritesInWalk {u with mem := m_ref}
        (newEvents u (AArch64_TranslateAddress va acc true size u)) := by
  let u_ref : State := {u with mem := m_ref}
  obtain ⟨ad, t_ref, hrun_ref, o, up, evs, hAg, hregs_ref, hmem_ref, hev_ref, hmemEv, hEv, hlu⟩ :=
    hDC u_ref va acc size c hDc htag
  have hnev_ref : newEvents u_ref (AArch64_TranslateAddress va acc true size u_ref) = evs := by
    rw [hrun_ref]; exact newEvents_of hev_ref
  have hug : ∀ e ∈ evs, unclsOrGICb e = true := by
    obtain ⟨d, hed, _, hd⟩ := translateAddress_unclsOrGIC va acc true size u_ref
    have hdeq : d = evs := by rw [← hnev_ref]; exact (newEvents_of hed).symm
    rw [← hdeq]; exact hd
  have hnoGIC_read : ∀ pa n va' kd tag,
      Sail.ConcurrencyInterfaceV1.Event.memRead pa n va' kd tag ∈ evs →
      pa >>> 16 ≠ GIC_BASE.toNat := by
    intro pa n va' kd tag he
    have hmem := memAccesses_memRead_mem' he
    rw [hmemEv] at hmem
    unfold accessesOf at hmem
    rw [List.mem_append] at hmem
    rcases hmem with hwalk | hupd
    · rw [List.mem_map] at hwalk
      obtain ⟨a, ha, heq⟩ := hwalk
      simp only [Prod.mk.injEq] at heq
      rw [← heq.2.1]
      exact (hDc.descMem a ha 0 (by decide)).2.1
    · cases up with
      | none => simp at hupd
      | some lu =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hupd
        rcases hupd with ⟨_, rfl, _⟩ | ⟨hf, _, _⟩
        · exact (hDc.descMem lu.addr (hlu lu rfl) 0 (by decide)).2.1
        · cases hf
  have hnoGIC_write : ∀ pa n va' kd v tag,
      Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va' kd v tag ∈ evs →
      pa >>> 16 ≠ GIC_BASE.toNat := by
    intro pa n va' kd v tag he
    have hmem := memAccesses_memWrite_mem' he
    rw [hmemEv] at hmem
    unfold accessesOf at hmem
    rw [List.mem_append] at hmem
    rcases hmem with hwalk | hupd
    · rw [List.mem_map] at hwalk
      obtain ⟨_, _, heq⟩ := hwalk
      simp only [Prod.mk.injEq] at heq
      cases heq.1
    · cases up with
      | none => simp at hupd
      | some lu =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hupd
        rcases hupd with ⟨hf, _, _⟩ | ⟨_, rfl, _⟩
        · cases hf
        · exact (hDc.descMem lu.addr (hlu lu rfl) 0 (by decide)).2.1
  have huncls : UnclassifiedReads (newEvents u_ref (AArch64_TranslateAddress va acc true size u_ref)) := by
    rw [hnev_ref]
    intro pa n va' kd tag he
    have h1 := hug _ he
    have hng := hnoGIC_read pa n va' kd tag he
    simp [unclsOrGICb, hng] at h1
    simp [h1]
  have hnocls : ∀ e ∈ evs, ∀ a, ¬ Touches armCls e a := by
    intro e he a ht
    cases e with
    | memRead pa n va' kd tag =>
      have h1 := hug _ he
      have hng := hnoGIC_read pa n va' kd tag he
      simp [unclsOrGICb, hng] at h1
      simp [Touches, h1] at ht
    | memWrite pa n va' kd v tag =>
      have h1 := hug _ he
      have hng := hnoGIC_write pa n va' kd v tag he
      simp [unclsOrGICb, hng] at h1
      simp [Touches, h1] at ht
    | _ => simp [Touches] at ht
  have httw : TTWWritesInWalk u_ref evs := by
    intro e he
    cases e with
    | memWrite pa n va' kd v tag =>
      cases kd with
      | AK_ttw _ =>
        cases v with
        | none => trivial
        | some val =>
          intro a hlo hhi
          have hmem := memAccesses_memWrite_mem' he
          rw [hmemEv] at hmem
          unfold accessesOf at hmem
          rw [List.mem_append] at hmem
          rcases hmem with hwalk | hupd
          · rw [List.mem_map] at hwalk
            obtain ⟨_, _, heq⟩ := hwalk
            simp only [Prod.mk.injEq] at heq
            cases heq.1
          · cases up with
            | none => simp at hupd
            | some lu =>
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hupd
              rcases hupd with ⟨hf, _, _⟩ | ⟨_, rfl, rfl⟩
              · cases hf
              · have hreads := (hlu lu rfl)
                have hreq : (translate c (memOf u_ref) (accessOf acc true) va).reads =
                    (translate c (memOf u_ref) ⟨false, true, false, true⟩ va).reads := by
                  unfold translate
                  have hvo : c.vaOutOfRange (accessOf acc true) va =
                      c.vaOutOfRange ⟨false, true, false, true⟩ va := by
                    unfold Cfg.vaOutOfRange Cfg.addrTop accessOf
                    rcases hDc.kind.2 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> rfl
                  rw [hvo]
                  split
                  · rfl
                  · generalize c.walkFrom (memOf u_ref) va 4 c.startLevel c.tableBase0 {} = w
                    rcases w with ⟨reads, res⟩
                    cases res <;> rfl
                rw [hreq] at hreads
                exact ⟨va, c, lu.addr, hDc.cfg, hreads, hlo, hhi⟩
      | _ => trivial
    | _ => trivial
  have hss := (translateAddress_sideSync va acc true size).2 u_ref u.mem
  have hu_eq : ({u_ref with mem := u.mem} : State) = u := by cases u; rfl
  rw [hu_eq] at hss
  have hsync0 := hss hside huncls
  have hsync : AArch64_TranslateAddress va acc true size u =
      withMem (replayWrites (newEvents u_ref (AArch64_TranslateAddress va acc true size u_ref)) u.mem)
        (.ok ad t_ref) := by
    calc AArch64_TranslateAddress va acc true size u
        = withMem (replayWrites (newEvents u_ref (AArch64_TranslateAddress va acc true size u_ref)) u.mem)
            (AArch64_TranslateAddress va acc true size u_ref) := hsync0
      _ = _ := by rw [hrun_ref]
  have hnev_eq : newEvents u (AArch64_TranslateAddress va acc true size u) =
      newEvents u_ref (AArch64_TranslateAddress va acc true size u_ref) := by
    simp [newEvents, finSt, withMem, hsync, hrun_ref, u_ref]
  obtain ⟨d, hed, hmd⟩ := (translateAddress_sideSync va acc true size).1 u_ref
  rw [hrun_ref] at hed hmd
  dsimp only [finSt] at hed hmd
  have hnd : newEvents u_ref (AArch64_TranslateAddress va acc true size u_ref) = d := by
    rw [hrun_ref]; exact newEvents_of hed
  refine ⟨ad, t_ref, o, up, hrun_ref, hsync, hnev_eq, ?_, hAg, hregs_ref, hmem_ref, hEv, ?_, ?_⟩
  · rw [hnev_eq, hnd]; exact hmd
  · intro e he a ht
    rw [hnev_eq, hnev_ref] at he
    exact absurd ht (hnocls e he a)
  · rw [hnev_eq, hnev_ref]; exact httw

/-- `AArch64_TranslateAddress` satisfies `Orig OEL0 OEL0` for aligned cache/DCZero accesses. -/
theorem orig_translateAddress_dc (hDC : SupplyDcTranslate) (va : BitVec 64) (acc : AccessDescriptor) (size : Int)
    (hacc : accDcB acc = true) :
    Orig OEL0 OEL0 (AArch64_TranslateAddress va acc true size) := by
  obtain ⟨hel, hns, hk, hplain⟩ := dcKind_of_b hacc
  refine ⟨(translateAddress_sideSync va acc true size).1, fun s m_ref u hu hside => ?_⟩
  obtain ⟨hctrl, hdis, hregs, hinv⟩ := hu
  obtain ⟨c, hc⟩ := hctrl.cfgAll va
  have hDc := dcScope_of_oel0 ⟨hctrl, hdis, hregs, hinv⟩ hc hel hns hk hplain
  obtain ⟨ad, t_ref, o, up, hrun_ref, hsync, hnev_eq, hm_replay, _, hregs_ref, hm_upd, hEv, hcls, httw⟩ :=
    translateAddress_dc_side_origins hDC (s := s) hDc hplain.2.2.2.2.1 hside
  have hcfg_same : ∀ x, cfgAt {u with mem := m_ref} x = cfgAt s x :=
    hctrl.cfgSame {u with mem := m_ref} hregs
  have httw_s : TTWWritesInWalk s (newEvents u (AArch64_TranslateAddress va acc true size u)) :=
    ttwWritesInWalk_of_takenMem hinv hcfg_same httw
  have hregs' : OriginRegsEq s.regs t_ref.regs := originRegsEq_of_regs hregs_ref hregs
  have hinv' : TakenMem s t_ref.mem := by
    rw [hm_upd]
    cases up with
    | none => simpa [applyUpdate] using hinv
    | some lu =>
      obtain ⟨ac, alt, halt, hlu_eq⟩ := hEv.1 lu rfl
      rw [← hlu_eq]
      exact takenMem_applyUpdate hinv hc halt (fun x c' hc' => hctrl.cfgUniform x va c' c hc' hc)
  refine ⟨⟨hcls, httw_s⟩, ?_, ?_⟩
  · intro a t ht
    rw [hsync] at ht
    dsimp only [withMem] at ht
    simp only [EStateM.Result.ok.injEq] at ht
    rcases ht with ⟨rfl, rfl⟩
    rw [← hm_replay]
    exact ⟨hctrl, hdis, hregs', hinv'⟩
  · intro _
    rw [hsync]; dsimp only [withMem, finSt]
    exact oel0_idle ⟨hctrl, hdis, hregs', hinv'⟩

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
