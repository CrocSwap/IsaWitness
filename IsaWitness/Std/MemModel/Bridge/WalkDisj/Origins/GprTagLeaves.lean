/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Tools.ReadKind
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.MemHooks
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Builders
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen

@[expose] public noncomputable section
/-!
# D2758: `OrigS` proofs for MTE `GPR` tag-access translation & aligned `Mem_set`

Covers `AArch64_TranslateAddress` (aligned) and `Mem_set` (aligned) when
`acc.acctype = .AccessType_GPR` with arbitrary `acc.tagaccess` (used by `CreateAccDescLDGSTG`
in `LDG`/`STG`/`STZG`/`ST2G`/`STZ2G`/`STGP`), wired via `OriginsSupply.2.2.2.2`
(`SupplyGprTagTranslate`).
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

/-- Decidable predicate for EL0 GPR accesses with arbitrary `tagaccess` (`LDG`/`STG`/`STZG`/`STGP`). -/
def accGprTagB (acc : AccessDescriptor) : Bool :=
  (acc.el == EL0) && (acc.ss == SecurityState.SS_NonSecure) &&
  (acc.acctype == .AccessType_GPR) &&
  !acc.transactional && !acc.nonfault && !acc.firstfault &&
  !acc.ls64 && !acc.a32lsmd

private theorem ss_eq_of_beq_gt {a : SecurityState} (h : (a == SecurityState.SS_NonSecure) = true) :
    a = SecurityState.SS_NonSecure := by
  cases a <;> first | rfl | cases h

private theorem acctype_eq_of_beq_gt {a b : AccessType} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem gprTag_of_b {acc : AccessDescriptor} (h : accGprTagB acc = true) :
    acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧
    acc.acctype = .AccessType_GPR ∧
    (acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.a32lsmd = false) := by
  simp only [accGprTagB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨beq_iff_eq.mp h1, ss_eq_of_beq_gt h2, acctype_eq_of_beq_gt h3, h4, h5, h6, h7, h8⟩

/-- Derive `SupplyGprTagScope {u with mem := m_ref} va acc c` directly from `OEL0 s m_ref u`. -/
theorem gprTagScope_of_oel0 {s u : State} {m_ref : Mem} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg}
    (hu : OEL0 s m_ref u) (hcfg : cfgAt s va = some c)
    (hel : acc.el = EL0) (hns : acc.ss = SecurityState.SS_NonSecure)
    (hk : acc.acctype = .AccessType_GPR)
    (hplain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.a32lsmd = false) :
    SupplyGprTagScope {u with mem := m_ref} va acc c := by
  let g : AccessDescriptor := { acc with tagaccess := false }
  have I : OriginInScope {u with mem := m_ref} va g c :=
    hu.1.inScope u m_ref va g c hu.2.2.1 hu.2.2.2 hcfg hel hns (Or.inl hk)
      ⟨hplain.1, hplain.2.1, hplain.2.2.1, hplain.2.2.2.1, rfl, hplain.2.2.2.2⟩
  have hacc_eq : accessOf acc true = accessOf g true := rfl
  refine ⟨I.cfg, hel, hns, hk, hplain, ?_, I.execEL0, I.aarch64, I.aa64el0, I.noA32, I.curSS,
    I.noSPE, I.debugQuiet, ?_⟩
  · simpa [g] using I.s1on
  · rw [hacc_eq]; exact I.descMem

private theorem memAccesses_memRead_gt {es : List Sail.ConcurrencyInterfaceV1.Event} {pa n : Nat}
    {va : Option Nat} {kd : Access_kind ArmFull.arm_acc_type} {tag : Bool}
    (he : Sail.ConcurrencyInterfaceV1.Event.memRead pa n va kd tag ∈ es) :
    (false, pa, n) ∈ memAccesses es := by
  unfold memAccesses
  rw [List.mem_filterMap]
  exact ⟨Sail.ConcurrencyInterfaceV1.Event.memRead pa n va kd tag, he, rfl⟩

private theorem memAccesses_memWrite_gt {es : List Sail.ConcurrencyInterfaceV1.Event} {pa n : Nat}
    {va : Option Nat} {kd : Access_kind ArmFull.arm_acc_type}
    {v : Option (BitVec (8 * n))} {tag : Option Bool}
    (he : Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va kd v tag ∈ es) :
    (true, pa, n) ∈ memAccesses es := by
  unfold memAccesses
  rw [List.mem_filterMap]
  exact ⟨Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va kd v tag, he, rfl⟩

/-- `Side`-transported `AArch64_TranslateAddress` theorem for `SupplyGprTagScope` (aligned GPR, any `tagaccess`). -/
theorem translateAddress_gprTag_side_origins (hGT : SupplyGprTagTranslate)
    {s u : State} {m_ref : Mem} {va : BitVec 64} {acc : AccessDescriptor}
    {size : Int} {c : Cfg}
    (hGt : SupplyGprTagScope {u with mem := m_ref} va acc c)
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
      SupplyGprTagEvidence c (memOf {u with mem := m_ref}) acc va o up ∧
      ClsTouchesEl0 s (newEvents u (AArch64_TranslateAddress va acc true size u)) ∧
      TTWWritesInWalk {u with mem := m_ref}
        (newEvents u (AArch64_TranslateAddress va acc true size u)) := by
  let u_ref : State := {u with mem := m_ref}
  obtain ⟨ad, t_ref, hrun_ref, o, up, evs, hAg, hregs_ref, hmem_ref, hev_ref, hmemEv, hEv, hlu⟩ :=
    hGT u_ref va acc size c hGt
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
    have hmem := memAccesses_memRead_gt he
    rw [hmemEv] at hmem
    unfold accessesOf at hmem
    rw [List.mem_append] at hmem
    rcases hmem with hwalk | hupd
    · rw [List.mem_map] at hwalk
      obtain ⟨a, ha, heq⟩ := hwalk
      simp only [Prod.mk.injEq] at heq
      rw [← heq.2.1]
      exact (hGt.descMem a ha 0 (by decide)).2.1
    · cases up with
      | none => simp at hupd
      | some lu =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hupd
        rcases hupd with ⟨_, rfl, _⟩ | ⟨hf, _, _⟩
        · exact (hGt.descMem lu.addr (hlu lu rfl) 0 (by decide)).2.1
        · cases hf
  have hnoGIC_write : ∀ pa n va' kd v tag,
      Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va' kd v tag ∈ evs →
      pa >>> 16 ≠ GIC_BASE.toNat := by
    intro pa n va' kd v tag he
    have hmem := memAccesses_memWrite_gt he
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
        · exact (hGt.descMem lu.addr (hlu lu rfl) 0 (by decide)).2.1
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
          have hmem := memAccesses_memWrite_gt he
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
                    rw [hGt.kind]; rfl
                  rw [hvo]
                  split
                  · rfl
                  · generalize c.walkFrom (memOf u_ref) va 4 c.startLevel c.tableBase0 {} = w
                    rcases w with ⟨reads, res⟩
                    cases res <;> rfl
                rw [hreq] at hreads
                exact ⟨va, c, lu.addr, hGt.cfg, hreads, hlo, hhi⟩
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

/-- `AArch64_TranslateAddress` satisfies `Orig OEL0 OEL0` for aligned GPR with arbitrary `tagaccess`. -/
theorem orig_translateAddress_gprTag (hGT : SupplyGprTagTranslate)
    (va : BitVec 64) (acc : AccessDescriptor) (size : Int)
    (hacc : accGprTagB acc = true) :
    Orig OEL0 OEL0 (AArch64_TranslateAddress va acc true size) := by
  obtain ⟨hel, hns, hk, hplain⟩ := gprTag_of_b hacc
  refine ⟨(translateAddress_sideSync va acc true size).1, fun s m_ref u hu hside => ?_⟩
  obtain ⟨hctrl, hdis, hregs, hinv⟩ := hu
  obtain ⟨c, hc⟩ := hctrl.cfgAll va
  have hGt := gprTagScope_of_oel0 ⟨hctrl, hdis, hregs, hinv⟩ hc hel hns hk hplain
  obtain ⟨ad, t_ref, o, up, hrun_ref, hsync, hnev_eq, hm_replay, _, hregs_ref, hm_upd, hEv, hcls, httw⟩ :=
    translateAddress_gprTag_side_origins hGT (s := s) hGt hside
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
      obtain ⟨ac, alt, halt, hlu_eq⟩ := hEv.2.2 lu rfl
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

/-- `AArch64_TranslateAddress` satisfies `OrigS OEL0S OEL0S OEL0S` for aligned GPR with arbitrary `tagaccess`. -/
theorem origS_translateAddress_gprTag (va : BitVec 64) (acc : AccessDescriptor) (size : Int)
    (hacc : accGprTagB acc = true) :
    OrigS OEL0S OEL0S OEL0S (AArch64_TranslateAddress va acc true size) := by
  refine ⟨orig_oel0S_of_supply' (translateAddress_sideSync va acc true size).1
    (fun hSup => orig_translateAddress_gprTag hSup.2.2.2.2 va acc size hacc), ?_⟩
  intro s m u hu hside e t herr _
  obtain ⟨hel, hns, hk, hplain⟩ := gprTag_of_b hacc
  obtain ⟨hSup, hctrl, hdis, hregs, hinv⟩ := hu
  obtain ⟨c, hc⟩ := hctrl.cfgAll va
  have hGt := gprTagScope_of_oel0 ⟨hctrl, hdis, hregs, hinv⟩ hc hel hns hk hplain
  obtain ⟨ad, t_ref, _, _, _, hsync, _, _, _, _, _, _, _, _⟩ :=
    translateAddress_gprTag_side_origins hSup.2.2.2.2 (s := s) hGt hside
  rw [hsync] at herr
  cases herr

/-- Bind rule for aligned `AArch64_TranslateAddress` with `accGprTagB`: exposes `IsEl0ReadByte` + `OkWritePage`. -/
theorem orig_translateAddress_gprTag_bind (hGT : SupplyGprTagTranslate)
    (va : BitVec 64) (acc : AccessDescriptor) (size : Int)
    (hacc : accGprTagB acc = true)
    {B : OPred} {β : Type} (k : AddressDescriptor → M β)
    (hmr : ∀ ad, MemReify (k ad))
    (hk : ∀ (hs : State) (ad : AddressDescriptor),
      (IsFault ad = false →
        ad.paddress.address.toNat % 4096 = va.toNat % 4096 ∧
        ((acc.read = true ∨ acc.write = true) →
          ∀ i, va.toNat % 4096 + i < 4096 →
            IsEl0ReadByte hs (ad.paddress.address.toNat + i) ∧
            (acc.write = true → OkWritePage hs (ad.paddress.address.toNat + i)))) →
      Orig (fun s m u => s = hs ∧ OEL0 s m u) B (k ad)) :
    Orig OEL0 B (AArch64_TranslateAddress va acc true size >>= k) := by
  obtain ⟨hel, hns, hkind, hplain⟩ := gprTag_of_b hacc
  refine ⟨mr_bind _ _ (translateAddress_sideSync va acc true size).1 hmr, fun s m_ref u hu hside => ?_⟩
  obtain ⟨hctrl, hdis, hregs, hinv⟩ := hu
  obtain ⟨dp, hep, hmp⟩ := (translateAddress_sideSync va acc true size).1 u
  have hnp : newEvents u (AArch64_TranslateAddress va acc true size u) = dp := newEvents_of hep
  cases hpu : AArch64_TranslateAddress va acc true size u with
  | error e t =>
    rw [bind_err hpu] at hside ⊢
    have h1 := (orig_translateAddress_gprTag hGT va acc size hacc).2 s m_ref u
      ⟨hctrl, hdis, hregs, hinv⟩ (by rw [hpu]; exact hside)
    rw [hpu] at h1
    exact ⟨h1.1, (fun _ _ h => by cases h), h1.2.2⟩
  | ok ad t =>
    rw [bind_ok hpu] at hside ⊢
    rw [hpu] at hep hmp; dsimp only [finSt] at hep hmp
    obtain ⟨df, hef, hmf⟩ := hmr ad t
    have htot : (finSt (k ad t)).events.toList = u.events.toList ++ (dp ++ df) := by
      rw [hef, hep, List.append_assoc]
    have hntot : newEvents u (k ad t) = dp ++ df := newEvents_of htot
    have hnf : newEvents t (k ad t) = df := newEvents_of hef
    rw [hntot, side_append] at hside
    have hside_p : Side armCls u.mem m_ref (newEvents u (AArch64_TranslateAddress va acc true size u)) := by
      rw [hnp]; exact hside.1
    obtain ⟨c, hc⟩ := hctrl.cfgAll va
    have hGt := gprTagScope_of_oel0 ⟨hctrl, hdis, hregs, hinv⟩ hc hel hns hkind hplain
    obtain ⟨ad_ref, t_ref, o, up, _, hsync, _, hm_replay, hagree, hregs_ref, hm_upd, hEv, hcls_p, httw_p⟩ :=
      translateAddress_gprTag_side_origins hGT (s := s) hGt hside_p
    rw [hpu] at hsync
    dsimp only [withMem] at hsync
    simp only [EStateM.Result.ok.injEq] at hsync
    obtain ⟨rfl, ht_eq⟩ := hsync
    have ht_regs : t.regs = t_ref.regs := by rw [ht_eq]
    have hcfg_same : ∀ x, cfgAt {u with mem := m_ref} x = cfgAt s x :=
      hctrl.cfgSame {u with mem := m_ref} hregs
    have hregs' : OriginRegsEq s.regs t.regs := originRegsEq_of_regs ht_regs (originRegsEq_of_regs hregs_ref hregs)
    have hinv' : TakenMem s (replayWrites dp m_ref) := by
      rw [← hnp, ← hm_replay, hm_upd]
      cases up with
      | none => simpa [applyUpdate] using hinv
      | some lu =>
        obtain ⟨ac, alt, halt, hlu_eq⟩ := hEv.2.2 lu rfl
        rw [← hlu_eq]
        exact takenMem_applyUpdate hinv hc halt (fun x c' hc' => hctrl.cfgUniform x va c' c hc' hc)
    have hpage_facts : IsFault ad = false →
        ad.paddress.address.toNat % 4096 = va.toNat % 4096 ∧
        ((acc.read = true ∨ acc.write = true) →
          ∀ i, va.toNat % 4096 + i < 4096 →
            IsEl0ReadByte s (ad.paddress.address.toNat + i) ∧
            (acc.write = true → OkWritePage s (ad.paddress.address.toNat + i))) := by
      intro hnfault
      have hag := hagree.2
      cases hout : o with
      | fault k lv =>
        rw [hout] at hag
        unfold IsFault at hnfault
        rw [hag.1] at hnfault
        cases k <;> exact absurd hnfault (by decide)
      | ok pa attrs nG gp =>
        rw [hout] at hag
        obtain ⟨alt, halt, halt_out0, _⟩ := hEv.1 pa attrs nG gp hout
        have halt_out : alt.outcome = .ok pa attrs nG gp := halt_out0.trans hout
        have hpa : ad.paddress.address.toNat = pa := hag.2.1
        rw [hpa]
        refine ⟨ok_pa_mod4096 halt halt_out, fun hrw_acc i hi => ?_⟩
        have hbounds := hctrl.cfgBounds va c hc
        have hcfg_same_sm : ∀ x, cfgAt {s with mem := m_ref} x = cfgAt s x :=
          hctrl.cfgSame {s with mem := m_ref} (originRegsEq_refl s.regs)
        have hcfg_sm : cfgAt {s with mem := m_ref} va = some c := by rw [hcfg_same_sm va]; exact hc
        have hfetch : (accessOf acc true).fetch = false := by
          unfold accessOf; rw [hkind]; rfl
        have hrw : (accessOf acc true).read = true ∨ (accessOf acc true).write = true := by
          unfold accessOf
          rcases hrw_acc with h | h <;> simp [h]
        have hmem_eq : memOf {u with mem := m_ref} = memOf {s with mem := m_ref} := rfl
        have halt_sm : alt ∈ (translate c (memOf {s with mem := m_ref}) (accessOf acc true) va).alts := by
          rw [← hmem_eq]; exact halt
        have hcfg_sm_i : cfgAt {s with mem := m_ref} (BitVec.ofNat 64 (va.toNat + i)) = some c := by
          rw [hcfg_same_sm, hctrl.cfgPage va i hi]; exact hc
        have hdata_sm : IsEl0DataByte {s with mem := m_ref} (pa + i) :=
          isEl0DataByte_same_page (u := {s with mem := m_ref}) hcfg_sm_i hfetch hrw halt_sm halt_out hi hbounds.1 hbounds.2
        have hread_s : IsEl0ReadByte s (pa + i) :=
          isEl0ReadByte_before hinv hcfg_same_sm (isEl0ReadByte_of_data hdata_sm)
        refine ⟨hread_s, fun hw => ?_⟩
        have hacc_w : (accessOf acc true).write = true := by unfold accessOf; exact hw
        have hokw_sm : OkWritePage {s with mem := m_ref} (pa + i) :=
          okWritePage_same_page (u := {s with mem := m_ref}) hcfg_sm hacc_w halt_sm halt_out hi
        exact okWritePage_before (s := s) (t := {s with mem := m_ref}) hinv hcfg_same_sm hokw_sm
    have hside_k : Side armCls t.mem (replayWrites dp m_ref) (newEvents t (k ad t)) := by
      rw [hnf, hmp]; exact hside.2
    have h2 := (hk s ad hpage_facts).2 s (replayWrites dp m_ref) t
      ⟨rfl, hctrl, hdis, hregs', hinv'⟩ hside_k
    have httw_s : TTWWritesInWalk s dp := by
      rw [← hnp]
      exact ttwWritesInWalk_of_takenMem hinv hcfg_same httw_p
    have hcls_s : ClsTouchesEl0 s dp := by
      rw [← hnp]; exact hcls_p
    refine ⟨⟨?_, ?_⟩, ?_, fun _ => h2.2.2 (oel0_idle ⟨hctrl, hdis, hregs', hinv'⟩)⟩
    · rw [hntot]; exact clsTouchesEl0_append hcls_s (by rw [← hnf]; exact h2.1.1)
    · rw [hntot]; exact ttwWritesInWalk_append httw_s (by rw [← hnf]; exact h2.1.2)
    · intro b v hv
      rw [hntot, replayWrites_append, ← hnf]
      exact h2.2.1 b v hv

private theorem size_cases_gt (size : Nat)
    (h : ((size == 1) || ((size == 2) || ((size == 4) || ((size == 8) || (size == 16))))) = true) :
    size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16 := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

private theorem addInt_toNat_gt (a : BitVec 56) (n : Nat) (h : a.toNat + n < 2 ^ 56) :
    (BitVec.addInt a (n : Int)).toNat = a.toNat + n := by
  change (a + BitVec.ofInt 56 (n : Int)).toNat = a.toNat + n
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  have hcast : ((n : Int) % ((2 ^ 56 : Nat) : Int)).toNat = n := by omega
  rw [hcast, Nat.mod_eq_of_lt h]

private theorem bind_assoc_gt {A B : OPred} {α β γ : Type}
    (p : M α) (f : α → M β) (g : β → M γ)
    (h : Orig A B (p >>= fun a => f a >>= g)) :
    Orig A B ((p >>= f) >>= g) := by
  have he : ((p >>= f) >>= g) = (p >>= fun a => f a >>= g) := by
    funext s; simp only [Bind.bind, EStateM.bind]; cases p s <;> rfl
  rw [he]; exact h

private theorem bind_pure_gt {A B : OPred} {α β : Type} (a : α) (f : α → M β)
    (h : Orig A B (f a)) : Orig A B ((pure a : M α) >>= f) := h

/-- Proves `Orig OEL0 OEL0 (AArch64_MemSingle_set__1 ... true ...)` for aligned GPR tag-access writes. -/
theorem orig_memSingle_set_gprTag (hSup : OriginsSupply)
    (address : BitVec 64) (size : Nat) (accdesc_in : AccessDescriptor)
    (ispair : Bool) (value_name : BitVec (size * 8))
    (hacc : accGprTagB accdesc_in = true) (hwrite : accdesc_in.write = true) :
    Orig OEL0 OEL0 (AArch64_MemSingle_set__1 address size accdesc_in true ispair value_name) := by
  have deps := memSingleSetDeps hSup
  have hk := (gprTag_of_b hacc).2.2.1
  have hnonTTW : ∀ u, AccessDescriptor_to_Access_kind accdesc_in ≠ .AK_ttw u := by
    exact IsaWitness.ReadKind.notWalk _ (by rw [hk]; exact fun e => by cases e)
  have hmr_phys : ∀ d sz a v, MemReify (PhysMemWrite d sz a none v) := fun d sz a v =>
    (SSDirect.ArmFull.Functions.PhysMemWrite d sz a none v).1
  have hmr_tr : ∀ va a al sz, MemReify (AArch64_TranslateAddress va a al sz) := fun va a al sz =>
    (translateAddress_sideSync va a al sz).1
  have hmr_ubv : ∀ l n, MemReify (undefined_bitvector_at l n) := fun l n => (deps.origUndefBV l n).1
  have hmr_ub : ∀ l u, MemReify (undefined_bool_at l u) := fun l _ => (deps.origUndefBool l).1
  have hmr_us : ∀ l u, MemReify (undefined_PhysMemRetStatus l u) := fun l _ => (deps.origUndefStatus l).1
  have hmr_lse2 : ∀ u, MemReify (HaveLSE2Ext u) := fun _ => deps.origHaveLSE2.1
  have hmr_ab : ∀ va f, MemReify (AArch64_Abort va f) := fun va f => (deps.origAbort va f).1
  have hmr_af : ∀ a, MemReify (AlignmentFault a) := fun a => (deps.origAlignFault a).1
  have hmr_cu : ∀ u, MemReify (ConstrainUnpredictableBool u) := fun u => (deps.origCU u).1
  have hmr_imp : ∀ s, MemReify (__IMPDEF_boolean s) := fun s => (deps.origImpdef s).1
  have hmr_ew : ∀ st d sz a, MemReify (HandleExternalWriteAbort st d sz a) := fun st d sz a => (deps.origExtWrite st d sz a).1
  have hmr_tc := deps.mrTagChecked
  have hmr_ft := deps.mrFailTx
  have hmr_ct := deps.mrCheckTag
  have hmr_tf := deps.mrTagFault
  have hmr_sp := deps.mrSpeLS
  have hmr_tx := deps.mrMemHasTx
  unfold AArch64_MemSingle_set__1
  refine orig_assert_bind _ _ _ ?_ (fun hsz_b => ?_); · mr_auto
  have hsz := size_cases_gt size hsz_b
  refine orig_bind OEL0 _ _ deps.origHaveLSE2 (fun w0 => ?_)
  suffices hpost : address.toNat % 4096 + size ≤ 4096 → _ by
    refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    · refine bind_assoc_gt _ _ _ ?_
      unfold AllInAlignedQuantity
      refine bind_assoc_gt _ _ _ ?_
      refine orig_assert_bind _ _ _ ?_ (fun _ => ?_); · mr_auto
      refine bind_pure_gt _ _ ?_
      refine orig_assert_bind _ _ _ ?_ (fun hal => hpost (page_bound_of_allInAligned16 address size hsz hal)); mr_auto
    · refine orig_assert_bind _ _ _ ?_ (fun hal => hpost (page_bound_of_isAligned address size hsz hal)); mr_auto
  intro hpage
  refine orig_haveMTE2_and_bind accdesc_in.tagchecked _ (oimp_refl OEL0) ?_ ?_; · intro _; mr_auto
  simp only [Bool.false_eq_true, ite_false]
  refine bind_pure_gt _ _ ?_
  refine orig_translateAddress_gprTag_bind hSup.2.2.2.2 address accdesc_in size hacc _ ?_ ?_; · intro _; mr_auto
  intro hs memaddrdesc hpf
  by_cases hflt : IsFault memaddrdesc = true
  · rw [ite_eq_left hflt]
    exact orig_bind OFF _ _ (oel0At_of_oel0_off (deps.origAbort _ _)) (fun _ =>
      ⟨by mr_auto, fun _ _ _ h => h.elim⟩)
  · have hnf : IsFault memaddrdesc = false := Bool.eq_false_iff.mpr hflt
    rw [ite_eq_right hflt]
    obtain ⟨hpa_mod, hpage_ok⟩ := hpf hnf
    have hpa_lt : memaddrdesc.paddress.address.toNat + size ≤ 2 ^ 56 := by
      have := memaddrdesc.paddress.address.isLt; omega
    have hbytes : ∀ a, memaddrdesc.paddress.address.toNat ≤ a →
        a < memaddrdesc.paddress.address.toNat + size → OkWritePage hs a ∧ IsEl0ReadByte hs a := by
      intro a hlo hhi
      have hi : address.toNat % 4096 + (a - memaddrdesc.paddress.address.toNat) < 4096 := by omega
      have h1 := hpage_ok (Or.inr hwrite) (a - memaddrdesc.paddress.address.toNat) hi
      rw [Nat.add_sub_cancel' hlo] at h1
      exact ⟨h1.2 hwrite, h1.1⟩
    refine orig_haveTME_bind _ oel0At_to_oel0 ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    refine orig_haveMTE2_and_bind accdesc_in.tagchecked _ oel0At_to_oel0 ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    refine orig_readIdle_bind _ (fun _ _ _ h => oel0_idle h.2) ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    refine orig_bind (OEL0At hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefStatus l))) (fun memstatus0 => ?_)
    refine orig_bind (OEL0At hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefBool l))) (fun atomic0 => ?_)
    refine orig_bind (OEL0At hs) _ _ (orig_ite _ _ _ (fun _ => orig_pure _ (ors_at hs)) (fun _ =>
      orig_ite _ _ _ (fun _ =>
        orig_bind (OEL0At hs) _ _ (orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origCU _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))) (fun _ =>
        orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origAlignFault _)) (fun _ => orig_bind OFF _ _ (oel0At_of_oel0_off (deps.origAbort _ _)) (fun _ => orig_pure _ (fun _ _ _ _ h _ => h.elim)))) (fun _ => orig_pure _ (ors_at hs))))
      (fun _ => orig_ite _ _ _ (fun _ => orig_pure _ (ors_at hs)) (fun _ => oel0At_of_oel0 (deps.origImpdef _))))) (fun atomic => ?_)
    refine orig_weaken _ ?_ (oimp_refl (OEL0At hs)) (oel0At_to_oel0 (hs := hs))
    refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    · refine orig_bind (OEL0At hs) _ _ (orig_physMemWrite_at memaddrdesc size accdesc_in none _ hs hnonTTW hbytes) (fun ms => ?_)
      exact orig_ite _ _ _ (fun _ => oel0At_of_oel0 (deps.origExtWrite _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))
    · refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
      · refine orig_assert_bind _ _ _ ?_ (fun hsz816 => ?_); · mr_auto
        have hhalf : Sail.Int.toNatChecked (Int.ediv size 2) = size / 2 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hsz816
          rcases hsz816 with rfl | rfl <;> decide
        have hhalf_pos : size = 8 ∨ size = 16 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hsz816; exact hsz816
        refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefBV l _)))) (fun _ => ?_)
        refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefBV l _)))) (fun _ => ?_)
        refine orig_bind (OEL0At hs) _ _ (orig_physMemWrite_at memaddrdesc _ accdesc_in none _ hs hnonTTW (fun a hlo hhi => hbytes a hlo (by omega))) (fun _ => ?_)
        refine orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtWrite _ _ _ _)) (fun _ => ?_)) (fun _ => ?_)
        all_goals
          refine orig_bind (OEL0At hs) _ _ (orig_physMemWrite_at _ _ accdesc_in none _ hs hnonTTW (fun a hlo hhi => ?_)) (fun _ => ?_)
          · dsimp only at hlo hhi
            rw [show (BitVec.addInt memaddrdesc.paddress.address (Sail.Int.toNatChecked (Int.ediv size 2) : Int)).toNat = memaddrdesc.paddress.address.toNat + size / 2 by rw [hhalf]; exact addInt_toNat_gt memaddrdesc.paddress.address (size / 2) (by omega)] at hlo hhi
            exact hbytes a (by omega) (by omega)
          · exact orig_ite _ _ _ (fun _ => oel0At_of_oel0 (deps.origExtWrite _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))
      · refine orig_bind (OEL0At hs) _ _ ?_ (fun _ => orig_pure _ (ors_at hs))
        refine orig_bind (OEL0At hs) _ _ ?_ (fun _ => orig_pure _ (ors_at hs))
        show Orig (OEL0At hs) (OEL0At hs) (IntRange.forIn' _ _ _)
        unfold IntRange.forIn'
        have hup : Sail.Int.toNatChecked ((size : Int) -i 1) = size - 1 := by
          rcases hsz with rfl | rfl | rfl | rfl | rfl <;> decide
        refine orig_intLoop_inv (ors_at hs)
          (fun i lv => 0 ≤ i ∧ i ≤ size ∧ (i < size → lv.1.paddress.address.toNat = memaddrdesc.paddress.address.toNat + i.toNat))
          _ _ ?_ (fun i hi lv hinv => ?_) _ _ _ ⟨by dsimp; omega, by dsimp; omega, fun _ => by simp⟩
        · intro _ _ _; mr_auto
        obtain ⟨hi0, hisz, hpa_cur⟩ := hinv
        have hi_lt : i.toNat < size := by
          simp only [Membership.mem] at hi
          have hhi := hi.1.2
          rw [hup] at hhi
          omega
        have hpa_cur1 : lv.1.paddress.address.toNat = memaddrdesc.paddress.address.toNat + i.toNat := hpa_cur (by omega)
        have hbyte_i : ∀ a, lv.1.paddress.address.toNat ≤ a → a < lv.1.paddress.address.toNat + 1 →
            OkWritePage hs a ∧ IsEl0ReadByte hs a := fun a hlo hhi =>
          hbytes a (by omega) (by omega)
        have hstep_orig : Orig (OEL0At hs) (OEL0At hs) (do
            let w__17 ← PhysMemWrite lv.1 1 accdesc_in none
              (Sail.BitVec.castWidth (Sail.BitVec.extractLsb value_name
                (Sail.Int.toNatChecked ((8 *i i) +i 7)) (Sail.Int.toNatChecked (8 *i i))))
            if (IsFault__2 w__17 : Bool) then HandleExternalWriteAbort w__17 lv.1 1 accdesc_in else pure ()
            pure (ForInStep.yield ({ lv.1 with paddress := { lv.1.paddress with address := BitVec.addInt lv.1.paddress.address 1 } }, w__17))) := by
          refine orig_bind (OEL0At hs) _ _ (orig_physMemWrite_at lv.1 1 accdesc_in none _ hs hnonTTW hbyte_i) (fun w17 => ?_)
          exact orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtWrite _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))
        refine ⟨hstep_orig, fun _ _ _ _ _ r t hr => ?_⟩
        dsimp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at hr
        cases hp1 : PhysMemWrite lv.1 1 accdesc_in none
            (Sail.BitVec.castWidth (Sail.BitVec.extractLsb value_name
              (Sail.Int.toNatChecked ((8 *i i) +i 7)) (Sail.Int.toNatChecked (8 *i i)))) _ with
        | error _ _ => rw [hp1] at hr; cases hr
        | ok w17 t1 =>
          rw [hp1] at hr; dsimp only at hr
          by_cases hf2 : IsFault__2 w17 = true
          · rw [ite_eq_left hf2] at hr; dsimp only [EStateM.bind] at hr
            cases hp2 : HandleExternalWriteAbort w17 lv.1 1 accdesc_in t1 with
            | error _ _ => rw [hp2] at hr; cases hr
            | ok _ t2 =>
              rw [hp2] at hr; dsimp only [EStateM.bind, EStateM.pure] at hr
              simp only [EStateM.Result.ok.injEq] at hr
              rcases hr with ⟨rfl, _⟩
              dsimp only
              refine ⟨by omega, by omega, fun hi_next => ?_⟩
              rw [show (BitVec.addInt lv.1.paddress.address 1).toNat = lv.1.paddress.address.toNat + 1 from by simpa using addInt_toNat_gt lv.1.paddress.address 1 (by omega), hpa_cur1]
              omega
          · rw [ite_eq_right hf2] at hr; dsimp only [EStateM.bind, EStateM.pure] at hr
            simp only [EStateM.Result.ok.injEq] at hr
            rcases hr with ⟨rfl, _⟩
            dsimp only
            refine ⟨by omega, by omega, fun hi_next => ?_⟩
            rw [show (BitVec.addInt lv.1.paddress.address 1).toNat = lv.1.paddress.address.toNat + 1 from by simpa using addInt_toNat_gt lv.1.paddress.address 1 (by omega), hpa_cur1]
            omega

/-- `OrigS OEL0S OEL0S OEL0S` for aligned `AArch64_MemSingle_set__1` with `accGprTagB acc = true`. -/
theorem origS_memSingle_set_gprTag
    (address : BitVec 64) (size : Nat) (accdesc_in : AccessDescriptor)
    (ispair : Bool) (value_name : BitVec (size * 8))
    (hacc : accGprTagB accdesc_in = true) (hwrite : accdesc_in.write = true) :
    OrigS OEL0S OEL0S OEL0S (AArch64_MemSingle_set__1 address size accdesc_in true ispair value_name) :=
  origS_oel0S_of_supply
    (RLDirect.ArmFull.Functions.AArch64_MemSingle_set__1 address size accdesc_in true ispair value_name).1
    (fun hSup => orig_memSingle_set_gprTag hSup address size accdesc_in ispair value_name hacc hwrite)
    (nosee_memSingle_set__1 address size accdesc_in true ispair value_name)

/-- `OrigS OEL0S OEL0S OEL0S` for aligned `Mem_set` with `accGprTagB` (covers 8-byte & 16-byte MTE stores). -/
theorem origS_mem_set_gprTag
    (address : BitVec 64) (size : Nat) (accdesc : AccessDescriptor)
    (value_in_name : BitVec (size * 8))
    (hacc : accGprTagB accdesc = true) (hwrite : accdesc.write = true)
    (hal : IsAligned__1 address size = true) :
    OrigS OEL0S OEL0S OEL0S (Mem_set address size accdesc value_in_name) := by
  have hk : accdesc.acctype = .AccessType_GPR := (gprTag_of_b hacc).2.2.1
  have hnot_asimd : (BEq.beq accdesc.acctype AccessType.AccessType_ASIMD) = false := by rw [hk]; rfl
  unfold Mem_set Mem_set__2
  simp only [Bool.false_eq_true, ite_false, hnot_asimd, Bool.false_and, hal, Bool.not_true,
    pure_bind, bind_assoc]
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun w6 => ?_)
  cases w6
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
    refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
    refine origS_bind OEL0S _ _ (by o_prove) (fun b => ?_)
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      exact origS_bind OEL0S _ _ (by o_prove) (fun _ => origS_memSingle_set_gprTag address size accdesc false _ hacc hwrite)
  · simp only [ite_true, bind_assoc]
    refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
    simp only [pure_bind]
    refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
    refine origS_bind OEL0S _ _ (by o_prove) (fun b => ?_)
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      exact origS_bind OEL0S _ _ (by o_prove) (fun _ => origS_memSingle_set_gprTag address size accdesc false _ hacc hwrite)

/-- Postcondition for `CreateAccDescLDGSTG`: produces `accGprTagB = true`, and `write = true` on `MemOp_STORE`. -/
theorem Builders.CreateAccDescLDGSTG (memop : MemOp) :
    OrigPost (_root_.ArmFull.Functions.CreateAccDescLDGSTG memop)
      (fun a => accGprTagB a = true ∧ (memop = .MemOp_STORE → a.write = true)) := by
  intro s m u hu a t h
  unfold _root_.ArmFull.Functions.CreateAccDescLDGSTG at h
  obtain ⟨ad, v1, h1, h⟩ := ok_bind h
  obtain ⟨ha1, ha2, ha3, _, ha5, ha6, ha7, _, ha9, hr1⟩ := Builders.newAccDesc_post .AccessType_GPR hu h1
  obtain ⟨tx, v2, h2, h⟩ := ok_bind h
  have hu1 : OEL0 s m v1 := ⟨hu.1, hu.2.1, originRegsEq_of_regs hr1 hu.2.2.1, hu.2.2.2⟩
  have htx := Builders.tme_branch_false hu1 h2
  cases h
  refine ⟨?_, fun hm => by subst hm; rfl⟩
  simp [accGprTagB, ha1, ha2, ha3, htx, ha5, ha6, ha7, ha9]; exact ⟨rfl, rfl⟩

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
