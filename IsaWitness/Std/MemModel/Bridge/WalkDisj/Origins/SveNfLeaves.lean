/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.MemSingle


@[expose] public noncomputable section
/-!
# D2731 / D2739: `Orig` proofs for SVE `LDNF1`/`LDFF1` (`MemSingleNF_read`) and `IFETCH` reads

1. `inScopeV2NF_of_oel0`: derives `SveNf.SupplyScopeNF` directly from `OriginControls.inScope`
   (zero new fields in `OriginControls`).
2. `orig_translateAddress_nf` / `orig_translateAddress_nf_bind`: `Side`-transported
   `AArch64_TranslateAddress` for all `GPR`/`IFETCH`/`ASIMD`/`SVE` including `.nonfault`/`.firstfault`.
3. `orig_physMemRead_ifetch`: `PhysMemRead` for `AccessType_IFETCH` (`armCls (.AK_ifetch _) = none`).
4. `orig_memSingleNF_read`: `Orig OEL0 OEL0 (MemSingleNF_read address size accdesc_in aligned)`.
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

/-- `accInScopeB` without `!acc.nonfault && !acc.firstfault` (covers SVE `LDNF1`/`LDFF1`). -/
def accInScopeNFB (acc : AccessDescriptor) : Bool :=
  (acc.el == EL0) && (acc.ss == SecurityState.SS_NonSecure) &&
  (match acc.acctype with
   | .AccessType_GPR | .AccessType_IFETCH | .AccessType_ASIMD | .AccessType_SVE => true
   | _ => false) &&
  !acc.transactional && !acc.ls64 && !acc.tagaccess && !acc.a32lsmd

private theorem ss_eq_of_beq_nf {a : SecurityState} (h : (a == SecurityState.SS_NonSecure) = true) :
    a = SecurityState.SS_NonSecure := by
  cases a <;> first | rfl | cases h

theorem accInScopeNF_of_b {acc : AccessDescriptor} (h : accInScopeNFB acc = true) :
    acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧ SupplyTranslateKind acc.acctype ∧
    (acc.transactional = false ∧ acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false) := by
  simp only [accInScopeNFB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨beq_iff_eq.mp h1, ss_eq_of_beq_nf h2, ?_, h4, h5, h6, h7⟩
  cases ht : acc.acctype <;> simp [SupplyTranslateKind, ht] at h3 ⊢

/-- Derive `SupplyScopeNF {u with mem := m_ref} va acc c` directly from `OEL0 s m_ref u`. -/
theorem inScopeV2NF_of_oel0 {s u : State} {m_ref : Mem} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg}
    (hu : OEL0 s m_ref u) (hcfg : cfgAt s va = some c)
    (hel : acc.el = EL0) (hns : acc.ss = SecurityState.SS_NonSecure)
    (hk : SupplyTranslateKind acc.acctype)
    (hplain : acc.transactional = false ∧ acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false) :
    SupplyScopeNF {u with mem := m_ref} va acc c := by
  let a0 : AccessDescriptor := { acc with nonfault := false, firstfault := false }
  have I : OriginInScope {u with mem := m_ref} va a0 c :=
    hu.1.inScope u m_ref va a0 c hu.2.2.1 hu.2.2.2 hcfg hel hns (originTranslateKind_of_supply hk)
      ⟨hplain.1, rfl, rfl, hplain.2.1, hplain.2.2.1, hplain.2.2.2⟩
  exact ⟨I.cfg, hel, hns, hk, hplain, I.s1on, I.execEL0, I.aarch64, I.aa64el0, I.noA32,
    I.curSS, I.noSPE, I.debugQuiet, I.descMem⟩

private theorem memAccesses_memRead_nf {es : List Sail.ConcurrencyInterfaceV1.Event} {pa n : Nat}
    {va : Option Nat} {kd : Access_kind ArmFull.arm_acc_type} {tag : Bool}
    (he : Sail.ConcurrencyInterfaceV1.Event.memRead pa n va kd tag ∈ es) :
    (false, pa, n) ∈ memAccesses es := by
  unfold memAccesses; rw [List.mem_filterMap]
  exact ⟨Sail.ConcurrencyInterfaceV1.Event.memRead pa n va kd tag, he, rfl⟩

private theorem memAccesses_memWrite_nf {es : List Sail.ConcurrencyInterfaceV1.Event} {pa n : Nat}
    {va : Option Nat} {kd : Access_kind ArmFull.arm_acc_type}
    {v : Option (BitVec (8 * n))} {tag : Option Bool}
    (he : Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va kd v tag ∈ es) :
    (true, pa, n) ∈ memAccesses es := by
  unfold memAccesses; rw [List.mem_filterMap]
  exact ⟨Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va kd v tag, he, rfl⟩

private theorem reads_eq_data_of_update_nf {c : Cfg} {m : PhysMem} {acc : AccessDescriptor}
    {aligned : Bool} {va : BitVec 64} {alt : Alt} {lu : LeafUpdate}
    (halt : alt ∈ (translate c m (accessOf acc aligned) va).alts)
    (hlu : alt.update = some lu) :
    lu.addr ∈ (translate c m ⟨false, true, false, true⟩ va).reads :=
  update_addr_mem_reads c m (accessOf acc aligned) va halt hlu

private theorem reads_eq_of_update_nf {c : Cfg} {m : PhysMem} {acc : AccessDescriptor}
    {aligned : Bool} {va : BitVec 64} {alt : Alt} {lu : LeafUpdate}
    (halt : alt ∈ (translate c m (accessOf acc aligned) va).alts)
    (hlu : alt.update = some lu) :
    lu.addr ∈ (translate c m (accessOf acc true) va).reads := by
  have hne : (c.epd || c.vaOutOfRange (accessOf acc aligned) va || c.e0pd) = false := by
    unfold translate at halt
    split at halt
    · simp only [List.mem_singleton] at halt; rw [halt] at hlu; cases hlu
    · rename_i hcond; exact Bool.eq_false_iff.mpr hcond
  have hne' : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = false := by
    simpa [accessOf, Cfg.vaOutOfRange, Cfg.addrTop] using hne
  have h0 := Bool.or_eq_false_iff.mp hne'
  have h00 := Bool.or_eq_false_iff.mp h0.1
  have hne0 : (c.epd || c.vaOutOfRange ⟨false, true, false, true⟩ va || c.e0pd) = false := by
    simp [h00.1, h0.2, vaOutOfRange_data_of_any c (accessOf acc true) va h00.2]
  have hreq : (translate c m (accessOf acc true) va).reads =
      (translate c m ⟨false, true, false, true⟩ va).reads := by
    unfold translate
    simp only [hne', hne0, Bool.false_eq_true, ↓reduceIte]
    generalize c.walkFrom m va 4 c.startLevel c.tableBase0 {} = w
    rcases w with ⟨reads, res⟩; cases res <;> rfl
  rw [hreq]
  exact update_addr_mem_reads c m (accessOf acc aligned) va halt hlu

/-- `Side`-transported `AArch64_TranslateAddress` for `SupplyScopeNF` (including SVE NF/FF). -/
theorem translateAddress_nf_side_origins (hNF : SupplySveNfTranslate)
    {s u : State} {m_ref : Mem} {va : BitVec 64} {acc : AccessDescriptor}
    {aligned : Bool} {size : Int} {c : Cfg}
    (I : SupplyScopeNF {u with mem := m_ref} va acc c)
    (hside : Side armCls u.mem m_ref (newEvents u (AArch64_TranslateAddress va acc aligned size u))) :
    ∃ (ad : AddressDescriptor) (t_ref : State),
      AArch64_TranslateAddress va acc aligned size {u with mem := m_ref} = .ok ad t_ref ∧
      AArch64_TranslateAddress va acc aligned size u =
        withMem (replayWrites
          (newEvents {u with mem := m_ref}
            (AArch64_TranslateAddress va acc aligned size {u with mem := m_ref})) u.mem)
          (.ok ad t_ref) ∧
      newEvents u (AArch64_TranslateAddress va acc aligned size u) =
        newEvents {u with mem := m_ref}
          (AArch64_TranslateAddress va acc aligned size {u with mem := m_ref}) ∧
      t_ref.mem = replayWrites
        (newEvents u (AArch64_TranslateAddress va acc aligned size u)) m_ref ∧
      ClsTouchesEl0 s (newEvents u (AArch64_TranslateAddress va acc aligned size u)) ∧
      TTWWritesInWalk {u with mem := m_ref}
        (newEvents u (AArch64_TranslateAddress va acc aligned size u)) ∧
      ((IsFault ad = true ∧ t_ref.regs = u.regs ∧ t_ref.mem = m_ref) ∨
       ∃ alt ∈ (translate c (memOf {u with mem := m_ref}) (accessOf acc aligned) va).alts,
         Agrees {u with mem := m_ref} va acc c alt.outcome ad ∧
         RegsAfter acc (translate c (memOf {u with mem := m_ref}) (accessOf acc aligned) va)
           {u with mem := m_ref} t_ref ∧
         t_ref.mem = applyUpdate c.ee m_ref alt.update) := by
  let u_ref : State := {u with mem := m_ref}
  obtain ⟨ad, t_ref, hrun_ref, hpost⟩ := hNF u_ref va acc aligned size c I
  have hug : ∀ e ∈ newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref),
      unclsOrGICb e = true := by
    obtain ⟨d, hed, _, hd⟩ := translateAddress_unclsOrGIC va acc aligned size u_ref
    rw [newEvents_of hed]; exact hd
  have hsync_from : ∀ (huncls : UnclassifiedReads (newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref)))
      (hnocls : ∀ e ∈ newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref), ∀ a, ¬ Touches armCls e a)
      (httw : TTWWritesInWalk u_ref (newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref))),
      AArch64_TranslateAddress va acc aligned size u =
        withMem (replayWrites (newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref)) u.mem) (.ok ad t_ref) ∧
      newEvents u (AArch64_TranslateAddress va acc aligned size u) =
        newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref) ∧
      t_ref.mem = replayWrites (newEvents u (AArch64_TranslateAddress va acc aligned size u)) m_ref ∧
      ClsTouchesEl0 s (newEvents u (AArch64_TranslateAddress va acc aligned size u)) ∧
      TTWWritesInWalk u_ref (newEvents u (AArch64_TranslateAddress va acc aligned size u)) := by
    intro huncls hnocls httw
    have hss := (translateAddress_sideSync va acc aligned size).2 u_ref u.mem
    have hu_eq : ({u_ref with mem := u.mem} : State) = u := by cases u; rfl
    rw [hu_eq] at hss
    have hsync : AArch64_TranslateAddress va acc aligned size u =
        withMem (replayWrites (newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref)) u.mem) (.ok ad t_ref) := by
      calc AArch64_TranslateAddress va acc aligned size u
          = withMem (replayWrites (newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref)) u.mem)
              (AArch64_TranslateAddress va acc aligned size u_ref) := hss hside huncls
        _ = _ := by rw [hrun_ref]
    have hnev_eq : newEvents u (AArch64_TranslateAddress va acc aligned size u) =
        newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref) := by
      simp [newEvents, finSt, withMem, hsync, hrun_ref, u_ref]
    obtain ⟨d, hed, hmd⟩ := (translateAddress_sideSync va acc aligned size).1 u_ref
    rw [hrun_ref] at hed hmd; dsimp only [finSt] at hed hmd
    have hnd : newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref) = d := by
      rw [hrun_ref]; exact newEvents_of hed
    refine ⟨hsync, hnev_eq, by rw [hnev_eq, hnd]; exact hmd, ?_, by rw [hnev_eq]; exact httw⟩
    intro e he a ht; rw [hnev_eq] at he; exact absurd ht (hnocls e he a)
  rcases hpost with ⟨hflt, hregs_ref, hmem_ref, evs, hev_ref, hma_nil⟩ | ⟨alt, halt, hAg, hregs_ref, hmem_upd, evs, hev_ref, hmemEv⟩
  · have hnev_ref : newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref) = evs := by
      rw [hrun_ref]; exact newEvents_of hev_ref
    have huncls : UnclassifiedReads (newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref)) := by
      rw [hnev_ref]; intro pa n va' kd tag he
      have hmem := memAccesses_memRead_nf he; rw [hma_nil] at hmem; cases hmem
    have hnocls : ∀ e ∈ newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref), ∀ a, ¬ Touches armCls e a := by
      rw [hnev_ref]; intro e he a ht
      cases e with
      | memRead pa n va' kd tag => have := memAccesses_memRead_nf he; rw [hma_nil] at this; cases this
      | memWrite pa n va' kd v tag => have := memAccesses_memWrite_nf he; rw [hma_nil] at this; cases this
      | _ => simp [Touches] at ht
    have httw : TTWWritesInWalk u_ref (newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref)) := by
      rw [hnev_ref]; intro e he
      cases e with
      | memWrite pa n va' kd v tag => have := memAccesses_memWrite_nf he; rw [hma_nil] at this; cases this
      | _ => trivial
    obtain ⟨hsync, hnev_eq, hm_rep, hcls, httw'⟩ := hsync_from huncls hnocls httw
    exact ⟨ad, t_ref, hrun_ref, hsync, hnev_eq, hm_rep, hcls, httw', Or.inl ⟨hflt, hregs_ref, hmem_ref⟩⟩
  · have hnev_ref : newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref) = evs := by
      rw [hrun_ref]; exact newEvents_of hev_ref
    have hnoGIC_read : ∀ pa n va' kd tag,
        Sail.ConcurrencyInterfaceV1.Event.memRead pa n va' kd tag ∈ evs →
        pa >>> 16 ≠ GIC_BASE.toNat := by
      intro pa n va' kd tag he
      have hmem := memAccesses_memRead_nf he
      rw [hmemEv] at hmem; unfold accessesOf at hmem; rw [List.mem_append] at hmem
      rcases hmem with hwalk | hupd'
      · rw [List.mem_map] at hwalk; obtain ⟨a, ha, heq⟩ := hwalk
        simp only [Prod.mk.injEq] at heq; rw [← heq.2.1]
        have hvo : c.vaOutOfRange (accessOf acc aligned) va = c.vaOutOfRange (accessOf acc true) va := by
          unfold Cfg.vaOutOfRange Cfg.addrTop accessOf; rfl
        have ha' : a ∈ (translate c (memOf u_ref) (accessOf acc true) va).reads := by
          have hreq : (translate c (memOf u_ref) (accessOf acc true) va).reads = (translate c (memOf u_ref) (accessOf acc aligned) va).reads := by
            unfold translate; rw [← hvo]; split
            · rfl
            · generalize c.walkFrom (memOf u_ref) va 4 c.startLevel c.tableBase0 {} = w; rcases w with ⟨reads, res⟩; cases res <;> rfl
          rw [hreq]; exact ha
        exact (I.descMem a ha' 0 (by decide)).2.1
      · cases hu : alt.update with
        | none => rw [hu] at hupd'; simp at hupd'
        | some lu =>
          rw [hu] at hupd'
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hupd'
          rcases hupd' with ⟨_, rfl, _⟩ | ⟨hf, _, _⟩
          · exact (I.descMem lu.addr (reads_eq_of_update_nf halt hu) 0 (by decide)).2.1
          · cases hf
    have hnoGIC_write : ∀ pa n va' kd v tag,
        Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va' kd v tag ∈ evs →
        pa >>> 16 ≠ GIC_BASE.toNat := by
      intro pa n va' kd v tag he
      have hmem := memAccesses_memWrite_nf he
      rw [hmemEv] at hmem; unfold accessesOf at hmem; rw [List.mem_append] at hmem
      rcases hmem with hwalk | hupd'
      · rw [List.mem_map] at hwalk; obtain ⟨_, _, heq⟩ := hwalk; simp only [Prod.mk.injEq] at heq; cases heq.1
      · cases hu : alt.update with
        | none => rw [hu] at hupd'; simp at hupd'
        | some lu =>
          rw [hu] at hupd'
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hupd'
          rcases hupd' with ⟨hf, _, _⟩ | ⟨_, rfl, _⟩
          · cases hf
          · exact (I.descMem lu.addr (reads_eq_of_update_nf halt hu) 0 (by decide)).2.1
    have huncls : UnclassifiedReads (newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref)) := by
      rw [hnev_ref]; intro pa n va' kd tag he
      have h1 := hug _ (by rw [hnev_ref]; exact he)
      have hng := hnoGIC_read pa n va' kd tag he
      simp [unclsOrGICb, hng] at h1; simp [h1]
    have hnocls : ∀ e ∈ newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref), ∀ a, ¬ Touches armCls e a := by
      rw [hnev_ref]; intro e he a ht
      cases e with
      | memRead pa n va' kd tag =>
        have h1 := hug _ (by rw [hnev_ref]; exact he)
        have hng := hnoGIC_read pa n va' kd tag he
        simp [unclsOrGICb, hng] at h1; simp [Touches, h1] at ht
      | memWrite pa n va' kd v tag =>
        have h1 := hug _ (by rw [hnev_ref]; exact he)
        have hng := hnoGIC_write pa n va' kd v tag he
        simp [unclsOrGICb, hng] at h1; simp [Touches, h1] at ht
      | _ => simp [Touches] at ht
    have httw : TTWWritesInWalk u_ref (newEvents u_ref (AArch64_TranslateAddress va acc aligned size u_ref)) := by
      rw [hnev_ref]; intro e he
      cases e with
      | memWrite pa n va' kd v tag =>
        cases kd with
        | AK_ttw _ =>
          cases v with
          | none => trivial
          | some val =>
            intro a hlo hhi
            have hmem := memAccesses_memWrite_nf he
            rw [hmemEv] at hmem; unfold accessesOf at hmem; rw [List.mem_append] at hmem
            rcases hmem with hwalk | hupd'
            · rw [List.mem_map] at hwalk; obtain ⟨_, _, heq⟩ := hwalk; simp only [Prod.mk.injEq] at heq; cases heq.1
            · cases hu : alt.update with
              | none => rw [hu] at hupd'; simp at hupd'
              | some lu =>
                rw [hu] at hupd'
                simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hupd'
                rcases hupd' with ⟨hf, _, _⟩ | ⟨_, rfl, rfl⟩
                · cases hf
                · exact ⟨va, c, lu.addr, I.cfg, reads_eq_data_of_update_nf halt hu, hlo, hhi⟩
        | _ => trivial
      | _ => trivial
    obtain ⟨hsync, hnev_eq, hm_rep, hcls, httw'⟩ := hsync_from huncls hnocls httw
    exact ⟨ad, t_ref, hrun_ref, hsync, hnev_eq, hm_rep, hcls, httw',
      Or.inr ⟨alt, halt, hAg, hregs_ref, hmem_upd⟩⟩

/-- `AArch64_TranslateAddress` satisfies `Orig OEL0 OEL0` for `accInScopeNFB` (including SVE NF/FF). -/
theorem orig_translateAddress_nf (hNF : SupplySveNfTranslate) (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (size : Int) (hacc : accInScopeNFB acc = true) :
    Orig OEL0 OEL0 (AArch64_TranslateAddress va acc aligned size) := by
  obtain ⟨hel, hns, hk, hplain⟩ := accInScopeNF_of_b hacc
  refine ⟨(translateAddress_sideSync va acc aligned size).1, fun s m_ref u hu hside => ?_⟩
  obtain ⟨hctrl, hdis, hregs, hinv⟩ := hu
  obtain ⟨c, hc⟩ := hctrl.cfgAll va
  have I := inScopeV2NF_of_oel0 ⟨hctrl, hdis, hregs, hinv⟩ hc hel hns hk hplain
  obtain ⟨ad, t_ref, hrun_ref, hsync, hnev_eq, hm_replay, hcls, httw, hres⟩ :=
    translateAddress_nf_side_origins hNF (s := s) I hside
  have hcfg_same : ∀ x, cfgAt {u with mem := m_ref} x = cfgAt s x :=
    hctrl.cfgSame {u with mem := m_ref} hregs
  have httw_s : TTWWritesInWalk s (newEvents u (AArch64_TranslateAddress va acc aligned size u)) :=
    ttwWritesInWalk_of_takenMem hinv hcfg_same httw
  have hregs_inv : OriginRegsEq s.regs t_ref.regs ∧ TakenMem s t_ref.mem := by
    rcases hres with ⟨_, hr, hm⟩ | ⟨alt, halt, _, hra, hm_upd⟩
    · exact ⟨originRegsEq_of_regs hr hregs, by rw [hm]; exact hinv⟩
    · exact ⟨originRegsEq_of_regsAfter hregs hra,
        by rw [hm_upd]; exact takenMem_applyUpdate hinv hc halt (fun x c' hc' => hctrl.cfgUniform x va c' c hc' hc)⟩
  refine ⟨⟨hcls, httw_s⟩, ?_, ?_⟩
  · intro a t ht
    rw [hsync] at ht; dsimp only [withMem] at ht; simp only [EStateM.Result.ok.injEq] at ht
    rcases ht with ⟨rfl, rfl⟩
    rw [← hm_replay]
    exact ⟨hctrl, hdis, hregs_inv.1, hregs_inv.2⟩
  · intro _
    rw [hsync]; dsimp only [withMem, finSt]
    exact oel0_idle ⟨hctrl, hdis, hregs_inv.1, hregs_inv.2⟩

/-- `sail_mem_read` with `armCls req.access_kind = none` (e.g. `IFETCH`) is unconditionally `Orig OEL0 OEL0`. -/
theorem orig_memRead_uncls {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak)
    (hcls_none : armCls req.access_kind = none) :
    Orig OEL0 OEL0 (PreSail.sail_mem_read req : M _) := by
  refine ⟨mr_memRead req, fun s m u ho _ => ?_⟩
  let ev : Sail.ConcurrencyInterfaceV1.Event :=
    .memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag
  let x1 : St := {u with events := u.events.push ev}
  have unf : (PreSail.sail_mem_read req : M _) u =
      ((PreSail.logEvent ev : M Unit) >>= fun _ =>
        (PreSail.readBytes (ue := ArmFull.exception) n req.pa.toNat : M _) >>=
          fun v => pure (.Ok v)) u := rfl
  have hnev : newEvents u ((PreSail.sail_mem_read req : M _) u) = [ev] := by
    obtain ⟨d, e, _⟩ := mr_memRead req u
    rw [newEvents_of e]
    rw [unf, bind_ok (rfl : (PreSail.logEvent ev : M Unit) u = .ok () x1)] at e
    rcases PreSail.readBytes_state (ue := ArmFull.exception) n req.pa.toNat x1 with
      ⟨v, hv⟩ | ⟨er, herr⟩
    · rw [bind_ok hv] at e; have : x1.events.toList = u.events.toList ++ d := e; simpa [x1] using this.symm
    · rw [bind_err herr] at e; have : x1.events.toList = u.events.toList ++ d := e; simpa [x1] using this.symm
  have hregs : (finSt ((PreSail.sail_mem_read req : M _) u)).regs = u.regs := by
    rw [unf, bind_ok (rfl : (PreSail.logEvent ev : M Unit) u = .ok () x1)]
    rcases PreSail.readBytes_state (ue := ArmFull.exception) n req.pa.toNat x1 with
      ⟨v, hv⟩ | ⟨er, herr⟩
    · rw [bind_ok hv]; rfl
    · rw [bind_err herr]; rfl
  rw [hnev]
  refine ⟨⟨?_, ?_⟩, ?_, fun hid => by rw [hregs]; exact hid⟩
  · intro x hx a ht
    rcases List.mem_singleton.mp hx with rfl
    simp [ev, Touches, hcls_none] at ht
  · intro e he; rcases List.mem_singleton.mp he with rfl; trivial
  · intro a t ht
    have htr : t.regs = u.regs := by have := hregs; rw [ht] at this; exact this
    exact ors_EE s m u t ho htr

/-- `PhysMemRead` with `AccessType_IFETCH` (`armCls (.AK_ifetch _) = none`) is unconditionally `Orig OEL0 OEL0`. -/
theorem orig_physMemRead_ifetch (origReadGIC : ∀ off, Orig OEL0 OEL0 (__ReadGIC off))
    (desc : AddressDescriptor) (size : Nat) (accdesc : AccessDescriptor)
    (ti : Option TranslationInfo) (hif : accdesc.acctype = .AccessType_IFETCH) :
    Orig OEL0 OEL0 (PhysMemRead desc size accdesc ti) := by
  unfold PhysMemRead
  dsimp only
  split
  · refine orig_bind OEL0 _ _ (origReadGIC _) (fun _ => orig_pure _ ors_EE)
  · split
    · exact orig_pure _ ors_EE
    · refine orig_bind OEL0 _ _ (orig_memRead_uncls _ ?_) (fun _ => orig_pure _ ors_EE)
      change armCls (AccessDescriptor_to_Access_kind accdesc) = none
      unfold AccessDescriptor_to_Access_kind; rw [hif]; rfl

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
