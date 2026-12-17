"""Adds the A6 heap family (heapW: LineCert.Heap line_run_H, LineCert.HeapLdp hstep_of_ldp) to
ldstu.tpl.json. Run once per template change; the template is the generator's input."""
import json, sys
P = sys.argv[1]
t = json.load(open(P))
t["heapW"] = r'''
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.CycleKeepsUserSplitPL
  IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CodeFetchView
  IsaWitness.Release IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.CardCycle
  IsaWitness.Release.Export.CardNoRetry
open IsaWitness.Release.Export.D2049.LineCertS3 (s0 pc_s0 seeReset_s0 x0F site1 regs1 fin1 hout84
  quiet0 view0 va0 inv0 hav0 cyc0 cclF s4F pnsF)
open IsaWitness.Release.Export.LineCert (SiteH MemDep MemOnly)

/-- The heap slot: the low byte of word 0's LDP pair at `stK true` (VA `@VA@`). -/
abbrev slot : BitVec 64 := @VA@#64

/-- The heap predicate: the slot holds `@V@` in the EL0 read view (a concurrency `HoldsAt`
shape: memory-only, on the low-VA footprint `{slot}`). -/
abbrev heapH : Nat → State → Prop := fun _ s => Translate.el0ReadByte? s slot = some @V@#8

/-- The exit heap fact: the slot still holds `@V@` after the line. -/
abbrev heapFin : State → Prop := fun t => Translate.el0ReadByte? t slot = some @V@#8

/-- The footprint `{slot}`. -/
abbrev heapF : Nat → BitVec 64 → Prop := fun _ va => va = slot

/-- The line's site with read/descriptor separation (`HeapLdp.hstep_of_ldp`'s side condition). -/
abbrev siteR : Nat → State → Prop :=
  SiteH site1 (fun _ u => IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint u)

/-- The slot holds `@V@` at `stK true` (word 0's LDP view, `LineCertS3.view0`). -/
theorem heapH_s0 : heapH 0 s0 := by
  have h := (view0.2.1 0 (by decide))
  rw [va0, seeReset_s0] at h
  have e1 : slot = slot + BitVec.ofNat 64 0 := by decide
  have e2 : (pair16 (0 : BitVec 64) 0).extractLsb' (8 * 0) 8 = @V@#8 := by decide +kernel
  show Translate.el0ReadByte? s0 slot = some @V@#8
  rw [e1, h, e2]

theorem memOnly_heapH (k : Nat) : MemOnly (heapF k) (heapH k) :=
  fun _ _ hv h => by simp only [heapH] at h ⊢; rw [hv slot rfl, h]

theorem memDep_heapH (k : Nat) : MemDep (heapF k) (heapH k) :=
  fun s t hv _ h => memOnly_heapH k s t hv h

private theorem low_heapF (k : Nat) : ∀ va, heapF k va → va.getLsbD 55 = false := by
  rintro va rfl; decide

section ClosedH
attribute [local instance] missingSysValid modelFacts_ForArch modelFacts_Kit_Memory_Security
  arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Fetch_FetchWord
  step_S3ExecSet step_S3ExecChain step_S3MemHelpers arch_S3Fetch modelFacts_Add_PairReads
  arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
  arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
  arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_AFDB
  arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
  arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl s3V2Top_Facts s3V2Top_Leaves
  arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose
  arch_ArchFacts_Exception_RestoreComposeMono modelFacts_Model_EndOfDecode
  arch_ArchFacts_Debug_Off_Pmu step_UserEndFrame modelFacts_Model_LocFrame_Restore step_S3Undef
  arch_S3ProfileOff arch_S3Interrupt step_S3SyncEnd step_StepFacts

private theorem hav0R : FormAvoidsOkPL @scallPT userPcall
    IsaWitness.Release.Export.L6Retry.fullInventory rebuildAvoid
    (IsaWitness.Release.Export.LtbWitness.cardWord 0) :=
  IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop hav0

/-- `LineCertS3.hnr1`, restated here (private there). -/
private theorem hnr1L : ∀ k, k < 1 →
    NonRaiserWord (IsaWitness.Release.Export.LtbWitness.cardWord k) = true := by
  intro k hk; obtain rfl : k = 0 := by omega
  decide +kernel

/-- `LineCertS3.harm0`, restated here (private there). -/
private theorem harm0L {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ k, k < 1 → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I0 hI0)
        IsaWitness.Release.Export.L6Retry.fullInventory u c0 acc →
      LineCert.siteLdp (IsaWitness.Release.Export.LtbWitness.cardWord 0) x0F 0 0 u →
      IsaWitness.Release.Export.CardCycle.FormRunOkAt real
        IsaWitness.Release.Export.L6Retry.fullInventory u
        (IsaWitness.Release.Export.LtbWitness.cardWord k) := by
  intro k hk u c0 acc H hs
  obtain rfl : k = 0 := by omega
  exact LineCert.armLdp I0 hI0 _ s4F H _ (by decide +kernel) x0F
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) 0 0 hs

/-- `LineCertS3.last1`, restated here (private there). -/
private theorem last1L {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ s t, s.regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * (1 - 1)) →
      LineCert.Inv I0 hI0 (real := real) IsaWitness.Release.Export.L6Retry.fullInventory
        IsaWitness.Release.Export.LtbWitness.cardWord site1 regs1 (1 - 1) s →
      UserCycle real IsaWitness.Release.Export.L6Retry.fullInventory s t →
      t.regs._PC = 0x84#64 ∧ fin1 t := by
  intro s t hps hI hc
  obtain ⟨hp, hg⟩ := LineCert.ldpStep I0 hI0 _ _ site1 cclF s4F pnsF
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real) 0 x0F 0 0 s t
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide) (fun _ h => h) hI.2 hc
  refine ⟨by rw [hp, hps]; decide, ?_⟩
  show t.regs.gpr = _
  rw [hg, hI.1]
  rfl

/-- `LineCertS3.keep1`, restated here (private there). -/
private theorem keep1L {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ k u t, k < 1 → u.regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * k) →
      LineCert.Inv I0 hI0 (real := real) IsaWitness.Release.Export.L6Retry.fullInventory
        IsaWitness.Release.Export.LtbWitness.cardWord site1 regs1 k u →
      UserCycle real IsaWitness.Release.Export.L6Retry.fullInventory u t →
      QuietPend u.regs → QuietPend t.regs := by
  intro k u t hk _ hIu hc hq
  obtain rfl : k = 0 := by omega
  obtain ⟨c, acc, sF, B⟩ := LineCert.start_of_ready I0 hI0 _ _ site1 0 u hIu.2
  have hag := next_agree B
    (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop hav0) hc
  obtain ⟨c0, acc0, H, -⟩ := hIu.2
  have hc0 : ∃ c1, Translate.cfgAt (seeReset u) (seeReset u).regs._PC = some c1 := by
    rcases H.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;> exact ⟨c0, hs.cfg⟩
  obtain ⟨c1, hc1⟩ := hc0
  obtain ⟨-, hhcr, -⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree hc1 hag
  have hh : ArmFull.Register.HCR_EL2.get t.regs = ArmFull.Register.HCR_EL2.get u.regs := hhcr
  obtain ⟨hq1, hq2⟩ := hq
  refine ⟨?_, by rw [hh]; exact hq2⟩
  rcases IsaWitness.Release.Export.GicPendingMono.instrCycle_gicPendingMono hc with h | h
  · exact h
  · rw [h]; exact hq1

private theorem rdd0 : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s0) := by
  rw [seeReset_s0]; exact IsaWitness.Release.Export.LtbCt0Witness.readDescDisjoint_stK true

private theorem ivR {real : Type} [SailReal real] [SailReal.Laws real] (k : Nat) (s : State) :
    LineCert.Inv I0 hI0 (real := real) IsaWitness.Release.Export.L6Retry.fullInventory
      IsaWitness.Release.Export.LtbWitness.cardWord siteR regs1 k s →
    LineCert.Inv I0 hI0 (real := real) IsaWitness.Release.Export.L6Retry.fullInventory
      IsaWitness.Release.Export.LtbWitness.cardWord site1 regs1 k s :=
  fun ⟨r, ⟨c0, acc, h1, h2, h3, h4, h5, h6, ⟨h7, _⟩, h8⟩⟩ =>
    ⟨r, ⟨c0, acc, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

private theorem invR0 {real : Type} [SailReal real] [SailReal.Laws real] :
    LineCert.Inv I0 hI0 (real := real) IsaWitness.Release.Export.L6Retry.fullInventory
      IsaWitness.Release.Export.LtbWitness.cardWord siteR regs1 0 s0 :=
  let ⟨c0, acc, h1, h2, h3, h4, h5, h6, h7, h8⟩ := (inv0 (real := real)).2
  ⟨inv0.1, ⟨c0, acc, h1, h2, h3, h4, h5, h6, ⟨h7, rdd0⟩, h8⟩⟩

/-- The heap obligation at the last (LDP) word: `HeapLdp.hstep_of_ldp` at `siteR`. -/
private theorem hfinR {real : Type} [SailReal real] [SailReal.Laws real] :
    ∀ s t, s.regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * (1 - 1)) →
      LineCert.Inv I0 hI0 (real := real) IsaWitness.Release.Export.L6Retry.fullInventory
        IsaWitness.Release.Export.LtbWitness.cardWord siteR regs1 (1 - 1) s → heapH (1 - 1) s →
      UserCycle real IsaWitness.Release.Export.L6Retry.fullInventory s t → heapFin t :=
  fun s t _ hI hH hc => LineCert.hstep_of_ldp I0 hI0 _ _ siteR cclF s4F pnsF
    (IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0)
    (IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real) (memOnly_heapH 0)
    (low_heapF 0) 0 x0F 0 0 s t (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide) (fun _ h => h.1) (fun _ h => h.2)
    hav0R hI.2 hc hH

end ClosedH

section ClosedH2
attribute [local instance] missingSysValid

/-- **D2189 joint witness of `LineCert.line_run_H`**: LineCertS3's one-word LDP line at
`stK true`, with the slot `@VA@` holding `@V@` carried to the exit by `hstep_of_ldp`. -/
theorem w_line_run_H : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (IsaWitness.ModelIface.Arch.S3Interrupt.Facts ∧
      IsaWitness.ModelIface.Step.S3SyncEnd.Facts ∧
      ∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32) (Site : Nat → State → Prop)
        (Regs : Nat → Vector (BitVec 64) 31 → Prop),
      IsaWitness.ModelIface.Step.StepFacts ∧
      ∃ (n : Nat), 0 < n ∧
      ∃ (base ret : BitVec 64) (Fin : State → Prop), ¬ InLine base n ret ∧
      (∀ k, k < n → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
        S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc → Site k u →
        FormRunOkAt real inv u (words k)) ∧
      (∀ k, k < n → NonRaiserWord (words k) = true) ∧
      (∀ k : Nat, k + 1 < n →
        FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k)) ∧
      (∀ k : Nat, k + 1 < n → (words k).extractLsb' 12 20 ≠ eretTop) ∧
      (∀ (k : Nat) (s t : State), k + 1 < n →
        LineCert.Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
        ∃ e0 e1 e2 e3 : BitVec 8, CodeFetchView.codeWord e0 e1 e2 e3 = words (k + 1) ∧
          NextWordFacts inv (seeReset t) e0 e1 e2 e3) ∧
      (∀ (k : Nat) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
        k + 1 < n → LineCert.Inv I hI (real := real) inv words Site Regs k s →
        UserCycle real inv s t → Start real inv t c acc (words (k + 1)) sF →
        (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site (k + 1) (seeReset t)) ∧
      (∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) →
        LineCert.Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
        t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Regs (k + 1) t.regs.gpr) ∧
      (∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) →
        LineCert.Inv I hI (real := real) inv words Site Regs (n - 1) s →
        UserCycle real inv s t → t.regs._PC = ret ∧ Fin t) ∧
      (∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) →
        LineCert.Inv I hI (real := real) inv words Site Regs k u → UserCycle real inv u t →
        QuietPend u.regs → QuietPend t.regs) ∧
      ∃ (H : Nat → State → Prop) (HFin : State → Prop) (F : Nat → BitVec 64 → Prop),
      (∀ k, MemDep (F k) (H k)) ∧
      (∀ k s t, k + 1 < n → LineCert.Inv I hI (real := real) inv words Site Regs k s → H k s →
        UserCycle real inv s t → H (k + 1) t) ∧
      (∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) →
        LineCert.Inv I hI (real := real) inv words Site Regs (n - 1) s → H (n - 1) s →
        UserCycle real inv s t → HFin t) ∧
      ∃ (s : State), s.regs._PC = base ∧
        LineCert.Inv I hI (real := real) inv words Site Regs 0 s ∧ H 0 s ∧ QuietPend s.regs) :=
  fun {real} _ _ => ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
    ⟨arch_S3Interrupt, step_S3SyncEnd, IsaWitness.Release.Export.L6Retry.fullInventory,
      IsaWitness.Release.Export.LtbWitness.cardWord, siteR, regs1, step_StepFacts, 1,
      by decide, 0x80#64, 0x84#64, fin1, hout84,
      fun k hk u c0 acc H hs => harm0L k hk u c0 acc H hs.1, hnr1L,
      fun _ hk => absurd hk (by omega), fun _ hk => absurd hk (by omega),
      fun _ _ _ hk => absurd hk (by omega), fun _ _ _ _ _ _ hk => absurd hk (by omega),
      fun _ _ _ hk => absurd hk (by omega),
      fun s t hp hI hc => last1L s t hp (ivR _ s hI) hc,
      fun k u t hk hp hI hc hq => keep1L k u t hk hp (ivR k u hI) hc hq,
      heapH, heapFin, heapF, memDep_heapH, fun _ _ _ hk => absurd hk (by omega),
      hfinR (real := real), s0, pc_s0, invR0, heapH_s0, quiet0⟩⟩

/-- **D2189 joint witness of `LineCert.hstep_of_ldp`**: word 0's LDP at `stK true` and a user
cycle, with the memory-only slot predicate (`@VA@` holds `@V@`) on the low footprint `{slot}`. -/
theorem w_hstep_of_ldp : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (
      ∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32) (Site : Nat → State → Prop),
      IsaWitness.Std.ArchFacts.CfgAtControlLocal ∧ IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧
      IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.PrimNoSee ∧
      IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.CanonSeeClean
        (IsaWitness.Forms.Export.Inventory.canon I hI) ∧
      (∀ (f : Form) (W : FormWitness f), IsaWitness.Forms.Export.Inventory.canon I hI f = some W →
        ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe) ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts ∧
      IsaWitness.ModelIface.Step.StepFacts ∧ IsaWitness.ModelIface.Step.S3Undef.Facts ∧
      ∃ (F : BitVec 64 → Prop) (P : State → Prop), MemOnly F P ∧
        (∀ va, F va → va.getLsbD 55 = false) ∧
      ∃ (k : Nat) (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) (lo hi : BitVec 64)
        (s t : State),
        classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form ∧
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.encode x = words k ∧ x.sf = 1#1 ∧
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.ovLDP x = false ∧ x.Rn.toNat ≠ 31 ∧
        x.Rt.toNat ≠ 31 ∧ x.Rt2.toNat ≠ 31 ∧
        (∀ u, Site k u → LineCert.siteLdp (words k) x lo hi u) ∧
        (∀ u, Site k u → IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint u) ∧
        FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid (words k) ∧
        Ready I hI (real := real) inv words Site k (seeReset s) ∧ UserCycle real inv s t ∧
        P s) :=
  fun {real} _ _ =>
    let ⟨t, hc⟩ := cyc0 (real := real)
    ⟨_, _, I0, hI0, missingSysValid, modelFacts_ForArch, withS3Facts
      ⟨IsaWitness.Release.Export.L6Retry.fullInventory,
        IsaWitness.Release.Export.LtbWitness.cardWord, siteR, cclF, s4F, pnsF,
        IsaWitness.Release.Export.CanonDraws.canon_seeClean I0 hI0,
        IsaWitness.Release.Export.CanonDraws.canon_drawsSafe I0 hI0 real,
        (haveI := step_StepFacts; inferInstance), step_StepFacts, step_S3Undef,
        heapF 0, heapH 0, memOnly_heapH 0, low_heapF 0, 0, x0F, 0, 0, s0, t,
        by decide +kernel, by decide +kernel, by decide, by decide +kernel, by decide, by decide,
        by decide, fun _ h => h.1, fun _ h => h.2, hav0R, invR0.2, hc, heapH_s0⟩⟩

end ClosedH2
'''
json.dump(t, open(P, "w"), indent=0)
