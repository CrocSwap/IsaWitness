/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.Tail
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.Tail
public import IsaWitness.ModelIface.Arch.Translate.Internal.Loop.StageTail
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Perms
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.Disch

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

-- CORE: compose the exact post-walk continuation with the walk invariants,
-- including the cache overrides and output descriptor relation.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

theorem oaSpace (va : BitVec 64) (w : S1TTWParams) (ws : TTWState) :
    OkAll (StageOA va w.d128 w.tgx ws) (fun oa => oa.paspace = ws.baseaddress.paspace) := by
  unfold StageOA
  repeat (refine OkAll.bind (fun _ => ?_))
  exact OkAll.pure rfl

theorem noFault_run (s : State) :
    Runs (NoFault ()) s (fun f t => Frame s t ∧ f.statuscode = Fault.Fault_None) := by
  unfold NoFault
  refine Runs.bind (Runs.frameOk (by unfold undefined_FaultRecord; frame2_tac) fun _ t1 h1 => ?_)
  refine Runs.bind (Runs.frameOk (by unfold __UNKNOWN_AccessDescriptor; frame2_tac) fun _ t2 h2 =>
      ?_)
  refine Runs.bind (Runs.frameOk (by unfold GPCNoFault undefined_GPCFRecord; frame2_tac) fun _ t3
      h3 => ?_)
  exact Runs.pure ⟨h1.trans (h2.trans h3), rfl⟩

theorem createAddress_run (va : BitVec 64) (pa : FullAddress) (attrs : MemoryAttributes) (s : State)
    :
    Runs (CreateAddressDescriptor va pa attrs) s (fun ad t =>
      Frame s t ∧ ad.vaddress = va ∧ ad.paddress = pa ∧
      ad.memattrs = attrs ∧ ad.fault.statuscode = Fault.Fault_None) := by
  unfold CreateAddressDescriptor
  refine Runs.bind (Runs.frameOk (by unfold undefined_AddressDescriptor; frame2_tac) fun _ t h =>
      ?_)
  refine Runs.bind (Runs.mono (noFault_run t) fun _ _ hf => ?_)
  exact Runs.pure ⟨h.trans hf.1, rfl, rfl, rfl, hf.2⟩

theorem outputMecid_nonSecure (w : S1TTWParams) (regime : Regime) (va : BitVec 64)
    (desc : BitVec 128) (s : State) :
    AArch64_S1OutputMECID w regime (AArch64_GetVARange va) PASpace.PAS_NonSecure desc s =
      .ok DEFAULT_MECID s := by
  unfold AArch64_S1OutputMECID
  cases h : w.emec <;> try rfl
  split <;> rfl

theorem normalNC_run (s : State) :
    Runs (NormalNCMemAttr ()) s (fun m t => Frame s t ∧
      m.memtype = MemType.MemType_Normal ∧ m.shareability = Shareability.Shareability_OSH ∧
      m.tags = MemTagType.MemTag_Untagged ∧ m.notagaccess = false ∧
      m.inner.attrs = MemAttr_NC ∧ m.outer.attrs = MemAttr_NC) := by
  unfold NormalNCMemAttr
  refine Runs.bind (Runs.frameOk (by unfold undefined_MemAttrHints; frame2_tac) fun _ t1 h1 => ?_)
  refine Runs.bind (Runs.frameOk (by unfold undefined_MemoryAttributes; frame2_tac) fun _ t2 h2 =>
      ?_)
  exact Runs.pure ⟨h1.trans h2, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mairByte_for_leaf (c : Cfg) (a : Access) (d : BitVec 64) :
    let i := field d.toNat 4 2
    i < 8 ∧ (c.attrs a d.toNat).mairByte = mairByte c.mair i := by
  dsimp only
  constructor
  · exact Nat.mod_lt _ (by decide)
  · unfold Cfg.attrs mairByte
    simp only [field]
    rw [show 8 * (d.toNat >>> 2 % 8) + 7 + 1 - 8 * (d.toNat >>> 2 % 8) = 8 by omega]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]

theorem readAttrs {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (H : L4Hyp s s0 va c wp0 w) (a : Access) (d : BitVec 64) :
    let a := c.attrs a d.toNat
    ∃ m, runVal (S1DecodeMemAttrs a.mairByte (BitVec.ofNat 2 a.sh) true wp0) s = some m ∧
      maRel a.mairByte (BitVec.ofNat 2 a.sh) m := by
  dsimp only
  obtain ⟨hi, hb⟩ := mairByte_for_leaf c a d
  rw [hb, H.facts.mairEq]
  have zero := H.facts.zero
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at zero
  have disch0 := (disch_ok _ H.facts.v1 va).runVal H.facts.wpRun zero.1
  have root : L4Hyp s s0 va c wp0 wp0 := ⟨H.facts, H.regs, rfl, disch0, H.exec⟩
  obtain ⟨m, t, run, _, rel⟩ :=
    decOk root (field d.toNat 4 2) hi (BitVec.ofNat 2 (c.attrs a d.toNat).sh) s H.regs
  exact ⟨m, by simp only [runVal, run], rel⟩

omit hMF in
def tailAttrsRel (a : Attrs) (raw m : MemoryAttributes) : Prop :=
  m.xs = raw.xs ∧
  if a.forceNC then
    m.memtype = MemType.MemType_Normal ∧ m.shareability = Shareability.Shareability_OSH ∧
    m.tags = MemTagType.MemTag_Untagged ∧ m.notagaccess = false
  else
    m.memtype = raw.memtype ∧ m.tags = raw.tags ∧ m.notagaccess = raw.notagaccess ∧
    m.shareability = EffectiveShareability raw ∧
    (raw.memtype = MemType.MemType_Device → m.device = raw.device)

theorem agreeAttrs {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (H : L4Hyp s s0 va c wp0 w) (a : Access) (d : BitVec 64)
    (raw m : MemoryAttributes)
    (rawOK : let v := c.attrs a d.toNat; maRel v.mairByte (BitVec.ofNat 2 v.sh) raw)
    (post : tailAttrsRel (c.attrs a d.toNat) raw m) :
    AttrsAgree s va c (c.attrs a d.toNat) m := by
  obtain ⟨seen, obs, admitted⟩ := readAttrs H a d
  obtain ⟨ty, xs, tags, na, dev, sh⟩ := maRel_agree rawOK admitted
  refine ⟨wp0, seen, H.facts.wpRun, obs, post.1.trans xs, ?_⟩
  have hp := post.2
  by_cases force : (c.attrs a d.toNat).forceNC = true
  · simpa only [force, ite_true] using hp
  · simp only [force] at hp ⊢
    obtain ⟨mTy, mTags, mNa, mSh, mDev⟩ := hp
    refine ⟨mTy.trans ty, mTags.trans tags, mNa.trans na, ?_, ?_⟩
    · intro known
      apply mSh.trans
      apply sh
      rcases known with hs | hdev | hnc
      · apply Or.inl
        intro eq
        have below : (c.attrs a d.toNat).sh < 4 := Nat.mod_lt _ (by decide)
        have eqNat := congrArg BitVec.toNat eq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt below] at eqNat
        exact hs eqNat
      · exact Or.inr (Or.inl hdev)
      · exact Or.inr (Or.inr hnc)
    · intro hh
      exact (mDev (ty.trans hh)).trans (dev hh)

theorem icache_det (r : Regime) (s0 : State) (scope : isV1Regime r = true) :
    DetH (AArch64_S1ICacheEnabled r) (AArch64_S1ICacheEnabled r) s0 Eq := by
  cases r <;> simp only [isV1Regime, Bool.false_eq_true] at scope <;>
    (unfold AArch64_S1ICacheEnabled; det_tac)

theorem liftEvalTo {α ε : Type} {m : SailM α} {s s0 : State} {a : α}
    (h : EvalTo m s0 a) (hs : s.regs = s0.regs)
    {P : α → State → Prop} {F : ε → State → Prop}
    (next : ∀ t, Frame s t → P a t) : RunsE (liftM m : SailME ε α) s P F := by
  obtain ⟨u, run, frame⟩ := h s hs
  exact RunsE.lift ⟨a, u, run, next u frame⟩

theorem fetchNC_runs {ε : Type} (r : Regime) (acc : AccessDescriptor)
    (m : MemoryAttributes) (s s0 : State) (hs : s.regs = s0.regs) (enabled : Bool)
    (ic : EvalTo (AArch64_S1ICacheEnabled r) s0 enabled) :
    RunsE (if acc.acctype == AccessType.AccessType_IFETCH then
      if m.memtype == MemType.MemType_Device then pure true
      else do let on ← liftM (AArch64_S1ICacheEnabled r); pure (!on)
      else (pure false : SailME ε Bool)) s
      (fun b t => Frame s t ∧
        b = ((acc.acctype == AccessType.AccessType_IFETCH) &&
          ((m.memtype == MemType.MemType_Device) || !enabled))) (fun _ _ => False) := by
  refine RunsE.ite ?_ ?_
  · intro fetch
    refine RunsE.ite ?_ ?_
    · intro dev
      exact RunsE.pure ⟨Frame.refl _, by simp [fetch, dev]⟩
    · intro dev
      have h : (m.memtype == MemType.MemType_Device) = false := Bool.eq_false_iff.mpr dev
      refine RunsE.bind (liftEvalTo ic hs fun t frame => ?_)
      exact RunsE.pure ⟨frame, by simp [fetch, h]⟩
  · intro fetch
    have h : (acc.acctype == AccessType.AccessType_IFETCH) = false := Bool.eq_false_iff.mpr fetch
    exact RunsE.pure ⟨Frame.refl _, by simp [h]⟩

theorem dataNC_runs {ε : Type} (r : Regime) (acc : AccessDescriptor)
    (m : MemoryAttributes) (s s0 : State) (hs : s.regs = s0.regs) (enabled : Bool)
    (dc : EvalTo (AArch64_S1DCacheEnabled r) s0 enabled) :
    RunsE (do
      let disabled ← if acc.acctype != AccessType.AccessType_IFETCH then
        (do let on ← liftM (AArch64_S1DCacheEnabled r); pure (!on))
        else pure false
      pure (disabled && (m.memtype == MemType.MemType_Normal)) : SailME ε Bool) s
      (fun b t => Frame s t ∧
        b = ((acc.acctype != AccessType.AccessType_IFETCH) && !enabled &&
          (m.memtype == MemType.MemType_Normal))) (fun _ _ => False) := by
  by_cases notFetch : (acc.acctype != AccessType.AccessType_IFETCH) = true
  · simp only [notFetch, ite_true, Bool.true_and]
    refine RunsE.bind (RunsE.bind (liftEvalTo dc hs fun t frame => RunsE.pure ?_))
    exact RunsE.pure ⟨frame, rfl⟩
  · have h : (acc.acctype != AccessType.AccessType_IFETCH) = false := Bool.eq_false_iff.mpr notFetch
    simp only [h, Bool.false_and, Bool.false_eq_true, ite_false]
    exact RunsE.bind (RunsE.pure (RunsE.pure ⟨Frame.refl s, rfl⟩))

omit hMF in
def cachePrepared (a : Attrs) (raw m : MemoryAttributes) : Prop :=
  if a.forceNC then
    m.xs = raw.xs ∧ m.memtype = MemType.MemType_Normal ∧
    m.tags = MemTagType.MemTag_Untagged ∧ m.notagaccess = false ∧
    m.inner.attrs = MemAttr_NC ∧ m.outer.attrs = MemAttr_NC
  else m = raw

theorem cachePrepared_final {a : Attrs} {raw m : MemoryAttributes} (h : cachePrepared a raw m) :
    tailAttrsRel a raw {m with shareability := EffectiveShareability m} := by
  unfold cachePrepared at h
  unfold tailAttrsRel
  by_cases force : a.forceNC = true
  · simp only [force, ite_true] at h ⊢
    obtain ⟨xs, ty, tags, na, i, o⟩ := h
    exact ⟨xs, ty, by simp [EffectiveShareability, i, o], tags, na⟩
  · simp only [force] at h ⊢
    subst m
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem forceNC_cases (c : Cfg) (a : Access) (d : BitVec 64) :
    let attrs := c.attrs a d.toNat
    attrs.forceNC = ((a.fetch && (attrs.device || !c.icache)) ||
      (!a.fetch && !attrs.device && !c.dcache)) := by
  unfold Cfg.attrs Attrs.device
  cases a.fetch <;> simp

theorem normal_iff_not_device (m : MemType) :
    (m == MemType.MemType_Normal) = !(m == MemType.MemType_Device) := by cases m <;> rfl

theorem tailEL2_off {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (H : L4Hyp s s0 va c wp0 w) {ε : Type} (on : SailME ε Bool) (t : State) (ht : t.regs = s0.regs)
        :
    RunsE (if c.regime == Regime.Regime_EL10 then
      (do let b ← liftM (EL2Enabled ()); if b then on else pure false)
      else pure false) t (fun b u => Frame t u ∧ b = false) (fun _ _ => False) := by
  refine RunsE.ite ?_ (fun _ => RunsE.pure ⟨Frame.refl _, rfl⟩)
  intro r
  obtain ⟨e, he, off⟩ := H.facts.el2
  have compare : (c.regime == Regime.Regime_EL10) = isEL10 c.regime := by cases c.regime <;> rfl
  rw [compare] at r
  have eq : e = false := by simpa [r] using off
  refine RunsE.bind (liftEvalTo (EvalTo.ofDetH (el2Enabled_det s0) (eq ▸ he) H.regs) ht fun _
      frame => ?_)
  simp only [Bool.false_eq_true, ite_false]
  exact RunsE.pure ⟨frame, rfl⟩

theorem tailTagChoice {ε : Type} (raw : MemoryAttributes) (s : State) :
    RunsE (do
      let enabled ← liftM (HaveMTE2Ext ())
      let tagged ← pure (enabled && raw.tags == MemTagType.MemTag_AllocationTagged)
      if tagged then
        let choice ← liftM (ConstrainUnpredictableBool Unpredictable.Unpredictable_S1CTAGGED)
        pure (!choice)
      else pure false : SailME ε Bool) s (fun _ t => Frame s t) (fun _ _ => False) := by
  have feat : FrameOk (HaveMTE2Ext ()) := by
    intro t
    refine ⟨featureAt t.regs .FEAT_MTE2, t, ?_, Frame.refl t⟩
    rw [HaveMTE2Ext, feature_run]
  refine RunsE.bind (RunsE.liftFrame feat fun _ _ frame => ?_)
  refine RunsE.bind (RunsE.pure ?_)
  refine RunsE.ite ?_ (fun _ => RunsE.pure frame)
  intro _
  exact RunsE.bind (RunsE.liftFrame (by unfold ConstrainUnpredictableBool; frame2_tac)
    fun _ _ f => RunsE.pure (frame.trans f))

theorem flaggedFault (f : FaultRecord) :
    (f.statuscode != Fault.Fault_None) = false ↔ f.statuscode = Fault.Fault_None := by
  constructor
  · intro eq
    cases h : f.statuscode <;> rw [h] at eq <;> first | rfl | contradiction
  · intro h
    rw [h]
    rfl

theorem s1Tail_ok : StS1Tail := by
  intro s s0 va c wp0 w H acc scope aligned L d ws da ipa descriptor f memDesc newDesc a64 aligned2
      leaf t ht
  let a := accessOf acc aligned
  let attrs := c.attrs a d.toNat
  have tlb : ArmFull.readReg Register.__tlb_enabled t = .ok false t := by
    have localOff : Register.__tlb_enabled.get t.regs = false := by
        rw [ht, ← H.regs]; exact H.facts.tlb
    change EStateM.Result.ok (Register.__tlb_enabled.get t.regs) t = _
    rw [localOff]
  unfold IsaWitness.Std.Translate.Loop.StageLoopBodies.s1Tail
  dsimp only
  refine RunsE.bind (RunsE.bind (RunsE.lift ⟨false, t, tlb, ?_⟩))
  refine RunsE.bind (RunsE.pure ?_)
  refine RunsE.pure ?_
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, pure_bind]
  refine RunsE.ite ?_ ?_
  · intro bad
    refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun adr u frame => RunsE.pure ⟨frame, rfl, ?_⟩)
    intro clean
    rw [clean] at bad
    cases bad
  · intro clean
    have hf : f.statuscode = Fault.Fault_None := flaggedFault f |>.mp (Bool.eq_false_iff.mpr clean)
    obtain ⟨legal, level, base, space, contiguous, raw⟩ := leaf hf
    have useOA : RegsRuns (StageOA va w.d128 w.tgx ws) s0
        (fun pa => pa.address.toNat = c.outputAddr L (c.leafBase L d.toNat) d.toNat va ∧
          pa.paspace = PASpace.PAS_NonSecure) := by
      intro st hs
      have hoa := oa_ok s s0 va c wp0 w H L d ws legal level base contiguous
      obtain ⟨out, u, run, frame, outAddr⟩ := hoa st hs
      have runW : StageOA va w.d128 w.tgx ws st = .ok out u := by
        rwa [H.zero.1]
      exact ⟨out, u, runW, frame, outAddr, ((oaSpace va w ws) st out u runW).trans space⟩
    refine RunsE.bind (RunsE.lift (Runs.regsRuns useOA ht fun oa u fo ⟨address, pas⟩ => ?_))
    refine RunsE.bind (RunsE.bind (RunsE.liftFrame (by frame2_tac) fun _ _ fl => ?_))
    refine RunsE.liftFrame (by unfold undefined_MemoryAttributes; frame2_tac) fun _ v fm => ?_
    have start := fo.trans (fl.trans fm)
    have ht' := start.1.trans ht
    have ic := EvalTo.ofDetH (icache_det c.regime s0 H.facts.v1) H.facts.ic H.regs
    have dc := EvalTo.ofDetH (dcache_det c.regime s0 H.facts.v1) H.facts.dc H.regs
    have device : (ws.memattrs.memtype == MemType.MemType_Device) = attrs.device := maRel_device raw
    have normal : (ws.memattrs.memtype == MemType.MemType_Normal) = !attrs.device := by
      rw [normal_iff_not_device, device]
    have force := forceNC_cases c a d
    let fetchNC := a.fetch && (attrs.device || !c.icache)
    let dataNC := !a.fetch && !attrs.device && !c.dcache
    have forceSplit : attrs.forceNC = (fetchNC || dataNC) := force
    refine RunsE.bind (RunsE.mono (fetchNC_runs c.regime acc ws.memattrs v s0 ht' c.icache ic)
      (fun b m hm => ?_) (fun _ _ h => h))
    obtain ⟨ff, bf⟩ := hm
    have eqFetch : b = fetchNC := by rw [bf, device]; rfl
    refine RunsE.bind (RunsE.mono (P := fun m u => Frame v u ∧ cachePrepared attrs ws.memattrs m)
      ?_ ?_ (fun _ _ h => h))
    · apply RunsE.ite
      · intro fetch
        have forceOn : attrs.forceNC = true := by rw [forceSplit, ← eqFetch, fetch, Bool.true_or]
        refine RunsE.bind (RunsE.lift (Runs.mono (normalNC_run m) fun _ _ hn => ?_))
        refine RunsE.pure ⟨ff.trans hn.1, ?_⟩
        simp only [cachePrepared, forceOn, ite_true]
        exact ⟨True.intro, hn.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1, hn.2.2.2.2.2.2⟩
      · intro fetch
        refine RunsE.bind (RunsE.mono (dataNC_runs c.regime acc ws.memattrs m s0 (ff.1.trans ht')
            c.dcache dc)
          (fun bb n hn => ?_) (fun _ _ h => h))
        obtain ⟨fd, bd⟩ := hn
        have eqData : bb = dataNC := by
          rw [bd, normal]
          change ((!a.fetch && !c.dcache && !attrs.device)) = _
          unfold dataNC
          ac_rfl
        refine RunsE.ite ?_ ?_
        · intro data
          have forceOn : attrs.forceNC = true := by rw [forceSplit, ← eqData, data, Bool.or_true]
          refine RunsE.bind (RunsE.lift (Runs.mono (normalNC_run n) fun nc z hc => ?_))
          have fNC := ff.trans (fd.trans hc.1)
          refine RunsE.bind (RunsE.mono (tailTagChoice ws.memattrs z) (fun choice finish ft => ?_)
            (fun _ _ h => h))
          refine RunsE.pure ⟨fNC.trans ft, ?_⟩
          simp only [cachePrepared, forceOn, ite_true]
          cases choice <;>
            exact ⟨rfl, hc.2.1, by first | exact hc.2.2.2.1 | rfl, hc.2.2.2.2.1,
              hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩
        · intro data
          have forceOff : attrs.forceNC = false := by
            rw [forceSplit, ← eqFetch, ← eqData, Bool.eq_false_iff.mpr fetch, Bool.eq_false_iff.mpr
                data]
            rfl
          exact RunsE.pure ⟨ff.trans fd, by simp [cachePrepared, forceOff]⟩
    · intro prepared u hp
      obtain ⟨preparedFrame, preparedOK⟩ := hp
      have stateFrame := start.trans preparedFrame
      refine RunsE.bind
        (RunsE.mono (tailEL2_off H _ u (stateFrame.1.trans ht)) (fun b z hb => ?_) (fun _ _ h => h))
      obtain ⟨el2Frame, eq⟩ := hb
      simp only [eq, Bool.false_eq_true, ite_false]
      have ls64 := scope.plain.2.2.2.1
      simp only [ls64, Bool.false_and, Bool.false_eq_true, ite_false]
      refine RunsE.bind (RunsE.pure ?_)
      let cooked := { prepared with shareability := EffectiveShareability prepared }
      refine RunsE.bind (RunsE.lift (Runs.mono (createAddress_run va oa cooked z) fun ad m had =>
          ?_))
      obtain ⟨adFrame, adVA, adPA, adAttrs, adFault⟩ := had
      refine RunsE.bind (RunsE.lift ⟨DEFAULT_MECID, m, ?_, ?_⟩)
      · simpa only [adPA, pas] using outputMecid_nonSecure w c.regime va descriptor m
      · apply RunsE.pure
        refine ⟨stateFrame.trans (el2Frame.trans adFrame), rfl, fun _ => ?_⟩
        refine ⟨adVA, adFault, ?_, ?_, ?_⟩
        · simpa only [adPA] using address
        · simpa only [adPA] using pas
        · simpa only [adAttrs] using agreeAttrs H a d ws.memattrs cooked raw (cachePrepared_final
            preparedOK)

end IsaWitness.Std.Translate.Proof
