/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3MemSet
public import IsaWitness.ModelIface.Step.Shims

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Mem
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Step.S3MemSet
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem bind_okS_ms {α β : Type} {m : SailM α} {k : α → SailM β} {s t : State} {a : α}
    (h : m s = .ok a t) : (m >>= k) s = k a t := by
  simp only [bind, EStateM.bind, h]

private theorem result_after_ok_ms {α β : Type} {m : SailM α} {k : α → SailM β} {s : State}
    {P : EStateM.Result (Sail.Error exception) State β → Prop} {Q : α → State → Prop}
    (h1 : Runs m s Q) (h2 : ∀ a t, Q a t → P (k a t)) : P ((m >>= k) s) := by
  obtain ⟨a, t, hm, hq⟩ := h1
  simp only [bind, EStateM.bind, hm]
  exact h2 a t hq

private theorem impdef_lse2_ms (t : State) :
    (__IMPDEF_boolean "FEAT_LSE2: access is atomic" : SailM Bool) t = .ok false t := by
  unfold __IMPDEF_boolean ImpDefBool
  simp
  rfl

private theorem storeBytes_isSome_ms {n : Nat} (m : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat)
    (v : BitVec (8 * n)) (a : Nat) (h : (m.get? a).isSome) :
    ((storeBytes m pa v).get? a).isSome := by
  have hfold : ∀ (ps : List (Nat × BitVec 8)) (m0 : Std.ExtHashMap Nat (BitVec 8)),
      (m0.get? a).isSome →
        ((ps.foldl (fun acc p => acc.insert p.1 p.2) m0).get? a).isSome := by
    intro ps
    induction ps with
    | nil => intro m0 hm0; exact hm0
    | cons p ps ih =>
      intro m0 hm0
      refine ih _ ?_
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      split
      · rfl
      · rwa [← Std.ExtHashMap.get?_eq_getElem?]
  exact hfold _ m h

private theorem not_mmio_to_gu {pa k : Nat} (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16)
    (hpa : pa + k ≤ 2 ^ 56) (hmm : isMMIO pa = false) :
    let ad_addr : BitVec 56 := BitVec.ofNat 56 pa
    ((k == 4) && (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad_addr 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false ∧
    (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad_addr 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
  unfold isMMIO at hmm
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hmm
  have hlt : pa < 2 ^ 56 := by omega
  have hGB : (Sail.BitVec.castWidth (m := 40)
      (ZeroExtend1 (m := 40) GIC_BASE)).toNat = GIC_BASE.toNat := by decide
  have hUB : (Sail.BitVec.castWidth (m := 40)
      (ZeroExtend1 (m := 40) UART_BASE)).toNat = UART_BASE.toNat := by decide
  have hG : (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb (BitVec.ofNat 56 pa) 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    slice_ne (BitVec.ofNat 56 pa) _ (by
      rw [hGB]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hmm.1)
  have hU : (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb (BitVec.ofNat 56 pa) 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false :=
    slice_ne (BitVec.ofNat 56 pa) _ (by
      rw [hUB]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hmm.2)
  exact ⟨by rw [hG, Bool.and_false], hU⟩

private theorem normalOrTaken_forIn_boundsFrom {β : Type} (first size : Nat)
    (body : Int → β → SailM (ForInStep β))
    (Inv : Nat → β → State → Prop) (Done : State → Prop)
    (hstep : ∀ (i : Nat), first ≤ i → i < first + size → ∀ b t, Inv i b t →
      (∃ b' t', body i b t = .ok (.yield b') t' ∧ Inv (i + 1) b' t') ∨
      (∃ tE, body i b t = .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE))
    (init : β) (s : State) (h0 : Inv first init s) {r : IntRange}
    (hr : r = RangeFold.boundsFrom first size) :
    (∃ b t, forIn (m := SailM) r init body s = .ok b t ∧ Inv (first + size) b t) ∨
    (∃ tE, forIn (m := SailM) r init body s = .error (.User (.Error_ExceptionTaken ())) tE ∧
      Done tE) := by
  subst hr
  have aux (remaining start : Nat) (hs : first ≤ start) (h : start + remaining = first + size)
      (b : β) (t : State)
      (modular : (↑start - (RangeFold.boundsFrom first size).start) %
        (RangeFold.boundsFrom first size).step = 0)
      (hI : Inv start b t) :
      (∃ b' t', IntRange.forIn'.loop (RangeFold.boundsFrom first size)
        (fun i _ b => body i b) b start modular t = .ok b' t' ∧ Inv (first + size) b' t') ∨
      (∃ tE, IntRange.forIn'.loop (RangeFold.boundsFrom first size)
        (fun i _ b => body i b) b start modular t =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) := by
    induction remaining generalizing start b t with
    | zero =>
      have outside : ¬ (start : Int) ∈ RangeFold.boundsFrom first size := by
        rw [RangeFold.mem_boundsFrom]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right outside]
      have atEnd : start = first + size := by omega
      subst atEnd; exact Or.inl ⟨b, t, rfl, hI⟩
    | succ k ih =>
      have mem : (start : Int) ∈ RangeFold.boundsFrom first size :=
        RangeFold.mem_boundsFrom.mpr ⟨by omega, by omega⟩
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
      rcases hstep start hs (by omega) b t hI with ⟨b', t', hok, hI'⟩ | ⟨tE, herr, hDone⟩
      · simp only [bind, EStateM.bind, hok]
        exact ih (start + 1) (by omega) (by omega) b' t' (by simp [RangeFold.boundsFrom]) hI'
      · simp only [bind, EStateM.bind, herr]
        exact Or.inr ⟨tE, rfl, hDone⟩
  exact aux size first (Nat.le_refl _) rfl init s (by simp [RangeFold.boundsFrom]) h0

private theorem normalOrTaken_forIn_then_pure (first size : Nat)
    (body : Int → Unit → SailM (ForInStep Unit)) (Inv Done : State → Prop)
    (hstep : ∀ (i : Nat), first ≤ i → i < first + size → ∀ t, Inv t →
      (∃ t', body i () t = .ok (.yield ()) t' ∧ Inv t') ∨
      (∃ tE, body i () t = .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE))
    (s : State) (h0 : Inv s) {r : IntRange} (hr : r = RangeFold.boundsFrom first size) :
    (∃ t, (forIn (m := SailM) r () body >>= fun _ => pure ()) s = .ok () t ∧ Inv t) ∨
    (∃ tE, (forIn (m := SailM) r () body >>= fun _ => pure ()) s =
      .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) := by
  rcases normalOrTaken_forIn_boundsFrom (Done := Done) first size body (fun _ _ t => Inv t)
      (fun i h1 h2 _ t hI => by
        rcases hstep i h1 h2 t hI with ⟨t', hok, hI'⟩ | ⟨tE, herr, hD⟩
        · exact Or.inl ⟨(), t', hok, hI'⟩
        · exact Or.inr ⟨tE, herr, hD⟩) () s h0 hr with
    ⟨⟨⟩, t, hok, hI⟩ | ⟨tE, herr, hD⟩
  · exact Or.inl ⟨t, by simp only [bind, EStateM.bind, hok]; rfl, hI⟩
  · exact Or.inr ⟨tE, by simp only [bind, EStateM.bind, herr], hD⟩

private theorem runs_forIn_bounds_ms {β : Type} (size : Nat)
    (body : Int → β → SailM (ForInStep β)) (Inv : Nat → β → State → Prop)
    (hstep : ∀ (i : Nat), i < size → ∀ b t, Inv i b t →
      Runs (body i b) t fun r t' => ∃ b', r = .yield b' ∧ Inv (i + 1) b' t')
    (init : β) (s : State) (h0 : Inv 0 init s) {r : IntRange}
    (hr : r = RangeFold.boundsFrom 0 size) :
    Runs (forIn (m := SailM) r init body) s (Inv size) := by
  have h := normalOrTaken_forIn_boundsFrom (Done := fun _ => False) 0 size body Inv
    (fun i _ hi b t hI => by
      obtain ⟨r, t', hok, b', rfl, hI'⟩ := hstep i (by omega) b t hI
      exact Or.inl ⟨b', t', hok, hI'⟩)
    init s h0 hr
  rcases h with ⟨b, t, hok, hI⟩ | ⟨_, _, hF⟩
  · exact ⟨b, t, hok, by simpa using hI⟩
  · exact hF.elim

private theorem unalignedFaults_frame {s u : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hRcw : acc.rcw = false) (hLs64 : acc.ls64 = false)
    (memory : MemPremises s) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hu : u.regs = s.regs) :
    Runs (AArch64_UnalignedAccessFaults acc va n) u (fun _ u' => Frame u u') := by
  have hDet : DetH (AlignmentEnforced ()) (AlignmentEnforced ()) s (fun x y => x = y) :=
    alignmentEnforced_det s scope.execEL0
  have hAl : Runs (AlignmentEnforced ()) u (fun b u' => b = false ∧ Frame u u') :=
    runs_of_runVal hDet memory.noAlignCheck hu fun u' fr => ⟨rfl, fr⟩
  have hGcs : (acc.acctype == .AccessType_GCS) = false := by
    rcases hTy with h | h <;> rw [h] <;> rfl
  have hN16 : ((n : Int) ≤b 16) = true := by
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold AArch64_UnalignedAccessFaults
  obtain ⟨b, u1, hAlRun, rfl, fr1⟩ := hAl
  refine Runs.bind ⟨false, u1, hAlRun, ?_⟩
  simp only [Bool.false_eq_true, ite_false, hGcs, hRcw, hLs64]
  have hreg1 : u1.regs = s.regs := fr1.1.trans hu
  have hLse : HaveLSE2Ext () u1 = .ok true u1 := by
    rw [HaveLSE2Ext, feature_run, hreg1, memory.lse2]
  have hAllQ : ∀ t : State,
      AllInAlignedQuantity va n 16 t =
        .ok (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) t :=
    fun t => by
      unfold AllInAlignedQuantity
      rw [bind_okS_ms (show ArmFull.assert ((n : Int) ≤b 16) _ t = .ok () t by rw [hN16]; rfl)]
      rfl
  cases hExAt : (acc.exclusive || acc.atomicop)
  · cases hOrd : ((acc.acqsc || acc.acqpc) || acc.relsc)
    · exact Runs.pure fr1
    · simp only [ite_true]
      refine Runs.bind ⟨true, u1, hLse, ?_⟩
      simp only [Bool.not_true, pure_bind, Bool.false_eq_true, ite_false]
      have hSctlr := LdstKit.sctlr1_run u1 (hreg1.symm ▸ scope.execEL0)
        (hreg1.symm ▸ scope.noA32) (hreg1.symm ▸ scope.aa64el0)
      let u2 := bumpState 667 (skipState (LdstKit.regime0Sites u1.regs) u1)
      have fr12 : Frame u1 u2 := (frame_skip _ u1).trans (frame_bump 667 _)
      refine Runs.bind ⟨LdstKit.sctlr0 u1.regs, u2, hSctlr, ?_⟩
      simp only [pure_bind]
      cases _get_SCTLRType_nAA (LdstKit.sctlr0 u1.regs) == 0#1
      · simp only [Bool.false_eq_true, ite_false]; exact Runs.pure (fr1.trans fr12)
      · simp only [ite_true]; exact ⟨_, u2, by rw [bind_okS_ms (hAllQ u2)]; rfl, fr1.trans fr12⟩
  · simp only [ite_true]
    refine Runs.bind ⟨true, u1, hLse, ?_⟩
    simp only [Bool.not_true, pure_bind, Bool.false_eq_true, ite_false]
    exact ⟨_, u1, by rw [bind_okS_ms (hAllQ u1)]; rfl, fr1⟩

private theorem memSingleSet_step
    {Inv Done : State → Prop} {s : State} {va : BitVec 64} {k : Nat}
    {acc : AccessDescriptor} {c : Cfg} (aligned : Bool) (v : BitVec (k * 8))
    (hInv : Inv s)
    (hInvCongr : ∀ t u, Inv t → t.regs = u.regs → t.mem = u.mem → t.tags = u.tags → Inv u)
    (scope : InScope s va acc c)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hLse : featureAt s.regs .FEAT_LSE2 = true) (hMte : featureAt s.regs .FEAT_MTE2 = false)
    (hTme : featureAt s.regs .FEAT_TME = false)
    (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) (hq : inQuantity16 va k)
    (hStep : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      Inv { s with mem := applyUpdate c.ee s.mem alt.update } ∧
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < k, isMMIO (pa + i) = false) ∧ pa + k ≤ 2 ^ 56 ∧
        (∀ i < k, (pa + i) / 4096 = pa / 4096) ∧
        ∀ (m' : Std.ExtHashMap Nat (BitVec 8)),
          (∀ a, m'.get? a ≠ (applyUpdate c.ee s.mem alt.update).get? a →
            a / 4096 = pa / 4096) →
          (∀ a, ((applyUpdate c.ee s.mem alt.update).get? a).isSome → (m'.get? a).isSome) →
          Inv { s with mem := m' })
    (hAbort : ∀ (fault : FaultRecord) (before : State),
      Inv before → TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      ∃ tE, AArch64_Abort va fault before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE)
    (hAlignAbort : ∀ (before : State), Inv before →
      ∃ tE, (do let f ← AlignmentFault acc; AArch64_Abort va f) before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) :
    (∃ t, AArch64_MemSingle_set__1 va k acc aligned false v s = .ok () t ∧ Inv t) ∨
      (∃ tE, AArch64_MemSingle_set__1 va k acc aligned false v s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) := by
  let Goal (res : EStateM.Result (Sail.Error exception) State Unit) :=
    (∃ t, res = .ok () t ∧ Inv t) ∨
      (∃ tE, res = .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE)
  change Goal (AArch64_MemSingle_set__1 va k acc aligned false v s)
  unfold AArch64_MemSingle_set__1
  have sizeOk : ArmFull.assert ((k == 1) || ((k == 2) || ((k == 4) || ((k == 8) || (k == 16)))))
      "sail-inputs/03-v8_base.sail:28082.69-28082.70" s = .ok () s := by
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [bind_okS_ms sizeOk]
  have lseOn : HaveLSE2Ext () s = .ok true s := by rw [HaveLSE2Ext, feature_run, hLse]
  rw [bind_okS_ms lseOn]; simp only [ite_true]
  have k16 : ((k : Int) ≤b 16) = true := by
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> rfl
  have inQ : AllInAlignedQuantity va k 16 s = .ok true s := by
    unfold AllInAlignedQuantity
    rw [bind_okS_ms (show ArmFull.assert ((k : Int) ≤b 16) _ s = .ok () s by rw [k16]; rfl)]
    exact congrArg (fun r => EStateM.Result.ok r s) hq
  refine result_after_ok_ms (P := Goal)
    (Runs.bind ⟨true, s, inQ, Runs.assert rfl rfl⟩ :
      Runs (do
        let valid ← AllInAlignedQuantity va k 16
        ArmFull.assert valid "sail-inputs/03-v8_base.sail:28085.54-28085.55") s
        (fun _ u => u = s)) fun _ u hu => ?_
  subst u
  have mteOff : HaveMTE2Ext () s = .ok false s := by rw [HaveMTE2Ext, feature_run, hMte]
  have tagQ : (do let e ← HaveMTE2Ext (); pure (e && acc.tagchecked) : SailM Bool) s =
      .ok false s := by rw [bind_okS_ms mteOff]; rfl
  rw [bind_okS_ms tagQ]; simp only [Bool.false_eq_true, ite_false, pure_bind]
  have hTr := translateAddress_with_fault_shape scope aligned k
  refine result_after_ok_ms (P := Goal) hTr fun ad u
      ⟨alt, member, events, agrees, fupd, _, hsh⟩ => ?_
  have hnf : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases hTy with h | h <;> rw [h] <;> rfl
  have hregsU : u.regs = s.regs := by
    have hr := fupd.1; unfold leafBase at hr
    split at hr
    · unfold regsAt at hr; simp only [hnf, Bool.false_eq_true, ite_false] at hr; exact hr
    · exact hr
  have hmemU : u.mem = applyUpdate c.ee s.mem alt.update := by
    have hm := fupd.2.1; unfold leafBase at hm
    split at hm
    · unfold regsAt at hm; simp only [hnf, Bool.false_eq_true, ite_false] at hm; exact hm
    · exact hm
  have htagsU : u.tags = s.tags := by
    have ht := fupd.2.2.2.2.2.2; unfold leafBase at ht
    split at ht
    · exact ht
    · exact ht
  have hInvU : Inv u := hInvCongr _ _ (hStep alt member).1 hregsU.symm hmemU.symm htagsU.symm
  cases hF : IsFault ad
  · simp only [Bool.false_eq_true, ite_false, pure_bind]
    have hTmeOff : HaveTME () u = .ok false u := by rw [HaveTME, feature_run, hregsU, hTme]
    rw [bind_okS_ms hTmeOff]; simp only [Bool.false_eq_true, ite_false, pure_bind]
    have mteOffU : HaveMTE2Ext () u = .ok false u := by rw [HaveMTE2Ext, feature_run, hregsU, hMte]
    have tagQU : (do let e ← HaveMTE2Ext (); pure (e && acc.tagchecked) : SailM Bool) u =
        .ok false u := by rw [bind_okS_ms mteOffU]; rfl
    rw [bind_okS_ms tagQU]; simp only [Bool.false_eq_true, ite_false, pure_bind]
    have hSpe : (PreSail.readReg Register.SPESampleInFlight : SailM Bool) u = .ok false u := by
      simp only [PreSail.readReg_apply, hregsU, scope.noSPE]
    rw [bind_okS_ms hSpe]; simp only [Bool.false_eq_true, ite_false, pure_bind]
    cases hout : alt.outcome with
    | fault fk fl =>
      rw [hout] at agrees; unfold IsFault at hF; rw [agrees.2.1] at hF
      cases fk <;> cases hF
    | ok pa attrs ng gp =>
      rw [hout] at agrees
      have hpa : ad.paddress.address.toNat = pa := agrees.2.2.1
      obtain ⟨hmm, hbound, hPage, hPageInv⟩ := (hStep alt member).2 pa attrs ng gp hout
      refine result_after_ok_ms (P := Goal)
        (Runs.frameOk (FrameOk.bind (FrameOk.occ 1636)
          (fun l => FrameOk.undefPMRS l)) (fun _ _ fr => fr)) fun ms1 u1 fr1 => ?_
      refine result_after_ok_ms (P := Goal)
        (Runs.frameOk (FrameOk.bind (FrameOk.occ 1637)
          (fun l => FrameOk.undefBool l)) (fun _ _ fr => fr)) fun at0 u2 fr2 => ?_
      have fr12 := fr1.trans fr2
      have hInv2 : Inv u2 :=
        hInvCongr _ _ hInvU fr12.1.symm fr12.2.1.symm fr12.2.2.2.2.2.2.symm
      let atomicProg : SailM Bool :=
        if (((BEq.beq ad.memattrs.memtype MemType.MemType_Normal) &&
            (ad.memattrs.inner.attrs == MemAttr_WB)) &&
            (ad.memattrs.outer.attrs == MemAttr_WB))
        then pure true
        else if ((((acc.exclusive || acc.atomicop) || acc.acqsc) || acc.acqpc) || acc.relsc)
          then (do
            let w13 ← ((do
              if !aligned then (do
                let w12 ← ConstrainUnpredictableBool Unpredictable.Unpredictable_MISALIGNEDATOMIC
                pure (!w12))
              else pure false) : SailM Bool)
            if w13 then (do let w14 ← AlignmentFault acc; AArch64_Abort va w14; pure at0)
            else pure true)
          else if aligned then pure (!false)
            else __IMPDEF_boolean "FEAT_LSE2: access is atomic"
      have hAtomic : (∃ atomic u3, atomicProg u2 = .ok atomic u3 ∧ Frame u2 u3) ∨
          (∃ tE, atomicProg u2 = .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) := by
        dsimp only [atomicProg]
        cases hNorm : (((BEq.beq ad.memattrs.memtype .MemType_Normal) &&
            (ad.memattrs.inner.attrs == MemAttr_WB)) &&
            (ad.memattrs.outer.attrs == MemAttr_WB))
        · simp only [Bool.false_eq_true, ite_false]
          cases hSpec : ((((acc.exclusive || acc.atomicop) || acc.acqsc) || acc.acqpc) || acc.relsc)
          · simp only [Bool.false_eq_true, ite_false]
            cases aligned
            · exact Or.inl ⟨false, u2,
                by simp only [Bool.false_eq_true, ite_false]; exact impdef_lse2_ms u2,
                Frame.refl u2⟩
            · exact Or.inl ⟨true, u2, by simp only [ite_true]; rfl, Frame.refl u2⟩
          · simp only [ite_true]
            cases aligned
            · simp only [Bool.not_false, ite_true]
              unfold ConstrainUnpredictableBool
              obtain ⟨l, u2a, hl, fr2a⟩ :=
                Runs.frameOk (s := u2) (FrameOk.occ 514) (fun _ _ fr => fr)
              obtain ⟨b12, u2', hb12, fr2b⟩ :=
                Runs.frameOk (s := u2a) (FrameOk.undefBool l) (fun _ _ fr => fr)
              have fr2' := fr2a.trans fr2b
              have h12 : ((PreSail.occLabel 514 >>= fun l => undefined_bool_at l ()) >>=
                  fun w12 => pure (!w12)) u2 = .ok (!b12) u2' := by
                rw [bind_okS_ms (by rw [bind_okS_ms hl]; exact hb12)]; rfl
              rw [bind_okS_ms h12]
              cases b12
              · simp only [Bool.not_false, ite_true]
                have hInv2' : Inv u2' :=
                  hInvCongr _ _ hInv2 fr2'.1.symm fr2'.2.1.symm fr2'.2.2.2.2.2.2.symm
                obtain ⟨tE, hAb, hDone⟩ := hAlignAbort u2' hInv2'
                right; refine ⟨tE, ?_, hDone⟩
                cases hAf : AlignmentFault acc u2' with
                | error e s' =>
                  simp only [bind, EStateM.bind, hAf] at hAb ⊢; cases hAb; rfl
                | ok w14 s' =>
                  simp only [bind, EStateM.bind, hAf] at hAb ⊢
                  rw [show AArch64_Abort va w14 s' =
                    .error (.User (.Error_ExceptionTaken ())) tE from hAb]
              · exact Or.inl ⟨true, u2',
                  by simp only [Bool.not_true, Bool.false_eq_true, ite_false]; rfl, fr2'⟩
            · exact Or.inl ⟨true, u2,
                by simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]; rfl,
                Frame.refl u2⟩
        · exact Or.inl ⟨true, u2, by simp only [ite_true]; rfl, Frame.refl u2⟩
      change Goal ((atomicProg >>= _) u2)
      rcases hAtomic with ⟨atomic, u3, hAtRun, fr23⟩ | ⟨tE, hAtErr, hDone⟩
      · rw [bind_okS_ms hAtRun]
        have frAll := fr12.trans fr23
        have hmemU3 : u3.mem = applyUpdate c.ee s.mem alt.update := frAll.2.1.trans hmemU
        cases atomic
        · simp only [Bool.false_eq_true, Bool.and_false, ite_false]
          let mBase := applyUpdate c.ee s.mem alt.update
          let loopInv (i : Nat) (p : AddressDescriptor × PhysMemRetStatus) (t : State) : Prop :=
            (i < k → p.1.paddress.address.toNat = pa + i) ∧
            t.regs = u3.regs ∧ t.tags = u3.tags ∧
            (∀ a, t.mem.get? a ≠ mBase.get? a → a / 4096 = pa / 4096) ∧
            (∀ a, (mBase.get? a).isSome → (t.mem.get? a).isSome)
          refine result_after_ok_ms (P := Goal)
            (Runs.bind ((runs_forIn_bounds_ms k _ loopInv ?step _ u3
              ⟨fun _ => by omega, rfl, rfl, fun a ha => (ha (by rw [hmemU3])).elim,
                fun a ha => by rw [hmemU3]; exact ha⟩ ?hr).mono
              fun b t h => Runs.pure h))
            fun _ t ⟨_, hrt, htt, hdiff, hdom⟩ => ?fin
          case fin =>
            exact Or.inl ⟨t, rfl, by
              have hInvT := hPageInv t.mem hdiff hdom
              exact hInvCongr _ _ hInvT (hrt.trans (frAll.1.trans hregsU)).symm rfl
                (htt.trans (frAll.2.2.2.2.2.2.trans htagsU)).symm⟩
          case hr =>
            rw [Int.toNatChecked_of_nonneg _ (by omega)]
            simp only [RangeFold.boundsFrom, IntRange.mk.injEq, true_and, and_true]
            omega
          case step =>
            intro i hi p t ⟨hpi0, hrt, htt, hdiff, hdom⟩
            have hpi : p.1.paddress.address.toNat = pa + i := hpi0 hi
            have hgu := not_mmio_to_gu (pa := pa + i) (k := 1) (Or.inl rfl)
              (by omega) (hmm i hi)
            have hadEq : p.1.paddress.address = BitVec.ofNat 56 (pa + i) := by
              apply BitVec.eq_of_toNat_eq
              simp [hpi, Nat.mod_eq_of_lt (by omega : pa + i < 2 ^ 56)]
            obtain ⟨w, t', hpmw, hnf, hmem', hregs', _, _, _, htags', _⟩ :=
              physMemWrite_run p.1 1 acc _ t
                (by rw [hadEq]; exact hgu.1) (by rw [hadEq]; exact hgu.2)
            refine Runs.bind ⟨w, t', hpmw, ?_⟩
            simp only [hnf, Bool.false_eq_true, ite_false, pure_bind]
            refine Runs.pure ⟨_, rfl, ?_, hregs'.trans hrt, htags'.trans htt, ?_, ?_⟩
            · intro hi1
              unfold Sail.BitVec.addInt
              rw [BitVec.toNat_add, hpi, show (BitVec.ofInt 56 1).toNat = 1 by decide,
                Nat.mod_eq_of_lt (by omega)]
              omega
            · intro a ha
              by_cases hsame : t'.mem.get? a = t.mem.get? a
              · exact hdiff a (hsame ▸ ha)
              · apply Classical.byContradiction; intro hp; apply hsame
                rw [hmem', hpi, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?]
                exact storeBytes_getElem?_out t.mem (pa + i) _ a fun j hj he =>
                  hp (by
                    have hj0 : j = 0 := by omega
                    subst hj0; rw [← he]; simpa using hPage i hi)
            · intro a ha; rw [hmem']; exact storeBytes_isSome_ms t.mem _ _ a (hdom a ha)
        · simp only [ite_true]
          have hgu := not_mmio_to_gu hk hbound (hmm 0 (by omega))
          have hadEq : ad.paddress.address = BitVec.ofNat 56 pa := by
            apply BitVec.eq_of_toNat_eq; simp [hpa, Nat.mod_eq_of_lt (by omega : pa < 2 ^ 56)]
          obtain ⟨ms', t, hpmw, hnf, hmemT, hregsT, _, _, _, htagsT, _⟩ :=
            physMemWrite_run ad k acc (Sail.BitVec.castWidth v) u3
              (by rw [hadEq]; exact hgu.1) (by rw [hadEq]; exact hgu.2)
          left; refine ⟨t, ?_, ?_⟩
          · rw [bind_okS_ms hpmw]; simp only [hnf, Bool.false_eq_true, ite_false]; rfl
          · have hInvT := hPageInv t.mem
              (fun a ha => by
                apply Classical.byContradiction; intro hp; apply ha
                rw [hmemT, hpa, hmemU3, Std.ExtHashMap.get?_eq_getElem?,
                  Std.ExtHashMap.get?_eq_getElem?]
                exact storeBytes_getElem?_out _ pa _ a fun i hi he => hp (he ▸ hPage i hi))
              (fun a ha => by rw [hmemT, hmemU3]; exact storeBytes_isSome_ms _ _ _ a ha)
            exact hInvCongr _ _ hInvT (hregsT.trans (frAll.1.trans hregsU)).symm rfl
              (htagsT.trans (frAll.2.2.2.2.2.2.trans htagsU)).symm
      · exact Or.inr ⟨tE, by
          change (atomicProg >>= _) u2 = _
          simp only [bind, EStateM.bind, hAtErr], hDone⟩
  · simp only [ite_true]
    obtain ⟨tshape, hacc⟩ := hsh hF
    have hnf' : (ad.fault.access.acctype == .AccessType_IFETCH) = false := by
      rw [hacc]; exact hnf
    obtain ⟨tE, hAb, hDone⟩ := hAbort ad.fault u hInvU tshape hnf'
    exact Or.inr ⟨tE, by simp only [bind, EStateM.bind, hAb], hDone⟩

theorem memSet_normal_or_taken_pf
    {Inv Done : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (v : BitVec (n * 8))
    (hInv : Inv s)
    (hInvCongr : ∀ t u, Inv t → t.regs = u.regs → t.mem = u.mem → t.tags = u.tags → Inv u)
    (hInvRegs : ∀ t, Inv t → t.regs = s.regs)
    (scope : InScope s va acc c)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hWr : acc.write = true) (hRcw : acc.rcw = false) (hLs64 : acc.ls64 = false)
    (hTx : acc.transactional = false) (memory : MemPremises s)
    (hTme : featureAt s.regs .FEAT_TME = false)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (hChunk : ∀ (t : State) (addr : BitVec 64) (k : Nat) (aligned : Bool),
      Inv t → (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) → inQuantity16 addr k →
      (addr = va ∨
        (acc.acctype = .AccessType_ASIMD ∧ n = 16 ∧ va.toNat % 8 = 0 ∧
          addr = BitVec.addInt va 8 ∧ k = 8) ∨
        (¬ inQuantity16 va n ∧ k = 1 ∧ ∃ j < n, addr = BitVec.addInt va (j : Int))) →
      ∃ c' : Cfg, InScope t addr acc c' ∧
        (∀ alt ∈ (translate c' (memOf t) (accessOf acc aligned) addr).alts,
          Inv { t with mem := applyUpdate c'.ee t.mem alt.update } ∧
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < k, isMMIO (pa + i) = false) ∧ pa + k ≤ 2 ^ 56 ∧
        (∀ i < k, (pa + i) / 4096 = pa / 4096) ∧
            ∀ (m' : Std.ExtHashMap Nat (BitVec 8)),
              (∀ a, m'.get? a ≠ (applyUpdate c'.ee t.mem alt.update).get? a →
                a / 4096 = pa / 4096) →
              (∀ a, ((applyUpdate c'.ee t.mem alt.update).get? a).isSome →
                (m'.get? a).isSome) →
              Inv { t with mem := m' }))
    (hAbort : ∀ (addr : BitVec 64) (fault : FaultRecord) (before : State),
      Inv before → TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      ∃ tE, AArch64_Abort addr fault before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE)
    (hAlignAbort : ∀ (addr : BitVec 64) (before : State),
      Inv before →
      ∃ tE, (do let f ← AlignmentFault acc; AArch64_Abort addr f) before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) :
    (∃ t, Mem_set va n acc v s = .ok () t ∧ Inv t) ∨
      (∃ tE, Mem_set va n acc v s = .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) := by
  let Goal (res : EStateM.Result (Sail.Error exception) State Unit) :=
    (∃ t, res = .ok () t ∧ Inv t) ∨
      (∃ tE, res = .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE)
  change Goal (Mem_set va n acc v s)
  unfold Mem_set
  rw [Sail.BitVec.castWidth_eq]
  unfold Mem_set__2; dsimp only
  simp only [Bool.false_eq_true, ite_false]
  have hnotNV2 : (acc.acctype == .AccessType_NV2) = false := by
    rcases hTy with h | h <;> rw [h] <;> rfl
  have hbe : LdstKit.BigEnd.bigEnd0 s.regs = false := by
    unfold runVal at little
    rw [LdstKit.BigEnd.bigEndian_run' acc.acctype hnotNV2 s
      ⟨scope.execEL0, scope.aarch64, scope.noA32, scope.aa64el0⟩] at little
    exact Option.some.inj little
  refine result_after_ok_ms (P := Goal)
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1646) (fun l => FrameOk.undefConstraint l))
      (fun _ _ fr => fr)) fun _ t1 fr1 => ?_
  refine result_after_ok_ms (P := Goal)
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1647) (fun l => FrameOk.undefBool l))
      (fun _ _ fr => fr)) fun _ u1 fr2 => ?_
  have fr12 := fr1.trans fr2
  have hAlGuard : Runs
      (if !IsAligned__1 va (n : Int) then AArch64_UnalignedAccessFaults acc va n else pure false)
      u1 (fun _ u2 => Frame u1 u2) := by
    cases hAl : IsAligned__1 va (n : Int)
    · simpa only [hAl, Bool.not_false, ite_true] using
        unalignedFaults_frame scope hTy hRcw hLs64 memory hn fr12.1
    · simpa only [hAl, Bool.not_true, Bool.false_eq_true, ite_false] using
        (Runs.pure (Frame.refl u1) : Runs (pure false) u1 (fun _ u2 => Frame u1 u2))
  refine result_after_ok_ms (P := Goal) hAlGuard fun alFault u2 fr23 => ?_
  have fr13 := fr12.trans fr23
  have hInv2 : Inv u2 := hInvCongr _ _ hInv fr13.1.symm fr13.2.1.symm fr13.2.2.2.2.2.2.symm
  cases alFault
  · simp only [Bool.false_eq_true, ite_false, pure_bind]
    rw [bind_okS_ms (LdstKit.BigEnd.bigEndian_run' acc.acctype hnotNV2 u2
      ⟨by rw [fr13.1]; exact scope.execEL0, by rw [fr13.1]; exact scope.aarch64,
       by rw [fr13.1]; exact scope.noA32, by rw [fr13.1]; exact scope.aa64el0⟩)]
    have hbe2 : LdstKit.BigEnd.bigEnd0 u2.regs = false := by rw [fr13.1]; exact hbe
    simp only [hbe2, Bool.false_eq_true, ite_false, pure_bind]
    let u3 := LdstKit.BigEnd.bigEndState u2
    have frAll := fr13.trans (frame_bigEndState u2)
    have hInv3 : Inv u3 := hInvCongr _ _ hInv frAll.1.symm frAll.2.1.symm frAll.2.2.2.2.2.2.symm
    have runChunk : ∀ (t : State) (addr : BitVec 64) (k : Nat) (al : Bool) (val : BitVec (k * 8)),
        Inv t → (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) → inQuantity16 addr k →
        (addr = va ∨
          (acc.acctype = .AccessType_ASIMD ∧ n = 16 ∧ va.toNat % 8 = 0 ∧
            addr = BitVec.addInt va 8 ∧ k = 8) ∨
          (¬ inQuantity16 va n ∧ k = 1 ∧ ∃ j < n, addr = BitVec.addInt va (j : Int))) →
        (∃ t', AArch64_MemSingle_set__1 addr k acc al false val t = .ok () t' ∧ Inv t') ∨
        (∃ tE, AArch64_MemSingle_set__1 addr k acc al false val t =
          .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) := by
      intro t addr k al val hIt hk hq hcase
      obtain ⟨c', hSc', hSt'⟩ := hChunk t addr k al hIt hk hq hcase
      have hrt := hInvRegs t hIt
      exact memSingleSet_step al val hIt hInvCongr hSc' hTy
        (hrt.symm ▸ memory.lse2) (hrt.symm ▸ memory.noMTE2) (hrt.symm ▸ hTme)
        hk hq hSt' (hAbort addr) (hAlignAbort addr)
    cases hHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8)
    · simp only [Bool.false_eq_true, ite_false]
      have hLse3 : HaveLSE2Ext () u3 = .ok true u3 := by
        rw [HaveLSE2Ext, feature_run, frAll.1, memory.lse2]
      have n16 : ((n : Int) ≤b 16) = true := by
        rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
      have hAllQ : (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false :
          SailM Bool) u3 = .ok (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 ==
            Align_bits va 16) u3 := by
        rw [bind_okS_ms hLse3]; simp only [ite_true]; unfold AllInAlignedQuantity
        rw [bind_okS_ms (show ArmFull.assert ((n : Int) ≤b 16) _ u3 = .ok () u3 by rw [n16]; rfl)]
        rfl
      rw [bind_okS_ms hAllQ]
      cases hInQ : (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 ==
          Align_bits va 16)
      · simp only [Bool.false_eq_true, Bool.false_and, ite_false]
        have hNotQ : ¬ inQuantity16 va n := by unfold inQuantity16; rw [hInQ]; decide
        have hNotAl : IsAligned__1 va (n : Int) = false := by
          apply isAligned1_false va n hn
          cases ha : isAligned va n
          · rfl
          · exact (hNotQ (inQuantity16_of_aligned hn ha)).elim
        simp only [hNotAl, Bool.false_eq_true, ite_false]
        have hnGt1 : (n >b 1) = true := by
          rcases hn with rfl | rfl | rfl | rfl | rfl
          · exact (hNotQ (inQuantity16_of (by omega) (by omega))).elim
          all_goals rfl
        rw [bind_okS_ms (show ArmFull.assert (n >b 1) _ u3 = .ok () u3 by rw [hnGt1]; rfl)]
        refine result_after_ok_ms (P := Goal)
          (Runs.bind (Runs.occLabel 1648 fun l u' frl =>
            (runs_map (Runs.frameOk (FrameOk.undefBV l _) fun _ u'' frv => frl.trans frv) :
              Runs _ u' (fun _ u'' => Frame u3 u''))))
          fun _ u4 fr34 => ?_
        refine result_after_ok_ms (P := Goal)
          (Runs.bind (Runs.occLabel 1649 fun l u' frl =>
            (runs_map (Runs.frameOk (FrameOk.undefBV l _) fun _ u'' frv => frl.trans frv) :
              Runs _ u' (fun _ u'' => Frame u4 u''))))
          fun _ u5 fr45 => ?_
        have fr35 := fr34.trans fr45
        have hInv5 : Inv u5 := hInvCongr _ _ hInv3 fr35.1.symm fr35.2.1.symm fr35.2.2.2.2.2.2.symm
        have hw11 : (do let w ← HaveLRCPC3Ext (); pure (w && false && false) :
            SailM Bool) u5 = .ok false u5 := by
          simp only [HaveLRCPC3Ext, feature_run, bind, EStateM.bind, pure, EStateM.pure,
            Bool.and_false]
        rw [bind_okS_ms hw11]; simp only [Bool.false_eq_true, ite_false]
        have hq0 : inQuantity16 va 1 := inQuantity16_of (by omega) (by omega)
        have hByte0 : (∃ t, AArch64_MemSingle_set va 1 acc false
              (Sail.BitVec.extractLsb v 7 0) u5 = .ok () t ∧ Inv t) ∨
            (∃ tE, AArch64_MemSingle_set va 1 acc false
              (Sail.BitVec.extractLsb v 7 0) u5 =
              .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) := by
          unfold AArch64_MemSingle_set
          exact runChunk u5 va 1 false _ hInv5 (Or.inl rfl) hq0 (Or.inl rfl)
        rcases hByte0 with ⟨u6, hB0, hInv6⟩ | ⟨tE, hB0Err, hDone⟩
        · rw [bind_okS_ms hB0]
          obtain ⟨dv, hcv⟩ := devpage2_run u6
          let cv := if (Sail.Int.toNatChecked dv == 0) then Constraint.Constraint_FAULT
            else Constraint.Constraint_NONE
          let u7 := bumpState 1195 u6
          rw [bind_okS_ms hcv]
          rw [bind_okS_ms (show ArmFull.assert _ _ u7 = .ok () u7 by
            split <;> rfl)]
          have hInv7 : Inv u7 := hInvCongr _ _ hInv6 rfl rfl rfl
          let al' := if BEq.beq cv Constraint.Constraint_NONE then true else false
          have hn2 : 2 ≤ n := by
            rcases hn with h | h | h | h | h
            · rw [h] at hNotQ; exact (hNotQ (inQuantity16_of (by omega) (by omega))).elim
            all_goals omega
          refine normalOrTaken_forIn_then_pure 1 (n - 1) _ Inv Done ?step u7 hInv7 ?hr
          case hr =>
            simp only [RangeFold.boundsFrom, IntRange.mk.injEq, true_and, and_true]; omega
          case step =>
            intro i _ hi t hIt
            have hq1 : inQuantity16 (BitVec.addInt va (i : Int)) 1 :=
              inQuantity16_of (by omega) (by omega)
            have hStepI := runChunk t (BitVec.addInt va (i : Int)) 1 al'
              (BitVec.castWidth (m := 1 * 8) (BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb v
                (Sail.Int.toNatChecked (((8 *i (i : Int)) +i 7)))
                (Sail.Int.toNatChecked ((8 *i (i : Int)))))))
              hIt (Or.inl rfl) hq1 (Or.inr (Or.inr ⟨hNotQ, rfl, i, by omega, rfl⟩))
            unfold AArch64_MemSingle_set
            rcases hStepI with ⟨t', hok, hIt'⟩ | ⟨tE, herr, hDone⟩
            · exact Or.inl ⟨t', by rw [bind_okS_ms hok]; rfl, hIt'⟩
            · exact Or.inr ⟨tE, by simp only [bind, EStateM.bind]; rw [herr], hDone⟩
        · exact Or.inr ⟨tE, by simp only [bind, EStateM.bind, hB0Err], hDone⟩
      · simp only [ite_true]
        have sizeOk : ArmFull.assert
            (((((n == 1) || (n == 2)) || (n == 4)) || (n == 8)) || (n == 16))
            "sail-inputs/03-v8_base.sail:28292.52-28292.53" u3 = .ok () u3 := by
          rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [bind_okS_ms sizeOk]
        exact runChunk u3 va n (IsAligned__1 va (n : Int)) (Sail.BitVec.castWidth v) hInv3 hn
          hInQ (Or.inl rfl)
    · simp only [ite_true]
      simp only [Bool.and_eq_true, beq_iff_eq] at hHalves
      obtain ⟨⟨hAsB, rfl⟩, hAl8⟩ := hHalves
      have hAs : acc.acctype = .AccessType_ASIMD := by
        revert hAsB; cases acc.acctype <;> intro h <;> first | rfl | exact absurd h (by decide)
      have h8 : va.toNat % 8 = 0 := by
        cases h : isAligned va 8
        · exact absurd ((isAligned1_false va 8 (by decide) h).symm.trans hAl8) (by decide)
        · unfold isAligned at h; simpa using h
      rw [bind_okS_ms (show ArmFull.assert _ _ u3 = .ok () u3 by rfl)]
      refine result_after_ok_ms (P := Goal)
        (Runs.bind (Runs.occLabel 1652 fun l u' frl =>
          (runs_map (Runs.frameOk (FrameOk.undefBV l _) fun _ u'' frv => frl.trans frv) :
              Runs _ u' (fun _ u'' => Frame u3 u''))))
        fun _ u4 fr34 => ?_
      refine result_after_ok_ms (P := Goal)
        (Runs.bind (Runs.occLabel 1653 fun l u' frl =>
          (runs_map (Runs.frameOk (FrameOk.undefBV l _) fun _ u'' frv => frl.trans frv) :
              Runs _ u' (fun _ u'' => Frame u4 u''))))
        fun _ u5 fr45 => ?_
      have fr35 := fr34.trans fr45
      have hInv5 : Inv u5 := hInvCongr _ _ hInv3 fr35.1.symm fr35.2.1.symm fr35.2.2.2.2.2.2.symm
      have hq1 : inQuantity16 va 8 := inQuantity16_of (by omega) (by omega)
      change Goal ((AArch64_MemSingle_set__1 va 8 acc (IsAligned__1 va 16) false
          (BitVec.castWidth (BitVec.castWidth (Sail.BitVec.extractLsb v 63 0))) >>= fun _ =>
        AArch64_MemSingle_set__1 (BitVec.addInt va 8) 8 acc (IsAligned__1 va 16) false
          (BitVec.castWidth (BitVec.castWidth (Sail.BitVec.extractLsb v 127 64)))) u5)
      rcases runChunk u5 va 8 (IsAligned__1 va 16)
          (BitVec.castWidth (BitVec.castWidth (Sail.BitVec.extractLsb v 63 0)))
          hInv5 (by decide) hq1 (Or.inl rfl) with
        ⟨u6, hHalf1, hInv6⟩ | ⟨tE, hErr1, hDone⟩
      · rw [bind_okS_ms hHalf1]
        have hq2 : inQuantity16 (BitVec.addInt va 8) 8 := by
          apply inQuantity16_of _ (by omega)
          rw [show (8 : Int) = ((8 : Nat) : Int) from rfl, addInt_natCast,
            BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        exact runChunk u6 (BitVec.addInt va 8) 8 (IsAligned__1 va 16)
          (BitVec.castWidth (BitVec.castWidth (Sail.BitVec.extractLsb v 127 64)))
          hInv6 (by decide) hq2 (Or.inr (Or.inl ⟨hAs, rfl, h8, rfl, rfl⟩))
      · exact Or.inr ⟨tE, by simp only [bind, EStateM.bind, hErr1], hDone⟩
  · simp only [ite_true]
    obtain ⟨tE, hAb, hDone⟩ := hAlignAbort va u2 hInv2
    right; refine ⟨tE, ?_, hDone⟩
    change ((do let f ← AlignmentFault acc; AArch64_Abort va f) >>= _) u2 = _
    simp only [bind, EStateM.bind] at hAb ⊢
    rw [hAb]

end IsaWitness.ModelIface.Step.S3MemSet
