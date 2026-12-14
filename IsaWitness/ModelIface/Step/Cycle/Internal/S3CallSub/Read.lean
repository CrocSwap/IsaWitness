/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3CallSub
public import IsaWitness.ModelIface.Step.Shims

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Mem
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Step.S3CallSub
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem bind_okS_rd {α β : Type} {m : SailM α} {k : α → SailM β} {s t : State} {a : α}
    (h : m s = .ok a t) : (m >>= k) s = k a t := by
  simp only [bind, EStateM.bind, h]

private theorem result_after_ok_rd {α β : Type} {m : SailM α} {k : α → SailM β} {s : State}
    {P : EStateM.Result (Sail.Error exception) State β → Prop} {Q : α → State → Prop}
    (h1 : Runs m s Q) (h2 : ∀ a t, Q a t → P (k a t)) : P ((m >>= k) s) := by
  obtain ⟨a, t, hm, hq⟩ := h1
  simp only [bind, EStateM.bind, hm]
  exact h2 a t hq

private theorem impdef_lse2_rd (t : State) :
    (__IMPDEF_boolean "FEAT_LSE2: access is atomic" : SailM Bool) t = .ok false t := by
  unfold __IMPDEF_boolean ImpDefBool
  simp
  rfl

private theorem not_mmio_to_gu_rd {pa k : Nat} (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16)
    (hpa : pa + k ≤ 2 ^ 56) (hmm : isMMIO pa = false) :
    let ad_addr : BitVec 56 := BitVec.ofNat 56 pa
    ((k ≥b 4) && (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad_addr 55 16) ==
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

private theorem readBytes_run_rd (n : Nat) (addr : Nat) (t : State)
    (h : ∀ i < n, (t.mem.get? (addr + i)).isSome) :
    ∃ v : BitVec (8 * n), (PreSail.readBytes n addr : SailM _) t = .ok (v, none) t := by
  induction n generalizing addr with
  | zero => exact ⟨_, rfl⟩
  | succ k ih =>
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h0
    rcases k with _ | k
    · refine ⟨b, ?_⟩
      unfold PreSail.readBytes
      simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get,
        EStateM.get, hb, pure, EStateM.pure]
    · obtain ⟨w, hw⟩ := ih (addr + 1) (fun i hi => by
        have h' := h (i + 1) (by omega)
        rwa [show addr + 1 + i = addr + (i + 1) by omega])
      refine ⟨w.append b, ?_⟩
      unfold PreSail.readBytes
      simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get,
        EStateM.get, hb, pure, EStateM.pure]
      rw [hw]

private theorem physMemRead_run_rd (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (t : State)
    (hG : ((n ≥b 4) && (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
        55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (hp : ∀ i < n, (t.mem.get? (ad.paddress.address.toNat + i)).isSome) :
    Runs (PhysMemRead ad n acc none) t (fun r t' => IsFault__2 r.1 = false ∧
      t'.mem = t.mem ∧ t'.regs = t.regs ∧ t'.tags = t.tags) := by
  unfold PhysMemRead
  dsimp only
  refine Runs.ite (fun hc => absurd (hG.symm.trans hc) Bool.false_ne_true) (fun _ => ?_)
  refine Runs.ite (fun hc => absurd (hU.symm.trans hc) Bool.false_ne_true) (fun _ => ?_)
  obtain ⟨v, hv⟩ := readBytes_run_rd n ad.paddress.address.toNat
    { t with events := t.events.push (.memRead ad.paddress.address.toNat n (some ad.vaddress.toNat)
      (AccessDescriptor_to_Access_kind acc) false) } hp
  have hrun : (PreSail.sail_mem_read (read_request acc none n ad.vaddress ad.paddress.address) :
      SailM (Sail.Result ((BitVec (8 * n)) × Option Bool) Fault)) t =
      .ok (Sail.Result.Ok (v, none))
          { t with events := t.events.push (.memRead ad.paddress.address.toNat n
        (some ad.vaddress.toNat) (AccessDescriptor_to_Access_kind acc) false) } := by
    unfold PreSail.sail_mem_read
    simp only [bind, EStateM.bind, PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, read_request, Option.map_some]
    rw [hv]
    rfl
  exact Runs.bind ⟨_, _, hrun, Runs.pure ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem normalOrTaken_forIn_boundsFrom_rd {β : Type} (first size : Nat)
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

private theorem runs_forIn_bounds_rd {β : Type} (size : Nat)
    (body : Int → β → SailM (ForInStep β)) (Inv : Nat → β → State → Prop)
    (hstep : ∀ (i : Nat), i < size → ∀ b t, Inv i b t →
      Runs (body i b) t fun r t' => ∃ b', r = .yield b' ∧ Inv (i + 1) b' t')
    (init : β) (s : State) (h0 : Inv 0 init s) {r : IntRange}
    (hr : r = RangeFold.boundsFrom 0 size) :
    Runs (forIn (m := SailM) r init body) s (Inv size) := by
  have h := normalOrTaken_forIn_boundsFrom_rd (Done := fun _ => False) 0 size body Inv
    (fun i _ hi b t hI => by
      obtain ⟨r, t', hok, b', rfl, hI'⟩ := hstep i (by omega) b t hI
      exact Or.inl ⟨b', t', hok, hI'⟩)
    init s h0 hr
  rcases h with ⟨b, t, hok, hI⟩ | ⟨_, _, hF⟩
  · exact ⟨b, t, hok, by simpa using hI⟩
  · exact hF.elim

private theorem unalignedFaults_frame_rd {s u : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hRcw : acc.rcw = false) (hLs64 : acc.ls64 = false)
    (memory : MemPremises s) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hu : u.regs = s.regs) :
    Runs (AArch64_UnalignedAccessFaults acc va n) u
      (fun b u' => Frame u u' ∧ (acc.exclusive = true → ¬ inQuantity16 va n → b = true)) := by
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
      rw [bind_okS_rd (show ArmFull.assert ((n : Int) ≤b 16) _ t = .ok () t by rw [hN16]; rfl)]
      rfl
  cases hExAt : (acc.exclusive || acc.atomicop)
  · have hNotEx : acc.exclusive = false := by
      cases h : acc.exclusive
      · rfl
      · rw [h, Bool.true_or] at hExAt; cases hExAt
    cases hOrd : ((acc.acqsc || acc.acqpc) || acc.relsc)
    · exact Runs.pure ⟨fr1, fun hex => absurd (hNotEx.symm.trans hex) Bool.false_ne_true⟩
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
      · simp only [Bool.false_eq_true, ite_false]
        exact Runs.pure ⟨fr1.trans fr12, fun hex
          => absurd (hNotEx.symm.trans hex) Bool.false_ne_true⟩
      · simp only [ite_true]
        exact ⟨_, u2, by rw [bind_okS_rd (hAllQ u2)]; rfl,
          ⟨fr1.trans fr12, fun hex => absurd (hNotEx.symm.trans hex) Bool.false_ne_true⟩⟩
  · simp only [ite_true]
    refine Runs.bind ⟨true, u1, hLse, ?_⟩
    simp only [Bool.not_true, pure_bind, Bool.false_eq_true, ite_false]
    refine ⟨_, u1, by rw [bind_okS_rd (hAllQ u1)]; rfl, ⟨fr1, fun _ hnq => ?_⟩⟩
    cases hq : (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16)
    · rfl
    · exact (hnq hq).elim

private theorem memSingleReadP_step
    {Inv Done : State → Prop} {s : State} {va : BitVec 64} {k : Nat}
    {acc : AccessDescriptor} {c : Cfg} (aligned ispair : Bool)
    (_hInv : Inv s)
    (hInvCongr : ∀ t u, Inv t → t.regs = u.regs → t.mem = u.mem → t.tags = u.tags → Inv u)
    (scope : InScope s va acc c)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hLse : featureAt s.regs .FEAT_LSE2 = true) (hMte : featureAt s.regs .FEAT_MTE2 = false)
    (hTme : featureAt s.regs .FEAT_TME = false)
    (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) (hq : inQuantity16 va k)
    (hp8 : ispair = true → aligned = true →
      (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = false →
      k = 8 ∨ k = 16)
    (hStep : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      Inv { s with mem := applyUpdate c.ee s.mem alt.update } ∧
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < k, isMMIO (pa + i) = false) ∧ pa + k ≤ 2 ^ 56 ∧
        ∀ i < k, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)
    (hAbort : ∀ (fault : FaultRecord) (before : State),
      Inv before → TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      ∃ tE, AArch64_Abort va fault before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE)
    (hAlignAbort : ∀ (before : State), Inv before →
      ∃ tE, (do let f ← AlignmentFault acc; AArch64_Abort va f) before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) :
    (∃ v t, AArch64_MemSingle_read__1 va k acc aligned ispair s = .ok v t ∧ Inv t ∧
      ∃ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧
          t.mem = applyUpdate c.ee s.mem alt.update ∧
          ∀ i < k, (t.mem.get? (pa + i)).isSome) ∨
      (∃ tE, AArch64_MemSingle_read__1 va k acc aligned ispair s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) := by
  let Goal (res : EStateM.Result (Sail.Error exception) State (BitVec (k * 8))) :=
    (∃ v t, res = .ok v t ∧ Inv t ∧
      ∃ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧
          t.mem = applyUpdate c.ee s.mem alt.update ∧
          ∀ i < k, (t.mem.get? (pa + i)).isSome) ∨
      (∃ tE, res = .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE)
  change Goal (AArch64_MemSingle_read__1 va k acc aligned ispair s)
  unfold AArch64_MemSingle_read__1
  have sizeOk : ArmFull.assert ((k == 1) || ((k == 2) || ((k == 4) || ((k == 8) || (k == 16)))))
      "sail-inputs/03-v8_base.sail:27987.69-27987.70" s = .ok () s := by
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [bind_okS_rd sizeOk]
  refine result_after_ok_rd (P := Goal)
    (Runs.bind (Runs.occLabel 1631 fun l u' frl =>
      (runs_map (Runs.frameOk (FrameOk.undefBV l _) fun _ u'' frv => frl.trans frv) :
        Runs _ u' (fun _ u'' => Frame s u'')))) fun val0 s0 fr0 => ?_
  have lseOn : HaveLSE2Ext () s0 = .ok true s0 := by rw [HaveLSE2Ext, feature_run, fr0.1, hLse]
  rw [bind_okS_rd lseOn]; simp only [ite_true]
  have k16 : ((k : Int) ≤b 16) = true := by
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> rfl
  have inQ : AllInAlignedQuantity va k 16 s0 = .ok true s0 := by
    unfold AllInAlignedQuantity
    rw [bind_okS_rd (show ArmFull.assert ((k : Int) ≤b 16) _ s0 = .ok () s0 by rw [k16]; rfl)]
    exact congrArg (fun r => EStateM.Result.ok r s0) hq
  refine result_after_ok_rd (P := Goal)
    (Runs.bind ⟨true, s0, inQ, Runs.assert rfl rfl⟩ :
      Runs (do
        let valid ← AllInAlignedQuantity va k 16
        ArmFull.assert valid "sail-inputs/03-v8_base.sail:27991.54-27991.55") s0
        (fun _ u => u = s0)) fun _ u hu => ?_
  subst u
  have mteOff : HaveMTE2Ext () s0 = .ok false s0 := by rw [HaveMTE2Ext, feature_run, fr0.1, hMte]
  have tagQ : (do let e ← HaveMTE2Ext (); pure (e && acc.tagchecked) : SailM Bool) s0 =
      .ok false s0 := by rw [bind_okS_rd mteOff]; rfl
  rw [bind_okS_rd tagQ]; simp only [Bool.false_eq_true, ite_false, pure_bind]
  have scope0 : InScope s0 va acc c := inScope_same_regs_mem scope fr0.1 fr0.2.1
  have hTr := translateAddress_with_fault_shape scope0 aligned k
  refine result_after_ok_rd (P := Goal) hTr fun ad u
      ⟨alt, member, events, agrees, fupd, _, hsh⟩ => ?_
  have hmemS0 : memOf s0 = memOf s := by unfold memOf; rw [fr0.2.1]
  rw [hmemS0] at member
  have hnf : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases hTy with h | h <;> rw [h] <;> rfl
  have hregsU : u.regs = s.regs := by
    have hr := fupd.1; unfold leafBase at hr
    split at hr
    · unfold regsAt at hr; simp only [hnf, Bool.false_eq_true, ite_false] at hr
      exact hr.trans fr0.1
    · exact hr.trans fr0.1
  have hmemU : u.mem = applyUpdate c.ee s.mem alt.update := by
    have hm := fupd.2.1; unfold leafBase at hm
    split at hm
    · unfold regsAt at hm; simp only [hnf, Bool.false_eq_true, ite_false] at hm; rw [hm, fr0.2.1]
    · rw [hm, fr0.2.1]
  have htagsU : u.tags = s.tags := by
    have ht := fupd.2.2.2.2.2.2; unfold leafBase at ht
    split at ht
    · exact ht.trans fr0.2.2.2.2.2.2
    · exact ht.trans fr0.2.2.2.2.2.2
  have hInvU : Inv u := hInvCongr _ _ (hStep alt member).1 hregsU.symm hmemU.symm htagsU.symm
  cases hF : IsFault ad
  · simp only [Bool.false_eq_true, ite_false]
    have hTmeOff : HaveTME () u = .ok false u := by rw [HaveTME, feature_run, hregsU, hTme]
    rw [bind_okS_rd hTmeOff]; simp only [Bool.false_eq_true, ite_false]
    have mteOffU : HaveMTE2Ext () u = .ok false u := by rw [HaveMTE2Ext, feature_run, hregsU, hMte]
    have tagQU : (do let e ← HaveMTE2Ext (); pure (e && acc.tagchecked) : SailM Bool) u =
        .ok false u := by rw [bind_okS_rd mteOffU]; rfl
    rw [bind_okS_rd tagQU]; simp only [Bool.false_eq_true, ite_false]
    have hSpe : (PreSail.readReg Register.SPESampleInFlight : SailM Bool) u = .ok false u := by
      simp only [PreSail.readReg_apply, hregsU, scope.noSPE]
    rw [bind_okS_rd hSpe]; simp only [Bool.false_eq_true, ite_false]
    cases hout : alt.outcome with
    | fault fk fl =>
      rw [hout] at agrees; unfold IsFault at hF; rw [agrees.2.1] at hF
      cases fk <;> cases hF
    | ok pa attrs ng gp =>
      rw [hout] at agrees
      have hpa : ad.paddress.address.toNat = pa := agrees.2.2.1
      obtain ⟨hmm, hbound, hPres⟩ := (hStep alt member).2 pa attrs ng gp hout
      refine result_after_ok_rd (P := Goal)
        (Runs.frameOk (FrameOk.bind (FrameOk.occ 1632)
          (fun l => FrameOk.undefBool l)) (fun _ _ fr => fr)) fun at0 u2 fr2 => ?_
      have hInv2 : Inv u2 :=
        hInvCongr _ _ hInvU fr2.1.symm fr2.2.1.symm fr2.2.2.2.2.2.2.symm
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
          else if aligned then pure (!ispair)
            else __IMPDEF_boolean "FEAT_LSE2: access is atomic"
      have hAtomic : (∃ atomic u3, atomicProg u2 = .ok atomic u3 ∧ Frame u2 u3 ∧
            (atomic = false →
              (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = false)) ∨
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
                by simp only [Bool.false_eq_true, ite_false]; exact impdef_lse2_rd u2,
                Frame.refl u2, fun _ => trivial⟩
            · exact Or.inl ⟨!ispair, u2, by simp only [ite_true]; rfl, Frame.refl u2,
                fun _ => trivial⟩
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
                rw [bind_okS_rd (by rw [bind_okS_rd hl]; exact hb12)]; rfl
              rw [bind_okS_rd h12]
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
                  by simp only [Bool.not_true, Bool.false_eq_true, ite_false]; rfl, fr2',
                  fun h => by cases h⟩
            · exact Or.inl ⟨true, u2,
                by simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]; rfl,
                Frame.refl u2, fun h => by cases h⟩
        · exact Or.inl ⟨true, u2, by simp only [ite_true]; rfl, Frame.refl u2, fun h => by cases h⟩
      change Goal ((atomicProg >>= _) u2)
      rcases hAtomic with ⟨atomic, u3a, hAtRun, fr23a, hNotSpec⟩ | ⟨tE, hAtErr, hDone⟩
      · rw [bind_okS_rd hAtRun]
        refine result_after_ok_rd (P := Goal)
          (Runs.frameOk (FrameOk.bind (FrameOk.occ 1633)
            (fun l => FrameOk.undefPMRS l)) (fun _ _ fr => fr)) fun ms1 u3 fr3a3 => ?_
        have frAll := (fr2.trans fr23a).trans fr3a3
        have hmemU3 : u3.mem = applyUpdate c.ee s.mem alt.update := frAll.2.1.trans hmemU
        have hregsU3 : u3.regs = s.regs := frAll.1.trans hregsU
        have htagsU3 : u3.tags = s.tags := frAll.2.2.2.2.2.2.trans htagsU
        have hInv3 : Inv u3
          := hInvCongr _ _ hInvU frAll.1.symm frAll.2.1.symm frAll.2.2.2.2.2.2.symm
        cases atomic
        · simp only [Bool.false_eq_true, ite_false]
          cases hPairAl : (aligned && ispair)
          · simp only [Bool.false_eq_true, ite_false]
            let loopInv (i : Nat)
                (p : AddressDescriptor × PhysMemRetStatus × BitVec (k * 8)) (t : State) : Prop :=
              (i < k → p.1.paddress.address.toNat = pa + i) ∧
              t.regs = u3.regs ∧ t.mem = u3.mem ∧ t.tags = u3.tags
            refine result_after_ok_rd (P := Goal)
              (Runs.bind ((runs_forIn_bounds_rd k _ loopInv ?step _ u3
                ⟨fun _ => by omega, rfl, rfl, rfl⟩ ?hr).mono
                fun b t h => Runs.pure h))
              fun p t ⟨_, hrt, hmt, htt⟩ => ?fin
            case fin =>
              exact Or.inl ⟨p.2.2, t, rfl,
                hInvCongr _ _ hInv3 hrt.symm hmt.symm htt.symm,
                alt, member, pa, attrs, ng, gp, hout, hmt.trans hmemU3,
                fun i hi => by rw [hmt, hmemU3]; exact hPres i hi⟩
            case hr =>
              rw [Int.toNatChecked_of_nonneg _ (by omega)]
              simp only [RangeFold.boundsFrom, IntRange.mk.injEq, true_and, and_true]
              omega
            case step =>
              intro i hi p t ⟨hpi0, hrt, hmt, htt⟩
              have hpi : p.1.paddress.address.toNat = pa + i := hpi0 hi
              have hgu := not_mmio_to_gu_rd (pa := pa + i) (k := 1) (Or.inl rfl)
                (by omega) (hmm i hi)
              have hadEq : p.1.paddress.address = BitVec.ofNat 56 (pa + i) := by
                apply BitVec.eq_of_toNat_eq
                simp [hpi, Nat.mod_eq_of_lt (by omega : pa + i < 2 ^ 56)]
              obtain ⟨r, t', hpmr, hnf, hmem', hregs', htags'⟩ :=
                physMemRead_run_rd p.1 1 acc t
                  (by rw [hadEq]; exact hgu.1) (by rw [hadEq]; exact hgu.2)
                  (fun j hj => by
                    rw [hpi, hmt, hmemU3, show j = 0 by omega, Nat.add_zero]; exact hPres i hi)
              refine Runs.bind ⟨r, t', hpmr, ?_⟩
              simp only [hnf, Bool.false_eq_true, ite_false]
              refine Runs.pure ⟨_, rfl, ?_, hregs'.trans hrt, hmem'.trans hmt, htags'.trans htt⟩
              intro hi1
              unfold Sail.BitVec.addInt
              rw [BitVec.toNat_add, hpi, show (BitVec.ofInt 56 1).toNat = 1 by decide,
                Nat.mod_eq_of_lt (by omega)]
              omega
          · simp only [ite_true]
            simp only [Bool.and_eq_true] at hPairAl
            have hk816 : k = 8 ∨ k = 16 := hp8 hPairAl.2 hPairAl.1 (hNotSpec rfl)
            have hSz816 : ArmFull.assert ((k == 8) || (k == 16))
                "sail-inputs/03-v8_base.sail:28041.37-28041.38" u3 = .ok () u3 := by
              rcases hk816 with rfl | rfl <;> rfl
            rw [bind_okS_rd hSz816]
            let halfsize : Nat := Sail.Int.toNatChecked (Int.ediv k 2)
            have hHalf : halfsize = 4 ∨ halfsize = 8 := by
              rcases hk816 with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
            have hHalfEq : 2 * halfsize = k := by rcases hk816 with rfl | rfl <;> rfl
            have hHalfK : halfsize = 1 ∨ halfsize = 2 ∨ halfsize = 4 ∨ halfsize = 8 ∨
                halfsize = 16 := by rcases hHalf with h | h <;> omega
            refine result_after_ok_rd (P := Goal)
              (Runs.bind (Runs.occLabel 1634 fun l u' frl =>
                (runs_map (Runs.frameOk (FrameOk.undefBV l _) fun _ u'' frv => frl.trans frv) :
                  Runs _ u' (fun _ u'' => Frame u3 u'')))) fun _ u4 fr34 => ?_
            refine result_after_ok_rd (P := Goal)
              (Runs.bind (Runs.occLabel 1635 fun l u' frl =>
                (runs_map (Runs.frameOk (FrameOk.undefBV l _) fun _ u'' frv => frl.trans frv) :
                  Runs _ u' (fun _ u'' => Frame u4 u'')))) fun _ u5 fr45 => ?_
            have fr35 := fr34.trans fr45
            have hmemU5 : u5.mem = applyUpdate c.ee s.mem alt.update := fr35.2.1.trans hmemU3
            have hgu1 := not_mmio_to_gu_rd hHalfK (by omega) (hmm 0 (by omega))
            have hadEq1 : ad.paddress.address = BitVec.ofNat 56 pa := by
              apply BitVec.eq_of_toNat_eq; simp [hpa, Nat.mod_eq_of_lt (by omega : pa < 2 ^ 56)]
            obtain ⟨r1, u6, hpmr1, hnf1, hmem6, hregs6, htags6⟩ :=
              physMemRead_run_rd ad halfsize acc u5
                (by rw [hadEq1]; exact hgu1.1) (by rw [hadEq1]; exact hgu1.2)
                (fun i hi => by rw [hpa, hmemU5]; exact hPres i (by omega))
            have hpmr1m : (((fun x => (x.1, Sail.BitVec.castWidth (m
              := 8 * (Sail.Int.toNatChecked (halfsize : Int))) x.2)) <$>
                PhysMemRead ad halfsize acc none) : SailM (PhysMemRetStatus × BitVec (8 *
                  (Sail.Int.toNatChecked (halfsize : Int))))) u5 =
                .ok (r1.1, Sail.BitVec.castWidth (m
                  := 8 * (Sail.Int.toNatChecked (halfsize : Int))) r1.2) u6 := by
              show EStateM.map _ _ u5 = _; simp only [EStateM.map, hpmr1]
            dsimp only [halfsize] at hpmr1m; rw [bind_okS_rd hpmr1m]
            simp only [hnf1, Bool.false_eq_true, ite_false]
            let ad2 : AddressDescriptor :=
              { ad with paddress :=
                  { ad.paddress with address := BitVec.addInt ad.paddress.address halfsize } }
            have hpa2 : ad2.paddress.address.toNat = pa + halfsize := by
              dsimp only [ad2]; unfold Sail.BitVec.addInt
              rw [BitVec.toNat_add, hpa, BitVec.toNat_ofInt]
              rcases hHalf with h | h <;> simp only [h] <;> omega
            have hgu2 := not_mmio_to_gu_rd hHalfK (by omega) (hmm halfsize (by omega))
            have hadEq2 : ad2.paddress.address = BitVec.ofNat 56 (pa + halfsize) := by
              apply BitVec.eq_of_toNat_eq
              simp [hpa2, Nat.mod_eq_of_lt (by omega : pa + halfsize < 2 ^ 56)]
            obtain ⟨r2, t, hpmr2, hnf2, hmemT, hregsT, htagsT⟩ :=
              physMemRead_run_rd ad2 halfsize acc u6
                (by rw [hadEq2]; exact hgu2.1) (by rw [hadEq2]; exact hgu2.2)
                (fun i hi => by
                  rw [hpa2, hmem6, hmemU5, Nat.add_assoc]; exact hPres (halfsize + i) (by omega))
            have hpmr2m : (((fun x => (x.1, Sail.BitVec.castWidth (m
              := 8 * (Sail.Int.toNatChecked (halfsize : Int))) x.2)) <$>
                PhysMemRead ad2 halfsize acc none) : SailM (PhysMemRetStatus × BitVec (8 *
                  (Sail.Int.toNatChecked (halfsize : Int))))) u6 =
                .ok (r2.1, Sail.BitVec.castWidth (m
                  := 8 * (Sail.Int.toNatChecked (halfsize : Int))) r2.2) t := by
              show EStateM.map _ _ u6 = _; simp only [EStateM.map, hpmr2]
            dsimp only [halfsize, ad2] at hpmr2m
            rw [bind_okS_rd hpmr2m]; simp only [hnf2, Bool.false_eq_true, ite_false]
            left; refine ⟨_, t, rfl, ?_, alt, member, pa, attrs, ng, gp, hout,
              hmemT.trans (hmem6.trans hmemU5),
              fun i hi => by rw [hmemT, hmem6, hmemU5]; exact hPres i hi⟩
            exact hInvCongr _ _ hInv3
                (hregsT.trans (hregs6.trans fr35.1)).symm
                (hmemT.trans (hmem6.trans fr35.2.1)).symm
                (htagsT.trans (htags6.trans fr35.2.2.2.2.2.2)).symm
        · simp only [ite_true]
          have hgu := not_mmio_to_gu_rd hk hbound (hmm 0 (by omega))
          have hadEq : ad.paddress.address = BitVec.ofNat 56 pa := by
            apply BitVec.eq_of_toNat_eq; simp [hpa, Nat.mod_eq_of_lt (by omega : pa < 2 ^ 56)]
          obtain ⟨r, t, hpmr, hnf, hmemT, hregsT, htagsT⟩ :=
            physMemRead_run_rd ad k acc u3
              (by rw [hadEq]; exact hgu.1) (by rw [hadEq]; exact hgu.2)
              (fun i hi => by rw [hpa, hmemU3]; exact hPres i hi)
          have hpmrm : (((fun x => (x.1, Sail.BitVec.castWidth (m := 8 * k) x.2)) <$>
              PhysMemRead ad k acc none) : SailM (PhysMemRetStatus × BitVec (8 * k))) u3 =
              .ok (r.1, Sail.BitVec.castWidth (m := 8 * k) r.2) t := by
            show EStateM.map _ _ u3 = _; simp only [EStateM.map, hpmr]
          rw [bind_okS_rd hpmrm]; simp only [hnf, Bool.false_eq_true, ite_false]
          left; refine ⟨_, t, rfl, hInvCongr _ _ hInv3 hregsT.symm hmemT.symm htagsT.symm,
            alt, member, pa, attrs, ng, gp, hout,
            hmemT.trans hmemU3, fun i hi => by rw [hmemT, hmemU3]; exact hPres i hi⟩
      · exact Or.inr ⟨tE, by
          change (atomicProg >>= _) u2 = _
          simp only [bind, EStateM.bind, hAtErr], hDone⟩
  · simp only [ite_true]
    obtain ⟨tshape, hacc⟩ := hsh hF
    have hnf' : (ad.fault.access.acctype == .AccessType_IFETCH) = false := by
      rw [hacc]; exact hnf
    obtain ⟨tE, hAb, hDone⟩ := hAbort ad.fault u hInvU tshape hnf'
    exact Or.inr ⟨tE, by simp only [bind, EStateM.bind, hAb], hDone⟩

private theorem inQuantity16_half_add_rd (va : BitVec 64) (h : Nat)
    (hh : h = 1 ∨ h = 2 ∨ h = 4 ∨ h = 8)
    (hal : IsAligned__1 va (h : Int) = true) :
    inQuantity16 va h ∧ inQuantity16 (BitVec.addInt va (h : Int)) h := by
  have hh5 : h = 1 ∨ h = 2 ∨ h = 4 ∨ h = 8 ∨ h = 16 := by
    rcases hh with rfl | rfl | rfl | rfl <;> omega
  have ha1 : isAligned va h = true := by
    cases ha : isAligned va h
    · exact absurd ((isAligned1_false va h hh5 ha).symm.trans hal) (by decide)
    · rfl
  have hmod : va.toNat % h = 0 := by unfold isAligned at ha1; simpa using ha1
  have hmod2 : (BitVec.addInt va (h : Int)).toNat % h = 0 := by
    rw [addInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hdvd : h ∣ 2 ^ 64 := by rcases hh with rfl | rfl | rfl | rfl <;> decide
    rw [Nat.mod_mod_of_dvd _ hdvd]
    have hlt : h < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.add_mod_right, hmod]
  have ha2 : isAligned (BitVec.addInt va (h : Int)) h = true := by
    unfold isAligned; simpa using hmod2
  exact ⟨inQuantity16_of_aligned hh5 ha1, inQuantity16_of_aligned hh5 ha2⟩

theorem memRead2_normal_or_taken
    {Inv Done : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (pair : Bool)
    (hInv : Inv s)
    (hInvCongr : ∀ t u, Inv t → t.regs = u.regs → t.mem = u.mem → t.tags = u.tags → Inv u)
    (hInvRegs : ∀ t, Inv t → t.regs = s.regs)
    (scope : InScope s va acc c)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hRcw : acc.rcw = false) (hLs64 : acc.ls64 = false) (memory : MemPremises s)
    (hTme : featureAt s.regs .FEAT_TME = false)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hp8 : pair = true → inQuantity16 va n →
      IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true →
      (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = false →
      n = 8 ∨ n = 16)
    (hChunk : ∀ (t : State) (addr : BitVec 64) (k : Nat) (aligned : Bool),
      Inv t → (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) → inQuantity16 addr k →
      ReadChunkCase s va n acc pair addr k aligned t →
      ∃ c' : Cfg, InScope t addr acc c' ∧
        (∀ alt ∈ (translate c' (memOf t) (accessOf acc aligned) addr).alts,
          Inv { t with mem := applyUpdate c'.ee t.mem alt.update } ∧
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < k, isMMIO (pa + i) = false) ∧ pa + k ≤ 2 ^ 56 ∧
            ∀ i < k, ((applyUpdate c'.ee t.mem alt.update).get? (pa + i)).isSome))
    (hAbort : ∀ (addr : BitVec 64) (fault : FaultRecord) (before : State),
      Inv before → TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      ∃ tE, AArch64_Abort addr fault before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE)
    (hAlignAbort : ∀ (addr : BitVec 64) (before : State),
      Inv before →
      ∃ tE, (do let f ← AlignmentFault acc; AArch64_Abort addr f) before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) :
    (∃ v t, Mem_read__2 va n acc pair false s = .ok v t ∧ Inv t) ∨
      (∃ tE, Mem_read__2 va n acc pair false s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) := by
  let Goal (res : EStateM.Result (Sail.Error exception) State (BitVec (n * 8))) :=
    (∃ v t, res = .ok v t ∧ Inv t) ∨
      (∃ tE, res = .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE)
  change Goal (Mem_read__2 va n acc pair false s)
  unfold Mem_read__2; dsimp only
  have hnotNV2 : (acc.acctype == .AccessType_NV2) = false := by
    rcases hTy with h | h <;> rw [h] <;> rfl
  refine result_after_ok_rd (P := Goal)
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1640) (fun l => FrameOk.undefConstraint l))
      (fun _ _ fr => fr)) fun _ t1 fr1 => ?_
  refine result_after_ok_rd (P := Goal)
    (Runs.bind (Runs.occLabel 1641 fun l u' frl =>
      (runs_map (Runs.frameOk (FrameOk.undefBV l _) fun _ u'' frv => frl.trans frv) :
        Runs _ u' (fun _ u'' => Frame t1 u'')))) fun valInit u1 fr2 => ?_
  have fr12 := fr1.trans fr2
  let halfsize : Nat := Sail.Int.toNatChecked (Int.ediv n 2)
  let alignment : Int := if pair then halfsize else n
  let aligned : Bool := IsAligned__1 va alignment
  have hAlGuard : Runs
      (if !aligned then AArch64_UnalignedAccessFaults acc va n else pure false)
      u1 (fun b u2 => Frame u1 u2 ∧
        (acc.exclusive = true → ¬ inQuantity16 va n → !aligned = true → b = true)) := by
    cases hAl : aligned
    · simpa only [hAl, Bool.not_false, ite_true] using
        (unalignedFaults_frame_rd scope hTy hRcw hLs64 memory hn fr12.1).mono
          (fun b u2 ⟨fr, hex⟩ => ⟨fr, fun h1 h2 _ => hex h1 h2⟩)
    · simp only [hAl, Bool.not_true, Bool.false_eq_true, ite_false]
      exact Runs.pure ⟨Frame.refl u1, fun _ _ h => by cases h⟩
  refine result_after_ok_rd (P := Goal) hAlGuard fun alFault u2 ⟨fr23, hExFault⟩ => ?_
  have fr13 := fr12.trans fr23
  have hInv2 : Inv u2 := hInvCongr _ _ hInv fr13.1.symm fr13.2.1.symm fr13.2.2.2.2.2.2.symm
  cases alFault
  · simp only [Bool.false_eq_true, ite_false, pure_bind]
    have finishRead : ∀ (prog : SailM (BitVec (n * 8))),
        ((∃ v t, prog u2 = .ok v t ∧ Inv t) ∨
          (∃ tE, prog u2 = .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE)) →
        Goal ((do
          let value_name ← prog
          let w__21 ← BigEndian acc.acctype
          let value_name : BitVec (n * 8) :=
            if w__21 then reverse_endianness value_name else value_name
          pure (Sail.BitVec.castWidth value_name)) u2) := by
      intro prog hprog
      rcases hprog with ⟨v, t, hok, hIt⟩ | ⟨tE, herr, hDone⟩
      · rw [bind_okS_rd hok]
        have hrt := hInvRegs t hIt
        rw [bind_okS_rd (LdstKit.BigEnd.bigEndian_run' acc.acctype hnotNV2 t
          ⟨by rw [hrt]; exact scope.execEL0, by rw [hrt]; exact scope.aarch64,
           by rw [hrt]; exact scope.noA32, by rw [hrt]; exact scope.aa64el0⟩)]
        have frBe := frame_bigEndState t
        exact Or.inl ⟨_, LdstKit.BigEnd.bigEndState t, rfl,
          hInvCongr _ _ hIt frBe.1.symm frBe.2.1.symm frBe.2.2.2.2.2.2.symm⟩
      · exact Or.inr ⟨tE, by simp only [bind, EStateM.bind, herr], hDone⟩
    refine finishRead _ ?_
    have runChunk : ∀ (t : State) (addr : BitVec 64) (k : Nat) (al p : Bool),
        Inv t → (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) → inQuantity16 addr k →
        (p = true → al = true →
          (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = false →
          k = 8 ∨ k = 16) →
        ReadChunkCase s va n acc pair addr k al t →
        (∃ v t', AArch64_MemSingle_read__1 addr k acc al p t = .ok v t' ∧ Inv t' ∧
          ∃ c', InScope t addr acc c' ∧
            ∃ alt ∈ (translate c' (memOf t) (accessOf acc al) addr).alts,
              ∃ pa a g p', alt.outcome = .ok pa a g p' ∧
                t'.mem = applyUpdate c'.ee t.mem alt.update ∧
                ∀ i < k, (t'.mem.get? (pa + i)).isSome) ∨
        (∃ tE, AArch64_MemSingle_read__1 addr k acc al p t =
          .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) := by
      intro t addr k al p hIt hk hq hpk hrc
      obtain ⟨c', hSc', hSt'⟩ := hChunk t addr k al hIt hk hq hrc
      have hrt := hInvRegs t hIt
      rcases memSingleReadP_step al p hIt hInvCongr hSc' hTy
        (hrt.symm ▸ memory.lse2) (hrt.symm ▸ memory.noMTE2) (hrt.symm ▸ hTme)
        hk hq hpk hSt' (hAbort addr) (hAlignAbort addr) with
        ⟨v, t', hok, hIt', alt, halt, pa, a, g, p', hout, hmem', hbk'⟩ | ⟨tE, herr, hDone⟩
      · exact Or.inl ⟨v, t', hok, hIt', c', hSc', alt, halt, pa, a, g, p', hout, hmem', hbk'⟩
      · exact Or.inr ⟨tE, herr, hDone⟩
    have scopeCongr : ∀ {t1 t2 : State} {addr c'}, t1.regs = t2.regs → t1.mem = t2.mem →
        InScope t1 addr acc c' → InScope t2 addr acc c' :=
      fun hr hm hsc => inScope_same_regs_mem hsc hr.symm hm.symm
    have scopeU2_of : ∀ {addr c'}, InScope u2 addr acc c' → InScope s addr acc c' :=
      fun hsc => scopeCongr fr13.1 fr13.2.1 hsc
    cases hHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8)
    · simp only [Bool.false_eq_true, ite_false]
      have hLse2 : HaveLSE2Ext () u2 = .ok true u2 := by
        rw [HaveLSE2Ext, feature_run, fr13.1, memory.lse2]
      have n16 : ((n : Int) ≤b 16) = true := by
        rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
      have hAllQ : (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false :
          SailM Bool) u2 = .ok (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 ==
            Align_bits va 16) u2 := by
        rw [bind_okS_rd hLse2]; simp only [ite_true]; unfold AllInAlignedQuantity
        rw [bind_okS_rd (show ArmFull.assert ((n : Int) ≤b 16) _ u2 = .ok () u2 by rw [n16]; rfl)]
        rfl
      rw [bind_okS_rd hAllQ]
      cases hInQ : (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 ==
          Align_bits va 16)
      · simp only [Bool.false_eq_true, ite_false]
        have hNotQ : ¬ inQuantity16 va n := by unfold inQuantity16; rw [hInQ]; decide
        have hn2 : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
          rcases hn with rfl | h | h | h | h
          · exact (hNotQ (inQuantity16_of (by omega) (by omega))).elim
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        have hHalf4 : halfsize = 1 ∨ halfsize = 2 ∨ halfsize = 4 ∨ halfsize = 8 := by
          rcases hn2 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        have hHalf5 : halfsize = 1 ∨ halfsize = 2 ∨ halfsize = 4 ∨ halfsize = 8 ∨
            halfsize = 16 := by rcases hHalf4 with h | h | h | h <;> omega
        cases hPA : (pair && aligned)
        · simp only [Bool.false_eq_true, ite_false]
          have hNotAl : IsAligned__1 va
              (if pair = true then (halfsize : Int) else (n : Int)) = false := by
            cases pair
            · simp only [Bool.false_eq_true, ite_false]
              apply isAligned1_false va n hn
              cases ha : isAligned va n
              · rfl
              · exact (hNotQ (inQuantity16_of_aligned hn ha)).elim
            · simpa only [Bool.true_and, aligned, alignment] using hPA
          have hNotExcl : acc.exclusive = false := by
            cases hex : acc.exclusive
            · rfl
            · have hbt := hExFault hex hNotQ (by simp [aligned, alignment, hNotAl])
              cases hbt
          rw [hNotAl]; simp only [Bool.false_eq_true, ite_false]
          have hnGt1 : (n >b 1) = true := by rcases hn2 with rfl | rfl | rfl | rfl <;> rfl
          rw [bind_okS_rd (show ArmFull.assert (n >b 1) _ u2 = .ok () u2 by rw [hnGt1]; rfl)]
          have hHalfOk : ArmFull.assert
              ((((halfsize == 1) || (halfsize == 2)) || (halfsize == 4)) || (halfsize == 8))
              "sail-inputs/03-v8_base.sail:28219.52-28219.53" u2 = .ok () u2 := by
            rcases hn2 with rfl | rfl | rfl | rfl <;> rfl
          rw [bind_okS_rd hHalfOk]
          refine result_after_ok_rd (P := Goal)
            (Runs.bind (Runs.occLabel 1642 fun l u' frl =>
              (runs_map (Runs.frameOk (FrameOk.undefBV l _) fun _ u'' frv => frl.trans frv) :
                Runs _ u' (fun _ u'' => Frame u2 u''))))
            fun _ u4 fr24 => ?_
          refine result_after_ok_rd (P := Goal)
            (Runs.bind (Runs.occLabel 1643 fun l u' frl =>
              (runs_map (Runs.frameOk (FrameOk.undefBV l _) fun _ u'' frv => frl.trans frv) :
                Runs _ u' (fun _ u'' => Frame u4 u''))))
            fun _ u5 fr45 => ?_
          have fr25 := fr24.trans fr45
          have hInv5 : Inv u5 := hInvCongr _ _ hInv2 fr25.1.symm fr25.2.1.symm fr25.2.2.2.2.2.2.symm
          have hw16 : (do let w ← HaveLRCPC3Ext (); pure (w && pair && false) : SailM Bool) u5 =
              .ok false u5 := by
            simp only [HaveLRCPC3Ext, feature_run, bind, EStateM.bind, pure, EStateM.pure,
              Bool.and_false]
          rw [bind_okS_rd hw16]; simp only [Bool.false_eq_true, ite_false]
          have hq0 : inQuantity16 va 1 := inQuantity16_of (by omega) (by omega)
          have hMem5 : u5.mem = s.mem := fr25.2.1.trans fr13.2.1
          have hrc0 : ReadChunkCase s va n acc pair va 1 false u5 :=
            .straddle0 hNotQ hHalves hNotExcl hNotAl rfl rfl rfl hMem5
          have hByte0 := runChunk u5 va 1 false false hInv5 (Or.inl rfl) hq0
            (fun h => by cases h) hrc0
          rcases hByte0 with
            ⟨v0, u6, hB0, hInv6, c0, hSc0, alt0, hAlt0, pa0, a0, g0, p0, hOk0, _, _⟩ |
            ⟨tE, hB0Err, hDone⟩
          · have hB0r : AArch64_MemSingle_read va 1 acc false u5 =
                .ok (Sail.BitVec.castWidth v0) u6 := by
              unfold AArch64_MemSingle_read; show EStateM.map _ _ u5 = _
              simp only [EStateM.map, hB0]
            rw [bind_okS_rd hB0r]
            have hSc0S : InScope s va acc c0 :=
              scopeCongr (fr25.1.trans fr13.1) (fr25.2.1.trans fr13.2.1) hSc0
            have hAlt0S : alt0 ∈ (translate c0 (memOf s) (accessOf acc false) va).alts := by
              have hm : memOf u5 = memOf s := by unfold memOf; rw [hMem5]
              rwa [hm] at hAlt0
            obtain ⟨dv, hcv⟩ := devpage2_run u6
            let cv := if (Sail.Int.toNatChecked dv == 0) then Constraint.Constraint_FAULT
              else Constraint.Constraint_NONE
            let u7 := bumpState 1195 u6
            rw [bind_okS_rd hcv]
            rw [bind_okS_rd (show ArmFull.assert _ _ u7 = .ok () u7 by split <;> rfl)]
            have hInv7 : Inv u7 := hInvCongr _ _ hInv6 rfl rfl rfl
            let al' := if BEq.beq cv Constraint.Constraint_NONE then true else false
            let rLoop : IntRange :=
              { start := (1 : Nat), stop := (Sail.Int.toNatChecked ((n : Int) - 1) : Nat),
                step := 1, step_pos := by omega }
            have hLoop := normalOrTaken_forIn_boundsFrom_rd (Done := Done) (r := rLoop) 1 (n - 1)
              (fun i value_name => do
                let w20 ← AArch64_MemSingle_read (BitVec.addInt va i) 1 acc al'
                let value_name := Sail.BitVec.updateSubrange value_name
                  (Sail.Int.toNatChecked (8 * i + 7)) (Sail.Int.toNatChecked (8 * i))
                  (Sail.BitVec.castWidth w20)
                pure (ForInStep.yield value_name))
              (fun _ _ t => Inv t)
              (fun i hi1 hi b t hIt => by
                have hq1 : inQuantity16 (BitVec.addInt va (i : Int)) 1 :=
                  inQuantity16_of (by omega) (by omega)
                have hrcI : ReadChunkCase s va n acc pair (BitVec.addInt va (i : Int)) 1 al' t :=
                  .straddleI hNotQ hHalves hNotExcl hNotAl rfl i hi1 (by omega) rfl
                    c0 hSc0S alt0 hAlt0S pa0 a0 g0 p0 hOk0
                unfold AArch64_MemSingle_read
                rcases runChunk t (BitVec.addInt va (i : Int)) 1 al' false hIt (Or.inl rfl) hq1
                    (fun h => by cases h) hrcI with
                  ⟨vi, t', hok, hIt', _⟩ | ⟨tE, herr, hDone⟩
                · exact Or.inl ⟨_, t', (by
                    simp only [bind, EStateM.bind, Functor.map, EStateM.map, hok]; rfl), hIt'⟩
                · exact Or.inr ⟨tE, (by
                    simp only [bind, EStateM.bind, Functor.map, EStateM.map, herr]), hDone⟩)
              (Sail.BitVec.updateSubrange valInit 7 0 (Sail.BitVec.castWidth v0)) u7 hInv7
              (by
                dsimp only [rLoop]; rw [Int.toNatChecked_of_nonneg _ (by omega)]
                simp only [RangeFold.boundsFrom, IntRange.mk.injEq, true_and, and_true]; omega)
            rcases hLoop with ⟨vFin, tFin, hok, hItFin⟩ | ⟨tE, herr, hDone⟩
            · dsimp only [al', cv, rLoop] at hok
              exact Or.inl ⟨vFin, tFin, by rw [bind_okS_rd hok]; rfl, hItFin⟩
            · dsimp only [al', cv, rLoop] at herr
              exact Or.inr ⟨tE, by simp only [bind, EStateM.bind] at herr ⊢; rw [herr], hDone⟩
          · exact Or.inr ⟨tE, (by
              unfold AArch64_MemSingle_read
              simp only [bind, EStateM.bind, Functor.map, EStateM.map, hB0Err]), hDone⟩
        · simp only [ite_true]
          simp only [Bool.and_eq_true] at hPA
          have hPairT : pair = true := hPA.1
          have hAlT : aligned = true := hPA.2
          have hAlHalf : IsAligned__1 va (halfsize : Int) = true := by
            simpa only [aligned, alignment, hPairT, ite_true] using hAlT
          have hHalfOk : ArmFull.assert
              ((((halfsize == 1) || (halfsize == 2)) || (halfsize == 4)) || (halfsize == 8))
              "sail-inputs/03-v8_base.sail:28204.52-28204.53" u2 = .ok () u2 := by
            rcases hn2 with rfl | rfl | rfl | rfl <;> rfl
          rw [bind_okS_rd hHalfOk]
          refine result_after_ok_rd (P := Goal)
            (Runs.bind (Runs.occLabel 1644 fun l u' frl =>
              (runs_map (Runs.frameOk (FrameOk.undefBV l _) fun _ u'' frv => frl.trans frv) :
                Runs _ u' (fun _ u'' => Frame u2 u'')))) fun _ u4 fr24 => ?_
          refine result_after_ok_rd (P := Goal)
            (Runs.bind (Runs.occLabel 1645 fun l u' frl =>
              (runs_map (Runs.frameOk (FrameOk.undefBV l _) fun _ u'' frv => frl.trans frv) :
                Runs _ u' (fun _ u'' => Frame u4 u'')))) fun _ u5 fr45 => ?_
          have fr25 := fr24.trans fr45
          have hInv5 : Inv u5 := hInvCongr _ _ hInv2 fr25.1.symm fr25.2.1.symm fr25.2.2.2.2.2.2.symm
          have hw8 : (do let w ← HaveLRCPC3Ext (); pure (w && false) : SailM Bool) u5 =
              .ok false u5 := by
            simp only [HaveLRCPC3Ext, feature_run, bind, EStateM.bind, pure, EStateM.pure,
              Bool.and_false]
          rw [bind_okS_rd hw8]; simp only [Bool.false_eq_true, ite_false]
          obtain ⟨hq1, hq2⟩ := inQuantity16_half_add_rd va halfsize hHalf4 hAlHalf
          have hMem5 : u5.mem = s.mem := fr25.2.1.trans fr13.2.1
          have hrc1 : ReadChunkCase s va n acc pair va halfsize true u5 :=
            .pairLo hPairT hNotQ hHalves rfl hAlHalf rfl rfl hMem5
          have hHalf1 := runChunk u5 va halfsize true false hInv5 hHalf5 hq1
            (fun h => by cases h) hrc1
          have hAlEq : IsAligned__1 va
              (if pair = true then (halfsize : Int) else (n : Int)) = true := by
            simpa only [aligned, alignment] using hAlT
          rw [hAlEq]
          unfold AArch64_MemSingle_read
          rcases hHalf1 with
            ⟨v1, u6, hH1, hInv6, c1, hSc1, alt1, hAlt1, pa1, a1, g1, p1, hOk1, hMem6, hBk1⟩ |
            ⟨tE, hErr1, hDone⟩
          · dsimp only [halfsize] at hH1
            have hSc1S : InScope s va acc c1 :=
              scopeCongr (fr25.1.trans fr13.1) (fr25.2.1.trans fr13.2.1) hSc1
            have hAlt1S : alt1 ∈ (translate c1 (memOf s) (accessOf acc true) va).alts := by
              have hm : memOf u5 = memOf s := by unfold memOf; rw [hMem5]
              rwa [hm] at hAlt1
            have hMem6S : u6.mem = applyUpdate c1.ee s.mem alt1.update := by
              rw [hMem6, hMem5]
            have hrc2 : ReadChunkCase s va n acc pair (BitVec.addInt va halfsize) halfsize true u6
              :=
              .pairHi hPairT hNotQ hHalves rfl hAlHalf rfl rfl c1 hSc1S alt1 hAlt1S
                pa1 a1 g1 p1 hOk1 hMem6S hBk1
            rcases runChunk u6 (BitVec.addInt va halfsize) halfsize true false hInv6 hHalf5 hq2
                (fun h => by cases h) hrc2 with
              ⟨v2, u7, hH2, hInv7, _⟩ | ⟨tE, hErr2, hDone⟩
            · dsimp only [halfsize] at hH2
              exact Or.inl ⟨_, u7, by
                simp only [bind, EStateM.bind, Functor.map, EStateM.map, pure, EStateM.pure,
                  hH1, hH2]; rfl, hInv7⟩
            · dsimp only [halfsize] at hErr2
              exact Or.inr ⟨tE, by
                simp only [bind, EStateM.bind, Functor.map, EStateM.map, pure, EStateM.pure,
                  hH1, hErr2], hDone⟩
          · dsimp only [halfsize] at hErr1
            exact Or.inr ⟨tE, by
              simp only [bind, EStateM.bind, Functor.map, EStateM.map, pure, EStateM.pure,
                hErr1], hDone⟩
      · simp only [ite_true]
        have hrcS : ReadChunkCase s va n acc pair va n aligned u2 :=
          .single hInQ hHalves rfl rfl fr13.2.1 rfl
        rcases runChunk u2 va n aligned pair hInv2 hn hInQ
            (fun hp hal hns
              => hp8 hp hInQ (by simpa only [aligned, alignment, hp, ite_true] using hal) hns)
            hrcS with
          ⟨v, t, hok, hIt, _⟩ | ⟨tE, herr, hDone⟩
        · exact Or.inl ⟨Sail.BitVec.castWidth v, t, by
            dsimp only [aligned, alignment, halfsize] at hok
            show EStateM.map _ _ u2 = _; simp only [EStateM.map, hok], hIt⟩
        · exact Or.inr ⟨tE, by
            dsimp only [aligned, alignment, halfsize] at herr
            show EStateM.map _ _ u2 = _; simp only [EStateM.map, herr], hDone⟩
    · simp only [ite_true]
      simp only [Bool.and_eq_true, beq_iff_eq] at hHalves
      obtain ⟨⟨hAsB, rfl⟩, hAl8⟩ := hHalves
      have hAs : acc.acctype = .AccessType_ASIMD := by
        revert hAsB; cases acc.acctype <;> intro h <;> first | rfl | exact absurd h (by decide)
      have h8 : va.toNat % 8 = 0 := by
        cases h : isAligned va 8
        · exact absurd ((isAligned1_false va 8 (by decide) h).symm.trans hAl8) (by decide)
        · unfold isAligned at h; simpa using h
      have hq1 : inQuantity16 va 8 := inQuantity16_of (by omega) (by omega)
      have h8eq : Int.toNatChecked (((16 : Nat) : Int).ediv 2) = 8 := rfl
      have hrc1 : ReadChunkCase s va 16 acc pair va 8 aligned u2 :=
        .simdLo hAs rfl h8 rfl rfl fr13.2.1 (by dsimp only [aligned, alignment, halfsize]; rfl)
      rcases runChunk u2 va 8 aligned pair hInv2 (by decide) hq1 (fun _ _ _ => Or.inl rfl) hrc1 with
        ⟨v1, u6, hH1, hInv6, c1, hSc1, alt1, hAlt1, pa1, a1, g1, p1, hOk1, hMem6, hBk1⟩ |
        ⟨tE, hErr1, hDone⟩
      · dsimp only [aligned, alignment, halfsize] at hH1
        have hH1Map : ((Sail.BitVec.castWidth (m
          := (Sail.Int.toNatChecked ((Int.toNatChecked (((16 : Nat) : Int).ediv 2)) : Int)) * 8) <$>
            AArch64_MemSingle_read__1 va (Int.toNatChecked (((16 : Nat) : Int).ediv 2)) acc
              (IsAligned__1 va (if pair = true then (Int.toNatChecked (((16 : Nat) : Int).ediv 2) :
                Int) else ((16 : Nat) : Int)))
              pair) : SailM (BitVec ((Sail.Int.toNatChecked ((Int.toNatChecked (((16 : Nat) :
                Int).ediv 2)) : Int)) * 8))) u2 =
            .ok (Sail.BitVec.castWidth v1) u6 := by
          show EStateM.map _ _ u2 = _; simp only [EStateM.map]
          rw [show AArch64_MemSingle_read__1 va (Int.toNatChecked (((16 : Nat) : Int).ediv 2)) acc
            (IsAligned__1 va (if pair = true then (Int.toNatChecked (((16 : Nat) : Int).ediv 2) :
              Int) else ((16 : Nat) : Int)))
            pair u2 = .ok v1 u6 from hH1]; rfl
        rw [bind_okS_rd hH1Map]
        have hSc1S : InScope s va acc c1 := scopeU2_of hSc1
        have hAlt1S : alt1 ∈ (translate c1 (memOf s) (accessOf acc aligned) va).alts := by
          have hm : memOf u2 = memOf s := by unfold memOf; rw [fr13.2.1]
          rwa [hm] at hAlt1
        have hMem6S : u6.mem = applyUpdate c1.ee s.mem alt1.update := by
          rw [hMem6, fr13.2.1]
        have hq2 : inQuantity16 (BitVec.addInt va 8) 8 := by
          apply inQuantity16_of _ (by omega)
          rw [show (8 : Int) = ((8 : Nat) : Int) from rfl, addInt_natCast,
            BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        have hrc2 : ReadChunkCase s va 16 acc pair (BitVec.addInt va 8) 8 aligned u6 :=
          .simdHi hAs rfl h8 rfl rfl (by dsimp only [aligned, alignment, halfsize]; rfl)
            c1 hSc1S alt1 hAlt1S pa1 a1 g1 p1 hOk1 hMem6S hBk1
        rcases runChunk u6 (BitVec.addInt va 8) 8 aligned pair hInv6 (by decide) hq2
            (fun _ _ _ => Or.inl rfl) hrc2 with
          ⟨v2, u7, hH2, hInv7, _⟩ | ⟨tE, hErr2, hDone⟩
        · dsimp only [aligned, alignment, halfsize] at hH2
          have hH2Map : ((Sail.BitVec.castWidth (m
            := (Sail.Int.toNatChecked ((Int.toNatChecked (((16 : Nat) : Int).ediv 2)) : Int)) * 8)
            <$>
              AArch64_MemSingle_read__1 (BitVec.addInt va (Int.toNatChecked (((16 : Nat) :
                Int).ediv 2)))
                (Int.toNatChecked (((16 : Nat) : Int).ediv 2)) acc
                (IsAligned__1 va (if pair = true then (Int.toNatChecked (((16 : Nat) : Int).ediv 2)
                  : Int) else ((16 : Nat) : Int)))
                pair) : SailM (BitVec ((Sail.Int.toNatChecked ((Int.toNatChecked (((16 : Nat) :
                  Int).ediv 2)) : Int)) * 8))) u6 =
              .ok (Sail.BitVec.castWidth v2) u7 := by
            show EStateM.map _ _ u6 = _; simp only [EStateM.map]
            rw [show AArch64_MemSingle_read__1 (BitVec.addInt va (Int.toNatChecked (((16 : Nat) :
              Int).ediv 2)))
              (Int.toNatChecked (((16 : Nat) : Int).ediv 2)) acc
              (IsAligned__1 va (if pair = true then (Int.toNatChecked (((16 : Nat) : Int).ediv 2) :
                Int) else ((16 : Nat) : Int)))
              pair u6 = .ok v2 u7 from hH2]; rfl
          rw [bind_okS_rd hH2Map]
          exact Or.inl ⟨_, u7, rfl, hInv7⟩
        · exact Or.inr ⟨tE, by
            dsimp only [aligned, alignment, halfsize] at hErr2
            simp only [bind, EStateM.bind, Functor.map, EStateM.map]
            rw [show AArch64_MemSingle_read__1 (BitVec.addInt va (Int.toNatChecked (((16 : Nat) :
              Int).ediv 2)))
              (Int.toNatChecked (((16 : Nat) : Int).ediv 2)) acc
              (IsAligned__1 va (if pair = true then (Int.toNatChecked (((16 : Nat) : Int).ediv 2) :
                Int) else ((16 : Nat) : Int)))
              pair u6 = .error (.User (.Error_ExceptionTaken ())) tE from hErr2], hDone⟩
      · exact Or.inr ⟨tE, by
          dsimp only [aligned, alignment, halfsize] at hErr1
          simp only [bind, EStateM.bind, Functor.map, EStateM.map]
          rw [show AArch64_MemSingle_read__1 va (Int.toNatChecked (((16 : Nat) : Int).ediv 2)) acc
            (IsAligned__1 va (if pair = true then (Int.toNatChecked (((16 : Nat) : Int).ediv 2) :
              Int) else ((16 : Nat) : Int)))
            pair u2 = .error (.User (.Error_ExceptionTaken ())) tE from hErr1], hDone⟩
  · simp only [ite_true]
    obtain ⟨tE, hAb, hDone⟩ := hAlignAbort va u2 hInv2
    right; refine ⟨tE, ?_, hDone⟩
    change ((do let f ← AlignmentFault acc; AArch64_Abort va f) >>= _) u2 = _
    simp only [bind, EStateM.bind] at hAb ⊢
    rw [hAb]

theorem memRead1_normal_or_taken
    {Inv Done : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (pair : Bool)
    (hInv : Inv s)
    (hInvCongr : ∀ t u, Inv t → t.regs = u.regs → t.mem = u.mem → t.tags = u.tags → Inv u)
    (hInvRegs : ∀ t, Inv t → t.regs = s.regs)
    (scope : InScope s va acc c)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hRcw : acc.rcw = false) (hLs64 : acc.ls64 = false) (memory : MemPremises s)
    (hTme : featureAt s.regs .FEAT_TME = false)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hp8 : pair = true → inQuantity16 va n →
      IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true →
      (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = false →
      n = 8 ∨ n = 16)
    (hChunk : ∀ (t : State) (addr : BitVec 64) (k : Nat) (aligned : Bool),
      Inv t → (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) → inQuantity16 addr k →
      ReadChunkCase s va n acc pair addr k aligned t →
      ∃ c' : Cfg, InScope t addr acc c' ∧
        (∀ alt ∈ (translate c' (memOf t) (accessOf acc aligned) addr).alts,
          Inv { t with mem := applyUpdate c'.ee t.mem alt.update } ∧
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < k, isMMIO (pa + i) = false) ∧ pa + k ≤ 2 ^ 56 ∧
            ∀ i < k, ((applyUpdate c'.ee t.mem alt.update).get? (pa + i)).isSome))
    (hAbort : ∀ (addr : BitVec 64) (fault : FaultRecord) (before : State),
      Inv before → TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      ∃ tE, AArch64_Abort addr fault before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE)
    (hAlignAbort : ∀ (addr : BitVec 64) (before : State),
      Inv before →
      ∃ tE, (do let f ← AlignmentFault acc; AArch64_Abort addr f) before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) :
    (∃ v t, Mem_read__1 va n acc pair s = .ok v t ∧ Inv t) ∨
      (∃ tE, Mem_read__1 va n acc pair s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) := by
  unfold Mem_read__1
  have sizeOk : ArmFull.assert
      (((((n == 1) || (n == 2)) || (n == 4)) || (n == 8)) || (n == 16))
      "sail-inputs/03-v8_base.sail:28184.48-28184.49" s = .ok () s := by
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [bind_okS_rd sizeOk]
  rcases memRead2_normal_or_taken pair hInv hInvCongr hInvRegs scope hTy hRcw hLs64 memory
      hTme hn hp8 hChunk hAbort hAlignAbort with
    ⟨v, t, hok, hIt⟩ | ⟨tE, herr, hDone⟩
  · exact Or.inl ⟨Sail.BitVec.castWidth v, t, by
      show EStateM.map _ _ s = _; simp only [EStateM.map, hok], hIt⟩
  · exact Or.inr ⟨tE, by show EStateM.map _ _ s = _; simp only [EStateM.map, herr], hDone⟩

theorem memRead_normal_or_taken
    {Inv Done : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg}
    (hInv : Inv s)
    (hInvCongr : ∀ t u, Inv t → t.regs = u.regs → t.mem = u.mem → t.tags = u.tags → Inv u)
    (hInvRegs : ∀ t, Inv t → t.regs = s.regs)
    (scope : InScope s va acc c)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hRcw : acc.rcw = false) (hLs64 : acc.ls64 = false) (memory : MemPremises s)
    (hTme : featureAt s.regs .FEAT_TME = false)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hChunk : ∀ (t : State) (addr : BitVec 64) (k : Nat) (aligned : Bool),
      Inv t → (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) → inQuantity16 addr k →
      ReadChunkCase s va n acc false addr k aligned t →
      ∃ c' : Cfg, InScope t addr acc c' ∧
        (∀ alt ∈ (translate c' (memOf t) (accessOf acc aligned) addr).alts,
          Inv { t with mem := applyUpdate c'.ee t.mem alt.update } ∧
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < k, isMMIO (pa + i) = false) ∧ pa + k ≤ 2 ^ 56 ∧
            ∀ i < k, ((applyUpdate c'.ee t.mem alt.update).get? (pa + i)).isSome))
    (hAbort : ∀ (addr : BitVec 64) (fault : FaultRecord) (before : State),
      Inv before → TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      ∃ tE, AArch64_Abort addr fault before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE)
    (hAlignAbort : ∀ (addr : BitVec 64) (before : State),
      Inv before →
      ∃ tE, (do let f ← AlignmentFault acc; AArch64_Abort addr f) before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) :
    (∃ v t, Mem_read va n acc s = .ok v t ∧ Inv t) ∨
      (∃ tE, Mem_read va n acc s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧ Done tE) := by
  unfold Mem_read
  have sizeOk : ArmFull.assert
      (((((n == 1) || (n == 2)) || (n == 4)) || (n == 8)) || (n == 16))
      "sail-inputs/03-v8_base.sail:28178.48-28178.49" s = .ok () s := by
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [bind_okS_rd sizeOk]
  rcases memRead2_normal_or_taken false hInv hInvCongr hInvRegs scope hTy hRcw hLs64 memory
      hTme hn (fun h => by cases h) hChunk hAbort hAlignAbort with
    ⟨v, t, hok, hIt⟩ | ⟨tE, herr, hDone⟩
  · exact Or.inl ⟨Sail.BitVec.castWidth v, t, by
      show EStateM.map _ _ s = _; simp only [EStateM.map, hok], hIt⟩
  · exact Or.inr ⟨tE, by show EStateM.map _ _ s = _; simp only [EStateM.map, herr], hDone⟩

end IsaWitness.ModelIface.Step.S3CallSub
