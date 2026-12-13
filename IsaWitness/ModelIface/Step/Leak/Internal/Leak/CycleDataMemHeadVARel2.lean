/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleDataMemHeadVA
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleDataMemHeadVA
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleMemCallDischargeRel2
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleMemCallDischargeRel2
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemHeadVA`: Head-VA extraction & reachability
    for release `Mem.Call`s

Proves that every successful release `Mem_read__2`, `Mem_set__2` (with `hi = false`), and
`MemAtomic` emits a non-empty `dataVATraceV2` whose head entry records `some va.toNat`, while
`AArch64_SetExclusiveMonitors` and `AArch64_ExclusiveMonitorsPass` emit empty `dataVATraceV2`
and empty `contentWrittenBytes`. Also exports `MemSingleReach` for `Mem_read__2` and `Mem_set__2`.
-/

namespace IsaWitness.Std.Leak.Rel2

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-! ## 1. Trace & `AArch64_TranslateAddress` VA helpers -/

/-- `dataVATraceV2` depends only on the value-erased event list. -/
theorem dataVATraceV2_eq_of_eraseValue_eq {l1 l2 : List Event}
    (h : l1.map eraseValue = l2.map eraseValue) :
    dataVATraceV2 l1 = dataVATraceV2 l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => cases h
  | cons e1 r1 ih =>
    cases l2 with
    | nil => cases h
    | cons e2 r2 =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hrest := ih h.2
      have h1 : dataVATraceV2 [e1] = dataVATraceV2 [e2] := by
        have he := h.1
        cases e1 <;> cases e2 <;> simp only [eraseValue, reduceCtorEq] at he
        all_goals
          try (cases he; rfl)
          try (simp only [Event.memWrite.injEq] at he; obtain ⟨_, rfl, rfl, rfl, _, _⟩ := he; rfl)
          try rfl
      have hcons1 : dataVATraceV2 (e1 :: r1) = dataVATraceV2 [e1] ++ dataVATraceV2 r1 :=
        dataVATraceV2_append [e1] r1
      have hcons2 : dataVATraceV2 (e2 :: r2) = dataVATraceV2 [e2] ++ dataVATraceV2 r2 :=
        dataVATraceV2_append [e2] r2
      rw [hcons1, hcons2, h1, hrest]

private def ReturnVA (va : BitVec 64) (m : SailM AddressDescriptor) : Prop :=
  ∀ s ad t, m s = .ok ad t → ad.vaddress = va

private theorem rva_bind {α : Type} {va : BitVec 64} {x : SailM α} {k : α → SailM AddressDescriptor}
    (hk : ∀ a, ReturnVA va (k a)) : ReturnVA va (x >>= k) :=
  fun s ad t h => by obtain ⟨a, u, _, ok⟩ := bind_ok_elim h; exact hk a u ad t ok

private theorem rva_ite {va : BitVec 64} (c : Prop) [Decidable c] {t e : SailM AddressDescriptor}
    (ht : ReturnVA va t) (he : ReturnVA va e) : ReturnVA va (if c then t else e) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact ht
  · exact he

/-- `AArch64_TranslateAddress va` always returns `ad.vaddress = va`. -/
theorem translateAddress_vaddress (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (size : Int) (s t : State) (ad : AddressDescriptor)
    (h : AArch64_TranslateAddress va acc aligned size s = .ok ad t) :
    ad.vaddress = va := by
  have hR : ReturnVA va (AArch64_TranslateAddress va acc aligned size) := by
    unfold AArch64_TranslateAddress
    refine rva_bind fun w1 => ?_
    dsimp only
    refine rva_ite _
      (rva_bind fun _ => rva_bind fun _ => rva_bind fun _ => rva_bind fun _ =>
        rva_bind fun _ => rva_bind fun _ => rva_bind fun _ => rva_bind fun _ =>
        rva_bind fun _ => rva_bind fun _ => rva_ite _
          (rva_bind fun _ => rva_bind fun _ => fun _ _ _ hp => by obtain ⟨rfl, _⟩ := pure_ok_elim
           hp; rfl)
          (rva_bind fun _ => fun _ _ _ hp => by obtain ⟨rfl, _⟩ := pure_ok_elim hp; rfl))
      (rva_bind fun _ => rva_bind fun _ => rva_bind fun _ => rva_bind fun _ =>
        rva_bind fun _ => rva_bind fun _ => rva_bind fun _ => rva_bind fun _ =>
        rva_bind fun _ => rva_ite _
          (rva_bind fun _ => rva_bind fun _ => fun _ _ _ hp => by obtain ⟨rfl, _⟩ := pure_ok_elim
           hp; rfl)
          (rva_bind fun _ => fun _ _ _ hp => by obtain ⟨rfl, _⟩ := pure_ok_elim hp; rfl))
  exact hR s ad t h

/-- Every release access type (`AccessType_GPR` or `AccessType_ASIMD`) produces an explicit
`isExplicitV2` read request. -/
theorem isReleaseAccType_readReq_explicit (acc : AccessDescriptor) (ti : Option TranslationInfo)
    (n : Nat) (va : BitVec 64) (pa : BitVec 56) (h : isReleaseAccType acc) :
    isExplicitV2 (read_request acc ti n va pa).access_kind = true := by
  rcases h.1 with h | h <;> simp [read_request, AccessDescriptor_to_Access_kind, h, isExplicitV2]

/-- Every release access type (`AccessType_GPR` or `AccessType_ASIMD`) produces an explicit
`isExplicitV2` write request. -/
theorem isReleaseAccType_writeReq_explicit (acc : AccessDescriptor) (ti : Option TranslationInfo)
    (n : Nat) (va : BitVec 64) (pa : BitVec 56) (v : BitVec (8 * n)) (h : isReleaseAccType acc) :
    isExplicitV2 (write_request acc ti n va pa v).access_kind = true := by
  rcases h.1 with h | h <;> simp [write_request, AccessDescriptor_to_Access_kind, h, isExplicitV2]

theorem lowEq_refl (s : State) : LowEq (fun _ => False) s s :=
  ⟨UserContentRegsEq.refl _, fun _ _ => rfl, rfl⟩

private theorem head?_append_of_some {α : Type} {l1 l2 : List α} {a : α}
    (h : l1.head? = some a) : (l1 ++ l2).head? = some a := by
  cases l1 with
  | nil => cases h
  | cons x xs => simpa using h

/-! ## 2. `PhysMemRead` / `PhysMemWrite` head-VA lemmas -/

/-- Outside GIC and UART, `PhysMemRead` with a release access type emits a single explicit
`.memRead` at `some ad.vaddress.toNat`. -/
theorem physMemRead_nonGic_head_va (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (hrelAcc : isReleaseAccType acc)
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (s t : State) (ret : PhysMemRetStatus) (val : BitVec (8 * n))
    (h1 : PhysMemRead ad n acc ti s = .ok (ret, val) t) :
    ret = CreatePhysMemRetStatus .Fault_None ∧ EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) =
        [(some ad.vaddress.toNat, n, false)] :=
      by
  have hG' : (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address
       (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this]; exact hG
  have hU' : (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address
       (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this]; exact hU
  have hPM : PhysMemRead ad n acc ti =
      (do
        let w__1 ← ConcurrencyInterfaceV1.sail_mem_read
          (read_request acc ti n ad.vaddress ad.paddress.address)
        pure (match w__1 with
          | Sail.Result.Ok (value, _) => (CreatePhysMemRetStatus Fault.Fault_None, value)
          | Sail.Result.Err statuscode =>
            (CreatePhysMemRetStatus statuscode,
              BitVec.castWidth (BitVec.zero (Int.toNatChecked (8 * ↑n)))))) := by
    unfold PhysMemRead; dsimp only
    split
    · next hc => exfalso; rw [Bool.and_eq_true] at hc
      exact absurd (hG'.symm.trans hc.2) Bool.false_ne_true
    · split
      · next hc => exact absurd (hU'.symm.trans hc) Bool.false_ne_true
      · rfl
  rw [hPM] at h1
  obtain ⟨w, u, o, h1'⟩ := bind_ok_elim h1
  obtain ⟨_, rfl⟩ := pure_ok_elim h1'
  let req := read_request acc ti n ad.vaddress ad.paddress.address
  obtain ⟨hp1, _, hd1, _, _, _⟩ :=
    explicit_sail_mem_read_pair req (fun _ => False) s s t t w w (lowEq_refl s) o o
  have hexp := isReleaseAccType_readReq_explicit acc ti n ad.vaddress ad.paddress.address hrelAcc
  have hreq_va : req.va.map (·.toNat) = some ad.vaddress.toNat := by simp [req, read_request]
  have hret := (physMemRead_nonGic_pair ad n acc ti hG (fun _ => False) s s t t (ret, val)
                (ret, val) (lowEq_refl s) (by rw [hPM]; exact h1) (by rw [hPM]; exact h1)).1
  refine ⟨hret, hp1, ?_⟩
  rw [hd1]; simp only [dataVATraceV2_memRead, req, hexp, ↓reduceIte, hreq_va]

/-- Outside GIC and UART, `PhysMemWrite` with a release access type emits a single explicit
`.memWrite` at `some ad.vaddress.toNat`. -/
theorem physMemWrite_nonGic_head_va (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) (v : BitVec (8 * n)) (hrelAcc : isReleaseAccType acc)
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (s t : State) (ret : PhysMemRetStatus)
    (h1 : PhysMemWrite ad n acc ti v s = .ok ret t) :
    ret = CreatePhysMemRetStatus .Fault_None ∧ EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) =
        [(some ad.vaddress.toNat, n, true)] :=
      by
  have hG' : (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address
       (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this]; exact hG
  have hU' : (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address
       (Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1)) 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
    have : Int.toNatChecked (↑(BitVec.length ad.paddress.address) - 1) = 55 := rfl
    rw [this]; exact hU
  have hPM : PhysMemWrite ad n acc ti v =
      (do
        let w__0 ← ConcurrencyInterfaceV1.sail_mem_write
          (write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v))
        pure (match w__0 with
          | Sail.Result.Ok _ => CreatePhysMemRetStatus Fault.Fault_None
          | Sail.Result.Err statuscode => CreatePhysMemRetStatus statuscode)) := by
    unfold PhysMemWrite; dsimp only
    split
    · next hc => exfalso; rw [Bool.and_eq_true] at hc
      exact absurd (hG'.symm.trans hc.2) Bool.false_ne_true
    · split
      · next hc => exact absurd (hU'.symm.trans hc) Bool.false_ne_true
      · rfl
  rw [hPM] at h1
  obtain ⟨w, u, o, h1'⟩ := bind_ok_elim h1
  obtain ⟨hret, rfl⟩ := pure_ok_elim h1'
  let req := write_request acc ti n ad.vaddress ad.paddress.address (Sail.BitVec.castWidth v)
  have hr := Mem.Store.sailMemWrite_run req (Sail.BitVec.castWidth v) rfl s
  have h1o : (PreSail.sail_mem_write req : SailM _) s = .ok w t := o
  rw [hr] at h1o; cases h1o
  let ev : Event :=
    .memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value req.tag
  have happ : ({ s with
      events := s.events.push ev,
      mem := (List.ofFn fun i : Fin n =>
              (req.pa.toNat + i.val, (Sail.BitVec.castWidth v : BitVec (8 * n)).extractLsb'
               (8 * i.val) 8)).foldl
        (fun m p => m.insert p.1 p.2) s.mem } : State).events.toList = s.events.toList ++ [ev] := by
        simp
  have hexp := isReleaseAccType_writeReq_explicit acc ti n ad.vaddress ad.paddress.address
      (Sail.BitVec.castWidth v) hrelAcc
  have hreq_va : req.va.map (·.toNat) = some ad.vaddress.toNat := by simp [req, write_request]
  refine ⟨by simpa using hret, EventsPrefix.of_append happ, ?_⟩
  rw [eventDelta_of_append happ]; simp only [ev, dataVATraceV2, req, hexp, ↓reduceIte, hreq_va,
                                             List.filterMap_cons, List.filterMap_nil]

/-! ## 3. `AArch64_SetExclusiveMonitors` and `AArch64_ExclusiveMonitorsPass` clean events -/

/-- `AArch64_SetExclusiveMonitors` emits zero explicit data events. -/
theorem setExclusive_events_clean (va : BitVec 64) (sz : Int) (s t : State)
    (hrel : DataMemRelease s)
    (h1 : AArch64_SetExclusiveMonitors va sz s = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [] := by
  unfold AArch64_SetExclusiveMonitors at h1
  obtain ⟨_, s1a, h1a, h1⟩ := bind_ok_elim h1
  have hs1a : s1a = { s with regs := Register.__ExclusiveMonitorSet.set true s.regs } := by
    simp only [ArmFull.writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet] at h1a
    cases h1a; rfl
  subst hs1a
  have hts_a : TScope { s with regs := Register.__ExclusiveMonitorSet.set true s.regs } :=
    tscope_of_setExcl (dataMemRelease_tscope hrel)
  obtain ⟨acc1, s1b, oc1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he1b, _, hr1b, _, hm1b, _, _⟩ :=
    (LQPLeaf.ArmFull.Functions.CreateAccDescExLDST .MemOp_LOAD false false).ok
        (fun _ => False) _ _ s1b s1b acc1 acc1 (lowEq_refl _) oc1 oc1
  have hacc_el : acc1.el = EL0 := createAccDescExLDST_el0 .MemOp_LOAD false false
      (s := { s with regs := Register.__ExclusiveMonitorSet.set true s.regs })
          (show (Register.PSTATE.get _).EL = EL0 from hrel.ctrl.atEL0) oc1
  have hts_b : TScope s1b := tscope_of_regs_eq hts_a hr1b
  obtain ⟨ua1, s1c, ou1, h1⟩ := bind_ok_elim h1
  have hu_lqp : LowEqPureAction
      (if !IsAligned__1 va sz then AArch64_UnalignedAccessFaults acc1 va sz else pure false) :=
    lqp_ite _ (fun _ => LQPLeaf.ArmFull.Functions.AArch64_UnalignedAccessFaults acc1 va sz) (fun _ => lqp_pure false)
  obtain ⟨_, he1c, _, hr1c, _, hm1c, _, _⟩ :=
    hu_lqp.ok (fun _ => False) s1b s1b s1c s1c ua1 ua1 (lowEq_refl _) ou1 ou1
  have hts_c : TScope s1c := tscope_of_regs_eq hts_b hr1c
  cases ua1 with
  | true =>
    simp only [↓reduceIte] at h1
    obtain ⟨_, _, hab1, _⟩ := bind_ok_elim h1
    obtain ⟨f, u, _, hab2⟩ := bind_ok_elim hab1
    exact absurd hab2 (abort_noOk va f u () _)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨ad1, s1d, ot1, h1⟩ := bind_ok_elim h1
    obtain ⟨_, rfl⟩ := pure_ok_elim h1
    have he1_eq : s1c.events = s.events := he1c.trans he1b
    have hdelta1 : eventDelta s t = eventDelta s1c t := by simp [eventDelta, he1_eq]
    have hm1c_eq : s1c.mem = s.mem := hm1c.trans hm1b
    have ⟨hp1, hng1⟩ := translateAddress_nonGicNonExplicit va acc1 (IsAligned__1 va sz) sz
      hacc_el s1c t ad1 hts_c.1.1 hts_c.1.2 hts_c.2.1 hts_c.2.2.1 hts_c.2.2.2 ot1
    have hclean := nonGicNonExplicit_to_dataVATraceV2_nil hng1
      (hrel.ctrl.noGicWalk s1c va acc1 (IsAligned__1 va sz) sz ad1 t hm1c_eq (by first
          | exact .inl (hr1c.trans hr1b)
          | exact .inr ⟨true, hr1c.trans hr1b⟩) hacc_el (createAccDescExLDST_release .MemOp_LOAD
                false false (x := { s with regs := Register.__ExclusiveMonitorSet.set true s.regs })
                    hrel.ctrl.atEL0 hrel.ctrl.noA32 hrel.ctrl.aa64 hrel.ctrl.secValid hrel.ctrl.nRW0
                        hrel.ctrl.secNS hrel.ctrl.tmeOff oc1) ot1)
    refine ⟨(EventsPrefix.of_eq he1_eq).trans hp1, ?_⟩
    rw [hdelta1]; exact hclean.2.2

/-- `AArch64_ExclusiveMonitorsPass` emits zero explicit data events. -/
theorem exclusivePass_events_clean (va : BitVec 64) (sz : Int) (s t : State) (pass : Bool)
    (hrel : DataMemRelease s)
    (h1 : AArch64_ExclusiveMonitorsPass va sz s = .ok pass t) :
    EventsPrefix s t ∧ dataVATraceV2 (eventDelta s t) = [] := by
  unfold AArch64_ExclusiveMonitorsPass at h1
  have hts_a : TScope s := dataMemRelease_tscope hrel
  obtain ⟨acc1, s1b, oc1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he1b, _, hr1b, _, hm1b, _, _⟩ :=
    (LQPLeaf.ArmFull.Functions.CreateAccDescExLDST .MemOp_STORE false false).ok
        (fun _ => False) s s s1b s1b acc1 acc1 (lowEq_refl _) oc1 oc1
  have hacc_el : acc1.el = EL0 :=
    createAccDescExLDST_el0 .MemOp_STORE false false hrel.ctrl.atEL0 oc1
  have hts_b : TScope s1b := tscope_of_regs_eq hts_a hr1b
  obtain ⟨ua1, s1c, ou1, h1⟩ := bind_ok_elim h1
  have hu_lqp : LowEqPureAction
      (if !IsAligned__1 va sz then AArch64_UnalignedAccessFaults acc1 va sz else pure false) :=
    lqp_ite _ (fun _ => LQPLeaf.ArmFull.Functions.AArch64_UnalignedAccessFaults acc1 va sz) (fun _ => lqp_pure false)
  obtain ⟨_, he1c, _, hr1c, _, hm1c, _, _⟩ :=
    hu_lqp.ok (fun _ => False) s1b s1b s1c s1c ua1 ua1 (lowEq_refl _) ou1 ou1
  have hts_c : TScope s1c := tscope_of_regs_eq hts_b hr1c
  cases ua1 with
  | true =>
    simp only [↓reduceIte] at h1
    obtain ⟨_, _, hab1, _⟩ := bind_ok_elim h1
    obtain ⟨f, u, _, hab2⟩ := bind_ok_elim hab1
    exact absurd hab2 (abort_noOk va f u () _)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    split at h1
    · obtain ⟨_, rfl⟩ := pure_ok_elim h1
      have he1_eq : t.events = s.events := he1c.trans he1b
      exact ⟨EventsPrefix.of_eq he1_eq, by simp [eventDelta, he1_eq, dataVATraceV2]⟩
    · obtain ⟨ad1, s1d, ot1, h1⟩ := bind_ok_elim h1
      cases hf : IsFault ad1 with
      | true =>
        simp only [hf, ↓reduceIte] at h1
        obtain ⟨_, _, hab, _⟩ := bind_ok_elim h1
        exact absurd hab (abort_noOk va ad1.fault s1d () _)
      | false =>
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at h1
        have htail_lqp :
            LowEqPureAction (do
              let passed ← IsExclusiveLocal ad1.paddress (ProcessorID ()) sz
              if passed && (ad1.memattrs.shareability != Shareability.Shareability_NSH) then
                IsExclusiveGlobal ad1.paddress (ProcessorID ()) sz
              else pure passed) :=
          lqp_bind (LQPLeaf.ArmFull.Functions.IsExclusiveLocal ad1.paddress (ProcessorID ()) sz) fun passed =>
            lqp_ite _ (fun _ => LQPLeaf.ArmFull.Functions.IsExclusiveGlobal ad1.paddress
                       (ProcessorID ()) sz)
              (fun _ => lqp_pure passed)
        have he_tail : t.events = s1d.events :=
          (htail_lqp.ok (fun _ => False) s1d s1d t t pass pass (lowEq_refl _) h1 h1).2.1
        have he1_eq : s1c.events = s.events := he1c.trans he1b
        have hm1c_eq : s1c.mem = s.mem := hm1c.trans hm1b
        have ⟨hp1, hng1⟩ := translateAddress_nonGicNonExplicit va acc1 (IsAligned__1 va sz) sz
          hacc_el s1c s1d ad1 hts_c.1.1 hts_c.1.2 hts_c.2.1 hts_c.2.2.1 hts_c.2.2.2 ot1
        have hclean := nonGicNonExplicit_to_dataVATraceV2_nil hng1
          (hrel.ctrl.noGicWalk s1c va acc1 (IsAligned__1 va sz) sz ad1 s1d hm1c_eq (by first
              | exact .inl (hr1c.trans hr1b)
              | exact .inr ⟨true, hr1c.trans hr1b⟩) hacc_el (createAccDescExLDST_release _ _ _
                    hrel.ctrl.atEL0 hrel.ctrl.noA32 hrel.ctrl.aa64 hrel.ctrl.secValid hrel.ctrl.nRW0
                        hrel.ctrl.secNS hrel.ctrl.tmeOff oc1) ot1)
        have hdelta : eventDelta s t = eventDelta s1c s1d := by simp [eventDelta, he1_eq, he_tail]
        refine ⟨(EventsPrefix.of_eq he1_eq).trans (hp1.trans (EventsPrefix.of_eq he_tail)), ?_⟩
        rw [hdelta]; exact hclean.2.2

/-! ## 4. `AArch64_MemSingle_read__1` and `AArch64_MemSingle_set__1` head-VA lemmas -/

private theorem forIn_loop_ep {β : Type} (range : IntRange)
    (R : Int → β → Prop)
    (body : Int → β → SailM (ForInStep β))
    (hf : ∀ i (hi : i ∈ range) b, R i b →
      ∀ s step u, body i b s = .ok step u →
        EventsPrefix s u ∧ (∀ b', step = .yield b' → R (i + range.step) b')) :
    ∀ (b : β) (idx : Int) (al : _) (s t : State) (b' : β),
      R idx b →
      IntRange.forIn'.loop range (fun i _ v => body i v) b idx al s = .ok b' t →
      EventsPrefix s t := by
  intro b idx al
  induction b, idx, al using IntRange.forIn'.loop.induct range with
  | case1 b idx al mem ih =>
    intro s t b' hR hrun
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem] at hrun
    obtain ⟨step, u, hstep, hcont⟩ := bind_ok_elim hrun
    obtain ⟨hpu, hR'⟩ := hf idx mem b hR s step u hstep
    cases step with
    | done d => obtain ⟨rfl, rfl⟩ := pure_ok_elim hcont; exact hpu
    | yield b1 => exact hpu.trans (ih b1 u t b' (hR' b1 rfl) hcont)
  | case2 b idx al out =>
    intro s t b' _ hrun
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out] at hrun
    obtain ⟨rfl, rfl⟩ := pure_ok_elim hrun
    exact EventsPrefix.refl _

/-- `AArch64_MemSingle_read__1 va` with a release access type emits a `dataVATraceV2` starting at
    `va`. -/
theorem memSingle_read_head_va (va : BitVec 64) (size : Nat) (acc : AccessDescriptor)
    (aligned ispair : Bool) (s t : State) (v : BitVec (size * 8))
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) (hrel : DataMemRelease s)
    (h1 : AArch64_MemSingle_read__1 va size acc aligned ispair s = .ok v t) :
    EventsPrefix s t ∧ ∃ k, (dataVATraceV2 (eventDelta s t)).head? = some (some va.toNat, k, false)
        :=
      by
  unfold AArch64_MemSingle_read__1 at h1
  obtain ⟨_, s1a, oa1, h1⟩ := bind_ok_elim h1
  obtain ⟨hsz, hs1a⟩ := assert_ok_elim _ _ oa1; subst s1a
  obtain ⟨val0, s1b, ou1, h1⟩ := bind_ok_elim h1
  have hlqp_ubv : LowEqPureAction
      (do (Sail.BitVec.castWidth) <$>
       (undefined_bitvector_at (← occLabel 1631) (Sail.Int.toNatChecked (size *i 8))) : SailM
           (BitVec (size * 8))) :=
    lqp_bind (lqp_occLabel 1631) fun lbl => lqp_map _ (lqp_choose_bv lbl _)
  obtain ⟨_, he1b, _, hr1b, _, hm1b, _, _⟩ :=
    hlqp_ubv.ok (fun _ => False) s s s1b s1b val0 val0 (lowEq_refl _) ou1 ou1
  obtain ⟨lse1, s1c, ol1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he1c, _, hr1c, _, hm1c, _, _⟩ :=
    (LQPLeaf.ArmFull.Functions.HaveLSE2Ext ()).ok (fun _ => False) s1b s1b s1c s1c lse1 lse1
        (lowEq_refl _) ol1 ol1
  dsimp only at h1
  obtain ⟨s1d, _, he1d, _, hr1d, hm1d, _, h1, _⟩ :=
    jp_lse_ok_elim
      (lqp_bind (LQPLeaf.ArmFull.Functions.AllInAlignedQuantity va size 16) fun w => lqp_assert w _)
      (lqp_assert _ _) (fun _ => False) s1c s1c t t v v (lowEq_refl _) h1 h1
  obtain ⟨mte1, s1e, om1, h1⟩ := bind_ok_elim h1
  have hr1_d : s1d.regs = s.regs := hr1d.trans (hr1c.trans hr1b)
  have hm1_d : s1d.mem = s.mem := hm1d.trans (hm1c.trans hm1b)
  have he1_d : s1d.events = s.events := he1d.trans (he1c.trans he1b)
  have hlqp_mte : LowEqPureAction (do pure ((← HaveMTE2Ext ()) && acc.tagchecked)) :=
    lqp_bind (LQPLeaf.ArmFull.Functions.HaveMTE2Ext ()) fun b => lqp_pure (b && acc.tagchecked)
  obtain ⟨_, he1e, _, hr1e, _, hm1e, _, _⟩ :=
    hlqp_mte.ok (fun _ => False) s1d s1d s1e s1e mte1 mte1 (lowEq_refl _) om1 om1
  have hmte1_false : mte1 = false := by
    obtain ⟨mb, u, omb, op⟩ := bind_ok_elim om1
    obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [hr1_d]; exact hrel.ctrl.mte2Off) omb
    obtain ⟨rfl, _⟩ := pure_ok_elim op; rfl
  subst hmte1_false
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨acc1', s1f, oa1', h1⟩ := bind_ok_elim h1
  obtain ⟨ha1', hs1f⟩ := pure_ok_elim oa1'; subst acc1'; subst s1f
  obtain ⟨ad1, s1g, ot1, h1⟩ := bind_ok_elim h1
  have hr1_e : s1e.regs = s.regs := hr1e.trans hr1_d
  have hm1_e : s1e.mem = s.mem := hm1e.trans hm1_d
  have he1_e : s1e.events = s.events := he1e.trans he1_d
  have hts_e : TScope s1e := tscope_of_regs_eq (dataMemRelease_tscope hrel) hr1_e
  have haux_g := translateAddress_preservesReleaseCtrl va acc aligned size ot1
  have hvad : ad1.vaddress = va := translateAddress_vaddress va acc aligned size s1e s1g ad1 ot1
  have ⟨hp_tr, hng_tr⟩ := translateAddress_nonGicNonExplicit va acc aligned size
    hel s1e s1g ad1 hts_e.1.1 hts_e.1.2 hts_e.2.1 hts_e.2.2.1 hts_e.2.2.2 ot1
  have hdv_tr : dataVATraceV2 (eventDelta s1e s1g) = [] :=
    (nonGicNonExplicit_to_dataVATraceV2_nil hng_tr
      (hrel.ctrl.noGicWalk s1e va acc aligned size ad1 s1g hm1_e (.inl (by assumption)) hel
       (by assumption) ot1)).2.2
  have hnf1 : IsFault ad1 = false := by
    cases hf : IsFault ad1 with
    | false => rfl
    | true =>
      rw [hf] at h1; simp only [↓reduceIte] at h1
      obtain ⟨_, _, hab, _⟩ := bind_ok_elim h1
      exact (abort_noOk _ _ _ _ _ hab).elim
  rw [hnf1] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨tme1, s1i, otme1, h1⟩ := bind_ok_elim h1
  obtain ⟨rfl, hs1i⟩ := haveTME_false (by rw [featureAt_congr haux_g.1,
                                              featureAt_congr (congrArg Regs.FeatureImpl hr1_e)];
                                              exact hrel.ctrl.tmeOff) otme1; subst s1i
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨mte1b, s1j, om1b, h1⟩ := bind_ok_elim h1
  have hmte1b : mte1b = false ∧ s1j = s1g := by
    obtain ⟨mb, u, omb, op⟩ := bind_ok_elim om1b
    obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [featureAt_congr haux_g.1,
                                                   featureAt_congr
                                                     (congrArg Regs.FeatureImpl hr1_e)]; exact
                                                     hrel.ctrl.mte2Off) omb
    obtain ⟨rfl, rfl⟩ := pure_ok_elim op; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, hs1j⟩ := hmte1b; subst s1j
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨spe1, s1k, ospe1, h1⟩ := bind_ok_elim h1
  obtain ⟨rfl, hs1k⟩ := readReg_speInFlight_false (by rw [haux_g.2,
                                                          hr1_e]; exact hrel.ctrl.speNotInFlight)
                                                          ospe1; subst s1k
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have hG_off := hrel.ctrl.noGicTrans s1e va acc aligned size ad1 s1g hm1_e (.inl (by assumption))
      hel (by assumption) ot1 (by assumption)
  have hU_off := hrel.ctrl.noUartTrans s1e va acc aligned size ad1 s1g hm1_e (.inl (by assumption))
      hel (by assumption) ot1 (by assumption)
  have hG0 : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
    simpa [bv_addInt_zero] using hG_off 0 (by omega) (by omega)
  have hU0 : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
    simpa [bv_addInt_zero] using hU_off 0 (by omega) (by omega)
  -- Peel at0, at1, ms0 (all LowEqPureAction)
  obtain ⟨at0, s1l, oat0, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he_at0, _, _, _, _, _, _⟩ :=
    (lqp_bind (lqp_occLabel 1632) fun l => lqp_choose_bool l).ok
        (fun _ => False) s1g s1g s1l s1l at0 at0 (lowEq_refl _) oat0 oat0
  have hlqp_atomic : LowEqPureAction
      (if (((BEq.beq ad1.memattrs.memtype MemType.MemType_Normal) &&
            (ad1.memattrs.inner.attrs == MemAttr_WB)) && (ad1.memattrs.outer.attrs == MemAttr_WB))
      then (pure true : SailM Bool)
      else
        if ((((acc.exclusive || acc.atomicop) || acc.acqsc) || acc.acqpc) || acc.relsc)
        then
          (do
            let w__13 ← (if (! aligned) then
                         (do let w__12 ← ConstrainUnpredictableBool
                          Unpredictable.Unpredictable_MISALIGNEDATOMIC
                          pure (! w__12)) else pure false)
            if w__13 then (do let w__14 ← AlignmentFault acc; AArch64_Abort va w__14; pure at0) else
              pure true)
        else
          if aligned then pure (! ispair) else __IMPDEF_boolean "FEAT_LSE2: access is atomic") := by
    split
    · exact lqp_pure true
    · split
      · refine lqp_bind ?_ fun w13 => ?_
        · split
          · exact lqp_bind (LQPLeaf.ArmFull.Functions.ConstrainUnpredictableBool _) fun b => lqp_pure (! b)
          · exact lqp_pure false
        · split
          · exact ⟨(fun _ _ _ _ _ _ _ _ h1 _ => by
              obtain ⟨_, _, _, ha⟩ := bind_ok_elim h1
              obtain ⟨_, _, hab, _⟩ := bind_ok_elim ha
              exact (abort_noOk _ _ _ _ _ hab).elim), trivial⟩
          · exact lqp_pure true
      · split
        · exact lqp_pure (! ispair)
        · exact lqp_impdef_lse2
  obtain ⟨at1, s1m, oat1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he_at1, _, _, _, _, _, _⟩ :=
    hlqp_atomic.ok (fun _ => False) s1l s1l s1m s1m at1 at1 (lowEq_refl _) oat1 oat1
  obtain ⟨ms0, s1n, oms0, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he_ms0, _, _, _, _, _, _⟩ :=
    (lqp_bind (lqp_occLabel 1633) fun l => lqp_undefined_PhysMemRetStatus l).ok
        (fun _ => False) s1m s1m s1n s1n ms0 ms0 (lowEq_refl _) oms0 oms0
  have he_pre : s1n.events = s1g.events := he_ms0.trans (he_at1.trans he_at0)
  have h_ep_sn : EventsPrefix s s1n :=
    ((EventsPrefix.of_eq he1_e).trans hp_tr).trans (EventsPrefix.of_eq he_pre)
  have hdv_sn : dataVATraceV2 (eventDelta s s1n) = [] := by
    have : eventDelta s s1n = eventDelta s1e s1g := by simp [eventDelta, he1_e, he_pre]
    rw [this]; exact hdv_tr
  cases at1 with
  | true =>
    obtain ⟨pr1, s1p, opm1, h1⟩ := bind_ok_elim h1
    simp only [Functor.map, EStateM.map] at opm1
    cases op1 : PhysMemRead ad1 size acc none s1n with
    | error _ _ => rw [op1] at opm1; cases opm1
    | ok rv1 u1 =>
      rw [op1] at opm1; cases opm1
      obtain ⟨hret1, hp_pm1, hdv_pm1⟩ :=
        physMemRead_nonGic_head_va ad1 size acc none hrelAcc hG0 hU0 s1n s1p rv1.1 rv1.2 op1
      dsimp +zeta only at h1
      rw [hret1, isFault2_none] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨_, rfl⟩ := pure_ok_elim h1
      refine ⟨h_ep_sn.trans hp_pm1, size, ?_⟩
      rw [eventDelta_concat h_ep_sn hp_pm1, dataVATraceV2_append, hdv_sn, List.nil_append,
          hdv_pm1, hvad]
      rfl
  | false =>
    cases hap : (aligned && ispair) with
    | true =>
      simp only [hap, ↓reduceIte] at h1
      obtain ⟨_, s1p, o1p, h1⟩ := bind_ok_elim h1
      obtain ⟨_, hs1p⟩ := assert_ok_elim _ _ o1p; subst s1p
      obtain ⟨_, s1q, o1q, h1⟩ := bind_ok_elim h1
      obtain ⟨_, he_q, _, _, _, _, _, _⟩ :=
        (lqp_bind (lqp_occLabel 1634) fun l => lqp_map _ (lqp_choose_bv l _)).ok
            (fun _ => False) s1n s1n s1q s1q _ _ (lowEq_refl _) o1q o1q
      obtain ⟨_, s1r, o1r, h1⟩ := bind_ok_elim h1
      obtain ⟨_, he_r, _, _, _, _, _, _⟩ :=
        (lqp_bind (lqp_occLabel 1635) fun l => lqp_map _ (lqp_choose_bv l _)).ok
            (fun _ => False) s1q s1q s1r s1r _ _ (lowEq_refl _) o1r o1r
      have he_qr : s1r.events = s1n.events := he_r.trans he_q
      obtain ⟨pr1, s1s, opm1, h1⟩ := bind_ok_elim h1
      simp only [Functor.map, EStateM.map] at opm1
      let hs0 : Nat := Sail.Int.toNatChecked (Int.ediv (↑size) 2)
      cases op1 : PhysMemRead ad1 hs0 acc none s1r with
      | error _ _ => rw [op1] at opm1; cases opm1
      | ok rv1 u1 =>
        rw [op1] at opm1; cases opm1
        obtain ⟨hret1, hp_pm1, hdv_pm1⟩ :=
          physMemRead_nonGic_head_va ad1 hs0 acc none hrelAcc hG0 hU0 s1r s1s rv1.1 rv1.2 op1
        dsimp +zeta only at h1
        rw [hret1, isFault2_none] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        have h_ep_rest : EventsPrefix s1s t := by
          obtain ⟨pr2, s1u, opm2, h1⟩ := bind_ok_elim h1
          simp only [Functor.map, EStateM.map] at opm2
          let ad_hi : AddressDescriptor :=
              { ad1 with paddress :=
                { ad1.paddress with address := BitVec.addInt ad1.paddress.address ↑hs0 } }
          cases op2 : PhysMemRead ad_hi hs0 acc none s1s with
          | error _ _ => rw [op2] at opm2; cases opm2
          | ok rv2 u2 =>
            rw [op2] at opm2; cases opm2
            have hhs := memSingle_halfsize_lt_16 hsz
            have hG_hi := hG_off _ hhs.1 hhs.2
            have hU_hi := hU_off _ hhs.1 hhs.2
            obtain ⟨hret2, hp_pm2,
                    _⟩ := physMemRead_nonGic_head_va ad_hi hs0 acc none hrelAcc hG_hi hU_hi s1s s1u
                    rv2.1 rv2.2 op2
            dsimp +zeta only at h1
            rw [hret2, isFault2_none] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
            obtain ⟨_, rfl⟩ := pure_ok_elim h1
            exact hp_pm2
        have h_ep_sr : EventsPrefix s s1r := h_ep_sn.trans (EventsPrefix.of_eq he_qr)
        have hdv_sr : dataVATraceV2 (eventDelta s s1r) = [] := by
          have : eventDelta s s1r = eventDelta s s1n := by simp [eventDelta, he_qr]
          rw [this]; exact hdv_sn
        refine ⟨h_ep_sr.trans (hp_pm1.trans h_ep_rest), hs0, ?_⟩
        rw [eventDelta_concat h_ep_sr (hp_pm1.trans h_ep_rest), dataVATraceV2_append, hdv_sr,
            List.nil_append,
            eventDelta_concat hp_pm1 h_ep_rest, dataVATraceV2_append, hdv_pm1, hvad]
        rfl
    | false =>
      simp only [hap, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨loop_res, s1q, oloop, h1⟩ := bind_ok_elim h1
      obtain ⟨_, rfl⟩ := pure_ok_elim h1
      have hstop16 := memSingle_stop_lt_16 hsz
      have hpos : (0 : Int) ≤ ↑(Int.toNatChecked (↑size - 1)) := by omega
      let rng : IntRange := { start := 0, stop := ↑(Int.toNatChecked (↑size - 1)), step := 1 }
      obtain ⟨loop_vars, s1q', oloop, h_lv⟩ := bind_ok_elim oloop
      obtain ⟨rfl, rfl⟩ := pure_ok_elim h_lv
      simp only [forIn, forIn', IntRange.forIn'] at oloop
      rw [IntRange.forIn'.loop.eq_1] at oloop
      have hmem0 : (↑(0 : Nat) : Int) ∈
          ({ start := ↑(0 : Nat), stop := ↑(Int.toNatChecked (↑size - 1)), step := 1 } : IntRange)
              := by
        simp [Membership.mem]
      rw [dite_eq_left hmem0] at oloop
      obtain ⟨step0, u0, hstep0, hcont0⟩ := bind_ok_elim oloop
      obtain ⟨pr0, s0a, opm0, hstep0⟩ := bind_ok_elim hstep0
      obtain ⟨hret0, hp_pm0, hdv_pm0⟩ :=
        physMemRead_nonGic_head_va ad1 1 acc none hrelAcc hG0 hU0 s1n s0a pr0.1 pr0.2 opm0
      rw [hret0, isFault2_none] at hstep0; simp only [Bool.false_eq_true, ↓reduceIte] at hstep0
      obtain ⟨rfl, hu0⟩ := pure_ok_elim hstep0; subst u0
      let R : Int → AddressDescriptor × PhysMemRetStatus × BitVec (size * 8) → Prop :=
        fun i x => x.1.paddress.address = BitVec.addInt ad1.paddress.address i
      have h_ep_rest : EventsPrefix s0a t := by
        refine forIn_loop_ep rng R _ ?_ _ 1 _ s0a t loop_res (by simp [R, bv_addInt_zero]) hcont0
        intro i hi x hR s' st' u' hbi
        have hi' : (0 : Int) ≤ i ∧ i ≤ ↑(Int.toNatChecked (↑size - 1)) := by simpa [rng] using hi.1
        have hi0 : 0 ≤ i := hi'.1
        have hi16 : i < 16 := Int.lt_of_le_of_lt hi'.2 hstop16
        have hGi :
            (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb x.1.paddress.address 55 16) ==
            Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
          rw [hR]; exact hG_off i hi0 hi16
        have hUi :
            (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb x.1.paddress.address 55 16) ==
            Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
          rw [hR]; exact hU_off i hi0 hi16
        obtain ⟨pri, si, opmi, hbi⟩ := bind_ok_elim hbi
        obtain ⟨hreti, hpi, _⟩ :=
          physMemRead_nonGic_head_va x.1 1 acc none hrelAcc hGi hUi s' si pri.1 pri.2 opmi
        rw [hreti, isFault2_none] at hbi; simp only [Bool.false_eq_true, ↓reduceIte] at hbi
        obtain ⟨rfl, rfl⟩ := pure_ok_elim hbi
        refine ⟨hpi, fun b' hb' => ?_⟩
        cases hb'
        simp [R, rng, hR, bv_addInt_addInt]
      refine ⟨h_ep_sn.trans (hp_pm0.trans h_ep_rest), 1, ?_⟩
      rw [eventDelta_concat h_ep_sn (hp_pm0.trans h_ep_rest), dataVATraceV2_append, hdv_sn,
          List.nil_append,
          eventDelta_concat hp_pm0 h_ep_rest, dataVATraceV2_append, hdv_pm0, hvad]
      rfl

/-- `AArch64_MemSingle_set__1 va` with a release access type emits a `dataVATraceV2` starting at
    `va`. -/
theorem memSingle_set_head_va (va : BitVec 64) (size : Nat) (acc : AccessDescriptor)
    (aligned ispair : Bool) (v : BitVec (size * 8)) (s t : State)
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) (hrel : DataMemRelease s)
    (h1 : AArch64_MemSingle_set__1 va size acc aligned ispair v s = .ok () t) :
    EventsPrefix s t ∧ ∃ k, (dataVATraceV2 (eventDelta s t)).head? = some (some va.toNat, k, true)
        :=
      by
  unfold AArch64_MemSingle_set__1 at h1
  obtain ⟨_, s1a, oa1, h1⟩ := bind_ok_elim h1
  obtain ⟨hsz, hs1a⟩ := assert_ok_elim _ _ oa1; subst s1a
  obtain ⟨lse1, s1c, ol1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he1c, _, hr1c, _, hm1c, _, _⟩ :=
    (LQPLeaf.ArmFull.Functions.HaveLSE2Ext ()).ok (fun _ => False) s s s1c s1c lse1 lse1
        (lowEq_refl _) ol1 ol1
  dsimp only at h1
  obtain ⟨s1d, _, he1d, _, hr1d, hm1d, _, h1, _⟩ :=
    jp_lse_ok_elim
      (lqp_bind (LQPLeaf.ArmFull.Functions.AllInAlignedQuantity va size 16) fun w => lqp_assert w _)
      (lqp_assert _ _) (fun _ => False) s1c s1c t t () () (lowEq_refl _) h1 h1
  obtain ⟨mte1, s1e, om1, h1⟩ := bind_ok_elim h1
  have hr1_d : s1d.regs = s.regs := hr1d.trans hr1c
  have hm1_d : s1d.mem = s.mem := hm1d.trans hm1c
  have he1_d : s1d.events = s.events := he1d.trans he1c
  have hlqp_mte : LowEqPureAction (do pure ((← HaveMTE2Ext ()) && acc.tagchecked)) :=
    lqp_bind (LQPLeaf.ArmFull.Functions.HaveMTE2Ext ()) fun b => lqp_pure (b && acc.tagchecked)
  obtain ⟨_, he1e, _, hr1e, _, hm1e, _, _⟩ :=
    hlqp_mte.ok (fun _ => False) s1d s1d s1e s1e mte1 mte1 (lowEq_refl _) om1 om1
  have hmte1_false : mte1 = false := by
    obtain ⟨mb, u, omb, op⟩ := bind_ok_elim om1
    obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [hr1_d]; exact hrel.ctrl.mte2Off) omb
    obtain ⟨rfl, _⟩ := pure_ok_elim op; rfl
  subst hmte1_false
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨acc1', s1f, oa1', h1⟩ := bind_ok_elim h1
  obtain ⟨ha1', hs1f⟩ := pure_ok_elim oa1'; subst acc1'; subst s1f
  obtain ⟨ad1, s1g, ot1, h1⟩ := bind_ok_elim h1
  have hr1_e : s1e.regs = s.regs := hr1e.trans hr1_d
  have hm1_e : s1e.mem = s.mem := hm1e.trans hm1_d
  have he1_e : s1e.events = s.events := he1e.trans he1_d
  have hts_e : TScope s1e := tscope_of_regs_eq (dataMemRelease_tscope hrel) hr1_e
  have haux_g := translateAddress_preservesReleaseCtrl va acc aligned size ot1
  have hvad : ad1.vaddress = va := translateAddress_vaddress va acc aligned size s1e s1g ad1 ot1
  have ⟨hp_tr, hng_tr⟩ := translateAddress_nonGicNonExplicit va acc aligned size
    hel s1e s1g ad1 hts_e.1.1 hts_e.1.2 hts_e.2.1 hts_e.2.2.1 hts_e.2.2.2 ot1
  have hdv_tr : dataVATraceV2 (eventDelta s1e s1g) = [] :=
    (nonGicNonExplicit_to_dataVATraceV2_nil hng_tr
      (hrel.ctrl.noGicWalk s1e va acc aligned size ad1 s1g hm1_e (.inl (by assumption)) hel
       (by assumption) ot1)).2.2
  have hnf1 : IsFault ad1 = false := by
    cases hf : IsFault ad1 with
    | false => rfl
    | true =>
      rw [hf] at h1; simp only [↓reduceIte] at h1
      obtain ⟨_, _, hab, _⟩ := bind_ok_elim h1
      exact (abort_noOk _ _ _ _ _ hab).elim
  rw [hnf1] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨tme1, s1i, otme1, h1⟩ := bind_ok_elim h1
  obtain ⟨rfl, hs1i⟩ := haveTME_false (by rw [featureAt_congr haux_g.1,
                                              featureAt_congr (congrArg Regs.FeatureImpl hr1_e)];
                                              exact hrel.ctrl.tmeOff) otme1; subst s1i
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨mte1b, s1j, om1b, h1⟩ := bind_ok_elim h1
  have hmte1b : mte1b = false ∧ s1j = s1g := by
    obtain ⟨mb, u, omb, op⟩ := bind_ok_elim om1b
    obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [featureAt_congr haux_g.1,
                                                   featureAt_congr
                                                     (congrArg Regs.FeatureImpl hr1_e)]; exact
                                                     hrel.ctrl.mte2Off) omb
    obtain ⟨rfl, rfl⟩ := pure_ok_elim op; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, hs1j⟩ := hmte1b; subst s1j
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨spe1, s1k, ospe1, h1⟩ := bind_ok_elim h1
  obtain ⟨rfl, hs1k⟩ := readReg_speInFlight_false (by rw [haux_g.2,
                                                          hr1_e]; exact hrel.ctrl.speNotInFlight)
                                                          ospe1; subst s1k
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have hG_off := hrel.ctrl.noGicTrans s1e va acc aligned size ad1 s1g hm1_e (.inl (by assumption))
      hel (by assumption) ot1 (by assumption)
  have hU_off := hrel.ctrl.noUartTrans s1e va acc aligned size ad1 s1g hm1_e (.inl (by assumption))
      hel (by assumption) ot1 (by assumption)
  have hG0 : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
    simpa [bv_addInt_zero] using hG_off 0 (by omega) (by omega)
  have hU0 : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad1.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
    simpa [bv_addInt_zero] using hU_off 0 (by omega) (by omega)
  -- Peel ms0, at0, at1 (all LowEqPureAction)
  obtain ⟨ms0, s1l, oms0, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he_ms0, _, _, _, _, _, _⟩ :=
    (lqp_bind (lqp_occLabel 1636) fun l => lqp_undefined_PhysMemRetStatus l).ok
        (fun _ => False) s1g s1g s1l s1l ms0 ms0 (lowEq_refl _) oms0 oms0
  obtain ⟨at0, s1m, oat0, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he_at0, _, _, _, _, _, _⟩ :=
    (lqp_bind (lqp_occLabel 1637) fun l => lqp_choose_bool l).ok
        (fun _ => False) s1l s1l s1m s1m at0 at0 (lowEq_refl _) oat0 oat0
  have hlqp_atomic : LowEqPureAction
      (if (((BEq.beq ad1.memattrs.memtype MemType.MemType_Normal) &&
            (ad1.memattrs.inner.attrs == MemAttr_WB)) && (ad1.memattrs.outer.attrs == MemAttr_WB))
      then (pure true : SailM Bool)
      else
        if ((((acc.exclusive || acc.atomicop) || acc.acqsc) || acc.acqpc) || acc.relsc)
        then
          (do
            let w__13 ← (if (! aligned) then
                         (do let w__12 ← ConstrainUnpredictableBool
                          Unpredictable.Unpredictable_MISALIGNEDATOMIC
                          pure (! w__12)) else pure false)
            if w__13 then (do let w__14 ← AlignmentFault acc; AArch64_Abort va w__14; pure at0) else
              pure true)
        else
          if aligned then pure (! ispair) else __IMPDEF_boolean "FEAT_LSE2: access is atomic") := by
    split
    · exact lqp_pure true
    · split
      · refine lqp_bind ?_ fun w13 => ?_
        · split
          · exact lqp_bind (LQPLeaf.ArmFull.Functions.ConstrainUnpredictableBool _) fun b => lqp_pure (! b)
          · exact lqp_pure false
        · split
          · exact ⟨(fun _ _ _ _ _ _ _ _ h1 _ => by
              obtain ⟨_, _, _, ha⟩ := bind_ok_elim h1
              obtain ⟨_, _, hab, _⟩ := bind_ok_elim ha
              exact (abort_noOk _ _ _ _ _ hab).elim), trivial⟩
          · exact lqp_pure true
      · split
        · exact lqp_pure (! ispair)
        · exact lqp_impdef_lse2
  obtain ⟨at1, s1n, oat1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, he_at1, _, _, _, _, _, _⟩ :=
    hlqp_atomic.ok (fun _ => False) s1m s1m s1n s1n at1 at1 (lowEq_refl _) oat1 oat1
  have he_pre : s1n.events = s1g.events := he_at1.trans (he_at0.trans he_ms0)
  have h_ep_sn : EventsPrefix s s1n :=
    ((EventsPrefix.of_eq he1_e).trans hp_tr).trans (EventsPrefix.of_eq he_pre)
  have hdv_sn : dataVATraceV2 (eventDelta s s1n) = [] := by
    have : eventDelta s s1n = eventDelta s1e s1g := by simp [eventDelta, he1_e, he_pre]
    rw [this]; exact hdv_tr
  cases at1 with
  | true =>
    obtain ⟨ret1, s1p, opm1, h1⟩ := bind_ok_elim h1
    obtain ⟨hret1, hp_pm1, hdv_pm1⟩ :=
      physMemWrite_nonGic_head_va ad1 size acc none _ hrelAcc hG0 hU0 s1n s1p ret1 opm1
    rw [hret1, isFault2_none] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨_, rfl⟩ := pure_ok_elim h1
    refine ⟨h_ep_sn.trans hp_pm1, size, ?_⟩
    rw [eventDelta_concat h_ep_sn hp_pm1, dataVATraceV2_append, hdv_sn, List.nil_append, hdv_pm1,
        hvad]
    rfl
  | false =>
    cases hap : (aligned && ispair) with
    | true =>
      simp only [hap, ↓reduceIte] at h1
      obtain ⟨_, s1p, o1p, h1⟩ := bind_ok_elim h1
      obtain ⟨_, hs1p⟩ := assert_ok_elim _ _ o1p; subst s1p
      obtain ⟨_, s1q, o1q, h1⟩ := bind_ok_elim h1
      obtain ⟨_, he_q, _, _, _, _, _, _⟩ :=
        (lqp_bind (lqp_occLabel 1638) fun l => lqp_map _ (lqp_choose_bv l _)).ok
            (fun _ => False) s1n s1n s1q s1q _ _ (lowEq_refl _) o1q o1q
      obtain ⟨_, s1r, o1r, h1⟩ := bind_ok_elim h1
      obtain ⟨_, he_r, _, _, _, _, _, _⟩ :=
        (lqp_bind (lqp_occLabel 1639) fun l => lqp_map _ (lqp_choose_bv l _)).ok
            (fun _ => False) s1q s1q s1r s1r _ _ (lowEq_refl _) o1r o1r
      have he_qr : s1r.events = s1n.events := he_r.trans he_q
      let hs0 : Nat := Sail.Int.toNatChecked (Int.ediv (↑size) 2)
      obtain ⟨ret1, s1s, opm1, h1⟩ := bind_ok_elim h1
      obtain ⟨hret1, hp_pm1, hdv_pm1⟩ :=
        physMemWrite_nonGic_head_va ad1 hs0 acc none _ hrelAcc hG0 hU0 s1r s1s ret1 opm1
      rw [hret1, isFault2_none] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      have h_ep_rest : EventsPrefix s1s t := by
        let ad_hi : AddressDescriptor :=
            { ad1 with paddress :=
              { ad1.paddress with address := BitVec.addInt ad1.paddress.address ↑hs0 } }
        obtain ⟨ret2, s1u, opm2, h1⟩ := bind_ok_elim h1
        have hhs := memSingle_halfsize_lt_16 hsz
        have hG_hi := hG_off _ hhs.1 hhs.2
        have hU_hi := hU_off _ hhs.1 hhs.2
        obtain ⟨hret2, hp_pm2, _⟩ :=
          physMemWrite_nonGic_head_va ad_hi hs0 acc none _ hrelAcc hG_hi hU_hi s1s s1u ret2 opm2
        rw [hret2, isFault2_none] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨_, rfl⟩ := pure_ok_elim h1
        exact hp_pm2
      have h_ep_sr : EventsPrefix s s1r := h_ep_sn.trans (EventsPrefix.of_eq he_qr)
      have hdv_sr : dataVATraceV2 (eventDelta s s1r) = [] := by
        have : eventDelta s s1r = eventDelta s s1n := by simp [eventDelta, he_qr]
        rw [this]; exact hdv_sn
      refine ⟨h_ep_sr.trans (hp_pm1.trans h_ep_rest), hs0, ?_⟩
      rw [eventDelta_concat h_ep_sr (hp_pm1.trans h_ep_rest), dataVATraceV2_append, hdv_sr,
          List.nil_append,
          eventDelta_concat hp_pm1 h_ep_rest, dataVATraceV2_append, hdv_pm1, hvad]
      rfl
    | false =>
      simp only [hap, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨loop_res, s1q, oloop, h1⟩ := bind_ok_elim h1
      obtain ⟨_, rfl⟩ := pure_ok_elim h1
      have hstop16 := memSingle_stop_lt_16 hsz
      have hpos : (0 : Int) ≤ ↑(Int.toNatChecked (↑size - 1)) := by omega
      let rng : IntRange := { start := 0, stop := ↑(Int.toNatChecked (↑size - 1)), step := 1 }
      obtain ⟨loop_vars, s1q', oloop, h_lv⟩ := bind_ok_elim oloop
      obtain ⟨rfl, rfl⟩ := pure_ok_elim h_lv
      simp only [forIn, forIn', IntRange.forIn'] at oloop
      rw [IntRange.forIn'.loop.eq_1] at oloop
      have hmem0 : (↑(0 : Nat) : Int) ∈
          ({ start := ↑(0 : Nat), stop := ↑(Int.toNatChecked (↑size - 1)), step := 1 } : IntRange)
              := by
        simp [Membership.mem]
      rw [dite_eq_left hmem0] at oloop
      obtain ⟨step0, u0, hstep0, hcont0⟩ := bind_ok_elim oloop
      obtain ⟨ret0, s0a, opm0, hstep0⟩ := bind_ok_elim hstep0
      obtain ⟨hret0, hp_pm0, hdv_pm0⟩ :=
        physMemWrite_nonGic_head_va ad1 1 acc none _ hrelAcc hG0 hU0 s1n s0a ret0 opm0
      rw [hret0, isFault2_none] at hstep0; simp only [Bool.false_eq_true, ↓reduceIte] at hstep0
      obtain ⟨rfl, hu0⟩ := pure_ok_elim hstep0; subst u0
      let R : Int → AddressDescriptor × PhysMemRetStatus → Prop :=
        fun i x => x.1.paddress.address = BitVec.addInt ad1.paddress.address i
      have h_ep_rest : EventsPrefix s0a t := by
        refine forIn_loop_ep rng R _ ?_ _ 1 _ s0a t loop_res (by simp [R, bv_addInt_zero]) hcont0
        intro i hi x hR s' st' u' hbi
        have hi' : (0 : Int) ≤ i ∧ i ≤ ↑(Int.toNatChecked (↑size - 1)) := by simpa [rng] using hi.1
        have hi0 : 0 ≤ i := hi'.1
        have hi16 : i < 16 := Int.lt_of_le_of_lt hi'.2 hstop16
        have hGi :
            (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb x.1.paddress.address 55 16) ==
            Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
          rw [hR]; exact hG_off i hi0 hi16
        have hUi :
            (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb x.1.paddress.address 55 16) ==
            Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
          rw [hR]; exact hU_off i hi0 hi16
        obtain ⟨reti, si, opmi, hbi⟩ := bind_ok_elim hbi
        obtain ⟨hreti, hpi, _⟩ :=
          physMemWrite_nonGic_head_va x.1 1 acc none _ hrelAcc hGi hUi s' si reti opmi
        rw [hreti, isFault2_none] at hbi; simp only [Bool.false_eq_true, ↓reduceIte] at hbi
        obtain ⟨rfl, rfl⟩ := pure_ok_elim hbi
        refine ⟨hpi, fun b' hb' => ?_⟩
        cases hb'
        simp [R, rng, hR, bv_addInt_addInt]
      refine ⟨h_ep_sn.trans (hp_pm0.trans h_ep_rest), 1, ?_⟩
      rw [eventDelta_concat h_ep_sn (hp_pm0.trans h_ep_rest), dataVATraceV2_append, hdv_sn,
          List.nil_append,
          eventDelta_concat hp_pm0 h_ep_rest, dataVATraceV2_append, hdv_pm0, hvad]
      rfl

/-! ## 5. Single-state `HeadVA` combinator for `Mem_read__2` and `Mem_set__2` -/

private def ReachEP {α : Type} (m : SailM α) : Prop :=
  ∀ s v t, DataMemRelease s → m s = .ok v t → MemSingleReach s t ∧ EventsPrefix s t

private def HeadVA {α : Type} (va : BitVec 64) (isWrite : Bool) (m : SailM α) : Prop :=
  ∀ s v t, DataMemRelease s → m s = .ok v t →
    MemSingleReach s t ∧ EventsPrefix s t ∧
      ∃ k, (dataVATraceV2 (eventDelta s t)).head? = some (some va.toNat, k, isWrite)

private theorem reachEP_pure {α : Type} (a : α) : ReachEP (Pure.pure a : SailM α) :=
  fun s _ t _ h => by obtain ⟨rfl, rfl⟩ := pure_ok_elim h; exact ⟨.refl _, EventsPrefix.refl _⟩

private theorem reachEP_lqp {α : Type} {m : SailM α} (hm : LowEqPureAction m) : ReachEP m :=
  fun s v t _ h => by
    obtain ⟨_, he, _, hr, _, hmem, _, _⟩ := hm.ok (fun _ => False) s s t t v v (lowEq_refl s) h h
    exact ⟨.step (.pure_rm hr hmem (by assumption)) (.refl _), EventsPrefix.of_eq he⟩

private theorem reachEP_bind {α β : Type} {x : SailM α} {k : α → SailM β}
    (hx : ReachEP x) (hk : ∀ a, ReachEP (k a)) : ReachEP (x >>= k) :=
  fun s b t hrel h => by
    obtain ⟨a, u, ox, ok⟩ := bind_ok_elim h
    obtain ⟨hru, hpu⟩ := hx s a u hrel ox
    obtain ⟨hrt, hpt⟩ := hk a u b t (hrel.afterReach hru) ok
    exact ⟨hru.trans hrt, hpu.trans hpt⟩

private theorem reachEP_map {α β : Type} (f : α → β) {m : SailM α} (hm : ReachEP m) :
    ReachEP (f <$> m) :=
  fun s b t hrel h => by
    simp only [Functor.map, EStateM.map] at h
    cases om : m s with
    | error _ _ => rw [om] at h; cases h
    | ok a u => rw [om] at h; cases h; exact hm s a t hrel om

private theorem reachEP_ms_read (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (al ip : Bool) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) :
    ReachEP (AArch64_MemSingle_read__1 va sz acc al ip) :=
  fun s v t hrel h =>
    ⟨.step (.read va sz acc al ip s t v hel (by assumption) h) (.refl _),
     (memSingle_read_head_va va sz acc al ip s t v hel hrelAcc hrel h).1⟩

private theorem reachEP_ms_set (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (al ip : Bool) (v : BitVec (sz * 8)) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) :
    ReachEP (AArch64_MemSingle_set__1 va sz acc al ip v) :=
  fun s _ t hrel h =>
    ⟨.step (.write va sz acc al ip v s t hel (by assumption) h) (.refl _),
     (memSingle_set_head_va va sz acc al ip v s t hel hrelAcc hrel h).1⟩

private theorem reachEP_forIn_yield {β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailM (ForInStep β))
    (hf : ∀ i b, ReachEP (body i b)) :
    ReachEP (forIn range init body) := by
  intro s b' t hrel hrun
  change IntRange.forIn'.loop range (fun i _ b => body i b) init range.start _ s = .ok b' t at hrun
  suffices ∀ (b : β) (idx : Int) (al : _) (s : State), DataMemRelease s →
      IntRange.forIn'.loop range (fun i _ b => body i b) b idx al s = .ok b' t →
      MemSingleReach s t ∧ EventsPrefix s t from
    this init range.start (by simp) s hrel hrun
  intro b idx al
  induction b, idx, al using IntRange.forIn'.loop.induct range with
  | case1 b idx al mem ih =>
    intro s hrel' hr
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem] at hr
    obtain ⟨st, u, hst, hc⟩ := bind_ok_elim hr
    obtain ⟨hru, hpu⟩ := hf idx b s st u hrel' hst
    cases st with
    | done d => obtain ⟨rfl, rfl⟩ := pure_ok_elim hc; exact ⟨hru, hpu⟩
    | yield b1 =>
      obtain ⟨hrt, hpt⟩ := ih b1 u (hrel'.afterReach hru) hc
      exact ⟨hru.trans hrt, hpu.trans hpt⟩
  | case2 b idx al out =>
    intro s _ hr
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out] at hr
    obtain ⟨rfl, rfl⟩ := pure_ok_elim hr; exact ⟨.refl _, EventsPrefix.refl _⟩

private theorem headVA_noOk {α : Type} (va : BitVec 64) (isWrite : Bool) {m : SailM α}
    (hno : ∀ s a t, m s ≠ .ok a t) : HeadVA va isWrite m :=
  fun s v t _ h => (hno s v t h).elim

private theorem headVA_bind_lqp {α β : Type} (va : BitVec 64) (isWrite : Bool)
    {x : SailM α} {k : α → SailM β}
    (hx : LowEqPureAction x) (hk : ∀ a, HeadVA va isWrite (k a)) :
    HeadVA va isWrite (x >>= k) :=
  fun s b t hrel h => by
    obtain ⟨a, u, ox, ok⟩ := bind_ok_elim h
    obtain ⟨_, he, _, hr, _, hmem, _, _⟩ := hx.ok (fun _ => False) s s u u a a (lowEq_refl s) ox ox
    have hru : MemSingleReach s u := .step (.pure_rm hr hmem (by assumption)) (.refl _)
    obtain ⟨hrt, hpt, k0, hhd⟩ := hk a u b t (hrel.afterReach hru) ok
    refine ⟨hru.trans hrt, (EventsPrefix.of_eq he).trans hpt, k0, ?_⟩
    have hd : eventDelta s t = eventDelta u t := by simp [eventDelta, he]
    rw [hd]; exact hhd

private theorem headVA_bind_first {α β : Type} (va : BitVec 64) (isWrite : Bool)
    {x : SailM α} {k : α → SailM β}
    (hx : HeadVA va isWrite x) (hk : ∀ a, ReachEP (k a)) :
    HeadVA va isWrite (x >>= k) :=
  fun s b t hrel h => by
    obtain ⟨a, u, ox, ok⟩ := bind_ok_elim h
    obtain ⟨hru, hpu, k0, hhd⟩ := hx s a u hrel ox
    obtain ⟨hrt, hpt⟩ := hk a u b t (hrel.afterReach hru) ok
    refine ⟨hru.trans hrt, hpu.trans hpt, k0, ?_⟩
    rw [eventDelta_concat hpu hpt, dataVATraceV2_append]
    exact head?_append_of_some hhd

private theorem headVA_map {α β : Type} (va : BitVec 64) (isWrite : Bool)
    (f : α → β) {m : SailM α} (hm : HeadVA va isWrite m) :
    HeadVA va isWrite (f <$> m) :=
  fun s b t hrel h => by
    simp only [Functor.map, EStateM.map] at h
    cases om : m s with
    | error _ _ => rw [om] at h; cases h
    | ok a u => rw [om] at h; cases h; exact hm s a t hrel om

private theorem headVA_ite {α : Type} (va : BitVec 64) (isWrite : Bool)
    (c : Prop) [Decidable c] {t e : SailM α}
    (ht : c → HeadVA va isWrite t) (he : ¬ c → HeadVA va isWrite e) :
    HeadVA va isWrite (if c then t else e) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact he hc

private theorem headVA_ms_read (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (al ip : Bool) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) :
    HeadVA va false (AArch64_MemSingle_read__1 va sz acc al ip) :=
  fun s v t hrel h =>
    let ⟨hp, hd⟩ := memSingle_read_head_va va sz acc al ip s t v hel hrelAcc hrel h
    ⟨.step (.read va sz acc al ip s t v hel (by assumption) h) (.refl _), hp, hd⟩

private theorem headVA_ms_set (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (al ip : Bool) (v : BitVec (sz * 8)) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) :
    HeadVA va true (AArch64_MemSingle_set__1 va sz acc al ip v) :=
  fun s _ t hrel h =>
    let ⟨hp, hd⟩ := memSingle_set_head_va va sz acc al ip v s t hel hrelAcc hrel h
    ⟨.step (.write va sz acc al ip v s t hel (by assumption) h) (.refl _), hp, hd⟩

private theorem reachEP_ms_read0 (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (al : Bool) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) :
    ReachEP (AArch64_MemSingle_read va sz acc al) := by
  unfold AArch64_MemSingle_read
  exact reachEP_map _ (reachEP_ms_read va sz acc al false hel hrelAcc)

private theorem reachEP_ms_set0 (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (al : Bool) (v : BitVec (sz * 8)) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) :
    ReachEP (AArch64_MemSingle_set va sz acc al v) := by
  unfold AArch64_MemSingle_set
  exact reachEP_ms_set va sz acc al false (Sail.BitVec.castWidth v) hel hrelAcc

private theorem headVA_ms_read0 (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (al : Bool) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) :
    HeadVA va false (AArch64_MemSingle_read va sz acc al) := by
  unfold AArch64_MemSingle_read
  exact headVA_map va false _ (headVA_ms_read va sz acc al false hel hrelAcc)

private theorem headVA_ms_set0 (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor)
    (al : Bool) (v : BitVec (sz * 8)) (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) :
    HeadVA va true (AArch64_MemSingle_set va sz acc al v) := by
  unfold AArch64_MemSingle_set
  exact headVA_ms_set va sz acc al false (Sail.BitVec.castWidth v) hel hrelAcc

private theorem headVA_bind_const_false {α : Type} (va : BitVec 64) (isWrite : Bool)
    {x : SailM Bool} {k : Bool → SailM α}
    (hx : LowEqPureAction x) (hf : ∀ s b u, x s = .ok b u → b = false)
    (hk : HeadVA va isWrite (k false)) :
    HeadVA va isWrite (x >>= k) :=
  fun s v t hrel h => by
    obtain ⟨b, u, ox, ok⟩ := bind_ok_elim h
    have hb := hf s b u ox; subst hb
    obtain ⟨_, he, _, hr, _, hmem, _, _⟩ :=
      hx.ok (fun _ => False) s s u u false false (lowEq_refl s) ox ox
    have hru : MemSingleReach s u := .step (.pure_rm hr hmem (by assumption)) (.refl _)
    obtain ⟨hrt, hpt, k0, hhd⟩ := hk u v t (hrel.afterReach hru) ok
    refine ⟨hru.trans hrt, (EventsPrefix.of_eq he).trans hpt, k0, ?_⟩
    have hd : eventDelta s t = eventDelta u t := by simp [eventDelta, he]
    rw [hd]; exact hhd

/-- `Mem_read__2 va` (with `hi = false`) reaches via `MemSingleReach` and emits a `dataVATraceV2`
starting at `some va.toNat`. -/
theorem memRead2_head_va_reaches
    (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (ispair : Bool)
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    (s t : State) (v : BitVec (size * 8))
    (hrel : DataMemRelease s)
    (h1 : Mem_read__2 va size acc ispair false s = .ok v t) :
    MemSingleReach s t ∧ EventsPrefix s t ∧
      ∃ k, (dataVATraceV2 (eventDelta s t)).head? = some (some va.toNat, k, false) := by
  have hH : HeadVA va false (Mem_read__2 va size acc ispair false) := by
    unfold Mem_read__2
    refine headVA_bind_lqp va false
        (lqp_bind (lqp_occLabel 1640) fun l => lqp_undefined_Constraint l) fun _ =>
      headVA_bind_lqp va false (lqp_bind (lqp_occLabel 1641) fun l => lqp_map _
                                (lqp_choose_bv l _)) fun _ =>
      headVA_bind_lqp va false (lqp_ite _
                                (fun _ => LQPLeaf.ArmFull.Functions.AArch64_UnalignedAccessFaults _
                                 _ _) (fun _ => lqp_pure false)) fun unf => ?_
    cases unf with
    | true =>
      dsimp only
      exact headVA_noOk va false fun s a t h => by
        obtain ⟨_, _, h1, _⟩ := bind_ok_elim h
        obtain ⟨_, _, _, hab⟩ := bind_ok_elim h1
        exact abort_noOk _ _ _ _ _ hab
    | false =>
      dsimp only
      refine headVA_bind_first va false ?_ (fun _ =>
        reachEP_bind (reachEP_lqp (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype)) fun _ =>
        reachEP_pure _)
      refine headVA_ite va false _
        (fun _ =>
          headVA_bind_first va false (headVA_map va false _
                                      (headVA_ms_read va _ acc _ _ hel hrelAcc)) fun _ =>
          reachEP_bind (reachEP_map _ (reachEP_ms_read _ _ acc _ _ hel hrelAcc)) fun _ =>
          reachEP_pure _)
        fun _ =>
      headVA_bind_lqp va false (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLSE2Ext ()) fun b =>
                                lqp_ite _ (fun _ => LQPLeaf.ArmFull.Functions.AllInAlignedQuantity
                                           _ _ _) (fun _ => lqp_pure false)) fun lse =>
      headVA_ite va false _
        (fun _ => headVA_map va false _ (headVA_ms_read va _ acc _ _ hel hrelAcc))
        fun _ =>
      headVA_ite va false _
        (fun _ =>
          headVA_bind_lqp va false (lqp_assert _ _) fun _ =>
          headVA_bind_lqp va false (lqp_bind (lqp_occLabel 1644) fun l => lqp_map _
                                    (lqp_choose_bv l _)) fun _ =>
          headVA_bind_lqp va false (lqp_bind (lqp_occLabel 1645) fun l => lqp_map _
                                    (lqp_choose_bv l _)) fun _ =>
          headVA_bind_const_false va false
            (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLRCPC3Ext ()) fun b => lqp_pure (b && false))
            (fun _ _ _ h => by obtain ⟨b, _, _, op⟩ := bind_ok_elim h; obtain ⟨rfl, _⟩ :=
             pure_ok_elim op; exact Bool.and_false b)
            (headVA_bind_first va false
              (headVA_ite va false _ (fun hc => by cases hc) fun _ =>
                headVA_bind_first va false (headVA_map va false _
                                            (headVA_ms_read0 va _ acc _ hel hrelAcc)) fun _ =>
                reachEP_bind (reachEP_map _ (reachEP_ms_read0 _ _ acc _ hel hrelAcc)) fun _ =>
                  reachEP_pure _)
              fun _ => reachEP_pure _))
        fun _ =>
      headVA_ite va false _
        (fun _ => headVA_map va false _ (headVA_ms_read va _ acc _ _ hel hrelAcc))
        fun _ =>
      headVA_bind_lqp va false (lqp_assert _ _) fun _ =>
      headVA_bind_lqp va false (lqp_assert _ _) fun _ =>
      headVA_bind_lqp va false (lqp_bind (lqp_occLabel 1642) fun l => lqp_map _
                                (lqp_choose_bv l _)) fun _ =>
      headVA_bind_lqp va false (lqp_bind (lqp_occLabel 1643) fun l => lqp_map _
                                (lqp_choose_bv l _)) fun _ =>
      headVA_bind_const_false va false
        (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLRCPC3Ext ()) fun b => lqp_bind
         (lqp_pure (b && ispair)) fun b2 => lqp_pure (b2 && false))
        (fun _ _ _ h => by obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨b2, _, _, op⟩ :=
         bind_ok_elim h; obtain ⟨rfl, _⟩ := pure_ok_elim op; exact Bool.and_false b2)
        (headVA_ite va false _ (fun hc => by cases hc) fun _ =>
          headVA_bind_first va false (headVA_ms_read0 va _ acc _ hel hrelAcc) fun _ =>
          reachEP_bind (reachEP_lqp lqp_constrainUnpredictable_devpage2) fun _ =>
          reachEP_bind (reachEP_lqp (lqp_assert _ _)) fun _ =>
          reachEP_bind (reachEP_forIn_yield _ _ _ fun _ _ =>
            reachEP_bind (reachEP_ms_read0 _ _ acc _ hel hrelAcc) fun _ =>
            reachEP_bind (reachEP_lqp (lqp_pure _)) fun _ =>
            reachEP_pure _) fun _ =>
          reachEP_pure _)
  exact hH s v t hrel h1

/-- `Mem_set__2 va` (with `hi = false`) reaches via `MemSingleReach` and emits a `dataVATraceV2`
starting at `some va.toNat`. -/
theorem memSet2_head_va_reaches
    (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (ispair : Bool)
    (v : BitVec (size * 8))
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    (s t : State)
    (hrel : DataMemRelease s)
    (h1 : Mem_set__2 va size acc ispair false v s = .ok () t) :
    MemSingleReach s t ∧ EventsPrefix s t ∧
      ∃ k, (dataVATraceV2 (eventDelta s t)).head? = some (some va.toNat, k, true) := by
  have hH : HeadVA va true (Mem_set__2 va size acc ispair false v) := by
    unfold Mem_set__2
    refine headVA_bind_lqp va true
        (lqp_bind (lqp_occLabel 1646) fun l => lqp_undefined_Constraint l) fun _ =>
      headVA_bind_lqp va true (lqp_bind (lqp_occLabel 1647) fun l => lqp_choose_bool l) fun _ =>
      headVA_bind_lqp va true (lqp_ite _
                               (fun _ => LQPLeaf.ArmFull.Functions.AArch64_UnalignedAccessFaults _
                                _ _) (fun _ => lqp_pure false)) fun unf => ?_
    cases unf with
    | true =>
      dsimp only
      exact headVA_noOk va true fun s a t h => by
        obtain ⟨_, _, h1, _⟩ := bind_ok_elim h
        obtain ⟨_, _, _, hab⟩ := bind_ok_elim h1
        exact abort_noOk _ _ _ _ _ hab
    | false =>
      dsimp only
      refine headVA_bind_lqp va true (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype) fun be =>
      headVA_bind_lqp va true (lqp_ite _ (fun _ => lqp_bind (lqp_assert _ _) fun _ => lqp_pure _)
                               (fun _ => lqp_pure _)) fun w =>
      headVA_ite va true _
        (fun _ =>
          headVA_bind_lqp va true (lqp_assert _ _) fun _ =>
          headVA_bind_lqp va true (lqp_bind (lqp_occLabel 1652) fun l => lqp_map _
                                   (lqp_choose_bv l _)) fun _ =>
          headVA_bind_lqp va true (lqp_bind (lqp_occLabel 1653) fun l => lqp_map _
                                   (lqp_choose_bv l _)) fun _ =>
          headVA_bind_first va true (headVA_ms_set va _ acc _ _ _ hel hrelAcc) fun _ =>
          reachEP_ms_set _ _ acc _ _ _ hel hrelAcc)
        fun _ =>
      headVA_bind_lqp va true (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLSE2Ext ()) fun b => lqp_ite
                               _ (fun _ => LQPLeaf.ArmFull.Functions.AllInAlignedQuantity _ _ _)
                                 (fun _ => lqp_pure false)) fun lse =>
      headVA_ite va true _
        (fun _ => headVA_bind_lqp va true (lqp_assert _ _) fun _ => headVA_ms_set va _ acc _ _ _
         hel hrelAcc)
        fun _ =>
      headVA_ite va true _
        (fun _ =>
          headVA_bind_lqp va true (lqp_assert _ _) fun _ =>
          headVA_bind_lqp va true (lqp_bind (lqp_occLabel 1650) fun l => lqp_map _
                                   (lqp_choose_bv l _)) fun _ =>
          headVA_bind_lqp va true (lqp_bind (lqp_occLabel 1651) fun l => lqp_map _
                                   (lqp_choose_bv l _)) fun _ =>
          headVA_bind_lqp va true (lqp_assert _ _) fun _ =>
          headVA_bind_const_false va true
            (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLRCPC3Ext ()) fun b => lqp_pure (b && false))
            (fun _ _ _ h => by obtain ⟨b, _, _, op⟩ := bind_ok_elim h; obtain ⟨rfl, _⟩ :=
             pure_ok_elim op; exact Bool.and_false b)
            (headVA_ite va true _ (fun hc => by cases hc) fun _ =>
              headVA_bind_lqp va true (lqp_assert _ _) fun _ =>
              headVA_bind_first va true (headVA_ms_set va _ acc _ _ _ hel hrelAcc) fun _ =>
              reachEP_ms_set _ _ acc _ _ _ hel hrelAcc))
        fun _ =>
      headVA_ite va true _
        (fun _ => headVA_bind_lqp va true (lqp_assert _ _) fun _ => headVA_ms_set va _ acc _ _ _
         hel hrelAcc)
        fun _ =>
      headVA_bind_lqp va true (lqp_assert _ _) fun _ =>
      headVA_bind_lqp va true (lqp_bind (lqp_occLabel 1648) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
      headVA_bind_lqp va true (lqp_bind (lqp_occLabel 1649) fun l => lqp_map _ (lqp_choose_bv l _)) fun _ =>
      headVA_bind_const_false va true
        (lqp_bind (LQPLeaf.ArmFull.Functions.HaveLRCPC3Ext ()) fun b => lqp_bind
         (lqp_pure (b && ispair)) fun b2 => lqp_pure (b2 && false))
        (fun _ _ _ h => by obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨b2, _, _, op⟩ :=
         bind_ok_elim h; obtain ⟨rfl, _⟩ := pure_ok_elim op; exact Bool.and_false b2)
        (headVA_ite va true _ (fun hc => by cases hc) fun _ =>
          headVA_bind_first va true (headVA_ms_set0 va 1 acc _ _ hel hrelAcc) fun _ =>
          reachEP_bind (reachEP_lqp lqp_constrainUnpredictable_devpage2) fun _ =>
          reachEP_bind (reachEP_lqp (lqp_assert _ _)) fun _ =>
          reachEP_bind (reachEP_forIn_yield _ () _ fun _ _ =>
            reachEP_bind (reachEP_ms_set0 _ 1 acc _ _ hel hrelAcc) fun _ => reachEP_pure _) fun _ =>
          reachEP_pure ())
  exact hH s () t hrel h1

/-! ## 6. `MemAtomic` head-VA lemma -/

/-- `MemAtomic va` with a release access type emits a `dataVATraceV2` starting at `some va.toNat`.
    -/
theorem memAtomic_head_va {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor)
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc)
    (s t : State) (v : BitVec k)
    (hrel : DataMemRelease s)
    (h1 : MemAtomic va cmp op acc s = .ok v t) :
    EventsPrefix s t ∧ ∃ n, (dataVATraceV2 (eventDelta s t)).head? = some (some va.toNat, n, false)
        :=
      by
  have h_ep_full : EventsPrefix s t :=
    (memAtomic_pair va cmp op cmp op acc hel hrelAcc (fun _ => False) s s t t v v hrel
     (lowEq_refl s) h1 h1 (fun _ _ => id) rfl).1
  unfold MemAtomic at h1
  obtain ⟨_, s1a, oa1, h1⟩ := bind_ok_elim h1
  obtain ⟨_, hs1a⟩ := assert_ok_elim _ _ oa1; subst s1a
  obtain ⟨_, s1b, oa2, h1⟩ := bind_ok_elim h1
  obtain ⟨_, hs1b⟩ := assert_ok_elim _ _ oa2; subst s1b
  obtain ⟨_, s1c, ou1, h1⟩ := bind_ok_elim h1
  have hlqp_ov : LowEqPureAction
      (do (Sail.BitVec.castWidth) <$>
       (undefined_bitvector_at (← occLabel 1654) (Sail.Int.toNatChecked (Sail.BitVec.length op))) :
           SailM (BitVec k)) :=
    lqp_bind (lqp_occLabel 1654) fun l => lqp_map _ (lqp_choose_bv l _)
  obtain ⟨_, he1c1, _, hr1c1, _, hm1c1, _, _⟩ :=
    hlqp_ov.ok (fun _ => False) s s s1c s1c _ _ (lowEq_refl _) ou1 ou1
  obtain ⟨_, s1c2, ou2, h1⟩ := bind_ok_elim h1
  have hlqp_nv : LowEqPureAction
      (do (Sail.BitVec.castWidth) <$>
       (undefined_bitvector_at (← occLabel 1655) (Sail.Int.toNatChecked (Sail.BitVec.length op))) :
           SailM (BitVec k)) :=
    lqp_bind (lqp_occLabel 1655) fun l => lqp_map _ (lqp_choose_bv l _)
  obtain ⟨_, he1c2, _, hr1c2, _, hm1c2, _, _⟩ :=
    hlqp_nv.ok (fun _ => False) s1c s1c s1c2 s1c2 _ _ (lowEq_refl _) ou2 ou2
  have he1d : s1c2.events = s.events := he1c2.trans he1c1
  have hr1d : s1c2.regs = s.regs := hr1c2.trans hr1c1
  have hm1d : s1c2.mem = s.mem := hm1c2.trans hm1c1
  by_cases htriv : True
  · obtain ⟨mte, s1e, omte, h1⟩ := bind_ok_elim h1
    have hlqp_mte : LowEqPureAction (do pure ((← HaveMTE2Ext ()) && acc.tagchecked)) :=
      lqp_bind (LQPLeaf.ArmFull.Functions.HaveMTE2Ext ()) fun b => lqp_pure (b && acc.tagchecked)
    obtain ⟨_, he1e, _, hr1e, _, hm1e, _, _⟩ :=
      hlqp_mte.ok (fun _ => False) s1c2 s1c2 s1e s1e mte mte (lowEq_refl _) omte omte
    have hmte_false : mte = false := by
      obtain ⟨mb, u, omb, op'⟩ := bind_ok_elim omte
      obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [hr1d]; exact hrel.ctrl.mte2Off) omb
      obtain ⟨rfl, _⟩ := pure_ok_elim op'; rfl
    subst hmte_false
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨acc', s1f, oacc', h1⟩ := bind_ok_elim h1
    obtain ⟨ha', hs1f⟩ := pure_ok_elim oacc'; subst acc'; subst s1f
    obtain ⟨ua, s1f2, oua, h1⟩ := bind_ok_elim h1
    let szA : Int := ↑(Int.toNatChecked (Int.ediv (Sail.BitVec.length op) 8))
    have hu_lqp : LowEqPureAction
        (if !IsAligned__1 va szA then AArch64_UnalignedAccessFaults acc va szA else pure false) :=
      lqp_ite _ (fun _ => LQPLeaf.ArmFull.Functions.AArch64_UnalignedAccessFaults acc va szA) (fun _ => lqp_pure false)
    obtain ⟨_, he1f2, _, hr1f2, _, hm1f2, _, _⟩ :=
      hu_lqp.ok (fun _ => False) s1e s1e s1f2 s1f2 ua ua (lowEq_refl _) oua oua
    cases ua with
    | true =>
      simp only [↓reduceIte] at h1
      obtain ⟨_, _, hab1, _⟩ := bind_ok_elim h1
      obtain ⟨f, u, _, hab2⟩ := bind_ok_elim hab1
      exact (abort_noOk va f u () _ hab2).elim
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨ad, s1g, otr, h1⟩ := bind_ok_elim h1
      have hr1_e : s1f2.regs = s.regs := hr1f2.trans (hr1e.trans hr1d)
      have hm1_e : s1f2.mem = s.mem := hm1f2.trans (hm1e.trans hm1d)
      have he1_e : s1f2.events = s.events := he1f2.trans (he1e.trans he1d)
      have hts_e : TScope s1f2 := tscope_of_regs_eq (dataMemRelease_tscope hrel) hr1_e
      have haux_g := translateAddress_preservesReleaseCtrl va acc (IsAligned__1 va szA) _ otr
      have hvad : ad.vaddress = va :=
        translateAddress_vaddress va acc (IsAligned__1 va szA) _ s1f2 s1g ad otr
      have ⟨hp_tr, hng_tr⟩ := translateAddress_nonGicNonExplicit va acc (IsAligned__1 va szA) _
        hel s1f2 s1g ad hts_e.1.1 hts_e.1.2 hts_e.2.1 hts_e.2.2.1 hts_e.2.2.2 otr
      have hdv_tr : dataVATraceV2 (eventDelta s1f2 s1g) = [] :=
        (nonGicNonExplicit_to_dataVATraceV2_nil hng_tr
          (hrel.ctrl.noGicWalk s1f2 va acc (IsAligned__1 va szA) _ ad s1g hm1_e
           (.inl (by assumption)) hel (by assumption) otr)).2.2
      have hnf : IsFault ad = false := by
        cases hf : IsFault ad with
        | false => rfl
        | true =>
          rw [hf] at h1; simp only [↓reduceIte] at h1
          obtain ⟨_, _, hab, _⟩ := bind_ok_elim h1
          exact (abort_noOk _ _ _ _ _ hab).elim
      rw [hnf] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨mte2, s1j, omte2, h1⟩ := bind_ok_elim h1
      have hmte2 : mte2 = false ∧ s1j = s1g := by
        obtain ⟨mb, u, omb, op'⟩ := bind_ok_elim omte2
        obtain ⟨rfl, rfl⟩ := haveMTE2Ext_false (by rw [featureAt_congr haux_g.1,
                                                       featureAt_congr
                                                         (congrArg Regs.FeatureImpl hr1_e)]; exact
                                                         hrel.ctrl.mte2Off) omb
        obtain ⟨b2, u2, ob2, op2⟩ := bind_ok_elim op'
        obtain ⟨rfl, rfl⟩ := pure_ok_elim ob2
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at op2
        obtain ⟨rfl, rfl⟩ := pure_ok_elim op2; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, hs1j⟩ := hmte2; subst s1j
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      have hG0 :
          (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
          Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false := by
        simpa [bv_addInt_zero] using hrel.ctrl.noGicTrans s1f2 va acc (IsAligned__1 va szA) _ ad s1g hm1_e (.inl (by assumption)) hel (by assumption) otr (by assumption) 0 (by omega) (by omega)
      have hU0 :
          (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
          Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false := by
        simpa [bv_addInt_zero] using hrel.ctrl.noUartTrans s1f2 va acc (IsAligned__1 va szA) _ ad s1g hm1_e (.inl (by assumption)) hel (by assumption) otr (by assumption) 0 (by omega) (by omega)
      obtain ⟨ms0, s1l, oms0, h1⟩ := bind_ok_elim h1
      obtain ⟨_, he_ms0, _, _, _, _, _, _⟩ :=
        (lqp_bind (lqp_occLabel 1656) fun l => lqp_undefined_PhysMemRetStatus l).ok
            (fun _ => False) s1g s1g s1l s1l ms0 ms0 (lowEq_refl _) oms0 oms0
      obtain ⟨_, s1m, oas, h1⟩ := bind_ok_elim h1
      obtain ⟨_, hs1m⟩ := assert_ok_elim _ _ oas; subst s1m
      obtain ⟨pr1, s1n, opm1, h1⟩ := bind_ok_elim h1
      simp only [Functor.map, EStateM.map] at opm1
      cases op1 : PhysMemRead ad _ acc none s1l with
      | error _ _ => rw [op1] at opm1; cases opm1
      | ok rv1 u1 =>
        rw [op1] at opm1; cases opm1
        obtain ⟨hret1, hp_pm1, hdv_pm1⟩ :=
          physMemRead_nonGic_head_va ad _ acc none hrelAcc hG0 hU0 s1l s1n rv1.1 rv1.2 op1
        have hr_ms0 : s1l.regs = s1g.regs :=
          ((lqp_bind (lqp_occLabel 1656) fun l => lqp_undefined_PhysMemRetStatus l).ok
           (fun _ => False) s1g s1g s1l s1l ms0 ms0 (lowEq_refl _) oms0 oms0).2.2.2.1
        have hr_rd : s1n.regs = s1l.regs := physMemRead_nonGic_preserves_regs ad _ acc none hG0 op1
        have h_ep_rest : EventsPrefix s1n t := by
          dsimp only at h1
          rw [hret1, isFault2_none] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨be, s1p, obe, h1⟩ := bind_ok_elim h1
          obtain ⟨_, he_be, _, hr_be, _, _, _, _⟩ :=
            (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype).ok
                (fun _ => False) s1n s1n s1p s1p be be (lowEq_refl _) obe obe
          obtain ⟨mso, s1q, omso, h1⟩ := bind_ok_elim h1
          have hmso : mso = false ∧ s1q = s1p := by
            obtain ⟨b, u, ob, op'⟩ := bind_ok_elim omso
            obtain ⟨rfl, rfl⟩ := haveMTEStoreOnlyExt_false
              (by rw [featureAt_congr (congrArg Regs.FeatureImpl hr_be),
                      featureAt_congr (congrArg Regs.FeatureImpl hr_rd),
                      featureAt_congr (congrArg Regs.FeatureImpl hr_ms0), featureAt_congr haux_g.1,
                      featureAt_congr (congrArg Regs.FeatureImpl hr1_e)]; exact
                      hrel.ctrl.mteStoreOnlyOff) ob
            simp only [Bool.false_eq_true, ↓reduceIte] at op'
            obtain ⟨rfl, rfl⟩ := pure_ok_elim op'; exact ⟨rfl, rfl⟩
          obtain ⟨hmso_f, hs1q⟩ := hmso; subst s1q; subst hmso_f
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨acc'', s1r, oac, h1⟩ := bind_ok_elim h1
          obtain ⟨hacc'', hs1r⟩ := pure_ok_elim oac; subst acc''; subst s1r
          obtain ⟨s1s, ow, h1⟩ := jp_ite_unit_ok_elim h1
          have hwrite_info := ite_memWrite_info _ _ s1p s1s ow fun _ ow => by
            obtain ⟨be2, u1w, obe2, ow⟩ := bind_ok_elim ow
            obtain ⟨_, he_be2, _, hr_be2, _, _, _, _⟩ :=
              (LQPLeaf.ArmFull.Functions.BigEndian acc.acctype).ok
                  (fun _ => False) s1p s1p u1w u1w be2 be2 (lowEq_refl _) obe2 obe2
            obtain ⟨ret2, u1w', opw, ow⟩ := bind_ok_elim ow
            have hG' : ∀ n : Nat, ((n == 4) &&
                (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
                  (Sail.Int.toNatChecked (((Sail.BitVec.length ad.paddress.address) -i 1))) 16) ==
                Sail.BitVec.castWidth (m := 40) (ZeroExtend1
                  (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) GIC_BASE))) = false :=
                  fun n => by
              change ((n == 4) && (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
                Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false
              rw [hG0, Bool.and_false]
            have hU' : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
                (Sail.Int.toNatChecked (((Sail.BitVec.length ad.paddress.address) -i 1))) 16) ==
                Sail.BitVec.castWidth (m := 40) (ZeroExtend1
                  (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1))))
                      UART_BASE)) = false := by
              change (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address
                                                       55 16) ==
                Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false
              exact hU0
            unfold PhysMemWrite at opw; dsimp +zeta only at opw
            rw [hG', hU'] at opw; simp only [Bool.false_eq_true, ↓reduceIte] at opw
            obtain ⟨w1, _, osw1, op1w⟩ := bind_ok_elim opw
            obtain ⟨rfl, rfl⟩ := pure_ok_elim op1w
            change (PreSail.sail_mem_write _ : SailM _) u1w = .ok w1 _ at osw1
            rw [Mem.Store.sailMemWrite_run _ _ rfl u1w] at osw1
            cases osw1
            rw [isFault2_none] at ow; simp only [Bool.false_eq_true, ↓reduceIte] at ow
            obtain ⟨_, rfl⟩ := pure_ok_elim ow
            refine ⟨EventsPrefix.of_append (by simp [he_be2]; rfl), hr_be2, ?_⟩
            rw [eventDelta_of_append (by simp [he_be2]; rfl)]
            exact isReleaseAccType_write_dataVATraceV2 hrelAcc none _ _ _ _
          have ht_eq : t = s1s := by
            obtain ⟨sp, u, osp, h1⟩ := bind_ok_elim h1
            obtain ⟨rfl, rfl⟩ := readReg_speInFlight_false
              (by rw [hwrite_info.2.1, hr_be, hr_rd, hr_ms0, haux_g.2,
                      hr1_e]; exact hrel.ctrl.speNotInFlight) osp
            simp only [Bind.bind, EStateM.bind, Pure.pure] at h1
            rw [osp] at h1
            simp only [Bool.false_eq_true, ↓reduceIte] at h1
            injection h1 with _ ht; exact ht.symm
          rw [ht_eq]
          exact (EventsPrefix.of_eq he_be).trans hwrite_info.1
        have h_ep_sl : EventsPrefix s s1l :=
          ((EventsPrefix.of_eq he1_e).trans hp_tr).trans (EventsPrefix.of_eq he_ms0)
        have hdv_sl : dataVATraceV2 (eventDelta s s1l) = [] := by
          have : eventDelta s s1l = eventDelta s1f2 s1g := by simp [eventDelta, he1_e, he_ms0]
          rw [this]; exact hdv_tr
        refine ⟨h_ep_full, Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length op) 8), ?_⟩
        rw [eventDelta_concat h_ep_sl (hp_pm1.trans h_ep_rest), dataVATraceV2_append, hdv_sl,
            List.nil_append,
            eventDelta_concat hp_pm1 h_ep_rest, dataVATraceV2_append, hdv_pm1, hvad]
        rfl
  · exact absurd trivial htriv


end IsaWitness.Std.Leak.Rel2
end
