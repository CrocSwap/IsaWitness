/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Defs.LeakFacts
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Core.Tools.Quiet

@[expose] public noncomputable section
/-! # IsaWitness.ModelIface.Step.Leak.Internal.LeakFetchND

NEW (SPRINT-90, D809/D827, cycle-design): proofs of the LeakFacts FetchND fields, verbatim from v10
FetchND/Fetch and FetchND/MappedV3 (branch boss-restore/evidence). The V2 helpers are the V3 ones
with `dataVATraceV2`. Small Arch-side facts the v10 proofs cite (`UserView.ifetchKind`) are
re-proved here, privately: Step cannot import the Arch modules. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Leak
open IsaWitness.Std.Kit.Closure (St M)
open IsaWitness.Std.UserView (fetchAccess)
set_option autoImplicit false

namespace IsaWitness.Std.Leak.LeakInst
open IsaWitness.Std.Translate.Proof
variable [IsaWitness.ModelIface.Step.StepFacts]
/-! v10 `UserView/Fetch/Internal/FetchData.lean` helpers (private there), verbatim. -/
theorem alignBits_toNat (x : BitVec 64) (n : Nat) :
    (Align_bits x (Int.ofNat n)).toNat = x.toNat / n * n := by
  have fdiv : fdiv_int (Int.ofNat x.toNat) (Int.ofNat n) =
      Int.ofNat (x.toNat / n) := by
    have nx : ¬ (x.toNat : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
    have nn : ¬ (n : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
    simp [fdiv_int, nx, nn, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
  have below : x.toNat / n * n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt
  unfold Align_bits Align_int
  rw [show Sail.BitVec.toNatInt x = Int.ofNat x.toNat from rfl, fdiv]
  change (Sail.BitVec.castWidth (Slice_int (Int.ofNat (x.toNat / n * n)) 0 64) : BitVec 64).toNat =
      _
  simp only [Slice_int]
  rw [castWidth_toNat _ rfl, castWidth_toNat _ rfl]
  have below65 : x.toNat / n * n < 2 ^ 65 := Nat.lt_trans below (by decide)
  simp only [get_slice_int, show Int.toNatChecked 0 = 0 by decide, BitVec.extractLsb'_toNat,
      Nat.shiftRight_zero]
  change (BitVec.ofInt 65 ((x.toNat / n * n : Nat) : Int)).toNat % 2 ^ 64 = _
  simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt below65, Nat.mod_eq_of_lt
      below]

theorem aligned4_ok (va : BitVec 64) (ha : va.toNat % 4 = 0) :
    IsAligned__1 va 4 = true := by
  unfold IsAligned__1
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  change va.toNat = (Align_bits va (Int.ofNat 4)).toNat
  rw [alignBits_toNat va 4]
  omega

theorem within16_ok (va : BitVec 64) (ha : va.toNat % 4 = 0) (s : State) :
    AllInAlignedQuantity va 4 16 s = .ok true s := by
  have bound := va.isLt
  have endByte : (Sail.BitVec.subInt (Sail.BitVec.addInt va 4) 1).toNat = va.toNat + 3 := by
    simp only [Sail.BitVec.subInt, Sail.BitVec.addInt]
    have equal : va + BitVec.ofInt 64 4 - BitVec.ofInt 64 1 = va + 3 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [equal]
    simp only [BitVec.toNat_add, show (3 : BitVec 64).toNat = 3 from rfl, Nat.reducePow]
    simp only [Nat.reducePow] at bound
    exact Nat.mod_eq_of_lt (by omega)
  have alignedEnd : Align_bits (Sail.BitVec.subInt (Sail.BitVec.addInt va 4) 1) 16 = Align_bits va
      16 := by
    apply BitVec.eq_of_toNat_eq
    change (Align_bits _ (Int.ofNat 16)).toNat = (Align_bits va (Int.ofNat 16)).toNat
    rw [alignBits_toNat _ 16, alignBits_toNat _ 16, endByte]
    omega
  unfold AllInAlignedQuantity
  rw [alignedEnd]
  simp [ArmFull.assert, PreSail.assert, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]

theorem mapRuns {α β : Type} (f : α → β) {m : SailM α} {s : State}
    {P : β → State → Prop} (h : Runs m s (fun a t => P (f a) t)) :
    Runs (f <$> m) s P := by
  obtain ⟨a, t, run, post⟩ := h
  exact ⟨f a, t, by simp only [Functor.map, EStateM.map, run], post⟩

theorem featureFrame (f : Feature) : FrameOk (IsFeatureImplemented f) :=
  fun s => ⟨featureAt s.regs f, s, feature_run f s, Frame.refl s⟩

theorem cast32 (x : BitVec 32) : (Sail.BitVec.castWidth x : BitVec 32) = x :=
  BitVec.eq_of_toNat_eq (castWidth_toNat _ rfl)

/-! v10 `UserView/Fetch/Internal/FetchPrelude.lean` (private there), verbatim. -/
theorem alignedPC (s : State) (aligned : s.regs._PC.toNat % 4 = 0) :
    AArch64_CheckPCAlignment () s = .ok () s := by
  unfold AArch64_CheckPCAlignment
  have low : (Sail.BitVec.castWidth (Sail.BitVec.extractLsb s.regs._PC 1 0) : BitVec 2) = 0#2 := by
    apply BitVec.eq_of_toNat_eq
    rw [castWidth_toNat _ rfl, sextract_toNat]
    simpa using aligned
  simp only [Bind.bind, EStateM.bind, IsaWitness.Std.thisInstrAddr_run,
    low, bne_self_eq_false, Bool.false_eq_true, ite_false, Pure.pure, EStateM.pure]

theorem legalFetch (s : State) (legal : s.regs.PSTATE.IL = 0#1) :
    AArch64_CheckIllegalState () s = .ok () s := by
  have h : Runs (AArch64_CheckIllegalState ()) s (fun _ t => t = s) := by
    unfold AArch64_CheckIllegalState
    refine Runs.bind (Runs.quiet (by unfold undefined_ExceptionRecord; quiet_tac) fun _ => ?_)
    refine Runs.bind (Runs.quiet (Quiet.boolAt _) fun _ => ?_)
    refine Runs.bind (Runs.quiet (Quiet.intAt _) fun _ => ?_)
    refine Runs.bind ⟨s.regs.PSTATE, s, rfl, ?_⟩
    simp only [legal, BitVec.reduceBEq, Bool.false_eq_true, ite_false]
    exact Runs.pure rfl
  obtain ⟨v, t, run, rfl⟩ := h
  cases v
  exact run

end IsaWitness.Std.Leak.LeakInst

namespace IsaWitness.Std.Leak.LeakInst.V3
open IsaWitness.Std.Leak.FetchND.V3 (NoData)
open IsaWitness.Std.Leak.FetchND (fin)
variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem dataVATraceV3_nil : dataVATraceV3 [] = [] := rfl
private theorem dataVATraceV3_append (a b : List Event) :
    dataVATraceV3 (a ++ b) = dataVATraceV3 a ++ dataVATraceV3 b := by
  unfold dataVATraceV3; exact List.filterMap_append

private theorem noData_iff {α : Type} (p : M α) :
    NoData p ↔ ∀ s : St, ∃ δ : List Event, (fin (p s)).events.toList = s.events.toList ++ δ ∧
      dataVATraceV3 δ = [] := by
  unfold NoData; exact Iff.rfl

/-- A run that keeps the event log. -/
private theorem of_events_eq {α : Type} (p : M α) (h : ∀ s : St, (fin (p s)).events = s.events) :
    NoData p :=
  (noData_iff p).2 fun s => ⟨[], by rw [h s, List.append_nil], dataVATraceV3_nil⟩

private theorem pureN {α : Type} (a : α) : NoData (pure a : M α) := of_events_eq _ (fun _ => rfl)
private theorem logEventN (e : Event) (h : dataVATraceV3 [e] = []) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit) :=
  (noData_iff _).2 fun s =>
      ⟨[e], by show (s.events.push e).toList = _; exact Array.toList_push .., h⟩

private theorem bindN {α β : Type} (p : M α) (f : α → M β) (hp : NoData p)
    (hf : ∀ a, NoData (f a)) : NoData (p >>= f) := by
  rw [noData_iff] at hp ⊢
  intro s
  obtain ⟨δ1, h1, t1⟩ := hp s
  simp only [Bind.bind, EStateM.bind]
  revert h1
  cases p s with
  | ok a s₁ =>
    intro h1
    obtain ⟨δ2, h2, t2⟩ := (noData_iff _).1 (hf a) s₁
    exact ⟨δ1 ++ δ2, by rw [h2, show s₁.events.toList = s.events.toList ++ δ1 from h1,
      List.append_assoc], by rw [dataVATraceV3_append, t1, t2]; rfl⟩
  | error e s₁ => intro h1; exact ⟨δ1, h1, t1⟩

private theorem readBytesN (n a : Nat) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.readBytes n a : M ((BitVec (8 * n)) × Option Bool))
        := by
  refine of_events_eq _ (fun s => ?_)
  rcases Sail.ConcurrencyInterfaceV1.PreSail.readBytes_state (ue := ArmFull.exception) n a s with
    ⟨v, hv⟩ | ⟨e, he⟩
  · rw [hv]; rfl
  · rw [he]; rfl

/-- A memory read whose access kind is not an explicit data access. -/
theorem memReadN {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak)
    (h : isExplicitV3 req.access_kind = false) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read
  refine bindN _ _ (logEventN _ ?_) (fun _ => bindN _ _ (readBytesN _ _) (fun _ => pureN _))
  simp [dataVATraceV3, h]

theorem physMemReadN (desc : AddressDescriptor) (size : Nat) (accdesc : AccessDescriptor)
    (ti : Option TranslationInfo) (hk : isExplicitV3 (AccessDescriptor_to_Access_kind accdesc) =
        false)
    (hmm : isMMIO desc.paddress.address.toNat = false) : NoData (PhysMemRead desc size accdesc ti)
        := by
  obtain ⟨gic, uart⟩ := Bool.or_eq_false_iff.mp hmm
  have hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    Mem.Store.slice_ne _ _ (beq_eq_false_iff_ne.mp gic)
  have hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false :=
    Mem.Store.slice_ne _ _ (beq_eq_false_iff_ne.mp uart)
  have hG' : ((size ≥b 4) && (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false := by
    rw [hG, Bool.and_false]
  unfold PhysMemRead
  dsimp only
  split
  · next hc => exact absurd (hG'.symm.trans hc) Bool.false_ne_true
  split
  · next hc => exact absurd (hU.symm.trans hc) Bool.false_ne_true
  exact bindN _ _ (memReadN _ hk) (fun _ => pureN _)

open IsaWitness.Std.Leak.FetchND.V3 (EvOK)
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Leak.LeakInst
theorem _root_.IsaWitness.Std.Leak.FetchND.V3.EvOK.of_eq {s t : State} (h : t.events = s.events) :
    EvOK s t :=
  ⟨[], by rw [h, List.append_nil], dataVATraceV3_nil⟩

theorem _root_.IsaWitness.Std.Leak.FetchND.V3.EvOK.trans {a b c : State} (h1 : EvOK a b) (h2 : EvOK
    b c) : EvOK a c := by
  obtain ⟨δ1, e1, d1⟩ := h1
  obtain ⟨δ2, e2, d2⟩ := h2
  exact ⟨δ1 ++ δ2, by rw [e2, e1, List.append_assoc], by rw [dataVATraceV3_append, d1, d2]; rfl⟩

/-- A successful run of a `NoData` action appends no explicit-data event. -/
theorem runs_ev_of_noData {α : Type} {m : SailM α} {v : State} {P : α → State → Prop}
    (hm : NoData m) (h : Runs m v P) : Runs m v (fun a t => P a t ∧ EvOK v t) := by
  obtain ⟨a, t, hrun, post⟩ := h
  refine ⟨a, t, hrun, post, ?_⟩
  obtain ⟨δ, e, d⟩ := (noData_iff m).1 hm v
  rw [hrun] at e
  exact ⟨δ, e, d⟩

/-- `fetchMemory_of_translate` with the event log: the translation and the payload read append only
non-explicit events. -/
theorem fetchMemory_ev (s : State) (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : va.toNat % 4 = 0) (tag : acc.tagchecked = false) (transaction : acc.transactional =
        false)
    (word : BitVec 32) (regs : Regs) (mem : Std.ExtHashMap Nat (BitVec 8))
    (translateRead : ∀ st, Frame s st →
      ∃ d u, AArch64_TranslateAddress va acc true 4 st = .ok d u ∧
        d.fault.statuscode = Fault.Fault_None ∧ Register.SPESampleInFlight.get u.regs = false ∧
        EvOK st u ∧
        ∀ v, Frame u v →
          Runs (PhysMemRead d 4 acc none) v (fun p t =>
            p = (CreatePhysMemRetStatus Fault.Fault_None, word) ∧ t.regs = regs ∧ t.mem = mem ∧ EvOK
                v t)) :
    Runs (AArch64_MemSingle_read va 4 acc true) s
      (fun w t => w = word ∧ t.regs = regs ∧ t.mem = mem ∧ EvOK s t) := by
  unfold AArch64_MemSingle_read AArch64_MemSingle_read__1
  refine mapRuns _ ?_
  refine Runs.bind (Runs.assert (by decide) ?_)
  refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 1631) fun l _ h => ?_))
  refine mapRuns _ (Runs.frameOk (FrameOk.undefBvAt l _) fun _ _ q => ?_)
  have f0 := h.trans q
  refine Runs.bind (Runs.frameOk (featureFrame .FEAT_LSE2) fun _ t h => ?_)
  have f1 := f0.trans h
  refine Runs.ite
    (fun _ => Runs.bind (Runs.bind ⟨true, t, within16_ok va aligned t, Runs.assert rfl ?_⟩))
    (fun _ => Runs.bind (Runs.assert (aligned4_ok va aligned) ?_))
  all_goals
    refine Runs.bind (Runs.bind (Runs.frameOk (featureFrame .FEAT_MTE2) fun _ _ frame => ?_))
    have f2 := f1.trans frame
    refine Runs.pure ?_
    simp only [tag, Bool.and_false, Bool.false_eq_true, ite_false]
    refine Runs.bind (Runs.pure ?_)
    obtain ⟨d, u, hrun, noFault, idle, evT, phys⟩ := translateRead _ f2
    refine Runs.bind ⟨d, u, hrun, ?_⟩
    have notFault : IsFault d = false := by rw [IsFault, noFault]; rfl
    simp only [notFault, Bool.false_eq_true, ite_false]
    refine Runs.bind (Runs.frameOk (featureFrame .FEAT_TME) fun tme v ht => ?_)
    refine Runs.ite (fun _ => ?_) (fun _ => ?_)
    all_goals
      try simp only [transaction, Bool.false_eq_true, ite_false, pure_bind]
      try dsimp only
    all_goals
      refine Runs.bind (Runs.bind (Runs.frameOk (featureFrame .FEAT_MTE2) fun _ z hm => ?_))
      have f3 := ht.trans hm
      refine Runs.pure ?_
      simp only [tag, Bool.and_false, Bool.false_eq_true, ite_false]
      have off : Register.SPESampleInFlight.get z.regs = false := by rw [f3.1, idle]
      refine Runs.bind ⟨false, z, ?_, ?_⟩
      · change EStateM.Result.ok (Register.SPESampleInFlight.get z.regs) z = _
        rw [off]
      · simp only [Bool.false_eq_true, ite_false]
        refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 1632) fun l _ h => ?_))
        refine Runs.frameOk (FrameOk.undefBool l) fun _ y j => ?_
        have f4 := f3.trans (h.trans j)
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Bool.not_false,
            pure_bind, ite_self]
        refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 1633) fun l _ h => ?_))
        refine Runs.frameOk (FrameOk.ofQuiet (Quiet.physMemRetStatus l)) fun _ readState k => ?_
        have fr := f4.trans (h.trans k)
        refine Runs.bind (mapRuns _ (Runs.mono (phys readState fr) fun p final hp => ?_))
        obtain ⟨rfl, hr, hm, evP⟩ := hp
        dsimp only
        have status : IsFault__2 (CreatePhysMemRetStatus Fault.Fault_None) = false := rfl
        simp only [status, Bool.false_eq_true, ite_false, cast32]
        exact Runs.pure ⟨rfl, hr, hm,
          (EvOK.of_eq f2.2.2.1).trans (evT.trans ((EvOK.of_eq fr.2.2.1).trans evP))⟩


theorem fetchInstr_ev (s : State) (aligned : s.regs._PC.toNat % 4 = 0)
    (acc : AccessDescriptor) (created : State) (create : CreateAccDescIFetch () s = .ok acc created)
    (word : BitVec 32) (regs : Regs) (mem : Std.ExtHashMap Nat (BitVec 8))
    (read : Runs (CheckSoftwareStep ())
      { created with regs := Register.BTypeCompatible.set false created.regs }
      (fun _ u => u.regs.PSTATE.nRW = 0#1 ∧ u.regs._PC = s.regs._PC ∧
        Runs (AArch64_MemSingle_read s.regs._PC 4 acc true) u
          (fun w t => w = word ∧ t.regs = regs ∧ t.mem = mem ∧ t.regs.PSTATE.IL = 0#1 ∧ EvOK s t)))
              :
    Runs (__FetchInstr s.regs._PC) s
      (fun a t => a = (.__A64, word) ∧ t.regs = regs ∧ t.mem = mem ∧ EvOK s t) := by
  unfold __FetchInstr
  refine Runs.bind (Runs.quiet (Quiet.bv _ _) fun _ => ?_)
  refine Runs.bind (Runs.quiet (Quiet.bv _ _) fun _ => ?_)
  refine Runs.bind (Runs.quiet (Quiet.boolAt _) fun _ => ?_)
  refine Runs.bind (Runs.quiet (by unfold undefined___InstrEnc; quiet_tac) fun _ => ?_)
  refine Runs.bind (Runs.quiet (Quiet.bv _ _) fun _ => ?_)
  refine Runs.bind ⟨acc, created, create, ?_⟩
  refine Runs.bind ⟨(), _, rfl, ?_⟩
  refine Runs.bind (Runs.mono read fun _ u hu => ?_)
  obtain ⟨a64, pc, memRun⟩ := hu
  refine Runs.bind ⟨u.regs.PSTATE, u, rfl, ?_⟩
  simp only [a64, beq_self_eq_true, ite_true]
  refine Runs.bind ⟨(), u, alignedPC u (by rwa [pc]), ?_⟩
  refine Runs.bind ⟨u.regs._PC, u, rfl, ?_⟩
  rw [pc]
  refine Runs.bind (Runs.mono memRun fun w t hw => ?_)
  obtain ⟨rfl, hregs, hmem, legal, ev⟩ := hw
  exact Runs.bind ⟨(), t, legalFetch t legal, Runs.pure ⟨rfl, hregs, hmem, ev⟩⟩

end IsaWitness.Std.Leak.LeakInst.V3

namespace IsaWitness.Std.Leak.LeakInst.V2
open IsaWitness.Std.Leak.FetchND (NoData fin)
variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem dataVATraceV2_nil : dataVATraceV2 [] = [] := rfl
private theorem dataVATraceV2_append (a b : List Event) :
    dataVATraceV2 (a ++ b) = dataVATraceV2 a ++ dataVATraceV2 b := by
  unfold dataVATraceV2; exact List.filterMap_append

private theorem noData_iff {α : Type} (p : M α) :
    NoData p ↔ ∀ s : St, ∃ δ : List Event, (fin (p s)).events.toList = s.events.toList ++ δ ∧
      dataVATraceV2 δ = [] := by
  unfold NoData; exact Iff.rfl

/-- A run that keeps the event log. -/
private theorem of_events_eq {α : Type} (p : M α) (h : ∀ s : St, (fin (p s)).events = s.events) :
    NoData p :=
  (noData_iff p).2 fun s => ⟨[], by rw [h s, List.append_nil], dataVATraceV2_nil⟩

private theorem pureN {α : Type} (a : α) : NoData (pure a : M α) := of_events_eq _ (fun _ => rfl)
private theorem logEventN (e : Event) (h : dataVATraceV2 [e] = []) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit) :=
  (noData_iff _).2 fun s =>
      ⟨[e], by show (s.events.push e).toList = _; exact Array.toList_push .., h⟩

private theorem bindN {α β : Type} (p : M α) (f : α → M β) (hp : NoData p)
    (hf : ∀ a, NoData (f a)) : NoData (p >>= f) := by
  rw [noData_iff] at hp ⊢
  intro s
  obtain ⟨δ1, h1, t1⟩ := hp s
  simp only [Bind.bind, EStateM.bind]
  revert h1
  cases p s with
  | ok a s₁ =>
    intro h1
    obtain ⟨δ2, h2, t2⟩ := (noData_iff _).1 (hf a) s₁
    exact ⟨δ1 ++ δ2, by rw [h2, show s₁.events.toList = s.events.toList ++ δ1 from h1,
      List.append_assoc], by rw [dataVATraceV2_append, t1, t2]; rfl⟩
  | error e s₁ => intro h1; exact ⟨δ1, h1, t1⟩

private theorem readBytesN (n a : Nat) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.readBytes n a : M ((BitVec (8 * n)) × Option Bool))
        := by
  refine of_events_eq _ (fun s => ?_)
  rcases Sail.ConcurrencyInterfaceV1.PreSail.readBytes_state (ue := ArmFull.exception) n a s with
    ⟨v, hv⟩ | ⟨e, he⟩
  · rw [hv]; rfl
  · rw [he]; rfl

/-- A memory read whose access kind is not an explicit data access. -/
theorem memReadN {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak)
    (h : isExplicitV2 req.access_kind = false) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read
  refine bindN _ _ (logEventN _ ?_) (fun _ => bindN _ _ (readBytesN _ _) (fun _ => pureN _))
  simp [dataVATraceV2, h]

theorem physMemReadN (desc : AddressDescriptor) (size : Nat) (accdesc : AccessDescriptor)
    (ti : Option TranslationInfo) (hk : isExplicitV2 (AccessDescriptor_to_Access_kind accdesc) =
        false)
    (hmm : isMMIO desc.paddress.address.toNat = false) : NoData (PhysMemRead desc size accdesc ti)
        := by
  obtain ⟨gic, uart⟩ := Bool.or_eq_false_iff.mp hmm
  have hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    Mem.Store.slice_ne _ _ (beq_eq_false_iff_ne.mp gic)
  have hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false :=
    Mem.Store.slice_ne _ _ (beq_eq_false_iff_ne.mp uart)
  have hG' : ((size ≥b 4) && (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false := by
    rw [hG, Bool.and_false]
  unfold PhysMemRead
  dsimp only
  split
  · next hc => exact absurd (hG'.symm.trans hc) Bool.false_ne_true
  split
  · next hc => exact absurd (hU.symm.trans hc) Bool.false_ne_true
  exact bindN _ _ (memReadN _ hk) (fun _ => pureN _)

open IsaWitness.Std.Leak.FetchND (EvOK)
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Leak.LeakInst
theorem _root_.IsaWitness.Std.Leak.FetchND.EvOK.of_eq {s t : State} (h : t.events = s.events) : EvOK
    s t :=
  ⟨[], by rw [h, List.append_nil], dataVATraceV2_nil⟩

theorem _root_.IsaWitness.Std.Leak.FetchND.EvOK.trans {a b c : State} (h1 : EvOK a b) (h2 : EvOK b
    c) : EvOK a c := by
  obtain ⟨δ1, e1, d1⟩ := h1
  obtain ⟨δ2, e2, d2⟩ := h2
  exact ⟨δ1 ++ δ2, by rw [e2, e1, List.append_assoc], by rw [dataVATraceV2_append, d1, d2]; rfl⟩

/-- A successful run of a `NoData` action appends no explicit-data event. -/
theorem runs_ev_of_noData {α : Type} {m : SailM α} {v : State} {P : α → State → Prop}
    (hm : NoData m) (h : Runs m v P) : Runs m v (fun a t => P a t ∧ EvOK v t) := by
  obtain ⟨a, t, hrun, post⟩ := h
  refine ⟨a, t, hrun, post, ?_⟩
  obtain ⟨δ, e, d⟩ := (noData_iff m).1 hm v
  rw [hrun] at e
  exact ⟨δ, e, d⟩


/-- `fetchMemory_of_translate` with the event log: the translation and the payload read append only
non-explicit events. -/
theorem fetchMemory_ev (s : State) (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : va.toNat % 4 = 0) (tag : acc.tagchecked = false) (transaction : acc.transactional =
        false)
    (word : BitVec 32) (regs : Regs) (mem : Std.ExtHashMap Nat (BitVec 8))
    (translateRead : ∀ st, Frame s st →
      ∃ d u, AArch64_TranslateAddress va acc true 4 st = .ok d u ∧
        d.fault.statuscode = Fault.Fault_None ∧ Register.SPESampleInFlight.get u.regs = false ∧
        EvOK st u ∧
        ∀ v, Frame u v →
          Runs (PhysMemRead d 4 acc none) v (fun p t =>
            p = (CreatePhysMemRetStatus Fault.Fault_None, word) ∧ t.regs = regs ∧ t.mem = mem ∧ EvOK
                v t)) :
    Runs (AArch64_MemSingle_read va 4 acc true) s
      (fun w t => w = word ∧ t.regs = regs ∧ t.mem = mem ∧ EvOK s t) := by
  unfold AArch64_MemSingle_read AArch64_MemSingle_read__1
  refine mapRuns _ ?_
  refine Runs.bind (Runs.assert (by decide) ?_)
  refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 1631) fun l _ h => ?_))
  refine mapRuns _ (Runs.frameOk (FrameOk.undefBvAt l _) fun _ _ q => ?_)
  have f0 := h.trans q
  refine Runs.bind (Runs.frameOk (featureFrame .FEAT_LSE2) fun _ t h => ?_)
  have f1 := f0.trans h
  refine Runs.ite
    (fun _ => Runs.bind (Runs.bind ⟨true, t, within16_ok va aligned t, Runs.assert rfl ?_⟩))
    (fun _ => Runs.bind (Runs.assert (aligned4_ok va aligned) ?_))
  all_goals
    refine Runs.bind (Runs.bind (Runs.frameOk (featureFrame .FEAT_MTE2) fun _ _ frame => ?_))
    have f2 := f1.trans frame
    refine Runs.pure ?_
    simp only [tag, Bool.and_false, Bool.false_eq_true, ite_false]
    refine Runs.bind (Runs.pure ?_)
    obtain ⟨d, u, hrun, noFault, idle, evT, phys⟩ := translateRead _ f2
    refine Runs.bind ⟨d, u, hrun, ?_⟩
    have notFault : IsFault d = false := by rw [IsFault, noFault]; rfl
    simp only [notFault, Bool.false_eq_true, ite_false]
    refine Runs.bind (Runs.frameOk (featureFrame .FEAT_TME) fun tme v ht => ?_)
    refine Runs.ite (fun _ => ?_) (fun _ => ?_)
    all_goals
      try simp only [transaction, Bool.false_eq_true, ite_false, pure_bind]
      try dsimp only
    all_goals
      refine Runs.bind (Runs.bind (Runs.frameOk (featureFrame .FEAT_MTE2) fun _ z hm => ?_))
      have f3 := ht.trans hm
      refine Runs.pure ?_
      simp only [tag, Bool.and_false, Bool.false_eq_true, ite_false]
      have off : Register.SPESampleInFlight.get z.regs = false := by rw [f3.1, idle]
      refine Runs.bind ⟨false, z, ?_, ?_⟩
      · change EStateM.Result.ok (Register.SPESampleInFlight.get z.regs) z = _
        rw [off]
      · simp only [Bool.false_eq_true, ite_false]
        refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 1632) fun l _ h => ?_))
        refine Runs.frameOk (FrameOk.undefBool l) fun _ y j => ?_
        have f4 := f3.trans (h.trans j)
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Bool.not_false,
            pure_bind, ite_self]
        refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 1633) fun l _ h => ?_))
        refine Runs.frameOk (FrameOk.ofQuiet (Quiet.physMemRetStatus l)) fun _ readState k => ?_
        have fr := f4.trans (h.trans k)
        refine Runs.bind (mapRuns _ (Runs.mono (phys readState fr) fun p final hp => ?_))
        obtain ⟨rfl, hr, hm, evP⟩ := hp
        dsimp only
        have status : IsFault__2 (CreatePhysMemRetStatus Fault.Fault_None) = false := rfl
        simp only [status, Bool.false_eq_true, ite_false, cast32]
        exact Runs.pure ⟨rfl, hr, hm,
          (EvOK.of_eq f2.2.2.1).trans (evT.trans ((EvOK.of_eq fr.2.2.1).trans evP))⟩


theorem fetchInstr_ev (s : State) (aligned : s.regs._PC.toNat % 4 = 0)
    (acc : AccessDescriptor) (created : State) (create : CreateAccDescIFetch () s = .ok acc created)
    (word : BitVec 32) (regs : Regs) (mem : Std.ExtHashMap Nat (BitVec 8))
    (read : Runs (CheckSoftwareStep ())
      { created with regs := Register.BTypeCompatible.set false created.regs }
      (fun _ u => u.regs.PSTATE.nRW = 0#1 ∧ u.regs._PC = s.regs._PC ∧
        Runs (AArch64_MemSingle_read s.regs._PC 4 acc true) u
          (fun w t => w = word ∧ t.regs = regs ∧ t.mem = mem ∧ t.regs.PSTATE.IL = 0#1 ∧ EvOK s t)))
              :
    Runs (__FetchInstr s.regs._PC) s
      (fun a t => a = (.__A64, word) ∧ t.regs = regs ∧ t.mem = mem ∧ EvOK s t) := by
  unfold __FetchInstr
  refine Runs.bind (Runs.quiet (Quiet.bv _ _) fun _ => ?_)
  refine Runs.bind (Runs.quiet (Quiet.bv _ _) fun _ => ?_)
  refine Runs.bind (Runs.quiet (Quiet.boolAt _) fun _ => ?_)
  refine Runs.bind (Runs.quiet (by unfold undefined___InstrEnc; quiet_tac) fun _ => ?_)
  refine Runs.bind (Runs.quiet (Quiet.bv _ _) fun _ => ?_)
  refine Runs.bind ⟨acc, created, create, ?_⟩
  refine Runs.bind ⟨(), _, rfl, ?_⟩
  refine Runs.bind (Runs.mono read fun _ u hu => ?_)
  obtain ⟨a64, pc, memRun⟩ := hu
  refine Runs.bind ⟨u.regs.PSTATE, u, rfl, ?_⟩
  simp only [a64, beq_self_eq_true, ite_true]
  refine Runs.bind ⟨(), u, alignedPC u (by rwa [pc]), ?_⟩
  refine Runs.bind ⟨u.regs._PC, u, rfl, ?_⟩
  rw [pc]
  refine Runs.bind (Runs.mono memRun fun w t hw => ?_)
  obtain ⟨rfl, hregs, hmem, legal, ev⟩ := hw
  exact Runs.bind ⟨(), t, legalFetch t legal, Runs.pure ⟨rfl, hregs, hmem, ev⟩⟩

end IsaWitness.Std.Leak.LeakInst.V2

namespace IsaWitness.Std.Leak.LeakInst

/-- v10 `UserView.ifetchKind` (Fetch/Internal/Fetch.lean, private there), re-proved: Step cannot
import the Arch-side class field. -/
private theorem ifetchKind {acc : AccessDescriptor} (access : accessOf acc true = fetchAccess) :
    acc.acctype = .AccessType_IFETCH := by
  have fetch := congrArg Access.fetch access
  change (acc.acctype == .AccessType_IFETCH) = true at fetch
  cases kind : acc.acctype
  all_goals first | rfl | (rw [kind] at fetch; cases fetch)

theorem ifetch_kind_nonExplicitV3 {acc : AccessDescriptor} (access : accessOf acc true =
    fetchAccess) :
    isExplicitV3 (AccessDescriptor_to_Access_kind acc) = false := by
  have kind := ifetchKind access
  unfold AccessDescriptor_to_Access_kind
  rw [kind]
  rfl

theorem ifetch_kind_nonExplicitV2 {acc : AccessDescriptor} (access : accessOf acc true =
    fetchAccess) :
    isExplicitV2 (AccessDescriptor_to_Access_kind acc) = false := by
  have kind := ifetchKind access
  unfold AccessDescriptor_to_Access_kind
  rw [kind]
  rfl

end IsaWitness.Std.Leak.LeakInst
