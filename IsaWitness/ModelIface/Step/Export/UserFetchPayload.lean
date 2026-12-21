/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.SveDataEvent
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.UserFetchPayloadDefs
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Internal.UserFetchPayloadDefs
import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.NoSveTraceEq
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.WalkV3.Address
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.S3TypedWalkTraceV3
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
import IsaWitness.ModelIface.Step.Fetch.Internal.Fetch
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleExplicitV3Compat
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof

/-! Non-MMIO instruction payload reads do not contribute explicit data events. -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Leak.FetchND.V3
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView
set_option autoImplicit false

private abbrev M := SailM
private abbrev St := State
private def fin {α : Type} : EStateM.Result (Sail.Error exception) State α → State
  | .ok _ s | .error _ s => s

private def NoData {α : Type} (p : M α) : Prop :=
  ∀ s : St, ∃ δ : List Event, (fin (p s)).events.toList = s.events.toList ++ δ ∧ dataVATraceV3 δ
      = []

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

private theorem bindN {α β : Type} (p : M α) (f : α → M β) (hp : NoData p) (hf : ∀ a, NoData (f
    a)) :
    NoData (p >>= f) := by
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
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.readBytes n a : M ((BitVec (8 * n)) × Option
        Bool)) := by
  refine of_events_eq _ (fun s => ?_)
  rcases Sail.ConcurrencyInterfaceV1.PreSail.readBytes_state (ue := ArmFull.exception) n a s with
      ⟨v, hv⟩ | ⟨e, he⟩
  · rw [hv]; rfl
  · rw [he]; rfl

/-- A memory read whose access kind is not an explicit data access. -/
private theorem memReadN {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) (h : isExplicitV3
        req.access_kind = false) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read
  refine bindN _ _ (logEventN _ ?_) (fun _ => bindN _ _ (readBytesN _ _) (fun _ => pureN _))
  simp [dataVATraceV3, h]

theorem EvOK.of_eq {s t : State} (h : t.events = s.events) : EvOK s t :=
  ⟨[], by rw [h, List.append_nil], dataVATraceV3_nil⟩

theorem EvOK.trans {a b c : State} (h1 : EvOK a b) (h2 : EvOK b c) : EvOK a c := by
  obtain ⟨δ1, e1, d1⟩ := h1
  obtain ⟨δ2, e2, d2⟩ := h2
  exact ⟨δ1 ++ δ2, by rw [e2, e1, List.append_assoc], by rw [dataVATraceV3_append, d1, d2]; rfl⟩

/-- A successful run of a `NoData` action appends no explicit-data event. -/
private theorem runs_ev_of_noData {α : Type} {m : SailM α} {v : State} {P : α → State → Prop}
    (hm : NoData m) (h : Runs m v P) : Runs m v (fun a t => P a t ∧ EvOK v t) := by
  obtain ⟨a, t, hrun, post⟩ := h
  refine ⟨a, t, hrun, post, ?_⟩
  obtain ⟨δ, e, d⟩ := (noData_iff m).1 hm v
  rw [hrun] at e
  exact ⟨δ, e, d⟩

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [hStore : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
include hStore in
private theorem physMemReadN (desc : AddressDescriptor) (size : Nat) (accdesc : AccessDescriptor)
    (ti : Option TranslationInfo) (hk : isExplicitV3 (AccessDescriptor_to_Access_kind accdesc) =
        false)
    (hmm : isMMIO desc.paddress.address.toNat = false) : NoData (PhysMemRead desc size accdesc
        ti) := by
  obtain ⟨gic, uart⟩ := Bool.or_eq_false_iff.mp hmm
  have hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    hStore.slice_ne _ _ (beq_eq_false_iff_ne.mp gic)
  have hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false :=
    hStore.slice_ne _ _ (beq_eq_false_iff_ne.mp uart)
  have hG' : ((size ≥b 4) && (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb
      desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false := by
    rw [hG, Bool.and_false]
  unfold PhysMemRead
  dsimp only
  split
  · next hc => exact absurd (hG'.symm.trans hc) Bool.false_ne_true
  split
  · next hc => exact absurd (hU.symm.trans hc) Bool.false_ne_true
  exact bindN _ _ (memReadN _ hk) (fun _ => pureN _)

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]

set_option linter.unusedSectionVars false
private theorem alignBits_toNat (x : BitVec 64) (n : Nat) :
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
  simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt below65,
             Nat.mod_eq_of_lt below]

private theorem aligned4_ok (va : BitVec 64) (ha : va.toNat % 4 = 0) :
    IsAligned__1 va 4 = true := by
  unfold IsAligned__1
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  change va.toNat = (Align_bits va (Int.ofNat 4)).toNat
  rw [alignBits_toNat va 4]
  omega

private theorem within16_ok (va : BitVec 64) (ha : va.toNat % 4 = 0) (s : State) :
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
      16 :=
    by
    apply BitVec.eq_of_toNat_eq
    change (Align_bits _ (Int.ofNat 16)).toNat = (Align_bits va (Int.ofNat 16)).toNat
    rw [alignBits_toNat _ 16, alignBits_toNat _ 16, endByte]
    omega
  unfold AllInAlignedQuantity
  rw [alignedEnd]
  simp [ArmFull.assert, PreSail.assert, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]

private theorem mapRuns {α β : Type} (f : α → β) {m : SailM α} {s : State}
    {P : β → State → Prop} (h : Runs m s (fun a t => P (f a) t)) :
    Runs (f <$> m) s P := by
  obtain ⟨a, t, run, post⟩ := h
  exact ⟨f a, t, by simp only [Functor.map, EStateM.map, run], post⟩

private theorem featureFrame (f : Feature) : FrameOk (IsFeatureImplemented f) :=
  fun s => ⟨featureAt s.regs f, s, feature_run f s, Frame.refl s⟩

private theorem cast32 (x : BitVec 32) : (Sail.BitVec.castWidth x : BitVec 32) = x :=
  BitVec.eq_of_toNat_eq (castWidth_toNat _ rfl)

private theorem alignedPC (s : State) (aligned : s.regs._PC.toNat % 4 = 0) :
    AArch64_CheckPCAlignment () s = .ok () s := by
  unfold AArch64_CheckPCAlignment
  have low : (Sail.BitVec.castWidth (Sail.BitVec.extractLsb s.regs._PC 1 0) : BitVec 2) = 0#2 := by
    apply BitVec.eq_of_toNat_eq
    rw [castWidth_toNat _ rfl, sextract_toNat]
    simpa using aligned
  simp only [Bind.bind, EStateM.bind, IsaWitness.Std.thisInstrAddr_run,
    low, bne_self_eq_false, Bool.false_eq_true, ite_false, Pure.pure, EStateM.pure]

private theorem legalFetch (s : State) (legal : s.regs.PSTATE.IL = 0#1) :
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

private theorem ifetch_kind_nonExplicit {acc : AccessDescriptor} (access : accessOf acc true =
    fetchAccess) :
    isExplicitV3 (AccessDescriptor_to_Access_kind acc) = false := by
  have kind := StepInt.ifetchKind access
  unfold AccessDescriptor_to_Access_kind
  rw [kind]
  exact isExplicitV3_ifetch


include hStore in
theorem payload {acc : AccessDescriptor} (access : accessOf acc true = fetchAccess)
    (d : AddressDescriptor) (ram : isMMIO d.paddress.address.toNat = false)
    {v : State} {P : _ → State → Prop} (run : Runs (PhysMemRead d 4 acc none) v P) :
    Runs (PhysMemRead d 4 acc none) v (fun p t => P p t ∧ EvOK v t) :=
  runs_ev_of_noData (physMemReadN d 4 acc none (ifetch_kind_nonExplicit access) ram) run

/-- `fetchMemory_of_translate` with the event log: the translation and the payload read append only
non-explicit events. -/
theorem fetchMemory_ev (s : State) (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : va.toNat % 4 = 0) (tag : acc.tagchecked = false) (transaction : acc.transactional
        = false)
    (word : BitVec 32) (regs : Regs) (mem : Std.ExtHashMap Nat (BitVec 8))
    (translateRead : ∀ st, Frame s st →
      ∃ d u, AArch64_TranslateAddress va acc true 4 st = .ok d u ∧
        d.fault.statuscode = Fault.Fault_None ∧ Register.SPESampleInFlight.get u.regs = false ∧
        EvOK st u ∧
        ∀ v, Frame u v →
          Runs (PhysMemRead d 4 acc none) v (fun p t =>
            p = (CreatePhysMemRetStatus Fault.Fault_None, word) ∧ t.regs = regs ∧ t.mem = mem ∧
                EvOK v t)) :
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

/-- `fetchInstr_of_parts` with the event log. -/
theorem fetchInstr_ev (s : State) (aligned : s.regs._PC.toNat % 4 = 0)
    (acc : AccessDescriptor) (created : State) (create : CreateAccDescIFetch () s = .ok acc created)
    (word : BitVec 32) (regs : Regs) (mem : Std.ExtHashMap Nat (BitVec 8))
    (read : Runs (CheckSoftwareStep ())
      { created with regs := Register.BTypeCompatible.set false created.regs }
      (fun _ u => u.regs.PSTATE.nRW = 0#1 ∧ u.regs._PC = s.regs._PC ∧
        Runs (AArch64_MemSingle_read s.regs._PC 4 acc true) u
          (fun w t => w = word ∧ t.regs = regs ∧ t.mem = mem ∧ t.regs.PSTATE.IL = 0#1 ∧ EvOK s
              t))) :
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

open IsaWitness.Std.Mem IsaWitness.Std.Regime
variable [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
private theorem mem_memAccesses {L : List Event} {pa n : Nat} {va : Option Nat}
    {k : Access_kind arm_acc_type} {tag : Bool} (h : Event.memRead pa n va k tag ∈ L) :
    (false, pa, n) ∈ memAccesses L := by
  unfold memAccesses
  exact List.mem_filterMap.2 ⟨_, h, rfl⟩

include hAS in
private theorem accessesOf_mem {c : Cfg} {m : PhysMem} {acc : Access} {va : BitVec 64} {alt : Alt}
    (halt : alt ∈ (translate c m acc va).alts) {w : Bool} {pa n : Nat}
    (h : (w, pa, n) ∈ accessesOf (translate c m acc va) alt.update) :
    pa ∈ (translate c m acc va).reads := by
  unfold accessesOf at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨a, ha, he⟩ := List.mem_map.1 h
    simp only [Prod.mk.injEq] at he
    rw [← he.2.1]; exact ha
  · cases hu : alt.update with
    | none => rw [hu] at h; cases h
    | some u =>
      rw [hu] at h
      have hm := (hAS.walkUpdateIsFlags c m acc va alt u halt hu).2.1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> exact hm

private def cutRegs (s : State) : Regs :=
  Register.__InstructionStep.set false (Register.BTypeCompatible.set false s.regs)
private theorem fetchWord_prefix {s t : State} {va : BitVec 64} {c : Cfg} {pa : Nat}
    {u : Option LeafUpdate} (hs : cfgAt s va = some c) (ht : cfgAt t va = some c)
    (mem : t.mem = s.mem) (aligned : va.toNat % 4 = 0)
    (ok : okResult (translate c (memOf s) fetchAccess va) = some (pa, u)) :
    fetchWord? t va = fetchWord? s va := by
  have raw : memOf t = memOf s := by unfold memOf; rw [mem]
  have translated : okResult (translate c (memOf t) fetchAccess va) = some (pa, u) := by rwa [raw]
  have lane (i : Nat) (hi : i < 4) :
      el0FetchByte? t (va + BitVec.ofNat 64 i) = el0FetchByte? s (va + BitVec.ofNat 64 i) := by
    have ct := (fetchWord_translateLane t va c ht aligned pa u translated i hi).1
    have cs := (fetchWord_translateLane s va c hs aligned pa u ok i hi).1
    unfold el0FetchByte?
    simp only [ct, cs, raw, mem]
  have zero : el0FetchByte? t va = el0FetchByte? s va := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using lane 0 (by decide)
  unfold fetchWord?
  rw [zero]
  have one : el0FetchByte? t (va + 1) = el0FetchByte? s (va + 1) := lane 1 (by decide)
  have two : el0FetchByte? t (va + 2) = el0FetchByte? s (va + 2) := lane 2 (by decide)
  have three : el0FetchByte? t (va + 3) = el0FetchByte? s (va + 3) := lane 3 (by decide)
  rw [one, two, three]
private theorem translateAddress_noData {st : State} {va : BitVec 64} {acc : AccessDescriptor} {c
    : Cfg}
    (size : Int) (scope : InScope st va acc c)
    (hreg : runVal (TranslationRegime EL0) st = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get st.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get st.regs) = 0#1) :
    ∃ d u, AArch64_TranslateAddress va acc true size st = .ok d u ∧
      ∃ δ, u.events.toList = st.events.toList ++ δ ∧ dataVATraceV3 δ = [] := by
  obtain ⟨_, facts⟩ := cfgAt_facts scope.cfg
  have noRME : featureAt st.regs .FEAT_RME = false := by
    have h := facts.rme
    unfold HaveRME runVal at h
    rw [IsaWitness.Std.feature_run] at h
    exact Option.some.inj h
  have E := translateEquiv st va acc true size c scope
  cases hrun : AArch64_TranslateAddress va acc true size st with
  | error e s' => rw [hrun] at E; exact E.elim
  | ok d u =>
    rw [hrun] at E
    obtain ⟨alt, halt, -, -, -, hacc, htake, -⟩ := E
    obtain ⟨-, hng⟩ := translateAddress_walkEventV3 va acc true size scope.el0 st u d
      facts.tlb noRME hreg hmde hhde hrun
    let δ := u.events.toList.drop st.events.size
    have hδ : u.events.toList = st.events.toList ++ δ := by
      rw [← htake]; exact (List.take_append_drop _ _).symm
    have hdrop : u.events.toList.drop st.events.size = δ := rfl
    have hdel : eventDelta st u = δ := eventDelta_of_append hδ
    rw [hdel] at hng
    refine ⟨d, u, rfl, δ, hδ, ?_⟩
    refine IsaWitness.Std.Leak.Sve.quiet hng ?_
    intro e he pa n v k tag hev
    subst hev
    have hm : (false, pa, n) ∈ accessesOf (translate c (memOf st) (accessOf acc true) va)
        alt.update := by
      rw [← hacc, hdrop]; exact mem_memAccesses he
    have hr := accessesOf_mem halt hm
    have := (scope.descMem pa hr 0 (by decide)).2.1
    simpa using this

private theorem translate_noData_cut {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c :
    Cfg}
    (scope : InScope s va acc c) (regs : t.regs = cutRegs s) (mem : t.mem = s.mem)
    (hreg : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1) :
    ∃ d u, AArch64_TranslateAddress va acc true 4 t = .ok d u ∧
      ∃ δ, u.events.toList = t.events.toList ++ δ ∧ dataVATraceV3 δ = [] := by
  have tscope := StepInt.scope_cut scope regs mem
  obtain ⟨_, fs⟩ := cfgAt_facts scope.cfg
  obtain ⟨_, ft⟩ := cfgAt_facts tscope.cfg
  have hreg' : runVal (TranslationRegime EL0) t = some .Regime_EL20 := by
    rw [ft.regime]; rw [fs.regime] at hreg; exact hreg
  refine translateAddress_noData 4 tscope hreg' ?_ ?_
  · rw [regs]; exact hmde
  · rw [regs]; exact hhde
theorem fetch_mapped_noData (s : State) (sc : FetchScope s) (c : Cfg)
    (config : cfgAt s s.regs._PC = some c)
    (allOk : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ isMMIO pa = false)
    (word : BitVec 32) (view : fetchWord? s s.regs._PC = some word)
    (hreg : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1) :
    ∃ δ, (resultState ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32))
        s)).events.toList =
      s.events.toList ++ δ ∧ dataVATraceV3 δ = [] := by
  obtain ⟨acc, c', descriptor, scope⟩ := sc.scope
  have sameCfg := Option.some.inj (scope.cfg.symm.trans config)
  subst sameCfg
  obtain ⟨actualAcc, created, create, hacc, descFrame, fetch, tag, transaction⟩ := ifetchAcc_run
      descriptor
  subst actualAcc
  obtain ⟨valid, nonsecure⟩ := scope_security scope
  obtain ⟨pa, u, _, _, _, _, ok, _, _, _, _, _, _⟩ :=
    fetchWord_physBytes s s.regs._PC c' scope.cfg sc.ready.aligned word view
  let afterBit : State := { created with regs := Register.BTypeCompatible.set false created.regs }
  have regsBit : afterBit.regs = Register.BTypeCompatible.set false s.regs := by
    dsimp only [afterBit]
    rw [descFrame.1]
  have step := checkSoftwareStep_off afterBit
    (by rw [regsBit]; exact sc.ready.el0)
    (by rw [regsBit]; exact scope.noA32)
    (by rw [regsBit]; exact valid)
    (by rw [regsBit]; exact nonsecure)
    (by rw [regsBit]; exact sc.softwareStepOff)
  have read := Runs.mono step fun _ afterStep frame => show
    afterStep.regs.PSTATE.nRW = 0#1 ∧ afterStep.regs._PC = s.regs._PC ∧
    Runs (AArch64_MemSingle_read s.regs._PC 4 acc true) afterStep
      (fun w t => w = word ∧ t.regs = fetchRegs s s.regs._PC ∧
        t.mem = applyUpdate c'.ee s.mem u ∧ t.regs.PSTATE.IL = 0#1 ∧ EvOK s t) from by
    have regsCut : afterStep.regs = cutRegs s := by
      rw [frame.1, cutRegs]
      exact congrArg (Register.__InstructionStep.set false) regsBit
    have memCut : afterStep.mem = s.mem := frame.2.1.trans descFrame.2.1
    have evCut : afterStep.events = s.events := frame.2.2.1.trans descFrame.2.2.1
    have memRun := fetchMemory_ev afterStep s.regs._PC acc sc.ready.aligned tag transaction word
      (fetchRegs s s.regs._PC) (applyUpdate c'.ee s.mem u) (by
        intro atTranslate f
        have atRegs : atTranslate.regs = cutRegs s := f.1.trans regsCut
        have atMem : atTranslate.mem = s.mem := f.2.1.trans memCut
        have cut := StepInt.scope_cut scope atRegs atMem
        have atView : fetchWord? atTranslate s.regs._PC = some word :=
          (fetchWord_prefix scope.cfg cut.cfg atMem sc.ready.aligned ok).trans view
        obtain ⟨otherPa, otherU, address, tr, selected, eqRun, nf, off, finalRegs, finalMem,
            readPhys⟩ :=
          StepFetch.fetchTranslate_of_equiv translateEquiv atTranslate s.regs._PC acc c' cut
              fetch sc.ready.aligned word atView
        have raw : memOf atTranslate = memOf s := by unfold memOf; rw [atMem]
        rw [raw, ok] at selected
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj selected)
        have guarded : fetchGuarded atTranslate s.regs._PC = fetchGuarded s s.regs._PC := by
          unfold fetchGuarded el0FetchGuarded?
          simp only [cut.cfg, scope.cfg, raw]
        have regOut : tr.regs = fetchRegs s s.regs._PC := by
          rw [finalRegs, guarded, atRegs]
          rfl
        have memOut : tr.mem = applyUpdate c'.ee s.mem u := by rwa [atMem] at finalMem
        -- the translation's events
        obtain ⟨d', u', run', δ, hδ, hdv⟩ := translate_noData_cut scope atRegs atMem hreg hmde hhde
        rw [eqRun] at run'
        cases run'
        -- the payload address is not MMIO
        have E := translateEquiv atTranslate s.regs._PC acc true 4 c' cut
        dsimp only at E
        rw [eqRun] at E
        obtain ⟨alt, halt, agree, -⟩ := E
        obtain ⟨pa', a', g', p', hout, hmm⟩ := allOk alt (by rw [← raw, ← fetch]; exact halt)
        rw [hout] at agree
        have hpa : address.paddress.address.toNat = pa' := agree.2.2.1
        have hmmio : isMMIO address.paddress.address.toNat = false := by rw [hpa]; exact hmm
        exact ⟨address, tr, eqRun, nf, off, ⟨δ, hδ, hdv⟩, fun v fv =>
          Runs.mono (runs_ev_of_noData (physMemReadN address 4 acc none
            (ifetch_kind_nonExplicit fetch) hmmio) (readPhys v fv))
            fun _ _ h => ⟨h.1.1, h.1.2.1.trans regOut, h.1.2.2.trans memOut, h.2⟩⟩)
    refine ⟨by rw [regsCut]; exact sc.ready.aarch64, by rw [regsCut]; rfl, ?_⟩
    exact Runs.mono memRun fun w t h =>
      ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.1]; exact sc.ready.legal, (EvOK.of_eq evCut).trans h.2.2.2⟩
  obtain ⟨_, t, eqRun, _, _, _, ev⟩ :=
    fetchInstr_ev s sc.ready.aligned acc created create word _ _ read
  rw [eqRun]
  exact ev

end IsaWitness.Std.Leak.FetchND.V3

namespace IsaWitness.Std.Leak.FetchND.V3
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
variable [IsaWitness.ModelIface.Step.StepFacts]

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem noSveOfEmpty {s t : State} (h : dataVATraceV3 (eventDelta s t) = []) :
    ∀ e ∈ eventDelta s t, sveDataEvent e = false := by
  have eq := dataVATraceV3_length (eventDelta s t)
  rw [h, List.length_nil, eq_comm, Nat.add_eq_zero_iff] at eq
  intro e he
  cases hv : sveDataEvent e with
  | false => rfl
  | true =>
    have mem := List.mem_filter.mpr ⟨he, hv⟩
    rw [List.length_eq_zero_iff.mp eq.2] at mem
    cases mem

variable [sec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem currentSecurity (s : State) (h : CycleExecReady s)
    (hz : Mem.security0 s.regs = .SS_NonSecure) :
    runVal (CurrentSecurityState ()) s = some .SS_NonSecure := by
  have cur := sec.securityStateAtEL0_run s h.1.user.noAArch32Above h.1.user.securityEncoding
  have el : s.regs.PSTATE.EL = EL0 := h.1.user.el0
  unfold runVal CurrentSecurityState
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE, el, cur, hz]

omit sec in
theorem hde_of_off {s : State} (off : Debug.Off s) : _get_EDSCR_Type_HDE (Register._EDSCR.get
    s.regs) = 0#1 := by
  obtain ⟨w, answers, hde, _, _⟩ := off.noHalt.edscr
  obtain ⟨t, actual, _⟩ := answers s ⟨rfl,rfl,rfl,rfl⟩
  rw [Exception.edscr_read_run] at actual
  have observed := (EStateM.Result.ok.inj actual).1
  have field := Debug.edscrHaltFields (Register._EDSCR.get s.regs)
    (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)
  rw [← observed] at hde
  exact field.1.symm.trans hde
end IsaWitness.Std.Leak.FetchND.V3
