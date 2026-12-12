/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FetchND.Walk
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FetchND.Gen
public import IsaWitness.Std.Cycle.Proof.FetchStepAnySecurity
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.TakeException
public import IsaWitness.Std.UserView.Fetch.Internal.Fetch
public import IsaWitness.Std.Arch.Exception.Internal.TranslateFault
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge
public import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.UserView.Fetch.Internal.FetchData
import all IsaWitness.Std.UserView.Fetch.Internal.FetchPrelude
import all IsaWitness.Std.UserView.Fetch.Internal.Fetch

/-!
# The instruction fetch appends no explicit-data event (A49(b), decision 277)

Three paths, as in `S3Fetch.fetch_cases`: a misaligned PC (PC-alignment fault), a faulting translation
(instruction abort) and a mapped fetch (translation, then the IFETCH payload read).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Leak.FetchND
set_option autoImplicit false
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.FetchCongr IsaWitness.Std.Kit.Closure.WKeep

private structure NoOk {α : Type} (m : SailM α) : Prop where
  never : ∀ s a t, m s ≠ .ok a t

private theorem bind_ok_elim {α β : Type} {x : SailM α} {k : α → SailM β} {s t : State} {b : β}
    (h : (x >>= k) s = .ok b t) : ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | error e u => simp [EStateM.bind, ox] at h
  | ok a u => simp [EStateM.bind, ox] at h; exact ⟨a, u, rfl, h⟩

private theorem noOk_bind_r {α β : Type} {x : SailM α} {k : α → SailM β}
    (hk : ∀ a, NoOk (k a)) : NoOk (x >>= k) := ⟨fun s b t h => by
  obtain ⟨a, u, _, h2⟩ := bind_ok_elim h
  exact (hk a).never u b t h2⟩

private theorem noOk_ite {α : Type} (c : Prop) [Decidable c] {x y : SailM α}
    (hx : c → NoOk x) (hy : ¬ c → NoOk y) : NoOk (if c then x else y) := by
  split
  · next hc => exact hx hc
  · next hc => exact hy hc

local macro "nook_step" : tactic => `(tactic| repeat'
  first
  | (intro x)
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine noOk_bind_r fun _ => ?_)
  | (ev_head ite; refine noOk_ite _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head ArmFull.Functions.AArch64_TakeException;
      exact ⟨IsaWitness.Std.UserView.Decode.takeException_noOk _ _ _ _⟩))

private theorem pcAlignmentFault_noOk : NoOk (AArch64_PCAlignmentFault ()) := by
  unfold AArch64_PCAlignmentFault; nook_step


/-! ## The translation cut (copies of the private helpers of `UserView/Fetch/Internal/Fetch`) -/

private def cutRegs (s : State) : Regs :=
  Register.__InstructionStep.set false (Register.BTypeCompatible.set false s.regs)

private def cutState (s : State) : State :=
  W Register.__InstructionStep false (W Register.BTypeCompatible false s)

private theorem runVal_cut {α : Type} {p : SailM α}
    (btype : BtypeKeep p) (step : StepKeep p) (s : State) :
    runVal p (cutState s) = runVal p s := by
  unfold cutState
  rw [runVal_write ((StepKeep.iff p).1 step), runVal_write ((BtypeKeep.iff p).1 btype)]

private theorem scope_cut {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (regs : t.regs = cutRegs s) (mem : t.mem = s.mem) :
    InScope t va acc c := by
  let base : State := { t with regs := s.regs }
  have b : InScope base va acc c := inScope_same_regs_mem scope rfl mem
  have ht : t = cutState base := by
    change t = { t with regs := cutRegs s }
    rw [← regs]
  rw [ht]
  refine {
    cfg := by unfold cutState; rw [cfgAt_Step, cfgAt_Btype, b.cfg]
    el0 := b.el0
    nonsecure := b.nonsecure
    kind := b.kind
    plain := b.plain
    s1on := (runVal_cut (BtypeAuto.ArmFull.Functions.AArch64_S1Enabled _ _)
      (StepAuto.ArmFull.Functions.AArch64_S1Enabled _ _) base).trans b.s1on
    execEL0 := b.execEL0
    aarch64 := b.aarch64
    aa64el0 := b.aa64el0
    noA32 := b.noA32
    curSS := (runVal_cut (BtypeAuto.ArmFull.Functions.CurrentSecurityState _)
      (StepAuto.ArmFull.Functions.CurrentSecurityState _) base).trans b.curSS
    noSPE := b.noSPE
    debugQuiet := by
      have debug := runVal_cut (BtypeAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions ())
        (StepAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions ()) base
      have halt := runVal_cut (BtypeAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint ())
        (StepAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint ()) base
      rw [debug, halt]
      exact b.debugQuiet
    descMem := b.descMem }

/-- The walk controls carry across the cut: the regime through the shared configuration, the debug bits
because the cut writes neither register. -/
private theorem translate_noData_cut {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (regs : t.regs = cutRegs s) (mem : t.mem = s.mem)
    (hreg : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1) :
    ∃ d u, AArch64_TranslateAddress va acc true 4 t = .ok d u ∧
      ∃ δ, u.events.toList = t.events.toList ++ δ ∧ dataVATraceV2 δ = [] := by
  have tscope := scope_cut scope regs mem
  obtain ⟨_, fs⟩ := cfgAt_facts scope.cfg
  obtain ⟨_, ft⟩ := cfgAt_facts tscope.cfg
  have hreg' : runVal (TranslationRegime EL0) t = some .Regime_EL20 := by
    rw [ft.regime]; rw [fs.regime] at hreg; exact hreg
  refine translateAddress_noData 4 tscope hreg' ?_ ?_
  · rw [regs]; exact hmde
  · rw [regs]; exact hhde

public section

/-- A run whose first part is `NoData` and never returns normally ends in that part's error state. -/
theorem noData_bind_noOk {α β : Type} {p : SailM α} {k : α → SailM β} (u : State) (hp : NoData p)
    (hno : ∀ a t, p u ≠ .ok a t) :
    ∃ δ, (resultState ((p >>= k) u)).events.toList = u.events.toList ++ δ ∧ dataVATraceV2 δ = [] := by
  obtain ⟨δ, h1, h2⟩ := (noData_iff p).1 hp u
  cases hu : p u with
  | ok a t => exact absurd hu (hno a t)
  | error e t =>
    have hb : (p >>= k) u = .error e t := by simp only [bind, EStateM.bind, hu]
    rw [hb]
    rw [hu] at h1
    exact ⟨δ, h1, h2⟩

/-- Misaligned PC: the fetch takes the PC-alignment fault with no explicit-data event. -/
theorem fetch_misaligned_noData (s : State) (hel : s.regs.PSTATE.EL = EL0)
    (h32 : Regime.noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hn : s.regs.PSTATE.nRW = 0#1) (valid : SecurityEncodingValid s.regs)
    (off : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hmis : s.regs._PC.toNat % 4 ≠ 0) :
    ∃ δ, (resultState ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s)).events.toList =
      s.events.toList ++ δ ∧ dataVATraceV2 δ = [] := by
  obtain ⟨u, k, frame, hEq⟩ := UserView.fetchInstr_pcAlignment_cut s hel h32 h64 hn valid off hmis
  rw [hEq]
  obtain ⟨δ, h1, h2⟩ := noData_bind_noOk (k := k) u
    (NdAuto.ArmFull.Functions.AArch64_PCAlignmentFault ()) (pcAlignmentFault_noOk.never u)
  have hev : u.events = s.events := frame.2.2.1
  exact ⟨δ, by rw [h1, hev], h2⟩

/-- Faulting translation: the fetch takes the instruction abort; the translation's events and the entry's
carry no explicit-data event. -/
theorem fetch_fault_noData (s : State) (scope : FetchScope s) (c : Cfg)
    (config : cfgAt s s.regs._PC = some c)
    (allFaults : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (hreg : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1) :
    ∃ δ, (resultState ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s)).events.toList =
      s.events.toList ++ δ ∧ dataVATraceV2 δ = [] := by
  obtain ⟨acc, actualCfg, descriptor, initialScope⟩ := scope.scope
  have sameCfg := Option.some.inj (initialScope.cfg.symm.trans config)
  subst actualCfg
  obtain ⟨actualAcc, created, create, hacc, descFrame, fetch, tag, _⟩ := ifetchAcc_run descriptor
  subst actualAcc
  obtain ⟨valid, nonsecure⟩ := scope_security initialScope
  let afterBit : State := { created with regs := Register.BTypeCompatible.set false created.regs }
  have regsBit : afterBit.regs = Register.BTypeCompatible.set false s.regs := by
    dsimp only [afterBit]
    rw [descFrame.1]
  have step := checkSoftwareStep_off afterBit
    (by rw [regsBit]; exact scope.ready.el0)
    (by rw [regsBit]; exact initialScope.noA32)
    (by rw [regsBit]; exact valid)
    (by rw [regsBit]; exact nonsecure)
    (by rw [regsBit]; exact scope.softwareStepOff)
  let Q (_ : AddressDescriptor) (t : State) : Prop :=
    ∃ δ, t.events.toList = s.events.toList ++ δ ∧ dataVATraceV2 δ = []
  have read := Runs.mono step fun _ afterStep frame => show
    afterStep.regs.PSTATE.nRW = 0#1 ∧ afterStep.regs._PC = s.regs._PC ∧
    (∃ (ad : AddressDescriptor) (cut : State) (tail : Unit → SailM (BitVec 32)),
      Q ad cut ∧ AArch64_MemSingle_read s.regs._PC 4 acc true afterStep =
        (AArch64_Abort s.regs._PC ad.fault >>= tail) cut) from by
    have regsCut : afterStep.regs = cutRegs s := by
      rw [frame.1, cutRegs]
      exact congrArg (Register.__InstructionStep.set false) regsBit
    have memCut : afterStep.mem = s.mem := frame.2.1.trans descFrame.2.1
    have evCut : afterStep.events = s.events := frame.2.2.1.trans descFrame.2.2.1
    refine ⟨by rw [regsCut]; exact scope.ready.aarch64, by rw [regsCut]; rfl, ?_⟩
    apply fetchMemory_abort_of_translate _ _ _ scope.ready.aligned tag Q
    intro atTranslate frame
    have atRegs : atTranslate.regs = cutRegs s := frame.1.trans regsCut
    have atMem : atTranslate.mem = s.mem := frame.2.1.trans memCut
    have atEv : atTranslate.events = s.events := frame.2.2.1.trans evCut
    have cut := scope_cut initialScope atRegs atMem
    obtain ⟨ad, t, translated, alt, hmemb, _, agree, _, _, _⟩ :=
      Exception.translateAddress_with_fault_shape cut true 4
    have raw : memOf atTranslate = memOf s := by unfold memOf; rw [atMem]
    obtain ⟨kind, level, outcome⟩ := allFaults alt (by simpa only [raw, fetch] using hmemb)
    rw [outcome] at agree
    simp only [Agrees] at agree
    have fault : IsFault ad = true := by
      rw [IsFault, agree.2.1]
      cases kind <;> rfl
    obtain ⟨d', u', run', δ, hδ, hdv⟩ := translate_noData_cut initialScope atRegs atMem hreg hmde hhde
    rw [translated] at run'
    cases run'
    exact ⟨ad, t, translated, fault, δ, by rw [hδ, atEv], hdv⟩
  obtain ⟨ad, cut, tail, hQ, fetchEq⟩ :=
    fetchInstr_abort_of_parts s scope.ready.aligned acc created create Q read
  rw [fetchEq]
  obtain ⟨δ1, h1, h1'⟩ := hQ
  obtain ⟨δ2, h2, h2'⟩ := noData_bind_noOk (k := tail) cut
    (NdAuto.ArmFull.Functions.AArch64_Abort _ _) (abort_noOk _ _ cut)
  exact ⟨δ1 ++ δ2, by rw [h2, h1, List.append_assoc], by rw [dataVATraceV2_append, h1', h2']; rfl⟩

/-! ## The mapped fetch -/

/-- `t`'s event log extends `s`'s by events with an empty explicit-data trace. -/
def EvOK (s t : State) : Prop := ∃ δ, t.events.toList = s.events.toList ++ δ ∧ dataVATraceV2 δ = []

theorem EvOK.of_eq {s t : State} (h : t.events = s.events) : EvOK s t :=
  ⟨[], by rw [h, List.append_nil], dataVATraceV2_nil⟩

theorem EvOK.trans {a b c : State} (h1 : EvOK a b) (h2 : EvOK b c) : EvOK a c := by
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

/-- `PhysMemRead` of a non-MMIO address with a non-explicit access kind appends no explicit-data event. -/
theorem physMemReadN (desc : AddressDescriptor) (size : Nat) (accdesc : AccessDescriptor)
    (ti : Option TranslationInfo) (hk : isExplicitV2 (AccessDescriptor_to_Access_kind accdesc) = false)
    (hmm : isMMIO desc.paddress.address.toNat = false) : NoData (PhysMemRead desc size accdesc ti) := by
  obtain ⟨gic, uart⟩ := Bool.or_eq_false_iff.mp hmm
  have hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    Mem.Store.slice_ne _ _ (beq_eq_false_iff_ne.mp gic)
  have hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false :=
    Mem.Store.slice_ne _ _ (beq_eq_false_iff_ne.mp uart)
  have hG' : ((size ≥b 4) && (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb desc.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false := by
    rw [hG, Bool.and_false]
  unfold PhysMemRead
  dsimp only
  split
  · next hc => exact absurd (hG'.symm.trans hc) Bool.false_ne_true
  split
  · next hc => exact absurd (hU.symm.trans hc) Bool.false_ne_true
  exact bindN _ _ (memReadN _ hk) (fun _ => pureN _)

private theorem ifetch_kind_nonExplicit {acc : AccessDescriptor} (access : accessOf acc true = fetchAccess) :
    isExplicitV2 (AccessDescriptor_to_Access_kind acc) = false := by
  have kind := UserView.ifetchKind access
  unfold AccessDescriptor_to_Access_kind
  rw [kind]
  exact isExplicitV2_ifetch

/-- `fetchMemory_of_translate` with the event log: the translation and the payload read append only
non-explicit events. -/
theorem fetchMemory_ev (s : State) (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : va.toNat % 4 = 0) (tag : acc.tagchecked = false) (transaction : acc.transactional = false)
    (word : BitVec 32) (regs : Regs) (mem : Std.ExtHashMap Nat (BitVec 8))
    (translateRead : ∀ st, Frame s st →
      ∃ d u, AArch64_TranslateAddress va acc true 4 st = .ok d u ∧
        d.fault.statuscode = Fault.Fault_None ∧ Register.SPESampleInFlight.get u.regs = false ∧
        EvOK st u ∧
        ∀ v, Frame u v →
          Runs (PhysMemRead d 4 acc none) v (fun p t =>
            p = (CreatePhysMemRetStatus Fault.Fault_None, word) ∧ t.regs = regs ∧ t.mem = mem ∧ EvOK v t)) :
    Runs (AArch64_MemSingle_read va 4 acc true) s
      (fun w t => w = word ∧ t.regs = regs ∧ t.mem = mem ∧ EvOK s t) := by
  unfold AArch64_MemSingle_read AArch64_MemSingle_read__1
  refine Translate.Proof.mapRuns _ ?_
  refine Runs.bind (Runs.assert (by decide) ?_)
  refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 1631) fun l _ h => ?_))
  refine Translate.Proof.mapRuns _ (Runs.frameOk (FrameOk.undefBvAt l _) fun _ _ q => ?_)
  have f0 := h.trans q
  refine Runs.bind (Runs.frameOk (featureFrame .FEAT_LSE2) fun _ t h => ?_)
  have f1 := f0.trans h
  refine Runs.ite
    (fun _ => Runs.bind (Runs.bind ⟨true, t, Translate.Proof.within16_ok va aligned t, Runs.assert rfl ?_⟩))
    (fun _ => Runs.bind (Runs.assert (Translate.Proof.aligned4_ok va aligned) ?_))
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
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, pure_bind, ite_self]
        refine Runs.bind (Runs.bind (Runs.frameOk (FrameOk.occ 1633) fun l _ h => ?_))
        refine Runs.frameOk (FrameOk.ofQuiet (Quiet.physMemRetStatus l)) fun _ readState k => ?_
        have fr := f4.trans (h.trans k)
        refine Runs.bind (Translate.Proof.mapRuns _ (Runs.mono (phys readState fr) fun p final hp => ?_))
        obtain ⟨rfl, hr, hm, evP⟩ := hp
        dsimp only
        have status : IsFault__2 (CreatePhysMemRetStatus Fault.Fault_None) = false := rfl
        simp only [status, Bool.false_eq_true, ite_false, Translate.Proof.cast32]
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
          (fun w t => w = word ∧ t.regs = regs ∧ t.mem = mem ∧ t.regs.PSTATE.IL = 0#1 ∧ EvOK s t))) :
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
  refine Runs.bind ⟨(), u, UserView.alignedPC u (by rwa [pc]), ?_⟩
  refine Runs.bind ⟨u.regs._PC, u, rfl, ?_⟩
  rw [pc]
  refine Runs.bind (Runs.mono memRun fun w t hw => ?_)
  obtain ⟨rfl, hregs, hmem, legal, ev⟩ := hw
  exact Runs.bind ⟨(), t, UserView.legalFetch t legal, Runs.pure ⟨rfl, hregs, hmem, ev⟩⟩

/-- Mapped fetch: the translation and the IFETCH payload read append no explicit-data event. -/
theorem fetch_mapped_noData (s : State) (sc : FetchScope s) (c : Cfg)
    (config : cfgAt s s.regs._PC = some c)
    (allOk : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ isMMIO pa = false)
    (word : BitVec 32) (view : fetchWord? s s.regs._PC = some word)
    (hreg : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1) :
    ∃ δ, (resultState ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s)).events.toList =
      s.events.toList ++ δ ∧ dataVATraceV2 δ = [] := by
  obtain ⟨acc, c', descriptor, scope⟩ := sc.scope
  have sameCfg := Option.some.inj (scope.cfg.symm.trans config)
  subst sameCfg
  obtain ⟨actualAcc, created, create, hacc, descFrame, fetch, tag, transaction⟩ := ifetchAcc_run descriptor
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
        have cut := scope_cut scope atRegs atMem
        have atView : fetchWord? atTranslate s.regs._PC = some word :=
          (UserView.fetchWord_prefix scope.cfg cut.cfg atMem sc.ready.aligned ok).trans view
        obtain ⟨otherPa, otherU, address, tr, selected, eqRun, nf, off, finalRegs, finalMem, readPhys⟩ :=
          fetchTranslate_of_equiv translateEquiv atTranslate s.regs._PC acc c' cut fetch sc.ready.aligned word atView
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

end

end IsaWitness.Std.Leak.FetchND
