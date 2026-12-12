/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FetchND.Fetch
import all IsaWitness.Std.UserView.Fetch.Internal.FetchData
import all IsaWitness.Std.UserView.Fetch.Internal.FetchPrelude
import all IsaWitness.Std.UserView.Fetch.Internal.Fetch

import all IsaWitness.Std.UserView.Leak.Internal.Leak.FetchND.Fetch
import all IsaWitness.Std.UserView.Leak.Internal.Leak.FetchND.Walk
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.FaultWalkV3
import all IsaWitness.Std.UserView.Leak.Internal.Leak.DataVATraceV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV3Compat
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveWalkAddress
/-! A successful mapped fetch has empty V3 data trace. The walk excludes GIC
reads using descriptor scope. The payload uses the non-MMIO IFETCH kind. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Leak.FetchND.V3
open IsaWitness.Std.Kit.Closure (St M)
set_option autoImplicit false
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.FetchCongr IsaWitness.Std.Kit.Closure.WKeep
private theorem translateAddress_noData {st : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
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
    refine IsaWitness.Std.Leak.quiet hng ?_
    intro e he pa n v k tag hev
    subst hev
    have hm : (false, pa, n) ∈ accessesOf (translate c (memOf st) (accessOf acc true) va) alt.update := by
      rw [← hacc, hdrop]; exact mem_memAccesses he
    have hr := accessesOf_mem halt hm
    have := (scope.descMem pa hr 0 (by decide)).2.1
    simpa using this

private theorem translate_noData_cut {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (regs : t.regs = cutRegs s) (mem : t.mem = s.mem)
    (hreg : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1) :
    ∃ d u, AArch64_TranslateAddress va acc true 4 t = .ok d u ∧
      ∃ δ, u.events.toList = t.events.toList ++ δ ∧ dataVATraceV3 δ = [] := by
  have tscope := scope_cut scope regs mem
  obtain ⟨_, fs⟩ := cfgAt_facts scope.cfg
  obtain ⟨_, ft⟩ := cfgAt_facts tscope.cfg
  have hreg' : runVal (TranslationRegime EL0) t = some .Regime_EL20 := by
    rw [ft.regime]; rw [fs.regime] at hreg; exact hreg
  refine translateAddress_noData 4 tscope hreg' ?_ ?_
  · rw [regs]; exact hmde
  · rw [regs]; exact hhde

private def NoData {α : Type} (p : M α) : Prop :=
  ∀ s : St, ∃ δ : List Event, (fin (p s)).events.toList = s.events.toList ++ δ ∧ dataVATraceV3 δ = []

private theorem noData_iff {α : Type} (p : M α) :
    NoData p ↔ ∀ s : St, ∃ δ : List Event, (fin (p s)).events.toList = s.events.toList ++ δ ∧ dataVATraceV3 δ = [] := by
  unfold NoData; exact Iff.rfl

/-- A run that keeps the event log. -/
private theorem of_events_eq {α : Type} (p : M α) (h : ∀ s : St, (fin (p s)).events = s.events) : NoData p :=
  (noData_iff p).2 fun s => ⟨[], by rw [h s, List.append_nil], dataVATraceV3_nil⟩

private theorem pureN {α : Type} (a : α) : NoData (pure a : M α) := of_events_eq _ (fun _ => rfl)
private theorem logEventN (e : Event) (h : dataVATraceV3 [e] = []) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit) :=
  (noData_iff _).2 fun s => ⟨[e], by show (s.events.push e).toList = _; exact Array.toList_push .., h⟩

private theorem bindN {α β : Type} (p : M α) (f : α → M β) (hp : NoData p) (hf : ∀ a, NoData (f a)) :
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
    exact ⟨δ1 ++ δ2, by rw [h2, show s₁.events.toList = s.events.toList ++ δ1 from h1, List.append_assoc], by rw [dataVATraceV3_append, t1, t2]; rfl⟩
  | error e s₁ => intro h1; exact ⟨δ1, h1, t1⟩

private theorem readBytesN (n a : Nat) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.readBytes n a : M ((BitVec (8 * n)) × Option Bool)) := by
  refine of_events_eq _ (fun s => ?_)
  rcases Sail.ConcurrencyInterfaceV1.PreSail.readBytes_state (ue := ArmFull.exception) n a s with ⟨v, hv⟩ | ⟨e, he⟩
  · rw [hv]; rfl
  · rw [he]; rfl

/-- A memory read whose access kind is not an explicit data access. -/
private theorem memReadN {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) (h : isExplicitV3 req.access_kind = false) :
    NoData (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read
  refine bindN _ _ (logEventN _ ?_) (fun _ => bindN _ _ (readBytesN _ _) (fun _ => pureN _))
  simp [dataVATraceV3, h]

private def EvOK (s t : State) : Prop := ∃ δ, t.events.toList = s.events.toList ++ δ ∧ dataVATraceV3 δ = []

private theorem EvOK.of_eq {s t : State} (h : t.events = s.events) : EvOK s t :=
  ⟨[], by rw [h, List.append_nil], dataVATraceV3_nil⟩

private theorem EvOK.trans {a b c : State} (h1 : EvOK a b) (h2 : EvOK b c) : EvOK a c := by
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

/-- `PhysMemRead` of a non-MMIO address with a non-explicit access kind appends no explicit-data event. -/
private theorem physMemReadN (desc : AddressDescriptor) (size : Nat) (accdesc : AccessDescriptor)
    (ti : Option TranslationInfo) (hk : isExplicitV3 (AccessDescriptor_to_Access_kind accdesc) = false)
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
    isExplicitV3 (AccessDescriptor_to_Access_kind acc) = false := by
  have kind := UserView.ifetchKind access
  unfold AccessDescriptor_to_Access_kind
  rw [kind]
  exact isExplicitV3_ifetch

/-- `fetchMemory_of_translate` with the event log: the translation and the payload read append only
non-explicit events. -/
private theorem fetchMemory_ev (s : State) (va : BitVec 64) (acc : AccessDescriptor)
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
private theorem fetchInstr_ev (s : State) (aligned : s.regs._PC.toNat % 4 = 0)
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
public theorem fetch_mapped_noData (s : State) (sc : FetchScope s) (c : Cfg)
    (config : cfgAt s s.regs._PC = some c)
    (allOk : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ isMMIO pa = false)
    (word : BitVec 32) (view : fetchWord? s s.regs._PC = some word)
    (hreg : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1) :
    ∃ δ, (resultState ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s)).events.toList =
      s.events.toList ++ δ ∧ dataVATraceV3 δ = [] := by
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

end IsaWitness.Std.Leak.FetchND.V3
