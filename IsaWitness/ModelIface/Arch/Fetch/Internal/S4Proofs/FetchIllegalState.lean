/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.Fetch
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.FetchPrelude
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.FetchStepAnySecurity

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof FetchCongr
open IsaWitness.Std.Kit.Closure.WKeep
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

omit [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] in
theorem drawAccess (l : ChoiceLabel) (s : State) :
    ∃ a, undefined_AccessDescriptor l () s = .ok a s := by
  simp only [undefined_AccessDescriptor, undefined_AccessType, undefined_SecurityState,
    undefined_MemAtomicOp, undefined_CacheOp, undefined_CacheOpScope, undefined_CacheType,
    undefined_VARange, undefined_MPAMinfo, undefined_PARTIDspaceType,
    internal_pick_at, PreSail.internal_pick_at, bind, EStateM.bind, undefined_bool_at,
    PreSail.undefined_bool_at, undefined_bitvector_at, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]
  exact ⟨_, rfl⟩

theorem ifetchAcc_some_anySecurity {s : State} (hel : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hn : s.regs.PSTATE.nRW = 0#1) (valid : SecurityEncodingValid s.regs) :
    ∃ a, ifetchAcc s = some a := by
  let t := bumpState 769 s
  let u := security0State t
  have ht : t.regs = s.regs := bump_regs _ _
  have hu : u.regs = s.regs := by
    change (security0State t).regs = _
    rw [security0State_eq t (ht.symm ▸ h32)]
    exact (skipState_regs _ _).trans ht
  have sec : SecurityStateAtEL EL0 t = .ok (security0 s.regs) u := by
    rw [securityStateAtEL0_run t (ht.symm ▸ h32) (ht.symm ▸ valid), ht]
  have mpam : GenMPAMcurEL .AccessType_IFETCH u =
      .ok (mpamIFetch0 s.regs) (skipState (mpamIFetch0Sites s.regs) u) := by
    unfold GenMPAMcurEL
    have read : (readReg Register.PSTATE : SailM ProcState) u = .ok s.regs.PSTATE u := by
      change EStateM.Result.ok u.regs.PSTATE u = _
      rw [hu]
    simp only [bind, EStateM.bind, read, hel, genMpamIFetch_run _ h32 h64 u hu valid hn]
  obtain ⟨sample, draw⟩ := drawAccess (nextLabel 769 s) t
  have read : (readReg Register.PSTATE : SailM ProcState) t = .ok s.regs.PSTATE t := by
    change EStateM.Result.ok t.regs.PSTATE t = _
    rw [ht]
  unfold ifetchAcc runVal CreateAccDescIFetch NewAccDesc
  simp only [bind, EStateM.bind, occLabel_run, show bumpState 769 s = t from rfl, draw,
    read, hel, sec, mpam, pure, EStateM.pure]
  exact ⟨_, rfl⟩

/-- **Misaligned fetch cut.** At A64 EL0 with software step off, in any security state, a
misaligned PC makes `__FetchInstr` reach `AArch64_PCAlignmentFault ()` right after the
descriptor and the step check, at a state whose registers differ from `s` only in
`BTypeCompatible` and `__InstructionStep`. -/
theorem fetchInstr_pcAlignment_cut (s : State) (hel : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hn : s.regs.PSTATE.nRW = 0#1) (valid : SecurityEncodingValid s.regs)
    (off : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hmis : s.regs._PC.toNat % 4 ≠ 0) :
    ∃ (u : State) (k : Unit → SailM (__InstrEnc × BitVec 32)),
      Frame { s with regs := (Register.__InstructionStep.set false
        (Register.BTypeCompatible.set false s.regs)) } u ∧
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        (AArch64_PCAlignmentFault () >>= k) u := by
  obtain ⟨acc, hacc⟩ := ifetchAcc_some_anySecurity hel h32 h64 hn valid
  obtain ⟨a, created, create, hsame, descFrame, -, -, -⟩ := ifetchAcc_run hacc
  let afterBit : State := { created with regs := Register.BTypeCompatible.set false created.regs }
  have regsBit : afterBit.regs = Register.BTypeCompatible.set false s.regs := by
    dsimp only [afterBit]
    rw [descFrame.1]
  have step := checkSoftwareStep_off_anySecurity afterBit
    (by rw [regsBit]; exact hel) (by rw [regsBit]; exact h32) (by rw [regsBit]; exact valid)
    (by rw [regsBit]; exact off)
  let stops
      (result : EStateM.Result (Sail.Error ArmFull.exception) State (__InstrEnc × BitVec 32)) :=
    ∃ (u : State) (k : Unit → SailM (__InstrEnc × BitVec 32)),
      Frame { s with regs := (Register.__InstructionStep.set false
        (Register.BTypeCompatible.set false s.regs)) } u ∧
      result = (AArch64_PCAlignmentFault () >>= k) u
  change stops ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s)
  unfold __FetchInstr
  refine afterQuiet (P := stops) (Quiet.bv _ _) fun _ => ?_
  refine afterQuiet (P := stops) (Quiet.bv _ _) fun _ => ?_
  refine afterQuiet (P := stops) (Quiet.boolAt _) fun _ => ?_
  refine afterQuiet (P := stops) (by unfold undefined___InstrEnc; quiet_tac) fun _ => ?_
  refine afterQuiet (P := stops) (Quiet.bv _ _) fun _ => ?_
  rw [IsaWitness.Std.Regime.bind_okS create]
  rw [IsaWitness.Std.Regime.bind_okS
    (show SetBTypeCompatible false created = .ok () afterBit from rfl)]
  refine result_after_ok (P := stops) step fun _ u hu => ?_
  have frame : Frame { s with regs := (Register.__InstructionStep.set false
      (Register.BTypeCompatible.set false s.regs)) } u := by
    have pre : Frame { s with regs := (Register.__InstructionStep.set false
        (Register.BTypeCompatible.set false s.regs)) }
        { afterBit with regs := Register.__InstructionStep.set false afterBit.regs } :=
      ⟨congrArg (fun r => Register.__InstructionStep.set false
          (Register.BTypeCompatible.set false r)) descFrame.1,
        descFrame.2⟩
    exact pre.trans hu
  have uRW : u.regs.PSTATE.nRW = 0#1 := by rw [frame.1]; exact hn
  have uPC : u.regs._PC = s.regs._PC := by rw [frame.1]; rfl
  rw [IsaWitness.Std.Regime.bind_okS
    (show readReg Register.PSTATE u = .ok u.regs.PSTATE u from rfl)]
  simp only [uRW, beq_self_eq_true, ite_true]
  have low :
      (Sail.BitVec.castWidth (Sail.BitVec.extractLsb u.regs._PC 1 0) : BitVec 2) ≠ 0#2 := by
    intro h
    apply hmis
    have := congrArg BitVec.toNat h
    rw [castWidth_toNat _ rfl, sextract_toNat] at this
    rw [← uPC]
    simpa using this
  have mis : AArch64_CheckPCAlignment () u = AArch64_PCAlignmentFault () u := by
    unfold AArch64_CheckPCAlignment
    simp only [Bind.bind, EStateM.bind, IsaWitness.Std.thisInstrAddr_run, bne_iff_ne, ne_eq, low,
      not_false_eq_true, decide_true, ite_true]
  exact ⟨u, _, frame, bind_eq_of_run_eq mis _⟩


/-- **Illegal-state fetch cut.** An aligned, in-scope EL0 A64 fetch whose word view answers reads
that word and reaches `AArch64_CheckIllegalState ()` at a state with the fetch's register writes. -/
theorem fetchInstr_illegal_cut (s : State) (hel : s.regs.PSTATE.EL = 0#2)
    (hn : s.regs.PSTATE.nRW = 0#1)
    (off : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (aligned : s.regs._PC.toNat % 4 = 0)
    (acc : AccessDescriptor) (c : Cfg) (descriptor : ifetchAcc s = some acc)
    (scope : InScope s s.regs._PC acc c)
    (word : BitVec 32) (view : fetchWord? s s.regs._PC = some word) :
    ∃ (t : State) (k : Unit → SailM (__InstrEnc × BitVec 32)),
      t.regs = fetchRegs s s.regs._PC ∧
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        (AArch64_CheckIllegalState () >>= k) t := by
  obtain ⟨actualAcc, created, create, hacc, descFrame, fetch, tag, transaction⟩ :=
    ifetchAcc_run descriptor
  subst actualAcc
  obtain ⟨valid, nonsecure⟩ := scope_security scope
  obtain ⟨pa, u, _, _, _, _, ok, _, _, _, _, _, _⟩ :=
    fetchWord_physBytes s s.regs._PC c scope.cfg aligned word view
  let afterBit : State := { created with regs := Register.BTypeCompatible.set false created.regs }
  have regsBit : afterBit.regs = Register.BTypeCompatible.set false s.regs := by
    dsimp only [afterBit]
    rw [descFrame.1]
  have step := checkSoftwareStep_off afterBit
    (by rw [regsBit]; exact hel)
    (by rw [regsBit]; exact scope.noA32)
    (by rw [regsBit]; exact valid)
    (by rw [regsBit]; exact nonsecure)
    (by rw [regsBit]; exact off)
  have read := Runs.mono step fun _ afterStep frame => show
    afterStep.regs.PSTATE.nRW = 0#1 ∧ afterStep.regs._PC = s.regs._PC ∧
    Runs (AArch64_MemSingle_read s.regs._PC 4 acc true) afterStep
      (fun w t => w = word ∧ t.regs = fetchRegs s s.regs._PC) from by
    have regsCut : afterStep.regs = cutRegs s := by
      rw [frame.1, cutRegs]
      exact congrArg (Register.__InstructionStep.set false) regsBit
    have memCut : afterStep.mem = s.mem := frame.2.1.trans descFrame.2.1
    have memRun := fetchMemory_of_translate afterStep s.regs._PC acc aligned tag transaction word
      (fetchRegs s s.regs._PC) (applyUpdate c.ee s.mem u) (by
        intro atTranslate f
        have atRegs : atTranslate.regs = cutRegs s := f.1.trans regsCut
        have atMem : atTranslate.mem = s.mem := f.2.1.trans memCut
        have cut := scope_cut scope atRegs atMem
        have atView : fetchWord? atTranslate s.regs._PC = some word :=
          (fetchWord_prefix scope.cfg cut.cfg atMem aligned ok).trans view
        obtain ⟨otherPa, otherU, address, tr, selected, eqRun, nf, off',
            finalRegs, finalMem, readPhys⟩ :=
          fetchTranslate_of_equiv Translate.Proof.translateEquiv
            atTranslate s.regs._PC acc c cut fetch
            aligned word atView
        have raw : memOf atTranslate = memOf s := by unfold memOf; rw [atMem]
        rw [raw, ok] at selected
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj selected)
        have guarded : fetchGuarded atTranslate s.regs._PC = fetchGuarded s s.regs._PC := by
          unfold fetchGuarded el0FetchGuarded?
          simp only [cut.cfg, scope.cfg, raw]
        have regOut : tr.regs = fetchRegs s s.regs._PC := by
          rw [finalRegs, guarded, atRegs]
          rfl
        have memOut : tr.mem = applyUpdate c.ee s.mem u := by rwa [atMem] at finalMem
        exact ⟨address, tr, eqRun, nf, off', fun v fv =>
          Runs.mono (readPhys v fv) fun _ _ h => ⟨h.1, h.2.1.trans regOut, h.2.2.trans memOut⟩⟩)
    refine ⟨by rw [regsCut]; exact hn, by rw [regsCut]; rfl, ?_⟩
    exact Runs.mono memRun fun w t h => ⟨h.1, h.2.1⟩
  let stops
      (result : EStateM.Result (Sail.Error ArmFull.exception) State (__InstrEnc × BitVec 32)) :=
    ∃ (t : State) (k : Unit → SailM (__InstrEnc × BitVec 32)),
      t.regs = fetchRegs s s.regs._PC ∧ result = (AArch64_CheckIllegalState () >>= k) t
  change stops ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s)
  unfold __FetchInstr
  refine afterQuiet (P := stops) (Quiet.bv _ _) fun _ => ?_
  refine afterQuiet (P := stops) (Quiet.bv _ _) fun _ => ?_
  refine afterQuiet (P := stops) (Quiet.boolAt _) fun _ => ?_
  refine afterQuiet (P := stops) (by unfold undefined___InstrEnc; quiet_tac) fun _ => ?_
  refine afterQuiet (P := stops) (Quiet.bv _ _) fun _ => ?_
  rw [IsaWitness.Std.Regime.bind_okS create]
  rw [IsaWitness.Std.Regime.bind_okS
    (show SetBTypeCompatible false created = .ok () afterBit from rfl)]
  refine result_after_ok (P := stops) read fun _ v hv => ?_
  obtain ⟨a64, pcEq, memRun⟩ := hv
  rw [IsaWitness.Std.Regime.bind_okS
    (show readReg Register.PSTATE v = .ok v.regs.PSTATE v from rfl)]
  simp only [a64, beq_self_eq_true, ite_true]
  rw [IsaWitness.Std.Regime.bind_okS (alignedPC v (by rwa [pcEq]))]
  refine result_after_ok (P := stops)
    (Q := fun a w => a = v.regs._PC ∧ w = v) ⟨_, _, rfl, rfl, rfl⟩ fun a w hw => ?_
  obtain ⟨rfl, rfl⟩ := hw
  rw [pcEq]
  refine result_after_ok (P := stops) memRun fun x t hx => ?_
  obtain ⟨rfl, hregs⟩ := hx
  exact ⟨t, _, hregs, rfl⟩

omit [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] in
private theorem syndrome_pavalid' (s : State) : (SimdAccess.syndrome s).1.pavalid = false := by
  unfold SimdAccess.syndrome
  dsimp only
  split <;> rfl

/-- With `PSTATE.IL = 1` at EL0, `AArch64_CheckIllegalState` takes one Illegal State exception to
EL1 or EL2 at the current PC, from a state whose registers are unchanged. -/
theorem checkIllegalState_route (t : State) (el0 : t.regs.PSTATE.EL = 0#2)
    (il : t.regs.PSTATE.IL = 1#1) (h3 : featureAt t.regs .FEAT_AA32EL3 = false) :
    ∃ (target : BitVec 2) (entry : State) (exc : ExceptionRecord),
      (target = EL1 ∨ target = EL2) ∧ (target = EL2 → (Regime.el2Enabled entry).1 = true) ∧
      entry.regs = t.regs ∧ exc.exceptype = .Exception_IllegalState ∧ exc.pavalid = false ∧
      AArch64_CheckIllegalState () t = AArch64_TakeException target exc t.regs._PC 0 entry := by
  let s2 := (Regime.el2Enabled t).2
  have r2 : s2.regs = t.regs := Regime.el2Enabled_regs t
  let s3 := (SimdAccess.syndrome s2).2
  have r3 : s3.regs = t.regs := (SimdAccess.syndrome_regs s2).trans r2
  have e3 : (Regime.el2Enabled s3).1 = (Regime.el2Enabled t).1 :=
    Exception.el2Enabled_congr t s3 r3 h3
  have pc2 : s2.regs._PC = t.regs._PC := by rw [r2]
  have el2 : s2.regs.PSTATE.EL = 0#2 := by rw [r2]; exact el0
  have el3 : s3.regs.PSTATE.EL = 0#2 := by rw [r3]; exact el0
  have hOff : ((BitVec.toNat 0x0#4 : Nat) : Int) = 0 := rfl
  let P (r : EStateM.Result (Sail.Error ArmFull.exception) State Unit) : Prop :=
    ∃ (target : BitVec 2) (entry : State) (exc : ExceptionRecord),
      (target = EL1 ∨ target = EL2) ∧ (target = EL2 → (Regime.el2Enabled entry).1 = true) ∧
      entry.regs = t.regs ∧ exc.exceptype = .Exception_IllegalState ∧ exc.pavalid = false ∧
      r = AArch64_TakeException target exc t.regs._PC 0 entry
  change P (AArch64_CheckIllegalState () t)
  unfold AArch64_CheckIllegalState
  refine afterQuiet (P := P) (by unfold undefined_ExceptionRecord; quiet_tac) fun _ => ?_
  refine afterQuiet (P := P) (Quiet.boolAt _) fun _ => ?_
  refine afterQuiet (P := P) (Quiet.intAt _) fun _ => ?_
  have rdAny : ∀ x : State, (readReg Register.PSTATE : SailM ProcState) x = .ok x.regs.PSTATE x :=
    fun _ => rfl
  have hEL0 : ((0#2 : BitVec 2) == EL0) = true := by decide
  have cond : ((0#2 : BitVec 2).toNat >b EL1.toNat) = false := by decide
  have elS3 : (SimdAccess.syndrome (Regime.el2Enabled t).2).2.regs.PSTATE.EL = 0#2 := el3
  have pcS2 : (Regime.el2Enabled t).2.regs._PC = t.regs._PC := pc2
  let exc : ExceptionRecord :=
    { (SimdAccess.syndrome s2).1 with exceptype := .Exception_IllegalState, syndrome := 0#25 }
  have excKind : exc.exceptype = .Exception_IllegalState := rfl
  have excPa : exc.pavalid = false := syndrome_pavalid' s2
  have rdH : (readReg Register.HCR_EL2 : SailM (BitVec 64)) (Regime.el2Enabled t).2 =
      .ok (Register.HCR_EL2.get t.regs) (Regime.el2Enabled t).2 := by
    change EStateM.Result.ok (Register.HCR_EL2.get s2.regs) s2 = _
    rw [r2]
  cases hb : (Regime.el2Enabled t).1
  · refine ⟨EL1, s3, exc, Or.inl rfl, (fun h => absurd h (by decide)), r3, excKind, excPa, ?_⟩
    simp only [bind, EStateM.bind, rdAny, il, el0, beq_self_eq_true, ite_true, hEL0,
      Regime.el2Enabled_run, hb,
      Bool.false_eq_true, ite_false, pure, EStateM.pure, thisInstrAddr_run,
      SimdAccess.exceptionSyndrome_run, elS3, cond, hOff, pcS2]
    rfl
  · by_cases tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get t.regs) = 1#1
    · refine ⟨EL2, s3, exc, Or.inr rfl, (fun _ => e3.trans hb), r3, excKind, excPa, ?_⟩
      simp only [bind, EStateM.bind, rdAny, il, el0, beq_self_eq_true, ite_true, hEL0,
        Regime.el2Enabled_run, hb,
        pure, EStateM.pure, thisInstrAddr_run, SimdAccess.exceptionSyndrome_run, rdH, tge,
        elS3, cond, Bool.false_eq_true, ite_false, hOff, pcS2]
      rfl
    · refine ⟨EL1, s3, exc, Or.inl rfl, (fun h => absurd h (by decide)), r3, excKind, excPa, ?_⟩
      have tgeB : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get t.regs) == 1#1) = false := by
        simpa using tge
      simp only [bind, EStateM.bind, rdAny, il, el0, beq_self_eq_true, ite_true, hEL0,
        Regime.el2Enabled_run, hb,
        pure, EStateM.pure, thisInstrAddr_run, SimdAccess.exceptionSyndrome_run, rdH, tgeB,
        elS3, cond, Bool.false_eq_true, ite_false, hOff, pcS2]
      rfl


end IsaWitness.Std.UserView
