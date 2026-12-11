/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseDischargeFixture
import all IsaWitness.Chip.GB10.ReleaseDischargeFixture
import all IsaWitness.Chip.GB10.ReleaseDischargeAccess
public import IsaWitness.Std.UserView.Cycle.Internal.SvcCycle
public import IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
public import IsaWitness.Std.UserView.Fetch.Internal.CycleAddress
public import IsaWitness.Std.UserView.Fetch.Internal.CycleFetchScope
public import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
public import IsaWitness.Std.UserView.Cycle.Internal.CyclePending
public import IsaWitness.Std.Forms.LoadStore.Exclusive.LDXP
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDXP
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Std.Arch.Choice.Internal.Kept
public import IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents
import all IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
public import IsaWitness.Std.Base.Memory.Call
import all IsaWitness.Std.Kit.Memory.Internal.ExclPairLoad
import all IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
public import IsaWitness.Std.Release.Setup.Internal.SeeResetPerInstruction
import all IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import all IsaWitness.Chip.GB10.RamBackingWitness
import all IsaWitness.Chip.GB10.TranslateScope
import all IsaWitness.Std.Arch.Fetch.FetchWord
import all IsaWitness.Std.UserView.Cycle.Internal.SvcCycle
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.Std.Arch.Debug.Internal.Off.SpePre
public import IsaWitness.Std.Arch.Debug.Internal.Off.Pmu

/-!
# GB10 raw-error fixture, part 1: the seed, the fetched state `fat` and its discharge (main results in `RawErrorFixture`)

The seed is the mapped-instruction state with the single word `LDXP X0, X0, [X1]` (Rt = Rt2 = 0, Rn = 1, X1 = 0)
and a choice oracle that draws 2 at the CONSTRAINED UNPREDICTABLE overlap site (label 1197), which selects the
transfer branch. The exclusive monitor is set (a 16-byte-aligned, mapped address; the translation reads a
descriptor, so events grow), then the model reaches `ModelDefect.ldxpOverlap128` and raises `Error.Assertion`.
That error passes both cycle handlers unchanged (`topLevel_assert`).

Main results:
- `RawErrorFixture.rawError_seed`: `__TopLevel` on the seed ends in that Assertion with a nonempty event delta.
- `RawErrorFixture.rawErrorFixture`: the existential form, with EL0 and AArch64 (`nRW = 0`).
- `RawErrorFixture.rawError_seed_corrected`: the same ending under the per-instruction SEE reset
  (`correctedTopLevel`), since the seed's SEE already equals the reset value.
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure.UserOnly IsaWitness.Chip
namespace IsaWitness.Chip.GB10
open TranslateScope IsaWitness.Std.Exception IsaWitness.Std.Forms.LoadStore.Exclusive
open IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

/-- The configuration registers read by the GB10 release state inputs agree. -/
private structure ReleaseCtrlEq (r q : Regs) : Prop where
  feat : q.FeatureImpl = r.FeatureImpl
  midr : Register.MIDR_EL1.get q = Register.MIDR_EL1.get r
  revidr : Register.REVIDR_EL1.get q = Register.REVIDR_EL1.get r
  sve : Register.__max_implemented_sveveclen.get q = Register.__max_implemented_sveveclen.get r
  sme : Register.__max_implemented_smeveclen.get q = Register.__max_implemented_smeveclen.get r
  pa : Register.__supported_pa_size.get q = Register.__supported_pa_size.get r
  pmu : Register.NUM_PMU_COUNTERS.get q = Register.NUM_PMU_COUNTERS.get r
  bp : Register.NUM_BREAKPOINTS.get q = Register.NUM_BREAKPOINTS.get r
  wp : Register.NUM_WATCHPOINTS.get q = Register.NUM_WATCHPOINTS.get r
  ctx : Register.__num_ctx_breakpoints.get q = Register.__num_ctx_breakpoints.get r
  dczid : Register.DCZID_EL0.get q = Register.DCZID_EL0.get r
  hcr : Register.HCR_EL2.get q = Register.HCR_EL2.get r
  tcr : Register.TCR_EL2.get q = Register.TCR_EL2.get r
  sctlr : Register.SCTLR_EL2.get q = Register.SCTLR_EL2.get r
  mair1 : Register.MAIR_EL1.get q = Register.MAIR_EL1.get r
  mair2 : Register.MAIR_EL2.get q = Register.MAIR_EL2.get r
  mair3 : Register.MAIR_EL3.get q = Register.MAIR_EL3.get r
  scr : Register.SCR_EL3.get q = Register.SCR_EL3.get r
  tlb : Register.__tlb_enabled.get q = Register.__tlb_enabled.get r
  x1 : q.gpr[1]? = r.gpr[1]?
  btype : q.PSTATE.BTYPE = r.PSTATE.BTYPE


private theorem ReleaseCtrlEq.coreMatches {r q : Regs} (c : ReleaseCtrlEq r q) {core : CoreProfile} (m : CoreMatches core r) : CoreMatches core q :=
  ⟨fun b h => by rw [c.midr]; exact m.1 b h, fun b h => by rw [c.revidr]; exact m.2.1 b h,
    fun f v h => (featureAt_congr c.feat f).trans (m.2.2 f v h)⟩

private theorem ReleaseCtrlEq.impdef {r q : Regs} (c : ReleaseCtrlEq r q) {core : CoreProfile} (m : CoreMatchesImpdef core r) : CoreMatchesImpdef core q :=
  ⟨fun n h => by rw [c.sve]; exact m.1 n h, fun n h => by rw [c.sme]; exact m.2 n h⟩

private theorem ReleaseCtrlEq.census {r q : Regs} (c : ReleaseCtrlEq r q) {core : CoreProfile} (m : CoreMatchesCensus core r) : CoreMatchesCensus core q where
  paBits w h := by rw [c.pa]; exact m.paBits w h
  pmuCounters n h := by rw [c.pmu]; exact m.pmuCounters n h
  debugResources n h := by
    have k := m.debugResources n h
    unfold DebugResources.Matches at k ⊢
    rw [c.bp, c.wp, c.ctx]; exact k
  zeroBlock b h := by rw [c.dczid]; exact m.zeroBlock b h

private theorem ReleaseCtrlEq.mairByte {r q : Regs} (c : ReleaseCtrlEq r q) {b : BitVec 8} (m : MairByteOk r b) : MairByteOk q b := by
  unfold MairByteOk at m ⊢
  rw [featureAt_congr c.feat, featureAt_congr c.feat]; exact m


private theorem ReleaseCtrlEq.inputs {s t : State} (c : ReleaseCtrlEq s.regs t.regs) (step : StepReady t)
    (matched : MatchesChipFull gb10 s.regs) (sample : ReleasePeCensus s) (host : ReleaseVheControls s)
    (gcs : Gb10ScrGcsEnRes0 s) :
    MatchesChipFull gb10 t.regs ∧ ReleasePeCensus t ∧ ReleaseVheControls t ∧ ReleaseEl0Cut t ∧
      Gb10ScrGcsEnRes0 t := by
  obtain ⟨i, core, imp⟩ := matched
  obtain ⟨j, ident, measured⟩ := sample
  refine ⟨⟨i, c.coreMatches core, c.impdef imp⟩, ⟨j, c.coreMatches ident, c.census measured⟩, ?_,
    ⟨step.user.el0, step.user.aarch64, step.off, step.cycle.emulatorOff, step.cycle.edesrZero, step.btt⟩, ?_⟩
  · refine ⟨by rw [c.hcr]; exact host.hcr, by rw [c.tcr]; exact host.tcr, by rw [c.tcr]; exact host.kernelT1sz,
      by rw [c.sctlr]; exact host.sctlr, by rw [c.mair2]; exact host.mair, ?_, fun b h => by rw [c.scr]; exact host.scr b h⟩
    intro i hi
    rw [c.mair1, c.mair3]
    exact ⟨c.mairByte (host.inactiveMair i hi).1, c.mairByte (host.inactiveMair i hi).2⟩
  · exact (gb10ScrGcsEnRes0_iff _).2 (by rw [c.scr]; exact (gb10ScrGcsEnRes0_iff _).1 gcs)



/-! Frames of the release control set through the cycle's own register writes. -/

private theorem ReleaseCtrlEq.chain {r q p : Regs} (a : ReleaseCtrlEq r q) (b : ReleaseCtrlEq q p) : ReleaseCtrlEq r p :=
  ⟨b.feat.trans a.feat, b.midr.trans a.midr, b.revidr.trans a.revidr, b.sve.trans a.sve, b.sme.trans a.sme, b.pa.trans a.pa, b.pmu.trans a.pmu, b.bp.trans a.bp, b.wp.trans a.wp, b.ctx.trans a.ctx, b.dczid.trans a.dczid, b.hcr.trans a.hcr, b.tcr.trans a.tcr, b.sctlr.trans a.sctlr, b.mair1.trans a.mair1, b.mair2.trans a.mair2, b.mair3.trans a.mair3, b.scr.trans a.scr, b.tlb.trans a.tlb, b.x1.trans a.x1, b.btype.trans a.btype⟩

private theorem ReleaseCtrlEq.rfl' (r : Regs) : ReleaseCtrlEq r r := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ctrl_set_SEE (r : Regs) : ∀ v, ReleaseCtrlEq r (Register.SEE.set v r) := by
  intro v; constructor <;> rfl

private theorem ctrl_set_InGuardedPage (r : Regs) : ∀ v, ReleaseCtrlEq r (Register.InGuardedPage.set v r) := by
  intro v; constructor <;> rfl

private theorem ctrl_set_InstructionStep (r : Regs) : ∀ v, ReleaseCtrlEq r (Register.__InstructionStep.set v r) := by
  intro v; constructor <;> rfl

private theorem ctrl_set_BTypeCompatible (r : Regs) : ∀ v, ReleaseCtrlEq r (Register.BTypeCompatible.set v r) := by
  intro v; constructor <;> rfl

private theorem ctrl_set_ExclusiveMonitorSet (r : Regs) : ∀ v, ReleaseCtrlEq r (Register.__ExclusiveMonitorSet.set v r) := by
  intro v; constructor <;> rfl

private theorem ctrl_set_BranchTaken (r : Regs) : ∀ v, ReleaseCtrlEq r (Register.__BranchTaken.set v r) := by
  intro v; constructor <;> rfl

private theorem ctrl_set_currentCond (r : Regs) : ∀ v, ReleaseCtrlEq r (Register.__currentCond.set v r) := by
  intro v; constructor <;> rfl

private theorem ctrl_set_ThisInstr (r : Regs) : ∀ v, ReleaseCtrlEq r (Register.__ThisInstr.set v r) := by
  intro v; constructor <;> rfl

private theorem ctrl_set_ThisInstrEnc (r : Regs) : ∀ v, ReleaseCtrlEq r (Register.__ThisInstrEnc.set v r) := by
  intro v; constructor <;> rfl



/-! The exclusive monitor: a 16-byte-aligned address sets it without a fault. -/

theorem skip_fields' (ks : List Nat) (s : State) : (skipState ks (bumpState 769 s)).events = s.events := by
  have h : ∀ (ks : List Nat) (u : State), (skipState ks u).events = u.events := by
    intro ks
    induction ks with
    | nil => intro u; rfl
    | cons k ks ih => intro u; exact ih (bumpState k u)
  exact h ks _

open IsaWitness.Std.Mem.ExclusiveMonitor in

theorem setExclusive_ok (s : State) (va : BitVec 64) (c : Cfg)
    (scope : InScope (monitorSetState s) va (monitorAccess .MemOp_LOAD (monitorSetState s)) c)
    (security : SecurityEncodingValid (monitorSetState s).regs) (aligned : IsAligned__1 va 16 = true)
    (reads : (translate c (memOf (monitorSetState s)) (accessOf (monitorAccess .MemOp_LOAD (monitorSetState s)) true)
      va).reads ≠ []) :
    ∃ t evs, AArch64_SetExclusiveMonitors va 16 s = .ok () t ∧ t.events.toList = s.events.toList ++ evs ∧
      evs ≠ [] := by
  rw [setExclusiveMonitors_run, setMonitor]
  have wrote : writeReg Register.__ExclusiveMonitorSet true s = .ok () (monitorSetState s) := rfl
  simp only [Regime.bind_okS wrote]
  unfold addressCheck
  have mk := Mem.createAccDescExLDST_run .MemOp_LOAD false false (monitorSetState s) scope.execEL0 scope.noA32
    scope.aa64el0 security scope.aarch64
  have frame := (Mem.Store.frame_bump 769 (monitorSetState s)).trans
    (Mem.Store.frame_skip (Mem.accSites (monitorSetState s).regs) (bumpState 769 (monitorSetState s)))
  have atPrep := inScope_same_regs_mem scope frame.1 frame.2.1
  obtain ⟨ad, u, translated, alt, _, evs, _, frameU, accesses, _⟩ := translateAddress_with_fault_shape atPrep true 16
  have memCut : memOf (skipState (Mem.accSites (monitorSetState s).regs) (bumpState 769 (monitorSetState s))) =
      memOf (monitorSetState s) := by
    funext a; unfold memOf; rw [frame.2.1]
  refine ⟨u, evs, ?_, ?_, ?_⟩
  · simp only [bind, EStateM.bind, mk, aligned, Bool.not_true, Bool.false_eq_true, ite_false, pure, EStateM.pure]
    simp only [monitorAccess] at translated
    rw [translated]
  · rw [frameU.2.2.1]
    have base : (leafBase (monitorAccess .MemOp_LOAD (monitorSetState s))
        (translate c (memOf (skipState (Mem.accSites (monitorSetState s).regs) (bumpState 769 (monitorSetState s))))
          (accessOf (monitorAccess .MemOp_LOAD (monitorSetState s)) true) va)
        (skipState (Mem.accSites (monitorSetState s).regs) (bumpState 769 (monitorSetState s)))).events =
        s.events := by
      unfold leafBase
      split
      · rw [regsAt_data (by rfl)]; exact (skip_fields' _ _)
      · exact (skip_fields' _ _)
    rw [base]
  · intro hnil
    subst hnil
    rw [memCut] at accesses
    simp only [memAccesses, List.filterMap_nil, accessesOf] at accesses
    cases hr : (translate c (memOf (monitorSetState s)) (accessOf (monitorAccess .MemOp_LOAD (monitorSetState s)) true)
      va).reads with
    | nil => exact reads hr
    | cons a rest => rw [hr] at accesses; simp at accesses


open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.ExclPairLoad IsaWitness.Std.Forms.AddSubShift in
theorem ldxp_overlap_run (b : Bool) (s : State)
    (draw : (Undef.range 0 2).run (nextLabel 1197 s) (bumpState 1197 s) = .ok 2 (bumpState 1197 s))
    (bti : b = true → btiFault (bumpState 1197 s) = false)
    (x1 : rd64 1#5 s.regs = 0#64)
    (t : State) (ht : AArch64_SetExclusiveMonitors 0#64 16
      (skipState (Mem.accSites s.regs) (bumpState 769 (bumpState 4434 (bumpState 4433 (bumpState 1197 s))))) =
        .ok () t) :
    (LDXP.prog b ⟨1#1, 0#5, 1#5, 0#5⟩).run s = .error (.Assertion ModelDefect.ldxpOverlap128.msg) t := by
  have skip (ks : List Nat) (u : State) : (skipState ks u).regs = u.regs := by
    induction ks generalizing u with
    | nil => rfl
    | cons k ks ih => exact ih (bumpState k u)
  have bump (k : Nat) (u : State) : (bumpState k u).regs = u.regs := rfl
  have tail : (exclLoadPairProg false 64 true 1#5 0#5 0#5).run (bumpState 1197 s) =
      .error (.Assertion ModelDefect.ldxpOverlap128.msg) t := by
    simp only [exclLoadPairProg, Prog.run_bump, Mem.accExLDSTProg, Mem.accDescProg_run, baseProg]
    rw [if_neg (by decide)]
    simp only [Prog.run_peek, Prog.run_call, skip, bump, x1]
    simp (config := {decide := true}) only [↓reduceIte, Call.run, Mem.Call.run]
    rw [show ((ExclPairLoad.dbytes (64 * 2) : Nat) : Int) = 16 from rfl, ht]
    simp only [Prog.run_call, Call.run, ModelDefect.run]
    rfl
  simp only [LDXP.prog, LDXP.elsz, exclLoadPairCUProg, ExclStoreCU.cuStep]
  simp (config := {decide := true}) only [↓reduceIte, Prog.run_choose, draw]
  rw [show pairAction 2 = .transfer true from rfl]
  dsimp only
  cases b with
  | false => exact tail
  | true =>
    simp only [EodCases.eodW, ↓reduceIte, Prog.run_test, bti rfl, Bool.false_eq_true]
    exact tail

open IsaWitness.Std.UserView in
/-- An assertion raised by the decoder passes both cycle handlers unchanged. -/
theorem topLevel_assert {real : Type} [SailReal real] (instr : BitVec 32) (drawn : __InstrEnc × BitVec 32)
    (fetched decoder T : State) (msg : String)
    (mid : userMid .__A64 instr fetched = .ok () decoder)
    (dec : (__DecodeExecute (real := real) .__A64 instr : SailM Unit) decoder = .error (.Assertion msg) T) :
    sailTryCatch (do
        sailTryCatch (do
            userMid .__A64 instr
            __DecodeExecute (real := real) .__A64 instr
            PMUEvent PMU_EVENT_INST_RETIRED)
          (execHandler drawn.1 drawn.2)
        userEnd)
      topHandler fetched = .error (.Assertion msg) T := by
  simp only [ArmFull.sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, bind, EStateM.bind, mid, dec]
  rfl


namespace RawErrorFixture

def word : BitVec 32 := LDXP.encode ⟨1#1, 0#5, 1#5, 0#5⟩

/-- Resolve every LDXP overlap draw (site 1197) to its top rank (Constraint_UNKNOWN). -/
noncomputable def overlapOracle : Oracle
  | .occ 1197 _, .fin n => ⟨n, Nat.lt_succ_self n⟩
  | label, primitive => (ReleaseFixture.MappedInstruction.state word).choiceState.1 label primitive

noncomputable def st : State :=
  let b := ReleaseFixture.MappedInstruction.state word
  { b with choiceState := (overlapOracle, b.choiceState.2) }

private theorem st_regs : st.regs = (vheWitness (-1)).regs := rfl

/-! Result helpers: name the state and value of a kernel-checked successful step. -/
def resSt {ε σ α : Type} (x : EStateM.Result ε σ α) : σ := match x with | .ok _ t => t | .error _ t => t
def resVal {ε σ α : Type} [Inhabited α] (x : EStateM.Result ε σ α) : α :=
  match x with | .ok v _ => v | .error _ _ => default
def isOkB {ε σ α : Type} (x : EStateM.Result ε σ α) : Bool := match x with | .ok _ _ => true | .error _ _ => false
theorem res_ok {ε σ α : Type} [Inhabited α] {x : EStateM.Result ε σ α} (h : isOkB x = true) :
    x = .ok (resVal x) (resSt x) := by
  cases x <;> simp_all [isOkB, resVal, resSt]

noncomputable def afterChoice : State := resSt ((undefined_bool_at (.site 7639) () : SailM Bool) st)
noncomputable def afterHalt : State := resSt ((Halted () : SailM Bool) afterChoice)
noncomputable def request : InterruptReq := resVal ((undefined_InterruptReq (.site 7640) () : SailM InterruptReq) afterHalt)
noncomputable def pend : State := resSt ((undefined_InterruptReq (.site 7640) () : SailM InterruptReq) afterHalt)
noncomputable def checked : State := resSt ((TakePendingInterrupts (allPendingClasses request) : SailM Bool) pend)
noncomputable def drawn : __InstrEnc × BitVec 32 := resVal ((userPrefix : SailM _) checked)
noncomputable def pre : State := resSt ((userPrefix : SailM (__InstrEnc × BitVec 32)) checked)
noncomputable def fat : State := resSt ((userFetchAddr : SailM (BitVec 64)) pre)

theorem reaches : ReachesPending st pend request := by
  refine ⟨resVal ((undefined_bool_at (.site 7639) () : SailM Bool) st), afterChoice, afterHalt,
    res_ok (by decide +kernel), ?_, res_ok (by decide +kernel)⟩
  have h : (match (Halted () : SailM Bool) afterChoice with | .ok false _ => true | _ => false) = true := by
    decide +kernel
  unfold afterHalt
  revert h
  cases (Halted () : SailM Bool) afterChoice with
  | ok v t => cases v <;> simp [resSt]
  | error e t => simp

theorem pending_eq : (TakePendingInterrupts (allPendingClasses request) : SailM Bool) pend = .ok false checked := by
  have h : (match (TakePendingInterrupts (allPendingClasses request) : SailM Bool) pend with
      | .ok false _ => true | _ => false) = true := by decide +kernel
  unfold checked
  revert h
  cases (TakePendingInterrupts (allPendingClasses request) : SailM Bool) pend with
  | ok v t => cases v <;> simp [resSt]
  | error e t => simp

theorem prefix_eq : (userPrefix : SailM (__InstrEnc × BitVec 32)) checked = .ok drawn pre := res_ok (by decide +kernel)

theorem addr_eq : (userFetchAddr : SailM (BitVec 64)) pre = .ok fat.regs._PC fat := by
  have h : (match (userFetchAddr : SailM (BitVec 64)) pre with | .ok pc t => pc == t.regs._PC | _ => false) = true := by
    decide +kernel
  unfold fat
  revert h
  cases (userFetchAddr : SailM (BitVec 64)) pre with
  | ok v t => simp [resSt]
  | error e t => simp

theorem fat_pc : fat.regs._PC = 0#64 := by decide +kernel

/-- All control-register agreements at once: one kernel evaluation of `fat`. -/
private theorem fat_ctrl_all :
    fat.regs.FeatureImpl = st.regs.FeatureImpl ∧
    Register.MIDR_EL1.get fat.regs = Register.MIDR_EL1.get st.regs ∧
    Register.REVIDR_EL1.get fat.regs = Register.REVIDR_EL1.get st.regs ∧
    Register.__max_implemented_sveveclen.get fat.regs = Register.__max_implemented_sveveclen.get st.regs ∧
    Register.__max_implemented_smeveclen.get fat.regs = Register.__max_implemented_smeveclen.get st.regs ∧
    Register.__supported_pa_size.get fat.regs = Register.__supported_pa_size.get st.regs ∧
    Register.NUM_PMU_COUNTERS.get fat.regs = Register.NUM_PMU_COUNTERS.get st.regs ∧
    Register.NUM_BREAKPOINTS.get fat.regs = Register.NUM_BREAKPOINTS.get st.regs ∧
    Register.NUM_WATCHPOINTS.get fat.regs = Register.NUM_WATCHPOINTS.get st.regs ∧
    Register.__num_ctx_breakpoints.get fat.regs = Register.__num_ctx_breakpoints.get st.regs ∧
    Register.DCZID_EL0.get fat.regs = Register.DCZID_EL0.get st.regs ∧
    Register.HCR_EL2.get fat.regs = Register.HCR_EL2.get st.regs ∧
    Register.TCR_EL2.get fat.regs = Register.TCR_EL2.get st.regs ∧
    Register.SCTLR_EL2.get fat.regs = Register.SCTLR_EL2.get st.regs ∧
    Register.MAIR_EL1.get fat.regs = Register.MAIR_EL1.get st.regs ∧
    Register.MAIR_EL2.get fat.regs = Register.MAIR_EL2.get st.regs ∧
    Register.MAIR_EL3.get fat.regs = Register.MAIR_EL3.get st.regs ∧
    Register.SCR_EL3.get fat.regs = Register.SCR_EL3.get st.regs ∧
    Register.__tlb_enabled.get fat.regs = Register.__tlb_enabled.get st.regs ∧
    fat.regs.gpr[1]? = st.regs.gpr[1]? ∧
    fat.regs.PSTATE.BTYPE = st.regs.PSTATE.BTYPE := by
  decide +kernel

private theorem fat_ctrl : ReleaseCtrlEq st.regs fat.regs :=
  let ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := fat_ctrl_all
  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩


/-! Fetch point: release inputs at `fat`. -/

theorem cfg_ext {a b : Cfg} (h0 : a.regime = b.regime) (h1 : a.tgx = b.tgx) (h2 : a.txsz = b.txsz) (h3 : a.tbi = b.tbi) (h4 : a.tbid = b.tbid) (h5 : a.epd = b.epd) (h6 : a.e0pd = b.e0pd) (h7 : a.hpd = b.hpd) (h8 : a.ha = b.ha) (h9 : a.hd = b.hd) (h10 : a.wxn = b.wxn) (h11 : a.ee = b.ee) (h12 : a.oaBits = b.oaBits) (h13 : a.lpa = b.lpa) (h14 : a.ps52 = b.ps52) (h15 : a.paMax52 = b.paMax52) (h16 : a.mair = b.mair) (h17 : a.ttbr = b.ttbr) (h18 : a.dcache = b.dcache) (h19 : a.icache = b.icache) (h20 : a.contigFault = b.contigFault) (h21 : a.nTFault = b.nTFault) : a = b := by
  cases a; cases b
  simp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  subst_vars
  rfl

def regIdx : Regime → Nat
  | .Regime_EL3 => 0 | .Regime_EL30 => 1 | .Regime_EL2 => 2 | .Regime_EL20 => 3 | .Regime_EL10 => 4
theorem regIdx_inj {a b : Regime} (h : regIdx a = regIdx b) : a = b := by
  cases a <;> cases b <;> simp_all [regIdx]
def tgIdx : TGx → Nat | .TGx_4KB => 0 | .TGx_16KB => 1 | .TGx_64KB => 2
theorem tgIdx_inj {a b : TGx} (h : tgIdx a = tgIdx b) : a = b := by
  cases a <;> cases b <;> simp_all [tgIdx]

/-- The configuration at `fat` checked in one kernel evaluation of `cfgAt fat`. -/
private theorem fat_cfg_all :
    (cfgAt fat 0#64).isSome = true ∧
    regIdx ((cfgAt fat 0#64).getD mappedCfg).regime = regIdx mappedCfg.regime ∧
    tgIdx ((cfgAt fat 0#64).getD mappedCfg).tgx = tgIdx mappedCfg.tgx ∧
    ((cfgAt fat 0#64).getD mappedCfg).txsz = mappedCfg.txsz ∧
    ((cfgAt fat 0#64).getD mappedCfg).tbi = mappedCfg.tbi ∧
    ((cfgAt fat 0#64).getD mappedCfg).tbid = mappedCfg.tbid ∧
    ((cfgAt fat 0#64).getD mappedCfg).epd = mappedCfg.epd ∧
    ((cfgAt fat 0#64).getD mappedCfg).e0pd = mappedCfg.e0pd ∧
    ((cfgAt fat 0#64).getD mappedCfg).hpd = mappedCfg.hpd ∧
    ((cfgAt fat 0#64).getD mappedCfg).ha = mappedCfg.ha ∧
    ((cfgAt fat 0#64).getD mappedCfg).hd = mappedCfg.hd ∧
    ((cfgAt fat 0#64).getD mappedCfg).wxn = mappedCfg.wxn ∧
    ((cfgAt fat 0#64).getD mappedCfg).ee = mappedCfg.ee ∧
    ((cfgAt fat 0#64).getD mappedCfg).oaBits = mappedCfg.oaBits ∧
    ((cfgAt fat 0#64).getD mappedCfg).lpa = mappedCfg.lpa ∧
    ((cfgAt fat 0#64).getD mappedCfg).ps52 = mappedCfg.ps52 ∧
    ((cfgAt fat 0#64).getD mappedCfg).paMax52 = mappedCfg.paMax52 ∧
    ((cfgAt fat 0#64).getD mappedCfg).mair = mappedCfg.mair ∧
    ((cfgAt fat 0#64).getD mappedCfg).ttbr = mappedCfg.ttbr ∧
    ((cfgAt fat 0#64).getD mappedCfg).dcache = mappedCfg.dcache ∧
    ((cfgAt fat 0#64).getD mappedCfg).icache = mappedCfg.icache ∧
    ((cfgAt fat 0#64).getD mappedCfg).contigFault = mappedCfg.contigFault ∧
    ((cfgAt fat 0#64).getD mappedCfg).nTFault = mappedCfg.nTFault := by
  decide +kernel

theorem fat_cfg : cfgAt fat 0#64 = some mappedCfg := by
  obtain ⟨some_, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21⟩ := fat_cfg_all
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp some_
  have hd : (cfgAt fat 0#64).getD mappedCfg = c := by rw [hc]; rfl
  have e : (cfgAt fat 0#64).getD mappedCfg = mappedCfg := cfg_ext (regIdx_inj k0) (tgIdx_inj k1) k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k20 k21
  rw [hc, ← hd, e]

theorem st_inputs : ReleaseL1Discharge st ∧ ∃ v, ReleaseFetchAt st v := by
  obtain ⟨matched, sample, host, cut⟩ := gb10_vhe_state_inputs (s := st) st_regs
  have gcs : Gb10ScrGcsEnRes0 st := (gb10ScrGcsEnRes0_iff _).2
    (st_regs.symm ▸ (gb10ScrGcsEnRes0_iff _).1 (gb10ScrGcsEnRes0_vheWitness (-1)))
  have d := gb10_discharges_release_L1 matched sample host cut gcs
  obtain ⟨v, walk, derived⟩ := d.lowerWalk 0#64 rfl rfl
  have cfg0 : cfgAt st 0#64 = some mappedCfg := cfgAt_some_of_regs mappedCfg_eq rfl
  have config := Option.some.inj (derived.symm.trans cfg0)
  have reads : (translate mappedCfg (memOf st) fetchAccess 0#64).reads = [0, 0x1000] := by
    change (translate mappedCfg (memOf (ReleaseFixture.MappedInstruction.state word)) fetchAccess 0#64).reads = _
    exact ReleaseFixture.MappedInstruction.fetchReads word
  have bytes : ReleaseDescriptorBytes st 0#64 mappedCfg fetchAccess := by
    intro a mem i hi
    rw [reads, ← mapped_reads] at mem
    obtain ⟨old, win⟩ := gb10_inScope_mapped.descMem a mem i hi
    exact ⟨Mem.Store.foldl_insert_isSome (ReleaseFixture.MappedInstruction.cells word) Prod.fst Prod.snd mappedState.mem _ old, win⟩
  exact ⟨d, v, walk, config.symm ▸ bytes, rfl, rfl, rfl⟩

/-- A register write keeps memory (proved on a variable state: on the concrete `checked` the defeq check unfolds
the model run instead of `W`). -/
private theorem W_mem {τ : Type} (R : RegisterRef Regs τ) (v : τ) (s : State) : (IsaWitness.Std.Kit.Closure.WKeep.W R v s).mem = s.mem := rfl

theorem ready_of {f : State} (hf : (userFetchAddr : SailM (BitVec 64)) pre = .ok f.regs._PC f) :
    StepReady f ∧ FetchScope f ∧ f.mem = st.mem := by
  obtain ⟨d, v, inputs⟩ := st_inputs
  have entry := (cyclePreFetchReady_iff st).1 (d.prefetch inputs)
  have draws := cycleDraws_of_reachesPending reaches
  have pendSt : pend = st := cycleDraws_state draws
  rw [← pendSt] at entry
  have same := takePending_false_same entry.1.user.aarch64 pending_eq
  obtain ⟨r1, s1⟩ := takePending_false_ready entry.1 entry.2 pending_eq
  have preEq := CyclePrefix.userPrefix_state r1.cycle.edesrZero prefix_eq
  obtain ⟨r2, s2⟩ := CyclePrefix.userPrefix_ready r1 s1 prefix_eq
  obtain ⟨r3, s3⟩ := CycleAddress.userFetchAddr_ready r2 s2 hf
  have fatEq := hf
  rw [userFetchAddr_run pre r2.user.aarch64] at fatEq
  have fatMem : f.mem = pre.mem := by rw [← (EStateM.Result.ok.inj fatEq).2]
  refine ⟨r3, s3, ?_⟩
  rw [fatMem, preEq, W_mem, ← pendSt]
  exact same.2.1

/-- The cycle prelude keeps the readiness and memory of `st` (stated for a variable fetch state, so the kernel
never unfolds `fat`). -/
theorem fat_ready : StepReady fat ∧ FetchScope fat ∧ fat.mem = st.mem := ready_of addr_eq


private theorem memOf_of {s : State} (h : s.mem = st.mem) : memOf s = memOf st := by
  funext a
  change s.mem.getD a 0#8 = st.mem.getD a 0#8
  rw [h]

theorem fat_memOf : memOf fat = memOf st := memOf_of fat_ready.2.2

/-- One EL0 fetch byte from a successful, update-free, non-MMIO translation: stated over a variable
configuration and address, so no defeq check can unfold `translate` on a concrete one. -/
private theorem el0FetchByte_of {s : State} {va : BitVec 64} {c : Cfg} {pa : Nat}
    (h1 : cfgAt s va = some c) (h2 : okResult (translate c (memOf s) fetchAccess va) = some (pa, none))
    (h3 : isMMIO pa = false) : el0FetchByte? s va = s.mem[pa]? := by
  unfold el0FetchByte?
  rw [h1]
  simp [h2, h3, need, applyUpdate]

/-- The fetched word at VA 0 of any state with the mapped configuration and the memory of
`MappedInstruction.state w`: generic in the state and the word, so neither `fat` nor the concrete LDXP encoding
is unfolded by a defeq check. -/
theorem word_of {s : State} {w : BitVec 32} (hcfg : cfgAt s 0#64 = some mappedCfg)
    (mem : s.mem = (ReleaseFixture.MappedInstruction.state w).mem)
    (hmemOf : memOf s = memOf (ReleaseFixture.MappedInstruction.state w)) : fetchWord? s 0#64 = some w := by
  have pa : okResult (translate mappedCfg (memOf s) fetchAccess 0#64) = some (ramStart, none) := by
    rw [hmemOf]
    exact ReleaseFixture.MappedInstruction.fetchPa w
  have lane (i : Fin 4) : el0FetchByte? s (0#64 + BitVec.ofNat 64 i.val) =
      some (w.extractLsb' (8 * (i : Nat)) 8) := by
    obtain ⟨conf, pa'⟩ := fetchWord_translateLane s 0#64 mappedCfg hcfg (by decide) ramStart none pa i i.isLt
    have ordinary := (ordinaryRamSpan (n := 4) (by decide) byteInRam).1 i i.isLt
    rw [el0FetchByte_of conf pa' ordinary, mem]
    exact ReleaseFixture.MappedInstruction.byte w i
  have b0 : el0FetchByte? s 0#64 = some (w.extractLsb' 0 8) := lane 0
  have b1 : el0FetchByte? s (0#64 + 1) = some (w.extractLsb' 8 8) := lane 1
  have b2 : el0FetchByte? s (0#64 + 2) = some (w.extractLsb' 16 8) := lane 2
  have b3 : el0FetchByte? s (0#64 + 3) = some (w.extractLsb' 24 8) := lane 3
  simp only [fetchWord?, b0, b1, b2, b3]
  change some (((w.extractLsb' 24 8 ++ w.extractLsb' 16 8) ++
    w.extractLsb' 8 8) ++ w.extractLsb' 0 8) = some w
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb' (w := 24) (len := 8)]

/-- `st`s memory is the mapped instruction states (by unfolding `st`, never the memory build). -/
private theorem st_mem : st.mem = (ReleaseFixture.MappedInstruction.state word).mem := by unfold st; rfl

private theorem memOf_congr {s t : State} (h : s.mem = t.mem) : memOf s = memOf t := by
  funext a
  change s.mem.getD a 0#8 = t.mem.getD a 0#8
  rw [h]

theorem fat_word : fetchWord? fat 0#64 = some word :=
  word_of fat_cfg (fat_ready.2.2.trans st_mem) (memOf_congr (fat_ready.2.2.trans st_mem))

theorem fat_discharge : ReleaseL1Discharge fat ∧ ∃ v, ReleaseL4Inputs fat v LDXP.form word := by
  obtain ⟨step, _, mem⟩ := fat_ready
  obtain ⟨matched, sample, host, _⟩ := gb10_vhe_state_inputs (s := st) st_regs
  have gcs : Gb10ScrGcsEnRes0 st := (gb10ScrGcsEnRes0_iff _).2
    (st_regs.symm ▸ (gb10ScrGcsEnRes0_iff _).1 (gb10ScrGcsEnRes0_vheWitness (-1)))
  obtain ⟨m', s', h', c', g'⟩ := ReleaseCtrlEq.inputs fat_ctrl step matched sample host gcs
  have d := gb10_discharges_release_L1 m' s' h' c' g'
  obtain ⟨v, walk, derived⟩ := d.lowerWalk 0#64 (by decide +kernel) rfl
  have config := Option.some.inj (derived.symm.trans fat_cfg)
  have reads : (translate mappedCfg (memOf fat) fetchAccess 0#64).reads = [0, 0x1000] := by
    rw [fat_memOf]
    change (translate mappedCfg (memOf (ReleaseFixture.MappedInstruction.state word)) fetchAccess 0#64).reads = _
    exact ReleaseFixture.MappedInstruction.fetchReads word
  have bytes : ReleaseDescriptorBytes fat 0#64 mappedCfg fetchAccess := by
    intro a hmem i hi
    rw [reads, ← mapped_reads] at hmem
    obtain ⟨old, win⟩ := gb10_inScope_mapped.descMem a hmem i hi
    rw [mem]
    exact ⟨Mem.Store.foldl_insert_isSome (ReleaseFixture.MappedInstruction.cells word) Prod.fst Prod.snd mappedState.mem _ old, win⟩
  have pa : okResult (translate mappedCfg (memOf fat) fetchAccess 0#64) = some (ramStart, none) := by
    rw [fat_memOf]
    change okResult (translate mappedCfg (memOf (ReleaseFixture.MappedInstruction.state word)) fetchAccess 0#64) = _
    exact ReleaseFixture.MappedInstruction.fetchPa word
  have fw := fat_word
  refine ⟨d, v, ⟨⟨by rw [fat_pc]; exact walk, by rw [fat_pc, config]; exact bytes,
    by decide +kernel, by decide +kernel, by decide +kernel⟩, by rw [fat_pc]; exact fw, by decide +kernel,
    fun k h => by cases h⟩⟩

theorem decoder_exists : ∃ fetched decoder,
    (__FetchInstr fat.regs._PC : SailM (__InstrEnc × BitVec 32)) fat = .ok (.__A64, word) fetched ∧
    userMid .__A64 word fetched = .ok () decoder ∧ CycleExecReady decoder ∧
    ThisInstrA64 decoder.regs ∧ Register.«__ThisInstr».get decoder.regs = word ∧
    MatchesChipFull gb10 decoder.regs ∧ UserReady LDXP.form decoder := by
  obtain ⟨d, v, inputs⟩ := fat_discharge
  exact d.instruction inputs

theorem cycle_word {fetched : State}
    (fetch : (__FetchInstr fat.regs._PC : SailM (__InstrEnc × BitVec 32)) fat = .ok (.__A64, word) fetched) :
    cycleA64Word st = some word := by
  refine cycleA64Word_iff.mpr ⟨request, pend, checked, fetched, reaches, pending_eq, ?_⟩
  have hz : (match (userPrefixA : SailM (__InstrEnc × BitVec 32)) checked with
      | .ok _ s1 => IsZero (Register.EDESR.get s1.regs) | _ => false) = true := by decide +kernel
  have pfx := prefix_eq
  rw [userPrefix_split] at pfx
  rw [svcFetchRun_eq]
  revert hz pfx
  cases ha : (userPrefixA : SailM (__InstrEnc × BitVec 32)) checked with
  | error e t => intro hz; simp at hz
  | ok v1 s1 =>
    intro hz pfx
    simp only at hz
    have hz' : IsZero (s1.regs.bank_BitVec_32 Bank_BitVec_32.EDESR) = true := hz
    simp [bind, EStateM.bind, ha, hz', readReg, PreSail.readReg_apply, pure, EStateM.pure] at pfx
    obtain ⟨-, rfl⟩ := pfx
    simp [bind, EStateM.bind, ha, hz', readReg, PreSail.readReg_apply, pure, EStateM.pure, addr_eq, fetch]


/-! The decoder and monitor states, named, and their bookkeeping-only distance from the fetch state. -/

open IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Closure.WKeep IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.LocAlg

@[irreducible] noncomputable def fetchedS : State := resSt ((__FetchInstr fat.regs._PC : SailM (__InstrEnc × BitVec 32)) fat)
@[irreducible] noncomputable def decS : State := resSt ((userMid .__A64 word : SailM Unit) fetchedS)
noncomputable def MR : Regs :=
  Register.__ExclusiveMonitorSet.set true (Register.SEE.set LDXP.form.seeIndex decS.regs)
noncomputable def baseB : State :=
  {fat with regs := bookkeepingReg.set MR (Register.SEE.set LDXP.form.seeIndex fat.regs)}

theorem decoder_named : (__FetchInstr fat.regs._PC : SailM (__InstrEnc × BitVec 32)) fat = .ok (.__A64, word) fetchedS ∧
    userMid .__A64 word fetchedS = .ok () decS ∧ CycleExecReady decS ∧ MatchesChipFull gb10 decS.regs ∧
    UserReady LDXP.form decS := by
  obtain ⟨fetched, decoder, f, m, ready, _, _, matched, user⟩ := decoder_exists
  have e1 : fetchedS = fetched := by unfold fetchedS; rw [f]; rfl
  subst e1
  have e2 : decS = decoder := by unfold decS; rw [m]; rfl
  subst e2
  exact ⟨f, m, ready, matched, user⟩

def BookEq (r q : Regs) : Prop := bookkeepingReg.set q r = q

theorem book_set_set (p q r : Regs) :
    bookkeepingReg.set p (bookkeepingReg.set q r) = bookkeepingReg.set p r := by
  simp only [bookkeepingReg]
  congr 1 <;> (funext i; simp only [RegMap.set]; repeat' split <;> simp_all)

theorem book_refl (r : Regs) : BookEq r r := by
  unfold BookEq
  cases r
  simp only [bookkeepingReg]
  congr 1 <;> (funext i; (try simp only [RegMap.set]); (repeat (split; · subst_vars; rfl)); try rfl)

theorem BookEq.trans {r q p : Regs} (h1 : BookEq r q) (h2 : BookEq q p) : BookEq r p := by
  unfold BookEq at *
  calc bookkeepingReg.set p r = bookkeepingReg.set p (bookkeepingReg.set q r) := (book_set_set p q r).symm
    _ = bookkeepingReg.set p q := by rw [h1]
    _ = p := h2

theorem book_see {r q : Regs} (v : Int) (h : BookEq r q) :
    BookEq (Register.SEE.set v r) (Register.SEE.set v q) := by
  unfold BookEq at *
  have comm : bookkeepingReg.set (Register.SEE.set v q) (Register.SEE.set v r) =
      Register.SEE.set v (bookkeepingReg.set q r) := rfl
  rw [comm, h]

theorem book_exmon (q : Regs) : BookEq q (Register.__ExclusiveMonitorSet.set true q) := by
  have same : W bookkeepingReg (Register.__ExclusiveMonitorSet.set true q) ({(default : State) with regs := q}) =
      {(default : State) with regs := Register.__ExclusiveMonitorSet.set true q} := by
    simp [W, bookkeepingReg, Register.__ExclusiveMonitorSet, Regs.ref_Bool, LocAlg.regmap_set_self]
    all_goals first | rfl | (funext i; simp only [RegMap.set]; repeat' split <;> simp_all)
  exact congrArg (fun x : State => x.regs) same

theorem book_fetch (s : State) (va : BitVec 64) : BookEq s.regs (fetchRegs s va) := by
  have same : W bookkeepingReg (fetchRegs s va) s = {s with regs := fetchRegs s va} := by
    simp [W, bookkeepingReg, fetchRegs, Register.__InstructionStep, Register.BTypeCompatible,
      Register.InGuardedPage, Regs.ref_Bool, LocAlg.regmap_set_self]
    all_goals first | rfl | (funext i; simp only [RegMap.set]; repeat' split <;> simp_all)
  exact congrArg (fun x : State => x.regs) same

theorem book_mid (s : State) : BookEq s.regs (midFlags s).regs := by
  have same : W bookkeepingReg (midFlags s).regs s = midFlags s := by
    simp [W, bookkeepingReg, midFlags, Register.__ExclusiveMonitorSet, Register.__BranchTaken, Regs.ref_Bool,
      LocAlg.regmap_set_self]
    all_goals first | rfl | (funext i; simp only [RegMap.set]; repeat' split <;> simp_all)
  exact congrArg (fun x : State => x.regs) same

theorem book_rec (s : State) (enc : __InstrEnc) (opcode : BitVec 32) (cond : BitVec 4) :
    BookEq s.regs (recordInstr s enc opcode cond).regs := by
  have same : W bookkeepingReg (recordInstr s enc opcode cond).regs s = recordInstr s enc opcode cond := by
    simp [W, bookkeepingReg, recordInstr, Register.__currentCond, Register.__ThisInstr, Register.__ThisInstrEnc,
      Regs.ref_BitVec_4, Regs.ref_BitVec_32, LocAlg.regmap_set_self]
  exact congrArg (fun x : State => x.regs) same

theorem book_userMid (s : State) (enc : __InstrEnc) (opcode : BitVec 32) (h : StepReady s) :
    ∃ t, userMid enc opcode s = .ok () t ∧ BookEq s.regs t.regs ∧ t.mem = s.mem ∧
      t.choiceState = s.choiceState ∧ t.events = s.events := by
  have emulator : __CheckForEmulatorTermination enc opcode s = .ok () s := by
    have off : (readReg Register.__emulator_termination_opcode : SailM (Option (BitVec 32))) s =
        .ok none s := by
      change EStateM.Result.ok (Register.__emulator_termination_opcode.get s.regs) s = _
      rw [show Register.__emulator_termination_opcode.get s.regs = none from h.cycle.emulatorOff]
    simp only [__CheckForEmulatorTermination, bind, EStateM.bind, off, pure, EStateM.pure]
  obtain ⟨a, pmu, ha, _⟩ := pmu_ready_config s h PMU_EVENT_INST_SPEC
  obtain ⟨a', pmu', memA, _, evA, csA, regsA⟩ := Debug.Off.pmu_quiet s h.off h.user PMU_EVENT_INST_SPEC
  rw [pmu] at pmu'
  obtain ⟨-, rfl⟩ := EStateM.Result.ok.inj pmu'
  have debugA := success_projection readinessDebug _ (pmu_readinessDebug PMU_EVENT_INST_SPEC) s a () pmu
  have bookA : BookEq s.regs a.regs := ambientPatch regsA (congrArg Prod.fst debugA)
    (congrArg (fun q => q.2.1) debugA) (congrArg (fun q => q.2.2) debugA)
  obtain ⟨cond, b, condition, hb, regsB⟩ := defaultCond_ready (midFlags a) enc (midFlags_ready a ha)
  have memB : b.mem = a.mem ∧ b.choiceState = a.choiceState ∧ b.events = a.events := by
    obtain ⟨c', hc'⟩ := defaultCondition (midFlags a) enc
    rw [hc'] at condition
    obtain ⟨-, rfl⟩ := EStateM.Result.ok.inj condition
    exact ⟨rfl, rfl, rfl⟩
  have rcd := recordInstr_ready b enc opcode cond hb
  obtain ⟨t, spe, ht, _⟩ := spePre_ready_config (recordInstr b enc opcode cond) rcd
  obtain ⟨t', spe', memT, _, evT, csT, regsT⟩ := Debug.Off.spePre_quiet (recordInstr b enc opcode cond) rcd.off
  rw [spe] at spe'
  obtain ⟨-, rfl⟩ := EStateM.Result.ok.inj spe'
  have debugT := success_projection readinessDebug _ (spePre_readinessDebug ()) _ t () spe
  have bookT : BookEq (recordInstr b enc opcode cond).regs t.regs := ambientPatch regsT (congrArg Prod.fst debugT)
    (congrArg (fun q => q.2.1) debugT) (congrArg (fun q => q.2.2) debugT)
  refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
  · unfold userMid
    simp only [bind, EStateM.bind, emulator, pmu]
    change (((__DefaultCond enc) >>= fun c =>
      __SetThisInstrDetails enc opcode c >>= fun _ => SPEPreExecution ()) (midFlags a)) = _
    simp only [bind, EStateM.bind, condition]
    have details : __SetThisInstrDetails enc opcode cond b = .ok () (recordInstr b enc opcode cond) := rfl
    rw [details]
    exact spe
  · have bookB : BookEq (midFlags a).regs b.regs := by
      unfold BookEq; rw [regsB]
      exact book_refl _
    exact bookA.trans ((book_mid a).trans (bookB.trans ((book_rec b enc opcode cond).trans bookT)))
  · rw [memT]; change b.mem = s.mem; rw [memB.1, memA]
  · rw [csT]; change b.choiceState = s.choiceState; rw [memB.2.1, csA]
  · rw [evT]; change b.events = s.events; rw [memB.2.2, evA]

end RawErrorFixture
end IsaWitness.Chip.GB10
