/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseDischargeAccess
public import IsaWitness.Chip.GB10.GcsOff
public import IsaWitness.Chip.ReleaseFetchBacking
public import IsaWitness.Chip.GB10.ReleaseDecodeInputs
public import IsaWitness.Chip.GB10.ReleaseBttCatalogue
import all IsaWitness.Chip.GB10.ReleaseBttCatalogue
public import IsaWitness.Chip.GB10.ReleaseOutcomeSelection
public import IsaWitness.Std.Arch.Exception.RoutedFootprint
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEncoding
public import IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Arch.Exception.RoutedFootprint
import all IsaWitness.Chip.GB10.ReleaseDischargeState
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Chip.GB10.ReleaseOutcomeSelection

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.SimdAccess
open IsaWitness.Std.Exception IsaWitness.Std.Kit.Closure.UserOnly IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- PMU event counter count is unmeasured on this deployment. The TRM supplies the
allowed options for the same PE whose processor identification matches the state. -/
def ReleasePmuOptions (s : State) : Prop :=
  ∃ pe : Fin gb10.peCount, CoreMatches (gb10.core pe) s.regs ∧
    ∃ count ∈ (if x925ByPe[pe] then [6, 31] else [6, 20] : List Nat),
      Register.NUM_PMU_COUNTERS.get s.regs = (count : Int)

theorem releasePmuOptions_of_census {s : State} (sample : ReleasePeCensus s) : ReleasePmuOptions s := by
  obtain ⟨pe, ident, observed⟩ := sample
  have options : ∀ j : Fin gb10.peCount, (gb10.core j).microarchitecture.pmuEventCounterCounts =
      some (if x925ByPe[j] then [6, 31] else [6, 20]) := by decide
  exact ⟨pe, ident, observed.pmuCounters _ (options pe)⟩

/-- Per-instruction address-space and PSTATE observations provided by the running program. -/
structure ReleaseFetchAt (s : State) (v : ReleaseWalkValues) : Prop where
  walk : ReleaseWalkAt s s.regs._PC v
  descriptors : ReleaseDescriptorBytes s s.regs._PC (v.config s) fetchAccess
  legal : s.regs.PSTATE.IL = 0#1
  aligned : s.regs._PC.toNat % 4 = 0
  singleStep : s.regs.PSTATE.SS = 0#1

/-- Inputs supplied by the Linux program at this selected instruction.
SEE is read at the beginning of the cut and proved stable through fetch and setup. -/
structure ReleaseL4Inputs (s : State) (v : ReleaseWalkValues) (f : Form) (word : BitVec 32) : Prop
    extends ReleaseFetchAt s v where
  fetchedWord : fetchWord? s s.regs._PC = some word
  seeLt : Register.SEE.get s.regs < f.seeIndex
  seeFloor : ∀ k, f.seeFloor = some k → k ≤ Register.SEE.get s.regs

/-- The actual A64 fetch and complete instruction setup reach a decoder-ready
state whose instruction register contains the selected word. -/
def ReleaseFetchedLatch (s : State) (word : BitVec 32) : Prop :=
  ∃ fetched decoder, (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) fetched ∧
    userMid .__A64 word fetched = .ok () decoder ∧ CycleExecReady decoder ∧
    ThisInstrA64 decoder.regs ∧ Register.«__ThisInstr».get decoder.regs = word

private theorem gb10_release_fetchedLatch {s : State} {word : BitVec 32} (d : ReleaseStateDischarge s)
    (ready : CyclePreFetchReady s) (view : fetchWord? s s.regs._PC = some word) : ReleaseFetchedLatch s word := by
  obtain ⟨fetched, fetch, stepF, cfgF⟩ := CycleExecuteFrames.fetch_success_ready_config s
    d.step ((cyclePreFetchReady_iff s).1 ready).2 word view
  obtain ⟨decoder, mid, stepD, cfgD⟩ := CycleExecuteFrames.userMid_ready_config fetched .__A64 word stepF
  exact ⟨fetched, decoder, fetch, mid, (cycleExecReady_iff decoder).2 ⟨stepD,
    nonSecure_of_config (cfgD.trans cfgF) ((cycleExecReady_iff s).1 d.execution).2⟩, userMid_instruction_of_ok word mid⟩

/-- A translation handoff fixes the address and the post-walk state at which the
physical backing premise is used. -/
def ReleaseReadAfterTranslation (s : State) : Prop :=
  ∀ (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (n : Nat)
    (desc : AddressDescriptor) (after : State) (ti : Option TranslationInfo),
    AArch64_TranslateAddress va acc aligned (n : Int) s = .ok desc after →
    desc.fault.statuscode = .Fault_None → 0 < n →
    ReleaseRamReadBacking gb10 after n desc.paddress.address.toNat →
    (∀ i < n, isMMIO (desc.paddress.address.toNat + i) = false) ∧
    ∃ value finish, PhysMemRead desc n acc ti after = .ok (CreatePhysMemRetStatus Fault.Fault_None, value) finish

/-- The target and state at the actual routed exception handoff. -/
def ReleaseRoutedEntry (s : State) : Prop :=
  ∀ (target : BitVec 2) (before : State), Drive.Same s before →
    (target = EL1 ∨ target = EL2 ∨ target = EL3) →
    Iesb.EntryCtx target before ∧ CatchQuiet before ∧
    ∀ (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (e : exception) (t : State),
      AArch64_TakeException target rec ret off before = .error (.User e) t →
      (entryFootprint target (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).restore
        before.regs t.regs = before.regs

private theorem gb10_release_routed {s : State} (matched : MatchesChipFull gb10 s.regs)
    (d : ReleaseStateDischarge s) : ReleaseRoutedEntry s := by
  intro target before same levels
  have nz : target ≠ EL0 := by rcases levels with eq | eq | eq <;> rw [eq] <;> decide
  obtain ⟨_, _, has2, has3, _⟩ := gb10_core_l1_features matched
  have present : haveEL s.regs target = true := by
    rcases levels with eq | eq | eq <;> rw [eq] <;> simp [haveEL, EL0, EL1, EL2, EL3, has2, has3]
  have host := vheHostAt d.vhe
  simp only [hostAt, Bool.and_eq_true] at host
  have u := d.step.user
  have enabled : el2At s.regs = (el2Enabled s).1 :=
    (EStateM.Result.ok.inj ((el2Query_run s u.noAArch32Above u.aa64el0).symm.trans (el2Enabled_run s))).1
  have ctx := exceptionEntry_ctx_of_available s before same u (haltedAt_of_off d.step.off)
    d.hardware.noRme (gb10_no_tme matched) target nz present (fun _ => enabled.symm.trans host.1.2)
  have quiet := catchQuiet_of_off s before d.step.off same
  exact ⟨ctx, quiet, fun rec ret off => Iesb.routed_footprintRestore target rec ret off before ctx quiet⟩

/-- The release decoder's chosen branch-preservation row, operand encoding,
source-specific guard and two SEE bounds at this actual instruction latch. -/
def ReleaseBranchInputs (s : State) : Prop :=
  ∃ row ∈ branchForms, ∃ x : row.fields, row.encode x = Register.«__ThisInstr».get s.regs ∧
    Register.SEE.get s.regs < row.form.seeIndex ∧
    (∀ k, row.form.seeFloor = some k → k ≤ Register.SEE.get s.regs) ∧ row.cfg x s

/-- Hardware-dependent hypotheses of the GB10 L1 card. The walk, chosen row and
actual fetch, latch and physical spans are indexed by the program's observations. -/
structure ReleaseL1Discharge (s : State) : Prop where
  state : ReleaseStateDischarge s
  pmuOptions : ReleasePmuOptions s
  gcsOff : ∀ el, el ≠ EL3 → GCSEnabled el s = .ok false s
  memory : Mem.Store.MemPremises s
  noStoreOnly : featureAt s.regs .FEAT_MTE_STORE_ONLY = false
  littleEndian : ∀ kind : AccessType, (kind == .AccessType_NV2) = false → runVal (BigEndian kind) s = some false
  walkAt : ∀ va, Register.__tlb_enabled.get s.regs = false →
    (∃ tg, tgDecode s va .Regime_EL20 = some tg) → ∃ v, ReleaseWalkAt s va v ∧ cfgAt s va = some (v.config s)
  lowerWalk : ∀ va, Register.__tlb_enabled.get s.regs = false → va.getLsbD 55 = false →
    ∃ v, ReleaseWalkAt s va v ∧ cfgAt s va = some (v.config s)
  configuration : ∀ {va v}, ReleaseWalkAt s va v → cfgAt s va = some (v.config s)
  access : ∀ {va acc v}, ReleaseWalkAt s va v → ReleaseUserDescriptor acc →
    ReleaseDescriptorBytes s va (v.config s) (accessOf acc true) → InScope s va acc (v.config s)
  prefetch : ∀ {v}, ReleaseFetchAt s v → CyclePreFetchReady s
  /-- Real fetch and complete setup produce the matching decoder and its chip and form readiness. -/
  instruction : ∀ {v f word}, ReleaseL4Inputs s v f word → ∃ fetched decoder,
    (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) fetched ∧
    userMid .__A64 word fetched = .ok () decoder ∧ CycleExecReady decoder ∧
    ThisInstrA64 decoder.regs ∧ Register.«__ThisInstr».get decoder.regs = word ∧
    MatchesChipFull gb10 decoder.regs ∧ UserReady f decoder
  fetchedLatch : ∀ {v word}, ReleaseFetchAt s v → fetchWord? s s.regs._PC = some word → ReleaseFetchedLatch s word
  latch : ∀ {v enc w word t u finish} (cond : BitVec 4), ReleaseFetchAt s v →
    fetchWord? s s.regs._PC = some word →
    (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (enc, w) t →
    (__SetThisInstrDetails enc w cond : SailM Unit) u = .ok () finish → ThisInstrA64 finish.regs
  routed : ReleaseRoutedEntry s
  read : ReleaseReadAfterTranslation s
  branch : ∀ {real : Type} [SailReal real] [SailReal.Laws real], ThisInstrA64 s.regs → ReleaseBranchInputs s →
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)) s
  selected : ∀ {real : Type} [SailReal real] (rows : List ReleaseOutcomeForm) (extra : State → Prop)
    (row : ReleaseOutcomeForm) (x : row.fields), row ∈ rows →
    row.encode x = Register.«__ThisInstr».get s.regs → Register.SEE.get s.regs < row.form.seeIndex →
    (∀ k, row.form.seeFloor = some k → k ≤ Register.SEE.get s.regs) → row.side real extra x s →
    gb10ReleaseOutcomeSelected (real := real) rows extra s

theorem gb10_discharges_release_L1 {s : State} (matched : MatchesChipFull gb10 s.regs)
    (sample : ReleasePeCensus s) (host : ReleaseVheControls s) (cut : ReleaseEl0Cut s)
    (gcs : Gb10ScrGcsEnRes0 s) : ReleaseL1Discharge s := by
  have d := gb10_release_state_discharge matched sample host cut
  have fetch {v} (f : ReleaseFetchAt s v) := gb10_release_prefetch d sample f.walk f.descriptors f.legal f.aligned f.singleStep
  exact {
    state := d
    pmuOptions := releasePmuOptions_of_census sample
    gcsOff := fun el h => gcsEnabled_gb10_off el s matched gcs cut.a64 h
    memory := gb10_vhe_memPremises matched d
    noStoreOnly := d.hardware.feature _ _ (by decide)
    littleEndian := gb10_vhe_littleEndian d
    walkAt := fun va tlb granule => by
      obtain ⟨v, w⟩ := ReleaseWalkAt.of_registers d va tlb granule
      exact ⟨v, w, gb10_release_cfgAt d sample w⟩
    lowerWalk := fun va tlb lower => by
      obtain ⟨v, w⟩ := ReleaseWalkAt.of_lower d va tlb lower
      exact ⟨v, w, gb10_release_cfgAt d sample w⟩
    configuration := gb10_release_cfgAt d sample
    access := gb10_release_inScope d sample
    prefetch := fetch
    instruction := by
      intro v f word inputs
      have pre := fetch inputs.toReleaseFetchAt
      obtain ⟨t, decoder, got, mid, phase, a64, exactWord⟩ := gb10_release_fetchedLatch d pre inputs.fetchedWord
      obtain ⟨full, hw, see⟩ := gb10_setup_inputs matched sample host d ((cyclePreFetchReady_iff s).1 pre).2
        inputs.fetchedWord got mid
      have u := ((cycleExecReady_iff decoder).1 phase).1.user
      exact ⟨t, decoder, got, mid, phase, a64, exactWord, full, hw.userReady f u.el0 u.aarch64
        (see.symm ▸ inputs.seeLt) (fun k h => see.symm ▸ inputs.seeFloor k h)⟩
    fetchedLatch := fun f view => gb10_release_fetchedLatch d (fetch f) view
    latch := fun cond f => userStep_thisInstrA64 cond ((cyclePreFetchReady_iff s).1 (fetch f)).2
    routed := gb10_release_routed matched d
    read := fun _ acc _ _ _ _ ti _ _ pos backed => gb10_release_physical_read acc ti pos backed
    branch := by
      intro real inst laws latch input
      obtain ⟨row, mem, x, op, lt, floor, guard⟩ := input
      exact gb10_selectedDecodeKeepsBtt s d.step latch ⟨row, mem, x, op, d.form row.form lt floor, matched, guard⟩
    selected := fun rows extra row x mem word hi lo side => ⟨row, mem, x, word, d.form row.form hi lo, matched, side⟩ }

/-- Supply the L1 selected-cycle callback at the instruction address used by the
actual fetch. The program only discharges the selected row's operand-specific guard. -/
theorem ReleaseL1Discharge.selectedAtFetch {s fetched decoder : State} {v : ReleaseWalkValues}
    {real : Type} [SailReal real] {rows : List ReleaseOutcomeForm} {extra : State → Prop}
    (d : ReleaseL1Discharge s) (row : ReleaseOutcomeForm) (x : row.fields) (listed : row ∈ rows)
    (inputs : ReleaseL4Inputs s v row.form (row.encode x))
    (got : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, row.encode x) fetched)
    (mid : userMid .__A64 (row.encode x) fetched = .ok () decoder) (side : row.side real extra x decoder) :
    CycleExecReady decoder ∧ ThisInstrA64 decoder.regs ∧ gb10ReleaseOutcomeSelected (real := real) rows extra decoder := by
  obtain ⟨t, finish, fetch, setup, phase, encoding, op, full, ready⟩ := d.instruction inputs
  rw [got] at fetch
  cases fetch
  rw [mid] at setup
  cases setup
  exact ⟨phase, encoding, row, listed, x, op.symm, ready, full, side⟩

/-- Convert the actual successful fetch alternatives' physical spans into the
configuration and fetch backing consumed by the complete-entry and cycle rows. -/
theorem ReleaseL1Discharge.fetchMemory {s : State} {v : ReleaseWalkValues}
    (d : ReleaseL1Discharge s) (walk : ReleaseWalkAt s s.regs._PC v)
    (payload : ∀ alt ∈ (translate (v.config s) (memOf s) fetchAccess s.regs._PC).alts,
      ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false ∧
        ReleaseRamReadBacking gb10 {s with mem := applyUpdate (v.config s).ee s.mem alt.update} 4 pa) :
    ∃ c, cfgAt s s.regs._PC = some c ∧
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → attrs.device = false) ∧ ReleaseFetchBacking gb10 s c :=
  ⟨_, d.configuration walk, fun a ha pa attrs n g h => (payload a ha pa attrs n g h).1,
    (releaseFetchBacking_iff _ _ _).2 (fun a ha pa attrs n g h => (payload a ha pa attrs n g h).2)⟩

end IsaWitness.Chip.GB10
end
