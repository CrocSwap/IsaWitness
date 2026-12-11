/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseDischarge
import all IsaWitness.Std.Arch.Translate.Internal.PropsWalk
public import IsaWitness.Chip.GB10.ReleaseScalarOutcomeRows
import all IsaWitness.Chip.GB10.ReleaseScalarOutcomeRows
import all IsaWitness.Chip.GB10.ReleaseOutcomeSelection
public import IsaWitness.Chip.GB10.ReleaseDischargeWitnessState
public import IsaWitness.Chip.GB10.RamBackingWitness
public import IsaWitness.Chip.GB10.EntryWitnessQueries
import all IsaWitness.Chip.GB10.EntryWitnessQueries
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import all IsaWitness.Chip.GB10.RamBackingWitness
import all IsaWitness.Chip.GB10.TranslateScope
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Arch.Fetch.FetchWord
import all IsaWitness.Std.Arch.Fetch.V22
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Chip.GB10.ReleaseDischarge
import all IsaWitness.Chip.GB10.ReleaseDischargeAccess
import all IsaWitness.Std.Model.Closure.UserOnly.Primitives

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure.UserOnly IsaWitness.Chip
namespace IsaWitness.Chip.GB10
open TranslateScope IsaWitness.Std.Exception IsaWitness.Std.Forms.Branch
set_option autoImplicit false
set_option maxRecDepth 14000

namespace ReleaseFixture

namespace MappedInstruction

private def cells (instruction : BitVec 32) :=
  wordBytes 0x1000 (BitVec.ofNat 64 (ramStart + 0x741)) ++ wordBytes ramStart (instruction.zeroExtend 64)

/-- VHE process memory with the selected A64 word at VA zero and a GB10 RAM leaf. -/
noncomputable def state (instruction : BitVec 32) : State := mappedWith (cells instruction)

variable (instruction : BitVec 32)
local notation "st" => state instruction

private def physical (a : Nat) : BitVec 8 :=
  match (cells instruction).reverse.find? (fun p => p.1 == a) with
  | some p => p.2
  | none => mappedMem a

private theorem memory : memOf st = physical instruction := by
  funext a
  change (state instruction).mem.getD a 0#8 = physical instruction a
  rw [Std.ExtHashMap.getD_eq_getD_getElem?]
  change (mappedWith (cells instruction)).mem[a]?.getD 0#8 = physical instruction a
  rw [mappedWith_get]
  unfold physical
  cases (cells instruction).reverse.find? (fun p => p.1 == a) with
  | some p => rfl
  | none =>
    have old := congrFun memOf_mapped a
    change mappedState.mem.getD a 0#8 = mappedMem a at old
    rw [Std.ExtHashMap.getD_eq_getD_getElem?] at old
    exact old

private theorem translation (access : Access)
    (reads : (translate mappedCfg (physical 0#32) access 0#64).reads = [0, 0x1000]) :
    translate mappedCfg (memOf st) access 0#64 = translate mappedCfg (physical 0#32) access 0#64 := by
  rw [memory instruction]
  apply readSetLocal
  intro a ha i hi
  rw [reads] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;>
    (iterate 8 (rcases i with _ | i; · rfl)
     omega)

private theorem dataReads : (translate mappedCfg (memOf st) (accessOf scopeAcc true) 0#64).reads = [0, 0x1000] := by
  rw [translation instruction _ (by decide +kernel)]
  decide +kernel

private theorem fetchReads : (translate mappedCfg (memOf st) fetchAccess 0#64).reads = [0, 0x1000] := by
  rw [translation instruction _ (by decide +kernel)]
  decide +kernel

private theorem bytes {access : Access}
    (reads : (translate mappedCfg (memOf st) access 0#64).reads = [0, 0x1000]) :
    ReleaseDescriptorBytes st 0#64 mappedCfg access := by
  intro a mem i hi
  rw [reads, ← mapped_reads] at mem
  obtain ⟨old, win⟩ := gb10_inScope_mapped.descMem a mem i hi
  exact ⟨Mem.Store.foldl_insert_isSome (cells instruction) Prod.fst Prod.snd mappedState.mem _ old, win⟩

private theorem dataInputs : ReleaseUserDescriptor scopeAcc := ⟨rfl, rfl, .inl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem registers : (state instruction).regs = (vheWitness (-1)).regs := rfl
private theorem cfg : cfgAt st 0#64 = some mappedCfg := cfgAt_some_of_regs mappedCfg_eq rfl

private theorem fetchPa : okResult (translate mappedCfg (memOf st) fetchAccess 0#64) = some (ramStart, none) := by
  let correct : Option (Nat × Option LeafUpdate) → Bool
    | some (pa, none) => pa == ramStart
    | _ => false
  have h : correct (okResult (translate mappedCfg (memOf st) fetchAccess 0#64)) = true := by
    rw [translation instruction _ (by decide +kernel)]
    decide +kernel
  cases e : okResult (translate mappedCfg (memOf st) fetchAccess 0#64) with
  | none => simp [e, correct] at h
  | some pair =>
    obtain ⟨pa,u⟩ := pair
    cases u with
    | some _ => simp [e, correct] at h
    | none => simp [e, correct] at h; rw [h]

private theorem byte (i : Fin 4) :
    (state instruction).mem[ramStart + i.val]? = some (instruction.extractLsb' (8 * (i : Nat)) 8) := by
  change (mappedWith (cells instruction)).mem[_]? = _
  rw [mappedWith_get]
  have index : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases index with h|h|h|h <;> rw [h] <;> rfl

private theorem word : fetchWord? st 0#64 = some instruction := by
  have lane (i : Fin 4) : el0FetchByte? st (0#64 + BitVec.ofNat 64 i.val) =
      some (instruction.extractLsb' (8 * (i : Nat)) 8) := by
    obtain ⟨conf, pa⟩ := fetchWord_translateLane st 0#64 mappedCfg (cfg instruction) (by decide) ramStart none (fetchPa instruction) i i.isLt
    have ordinary := (ordinaryRamSpan (n := 4) (by decide) byteInRam).1 i i.isLt
    unfold el0FetchByte?
    rw [conf]
    change (okResult (translate mappedCfg (memOf st) fetchAccess (0#64 + BitVec.ofNat 64 ↑i)) >>= fun (p,u) =>
      need (!isMMIO p) >>= fun _ => (applyUpdate mappedCfg.ee (state instruction).mem u)[p]?) = _
    rw [pa]
    change (need (!isMMIO (ramStart + i.val)) >>= fun _ => (state instruction).mem[ramStart + i.val]?) = _
    rw [ordinary]
    exact byte instruction i
  have b0 : el0FetchByte? st 0#64 = some (instruction.extractLsb' 0 8) := lane 0
  have b1 : el0FetchByte? st (0#64 + 1) = some (instruction.extractLsb' 8 8) := lane 1
  have b2 : el0FetchByte? st (0#64 + 2) = some (instruction.extractLsb' 16 8) := lane 2
  have b3 : el0FetchByte? st (0#64 + 3) = some (instruction.extractLsb' 24 8) := lane 3
  simp only [fetchWord?, b0, b1, b2, b3]
  change some (((instruction.extractLsb' 24 8 ++ instruction.extractLsb' 16 8) ++
    instruction.extractLsb' 8 8) ++ instruction.extractLsb' 0 8) = some instruction
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb' (w := 24) (len := 8)]

/-- Fetch premises for any actual instruction word in the singleton GB10 program. -/
theorem fetch : ReleaseL1Discharge st ∧ ∃ v, ReleaseFetchAt st v ∧ fetchWord? st (state instruction).regs._PC = some instruction := by
  obtain ⟨matched, sample, host, cut⟩ := gb10_vhe_state_inputs (registers instruction)
  have gcs : Gb10ScrGcsEnRes0 st := (gb10ScrGcsEnRes0_iff _).2
    ((registers instruction).symm ▸ (gb10ScrGcsEnRes0_iff _).1 (gb10ScrGcsEnRes0_vheWitness (-1)))
  have d := gb10_discharges_release_L1 matched sample host cut gcs
  obtain ⟨v, walk, derived⟩ := d.lowerWalk 0#64 rfl rfl
  have config := Option.some.inj (derived.symm.trans (cfg instruction))
  exact ⟨d, v, ⟨walk, config.symm ▸ bytes instruction (fetchReads instruction), rfl, rfl, rfl⟩, word instruction⟩

end MappedInstruction

local notation "branchWord" => 0x14000000#32

/-- A `B .` instruction lives in GB10 profile RAM at the leaf of the VHE walk. -/
noncomputable def state : State := MappedInstruction.state branchWord

private theorem fetchRam : (translate mappedCfg (memOf state) fetchAccess 0#64).alts.all releaseRAM = true := by
  rw [state, MappedInstruction.memory]
  decide +kernel

private theorem fetchBacking {v} (d : ReleaseL1Discharge state) (inputs : ReleaseFetchAt state v)
    (config : v.config state = mappedCfg) : ReleaseFetchBacking gb10 state mappedCfg := by
  obtain ⟨c, hc, _, backed⟩ := d.fetchMemory inputs.walk (by
    rw [config]
    intro alt inAlts pa attrs n g ok
    have h := List.all_eq_true.mp fetchRam alt inAlts
    simp only [releaseRAM, ok, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨?_, (releaseRamReadBacking_iff _ _ _ _).2 ?_⟩
    · simp [Attrs.device, h.1.1.2]
    · rw [h.1.1.1, Option.isNone_iff_eq_none.mp h.2]
      exact ⟨byteInRam, fun i hi => ⟨_, MappedInstruction.byte branchWord ⟨i, hi⟩⟩⟩)
  exact Option.some.inj (hc.symm.trans (MappedInstruction.cfg branchWord)) ▸ backed

/-- The model translates the same initial process address to signed RAM, then
performs an ordinary four-byte physical read at the *returned* state. -/
def normalRead : Prop :=
  ∃ desc after, AArch64_TranslateAddress 0#64 scopeAcc true 4 state = .ok desc after ∧
    desc.fault.statuscode = .Fault_None ∧ desc.paddress.address.toNat = 0x80000000 ∧
    ReleaseRamReadBacking gb10 after 4 desc.paddress.address.toNat ∧
    (∀ i < 4, isMMIO (desc.paddress.address.toNat + i) = false) ∧
    ∃ value finish, PhysMemRead desc 4 scopeAcc none after =
      .ok (CreatePhysMemRetStatus Fault.Fault_None, value) finish

private theorem read (d : ReleaseL1Discharge state) (scope : InScope state 0#64 scopeAcc mappedCfg) : normalRead := by
  have valid : (translate mappedCfg (memOf state) (accessOf scopeAcc true) 0#64).alts.all releaseRAM = true := by
    rw [state, MappedInstruction.memory]
    decide +kernel
  obtain ⟨desc, after, walk, alt, inAlts, _, agrees, frame, _⟩ := translateAddress scope scope.kind true 4
  have checked := List.all_eq_true.mp valid alt inAlts
  cases actual : alt.outcome with
  | fault kind level => simp only [releaseRAM, actual, Bool.false_eq_true] at checked
  | ok pa attrs dirty tag =>
    simp only [releaseRAM, actual, Bool.and_eq_true, beq_iff_eq] at checked
    have afterMem : after.mem = state.mem := by
      rw [frame.2.1, Option.isNone_iff_eq_none.mp checked.2, applyUpdate, leafBase_mem]
    have correct : Agrees state 0#64 scopeAcc mappedCfg (.ok pa attrs dirty tag) desc := actual ▸ agrees
    have address := correct.2.2.1.trans checked.1.1.1
    have backing : ReleaseRamReadBacking gb10 after 4 desc.paddress.address.toNat := by
      rw [address]
      refine (releaseRamReadBacking_iff _ _ _ _).2 ⟨byteInRam, ?_⟩
      intro i bound
      exact ⟨_, by rw [afterMem]; exact MappedInstruction.byte branchWord ⟨i,bound⟩⟩
    exact ⟨desc, after, walk, correct.2.1, address, backing,
      d.read 0#64 scopeAcc true 4 desc after none walk correct.2.1 (by decide) backing⟩

/-- The footprint on an actual supervisor-call entry from this same VHE state. -/
def observedEntry : Prop :=
  ∃ t, AArch64_TakeException EL2 entryWitnessRecord 4#64 0 state =
      .error (.User (.Error_ExceptionTaken ())) t ∧
    (entryFootprint EL2 (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe)).restore state.regs t.regs = state.regs

private theorem entry (d : ReleaseL1Discharge state) (matched : MatchesChipFull gb10 state.regs) : observedEntry := by
  obtain ⟨ctx, quiet, restore⟩ := d.routed EL2 state ⟨rfl,rfl,rfl,rfl⟩ (.inr (.inl rfl))
  have kind : EntryLivenessKind entryWitnessRecord.exceptype := (entryLivenessKind_iff _).2 (.inl (.inl rfl))
  have latch : ThisInstrA64 state.regs := (MappedInstruction.registers branchWord).symm ▸ vheWitness_thisInstrA64
  have record := EntryLivenessRecord.intro (r := state.regs) kind (fun _ => latch.not_t16) (by rfl)
  obtain ⟨t, result⟩ := takeException_el0_taken EL2 entryWitnessRecord 4#64 0 state ctx quiet d.state.step.user.el0
    (entryLivenessConfig_of_matches matched) record
  exact ⟨t, result, restore _ _ _ _ t result⟩

/-- The selected B row applies at the genuine decoder state reached by this fetch. -/
def branchOutcome : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real], ∃ fetched decoder,
    (__FetchInstr state.regs._PC : SailM (__InstrEnc × BitVec 32)) state = .ok (.__A64, branchWord) fetched ∧
    userMid .__A64 branchWord fetched = .ok () decoder ∧
    gb10ReleaseOutcomeSelected (real := real) releaseScalarOutcomeRows (fun _ => True) decoder ∧
    let act := (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get decoder.regs) : SailM Unit)
    AvoidsSErrorAt act decoder ∧ CycleOutcomeReady (fun t => CycleExecReady t ∧ True) CycleEpilogueReady (act decoder)

private theorem branch {v} (d : ReleaseL1Discharge state) (inputs : ReleaseL4Inputs state v B.form branchWord) :
    branchOutcome := by
  intro real inst laws
  obtain ⟨fetched, decoder, fetch, mid, _, _, _, _, _⟩ := d.instruction inputs
  have mem : bRow ∈ releaseScalarOutcomeRows := List.getElem_mem (l := releaseScalarOutcomeRows) (n := 31) (by decide)
  obtain ⟨phase, latch, selected⟩ := d.selectedAtFetch (real := real) (extra := fun _ => True)
    bRow (0#26 : BitVec 26) mem inputs fetch mid (fun _ _ => trivial)
  exact ⟨fetched, decoder, fetch, mid, selected, gb10_release_selected_outcome decoder phase latch selected⟩

/-- One program state supplies all chip, census and EL0/VHE inputs, an admitted
instruction walk, a real fetched/latched branch, an ordinary RAM data read and
an observed routed entry. The entry and read each start at the displayed state. -/
theorem joint :
    MatchesChipFull gb10 state.regs ∧ ReleasePeCensus state ∧ ReleaseVheControls state ∧
    ReleaseEl0Cut state ∧ Gb10ScrGcsEnRes0 state ∧ ReleaseL1Discharge state ∧
    (∃ v, ReleaseL4Inputs state v B.form branchWord ∧ InScope state 0#64 scopeAcc (v.config state) ∧
      CyclePreFetchReady state ∧ fetchWord? state state.regs._PC = some branchWord ∧
      ReleaseFetchedLatch state branchWord ∧ ReleaseFetchBacking gb10 state mappedCfg) ∧ normalRead ∧ observedEntry ∧ branchOutcome := by
  obtain ⟨matched, sample, host, cut⟩ := gb10_vhe_state_inputs (MappedInstruction.registers branchWord)
  have gcs : Gb10ScrGcsEnRes0 state := (gb10ScrGcsEnRes0_iff state).2
    ((MappedInstruction.registers branchWord).symm ▸ (gb10ScrGcsEnRes0_iff _).1 (gb10ScrGcsEnRes0_vheWitness (-1)))
  obtain ⟨d, v, inputs, word⟩ := MappedInstruction.fetch branchWord
  have config := Option.some.inj ((d.configuration inputs.walk).symm.trans (MappedInstruction.cfg branchWord))
  have data := d.access inputs.walk MappedInstruction.dataInputs
    (config.symm ▸ MappedInstruction.bytes branchWord (MappedInstruction.dataReads branchWord))
  have program : ReleaseL4Inputs state v B.form branchWord :=
    ⟨inputs, word, by decide, by intro k floor; cases floor⟩
  exact ⟨matched, sample, host, cut, gcs, d,
    ⟨v, program, data, d.prefetch inputs, word, d.fetchedLatch inputs word, fetchBacking d inputs config⟩,
    read d (config ▸ data), entry d matched, branch d program⟩



end ReleaseFixture
end IsaWitness.Chip.GB10
end
