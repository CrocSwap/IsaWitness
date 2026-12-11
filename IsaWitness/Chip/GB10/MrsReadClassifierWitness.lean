/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MrsReadReleaseOutcome
public import IsaWitness.Chip.GB10.MrsReadClassifierContext
public import IsaWitness.Chip.GB10.ReleaseDischargeFixture
import all IsaWitness.Chip.GB10.ReleaseDischargeFixture
import all IsaWitness.Chip.GB10.ReleaseDischarge
import all IsaWitness.Chip.GB10.ReleaseDecodeInputs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.El0User
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsReadRowsCatalogue
import all IsaWitness.Std.UserView.Decode.SysReg.Defs.MrsReadRowsShard00
import all IsaWitness.Std.Forms.System.Registers

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000

/-- MRS actually fetched at VA zero in profile RAM, with the outcome at the state reached by userMid. -/
def MrsFetchedOutcome (real : Type) [SailReal real] (x : Mrs.Fields) : Prop :=
  let word := Mrs.encode x
  let s := ReleaseFixture.MappedInstruction.state word
  ∃ fetched decoder,
    (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) fetched ∧
    userMid .__A64 word fetched = .ok () decoder ∧ Register.«__ThisInstr».get decoder.regs = word ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get decoder.regs)) decoder

private theorem reached (x : Mrs.Fields) :
    let word := Mrs.encode x
    let s := ReleaseFixture.MappedInstruction.state word
    ∃ fetched decoder,
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) fetched ∧
      userMid .__A64 word fetched = .ok () decoder ∧ Register.«__ThisInstr».get decoder.regs = word ∧
      UserReady Mrs.form decoder ∧ CycleExecReady decoder ∧ ThisInstrA64 decoder.regs ∧ VheWitnessShape decoder := by
  let s := ReleaseFixture.MappedInstruction.state (Mrs.encode x)
  obtain ⟨d, v, inputs, view⟩ := ReleaseFixture.MappedInstruction.fetch (Mrs.encode x)
  have program : ReleaseL4Inputs s v Mrs.form (Mrs.encode x) :=
    ⟨inputs, view, by change (-1 : Int) < Mrs.form.seeIndex; decide, by intro k floor; cases floor⟩
  obtain ⟨fetched, decoder, got, mid, phase, a64, exactWord, _, ready⟩ := d.instruction program
  have shape := gb10_setup_vhe d.state.vhe d.state.step ((cyclePreFetchReady_iff _).1 (d.prefetch inputs)).2 view got mid
  exact ⟨fetched, decoder, got, mid, exactWord, ready, phase, a64, shape⟩

/-- Every MRS encoding fetched from this mapped program has a cycle-ready actual decoder outcome. -/
theorem gb10_mrs_all_fetched_phase {real : Type} [SailReal real] (x : Mrs.Fields) :
    let word := Mrs.encode x
    let s := ReleaseFixture.MappedInstruction.state word
    ∃ fetched decoder,
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) fetched ∧
      userMid .__A64 word fetched = .ok () decoder ∧ Register.«__ThisInstr».get decoder.regs = word ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get decoder.regs) : SailM Unit) decoder) := by
  obtain ⟨fetched, decoder, got, mid, exactWord, ready, phase, a64, shape⟩ := reached x
  refine ⟨fetched, decoder, got, mid, exactWord, ?_⟩
  rw [exactWord]
  exact gb10_mrs_decoder_phase x decoder ready phase a64 shape

theorem gb10_mrs_fetched_of_el0UserOK {real : Type} [SailReal real] (x : Mrs.Fields)
    (classified : ∀ u, SysEl0Ctx u.regs → El0UserOK (Mrs.execute x u)) : MrsFetchedOutcome real x := by
  obtain ⟨fetched, decoder, got, mid, exactWord, ready, phase, a64, shape⟩ := reached x
  refine ⟨fetched, decoder, got, mid, exactWord, ?_⟩
  rw [exactWord]
  exact gb10_mrs_selected_of_el0UserOK x decoder ready phase a64 shape classified

/-- The full classifier, reached VHE state and selected decoder are exercised by the HCR_EL2
read for every destination register. -/
theorem gb10_mrsHcr_fetched_outcome {real : Type} [SailReal real] (rt : BitVec 5) :
    MrsFetchedOutcome real ⟨1,4,1,1,0,rt⟩ := by
  let x : Mrs.Fields := ⟨1,4,1,1,0,rt⟩
  have key : Mrs.selector x ∈ MrsRead.undefinedKeys := by
    rw [show Mrs.selector x = 0xe088#16 from (by decide : Mrs.selector ⟨1,4,1,1,0,0⟩ = 0xe088#16)]
    exact List.Mem.head _
  apply gb10_mrs_fetched_of_el0UserOK x
  intro s ctx
  rw [MrsRead.execute_undefined x s key ctx.el0]
  exact Or.inl rfl

/-- All selectors and destination registers exercise the release outcome through
real instruction fetch, userMid and the reached decoder state. -/
theorem gb10_mrs_all_fetched_outcome {real : Type} [SailReal real] (x : Mrs.Fields) :
    MrsFetchedOutcome real x := by
  obtain ⟨fetched, decoder, got, mid, exactWord, ready, phase, a64, shape⟩ := reached x
  refine ⟨fetched, decoder, got, mid, exactWord, ?_⟩
  rw [exactWord]
  exact gb10_mrs_release_outcome x decoder ready phase a64 shape.hardware.full (fun _ => shape)

end IsaWitness.Chip.GB10
end
