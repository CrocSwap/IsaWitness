/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainBacked
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready
import IsaWitness.ModelIface.Step.Export.InstructionData.MappedState

public section
namespace IsaWitness.Release.Instruction.Atomic.Synthetic
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.SveV1 IsaWitness.ModelIface.Arch.L3A.Chain
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config okAt)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private noncomputable def request : AccessDescriptor :=
  (ifetchAcc st).get (by decide +kernel)

private theorem scopeFetch : InScope st 0#64 request config where
  cfg := rfl
  el0 := rfl
  nonsecure := rfl
  kind := .inr (.inl rfl)
  plain := by decide +kernel
  s1on := by decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := user.aa64el0
  noA32 := user.noAArch32Above
  curSS := rfl
  noSPE := rfl
  debugQuiet := by
    have h : runVal (AArch64_GenerateDebugExceptions ()) st = some true ∨
        runVal (AArch64_GenerateDebugExceptions ()) st = some false := by decide +kernel
    refine ⟨?_, by decide +kernel⟩
    rcases h with h | h
    · exact ⟨true, h, .inr (by decide +kernel)⟩
    · exact ⟨false, h, .inl rfl⟩
  descMem := by
    intro a ha i hi
    obtain ⟨l, hl, _, bound, _⟩ := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainBacked.chain_reads (layout 0 config rfl) _ _ a ha
    unfold tbM at bound
    have b := backed (a + i) (by omega)
    simpa [BackedRam, isMMIO, Bool.or_eq_true] using b

private theorem leafFetch {alt : Alt}
    (ha : alt ∈ (translate config (memOf st) (accessOf request true) 0#64).alts) :
    (∃ a g p, alt.outcome = .ok 0x20000 a g p) ∧ alt.update = none := by
  rw [mem] at ha
  have chk : (translate config byte (accessOf request true) 0#64).alts.all
      okAt = true := by decide +kernel
  have ok := List.all_eq_true.mp chk alt ha
  unfold okAt at ok
  split at ok
  · rename_i pa a g p e
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at ok
    exact ⟨⟨a, g, p, by rw [e, ok.1]⟩, ok.2⟩
  · cases ok

theorem mappedFetch : ∃ c acc, FetchHyp st c acc ∧
    ∃ alt ∈ (translate c (memOf st) (accessOf acc true) st.regs._PC).alts,
      ∃ attrs ng gp, alt.outcome = .ok 0x20000 attrs ng gp := by
  have pc : st.regs._PC = 0#64 := rfl
  refine ⟨config, request, ⟨ready, rfl, ?_, ?_, rfl, entry.1.1.btt, rfl, entry.2.1.1,
    secure, dataBacked⟩, ?_⟩
  · rw [pc]
    refine .mapped scopeFetch premises ?_
    intro alt ha
    obtain ⟨⟨a, g, p, e⟩, upd⟩ := leafFetch ha
    refine ⟨_, a, g, p, e, ?_, by decide, ?_⟩
    · exact fun i hi => (backed _ (by omega)).2
    · rw [upd]
      exact fun i hi => (backed (0x20000 + i) (by omega)).1
  · rw [pc, mem]
    apply List.isEmpty_iff.mp
    decide +kernel
  · rw [pc]
    have h : (translate config (memOf st) (accessOf request true) 0#64).alts ≠ [] := by
      rw [mem]
      intro h
      have h' := congrArg List.isEmpty h
      exact Bool.false_ne_true h'
    obtain ⟨alt, ha⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨alt, ha, (leafFetch ha).1⟩

end IsaWitness.Release.Instruction.Atomic.Synthetic
