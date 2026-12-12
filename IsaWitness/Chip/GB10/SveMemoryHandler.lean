/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrHandlerFrame
public import IsaWitness.Chip.GB10.Ld1bBiHandlerFrame
public import IsaWitness.Chip.GB10.St1bBrHandlerFrame
public import IsaWitness.Chip.GB10.St1bBiHandlerFrame

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

theorem gb10_sve_memory_handler {real : Type} [SailReal real] (q : Query) (s : State)
    (rows : ∃ p ∈ ([⟨ld1bBrKey,ld1bBr⟩, ⟨ld1bBiKey,ld1bBi⟩, ⟨st1bBrKey,st1bBr⟩, ⟨st1bBiKey,st1bBi⟩] :
      List (Pattern model)), p.active q.word q.floor ∧ Ready p.descriptor s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : Cycle.DataMemoryBacked s) (memory : Mem.Store.MemPremises s) (inv : Cycle.Proof.ExecInvW [] s s)
    (ex : exception) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    CycleSynchronousEntryConfig z.regs ∧ Cycle.KernelMaintainedCfg z.regs := by
  obtain ⟨p, mem, active, ready⟩ := rows
  have all : p ∈ patterns := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp only [patterns, List.mem_cons, true_or, or_true]
  have sel : (decoder Empty).select q = some p.key := pattern_first masks_separated all active
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact gb10_ld1bBr_handler_frame q s sel ready phase latch matched ram memory inv ex z ran kind
  · exact gb10_ld1bBi_handler_frame q s sel ready phase latch matched ram memory inv ex z ran kind
  · exact gb10_st1bBr_handler_frame q s sel ready phase latch matched ram memory inv ex z ran kind
  · exact gb10_st1bBi_handler_frame q s sel ready phase latch matched ram memory inv ex z ran kind

end IsaWitness.Chip.GB10
end
