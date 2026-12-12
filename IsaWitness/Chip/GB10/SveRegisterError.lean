/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.WhileloHandlerError
public import IsaWitness.Chip.GB10.CntbHandlerError
public import IsaWitness.Chip.GB10.DupHandlerError
public import IsaWitness.Chip.GB10.PtrueHandlerError

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

open Cycle Cycle.Proof
theorem gb10_sve_register_error {real : Type} [SailReal real] (q : Query) (s : State)
    (reg : ∃ p ∈ ([⟨whileloKey,whilelo⟩, ⟨cntbKey,cntb⟩, ⟨dupKey,dup⟩, ⟨ptrueKey,ptrue⟩] :
      List (Pattern model)), p.active q.word q.floor ∧ Ready p.descriptor s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (inv : ExecInvW [] s s) (ex : exception) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z)
    (nt : IsExceptionTaken ex ≠ true) : ex = .Error_Undefined () := by
  obtain ⟨p, mem, active, ready⟩ := reg
  have all : p ∈ patterns := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp only [patterns, List.mem_cons, true_or, or_true]
  have sel : (decoder Empty).select q = some p.key := pattern_first masks_separated all active
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact gb10_whilelo_handler_error (real := real) q s sel ready phase latch matched inv ex z ran nt
  · exact gb10_cntb_handler_error (real := real) q s sel ready phase latch matched inv ex z ran nt
  · exact gb10_dup_handler_error (real := real) q s sel ready phase latch matched inv ex z ran nt
  · exact gb10_ptrue_handler_error (real := real) q s sel ready phase latch matched inv ex z ran nt

end IsaWitness.Chip.GB10
end
