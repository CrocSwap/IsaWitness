/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.Forms.Sve.Cntb.FinishDefs
public import IsaWitness.Chip.GB10.CntbStageOneFrame
public import IsaWitness.Chip.GB10.SveSelectedWord
import IsaWitness.Std.Forms.Sve.Cntb.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve.Cntb RegistryV2 RegistryV2.Sve Cycle Cycle.Proof
set_option autoImplicit false

theorem gb10_cntb_pattern_value {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some cntbKey) (ready : Ready cntb s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (_inv : ExecInvW [] s s) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    ∃ x : Fields, encode x = q.word ∧
      let value := countValue x.imm4 x.pattern s.regs
      z.regs = Forms.AddSubShift.writeX64 x.rd value (Register.SEE.set cntb.seeIndex s.regs) ∧
      (x.rd.toNat = 31 → z.regs.gpr = s.regs.gpr) ∧
      ∀ h : x.rd.toNat < 31, z.regs.gpr[x.rd.toNat]'h = value := by
  obtain ⟨active,_⟩ := sve_selected_word q cntb
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) sel ready
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  have frame := (gb10_cntb_stage_one_frame x s ready phase latch matched z ran).1
  refine ⟨x,eq,frame,?_,?_⟩
  · intro zero
    rw [frame,Forms.AddSubShift.writeX64,ite_eq_left zero]
    rfl
  · intro h
    rw [frame]
    simp [Forms.AddSubShift.writeX64, Nat.ne_of_lt h]
end IsaWitness.Chip.GB10
end
