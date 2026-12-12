/- SPDX-License-Identifier: Apache-2.0 -/
module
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

theorem gb10_cntb_decode_memory {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some cntbKey) (ready : Ready cntb s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (_inv : ExecInvW [] s s) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    z.mem = s.mem := by
  obtain ⟨active,_⟩ := sve_selected_word q cntb
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) sel ready
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  exact (gb10_cntb_stage_one_frame x s ready phase latch matched z ran).2.1
end IsaWitness.Chip.GB10
end
