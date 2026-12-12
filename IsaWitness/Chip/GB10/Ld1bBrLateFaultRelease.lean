/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrLateFaultTransfer
import all IsaWitness.Chip.GB10.SveCntdTerminal
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

open IsaWitness.Std.Cycle IsaWitness.Std.Leak
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.Forms.Sve.Bytes
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Chip
namespace IsaWitness.Chip.GB10.Ld1bBrRegistry
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

public theorem late_fault_release :
    let m := 0x25#16
    let b := 2047#64
    Mask.anyActive m 8 = true ∧
    let s := start m b
    (decoder Empty).select query = some ld1bBrKey ∧ Ready ld1bBr s ∧ CycleExecReady s ∧
    ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
    (∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e query.word s) ∧
    ∀ (real : Type) [SailReal real], DecoderOutcome (__DecodeExecute (real := real) .__A64 query.word) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 query.word) s := by
  refine ⟨by decide +kernel, sparse_release 0x25#16 2047#64 ?_⟩
  intro _ u hr hm _ _ acc hq data init
  obtain ⟨t,ran,epi,btt,_⟩ := late_fault_transfer u hr hm acc hq data init
  exact ⟨cycleDecodeOutcome_of_taken ran epi, terminalUser ran rfl (by intro _; rw [ran]; exact btt)⟩

end IsaWitness.Chip.GB10.Ld1bBrRegistry
