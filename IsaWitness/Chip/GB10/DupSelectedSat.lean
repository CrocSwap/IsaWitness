/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.DupSelectedRelease
public import IsaWitness.Chip.GB10.SveSelectionWitness
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Dup IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

public theorem dup_selected_sat :
    ∃ (q : Query) (s : State), (decoder Empty).select q = some dupKey ∧
      Ready dup s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
      (∃ e, lookup inventory dupKey = some e ∧ WordResult e q.word s) ∧
      ∀ (real : Type) [SailReal real], DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
        CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  let row : Pattern model := ⟨dupKey,dup⟩
  have mem : row ∈ patterns := by simp [patterns,row]
  have active : row.active 0x05203800#32 (-1) := ⟨of_decide_eq_true rfl,by
    change 0x05203800#32 &&& dup.mask = dup.value
    decide +kernel⟩
  let q : Query := ⟨0x05203800#32,-1,row,mem,active⟩
  obtain ⟨s,r,phase,enc,mt⟩ := sve_selection_witness dup (by decide +kernel) rfl
  have sel : (decoder Empty).select q = some dupKey :=
    pattern_first masks_separated mem active
  have res := sve_selected_word q dup mem sel r
  exact ⟨_,s,sel,r,phase,enc,mt,res.2,fun real _ =>
    (gb10_dup_selected_release (real := real) q s sel r phase enc mt).2.2⟩

end IsaWitness.Chip.GB10
