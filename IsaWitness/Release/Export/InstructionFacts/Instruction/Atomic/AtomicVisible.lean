/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.AtomicVisible
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Entry
public import IsaWitness.Release.Instruction.Atomic.Synthetic.ReadMap
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic
open IsaWitness.ModelIface
open ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Release.Instruction.Atomic IsaWitness.Release.Instruction.Atomic.Synthetic
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

export _root_.IsaWitness.Release.Instruction.Atomic (visible_after_taken)

open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)

theorem visibleByte :
    ∃ _ : ModelFacts.ForArch, Arch.S3Straddle.Facts ∧
      Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
      ∃ s t : State, TakenInv s { t with tags := s.tags } ∧ ReadDescDisjoint s ∧
        ∃ q, cfgAt t q = cfgAt s q ∧ ∃ b, el0ReadByte? t q = some b := by
  obtain ⟨s, hs, _, _, addr, heq⟩ := readablePage
  subst s
  have seen : el0ReadByte? st 0#64 = some 0#8 := by
    rw [el0ReadByte_of_pa hs addr (by decide), Synthetic.lookup,
      ite_eq_left ((in_ram _).mpr (by decide))]
    rfl
  suffices ∃ s : State, TakenInv s s ∧ ReadDescDisjoint s ∧ el0ReadByte? s 0#64 = some 0#8 by
    obtain ⟨u, hu, hd, h⟩ := this
    exact ⟨inferInstance, inferInstance, inferInstance, u, u, hu, hd, 0#64, rfl, 0#8, h⟩
  exact ⟨st, taken, hs, seen⟩

end IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic
