/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.FetchReadySame
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedFetch
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun.FetchReadySame
open ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Release.TwoRun (FetchReady)
open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
open IsaWitness.Std.SveV1 (stepSupplier)
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] stepSupplier

export _root_.IsaWitness.Release.TwoRun.FetchReadySame
  (fetchReady_same_regs_mem)

theorem same : Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] =>
    IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts ∧
    ∃ (pubMem : Nat → Prop) (s t : State), FetchReady pubMem s ∧ t.regs = s.regs ∧ t.mem = s.mem :=
  ⟨inferInstance, inferInstance, inferInstance, (fun _ => True), st, st, pairedReady, rfl, rfl⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun.FetchReadySame
