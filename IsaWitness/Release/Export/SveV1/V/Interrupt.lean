/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.SveV1.C
public import IsaWitness.Chip.Export.SveV1.V.Entry
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.UserSvePoll
import IsaWitness.ModelIface.Step.Export.SveV1.C
import IsaWitness.ModelIface.Step.Export.S3Prefix
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model Cycle UserView Exception.SvcDecode
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
attribute [local instance] stepSupplier

/-- With a readable aligned word, absence of an observation implies preemption.
The GPR bank and user stack therefore survive the whole cycle. -/
theorem interruptGpr {real : Type} [SailReal real]
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (absent : cycleA64Word s = none) :
    final.regs.gpr = s.regs.gpr ∧ final.regs.SP_EL0 = s.regs.SP_EL0 := by
  obtain ⟨req, v, draw, poll | taken⟩ := matchedPoll H matched
  · have seen := observedOfPoll H draw poll aligned view
    rw [absent] at seen
    cases seen
  · have run := topLevelOfInterrupt (real := real) H.ready.cfg.debugOff draw taken
    rw [ok] at run
    cases run
    obtain ⟨_, _, _, _, _, _, _, _, receipt, _⟩ := pollReceipt H matched taken
    exact interruptBanks receipt

end IsaWitness.Std.SveV1
