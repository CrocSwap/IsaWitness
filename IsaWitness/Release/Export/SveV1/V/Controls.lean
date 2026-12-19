/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.SveV1.V.Prefix
public import IsaWitness.Release.Export.SveV1.V.Trap
public import IsaWitness.ModelIface.Step.Export.SveV1.V.End
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.C2
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.NoUserFrames

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model Cycle Cycle.Proof UserView
set_option autoImplicit false
attribute [local instance] stepSupplier

theorem fetchView
    {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w) :
    x.regs.PSTATE = s.regs.PSTATE ∧ x.regs._PC = s.regs._PC ∧
    x.regs.gpr = s.regs.gpr ∧ x.regs.SP_EL0 = s.regs.SP_EL0 ∧
    x.regs._Z = s.regs._Z ∧ x.regs._P = s.regs._P ∧ x.regs._FFR = s.regs._FFR ∧
    SimdLength.lengthAt x.regs = SimdLength.lengthAt s.regs ∧
    projRegsSve x = projRegsSve s :=
  prefixView IsaWitness.Export.S4.s4_fetchInstr H reach

open Exception in
theorem abortUserControls {s f x z final : State} {c : Translate.Cfg}
    {acc a : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {see : Int} {va : BitVec 64}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (trace : SveAbortTrace va a (Register.SEE.set see x.regs) z)
    (idle : Register.SPESampleInFlight.get z.regs = false)
    (done : userEnd z = .ok () final) :
    let el := final.regs.PSTATE.EL
    let saved := final.regs.bank_BitVec_64 (spsrOf el)
    (el = EL1 ∨ el = EL2) ∧ final.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
    saved.extractLsb' 31 1 = s.regs.PSTATE.N ∧ saved.extractLsb' 30 1 = s.regs.PSTATE.Z ∧
    saved.extractLsb' 29 1 = s.regs.PSTATE.C ∧ saved.extractLsb' 28 1 = s.regs.PSTATE.V := by
  obtain ⟨ps, pc, _⟩ := fetchView H reach
  obtain ⟨levels, before, rec, same, q, d, reads, saved, status, _⟩ := abortEntry trace
  have pre : before.regs.PSTATE = s.regs.PSTATE := by rw [same]; exact ps
  have flags := IsaWitness.ModelIface.Arch.UserEntryFlags.Facts.entrySpsrNzcv
    before q.psr q rec d (by rw [pre]; exact H.ready.aarch64) reads.1 rfl
  rw [pre] at flags
  obtain ⟨bank, level, _⟩ := endControls idle done
  dsimp only
  rw [bank, level, status]
  exact ⟨levels, saved.trans pc, flags⟩

end IsaWitness.Std.SveV1
