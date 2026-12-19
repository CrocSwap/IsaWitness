/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserFormGap
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal

namespace IsaWitness.Release.Export.UserCensus
set_option autoImplicit false
public section

variable {canon inv : InventoryWitnesses} {s sF sX r : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
  {w : BitVec 32} {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
  {real : Type} [SailReal real]

theorem censusWriteFp [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    (d : DecodedForm inv) (H : S3HypFullG canon inv s c acc) :
    WriteFpOK (censusWritesFp d.witness) ∧ (censusWritesFp d.witness).Pairwise Exception.Disj := by
  have cen := hF.census_enc_v2 inv s c acc H _ _ d.inInv
  exact ⟨cen.1.2.2, cen.1.2.2.2.1⟩

theorem censusWriteGap [SailReal.Laws real] [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    [IsaWitness.ModelIface.ModelFacts.ForArch] [RestoreAlg.Facts] [RestoreCompose.Facts]
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF sX drawn w)
    (form : ExecForm real inv w sX r d cs) :
    WriteFpOK (censusWritesFp d.witness) ∧
    (censusWritesFp d.witness).Pairwise Exception.Disj ∧
    GapCtx canon (censusWritesFp d.witness) sX ∧ ExecInvP (censusWritesFp d.witness) sX r :=
  ⟨(censusWriteFp d H).1, (censusWriteFp d H).2,
    IsaWitness.Cycle.Proof.User.Effects.formGapCtx H reach form⟩

end
end IsaWitness.Release.Export.UserCensus
