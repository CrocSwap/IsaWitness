module
public import IsaWitness.Release.Interface.Card
public import IsaWitness.ModelIface.Core.Export.S1
public import IsaWitness.ModelIface.Arch.Export.C3
public import IsaWitness.Cycle.Export.S7
public import IsaWitness.ModelIface.Arch.Export.S6
public import IsaWitness.ModelIface.Arch.Export.S4
public import IsaWitness.ModelIface.Arch.Export.ArchFacts
public import IsaWitness.ModelIface.Step.Export.S5
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.Cycle.Export.S3
public import IsaWitness.Forms.Export
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.ModelIface.Decode.Export.S7c

/-! # Release.Signed (sink): the L1 card from the namespaces' exports

Assembles `L1Card` (signed CardAssemblyV2). S1 comes from `ModelIface.Core.Export.S1`. The fields
whose export is not in yet enter as hypotheses of `card_of_exports`: these are the open obligations
named in the land report. -/

@[expose] public section

namespace IsaWitness.Release
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.SummaryPhase0
set_option autoImplicit false

/-- S1 from the ModelIface export (28 signed theorems). -/
theorem s1Lattice : S1Lattice :=
  ⟨@IsaWitness.Export.S1.Summary.le_refl, @IsaWitness.Export.S1.Summary.le_trans,
    @IsaWitness.Export.S1.Summary.le_join_left,
    @IsaWitness.Export.S1.Summary.le_join_right,
    @IsaWitness.Export.S1.Summary.join_le, @IsaWitness.Export.S1.Summary.bot_le⟩

theorem s1Rules : S1Rules :=
  ⟨@IsaWitness.Export.S1.respects_iff_on, @IsaWitness.Export.S1.respects_mono,
    @IsaWitness.Export.S1.elChange_of_writes, @IsaWitness.Export.S1.respects_pure,
    @IsaWitness.Export.S1.respects_bind, @IsaWitness.Export.S1.respects_bind_join,
    @IsaWitness.Export.S1.respects_ite, @IsaWitness.Export.S1.respects_dite,
    @IsaWitness.Export.S1.respects_tryCatch, @IsaWitness.Export.S1.respects_readReg,
    @IsaWitness.Export.S1.respects_logEvent, @IsaWitness.Export.S1.respects_occLabel,
    @IsaWitness.Export.S1.respects_chooseAt, @IsaWitness.Export.S1.respects_choose,
    @IsaWitness.Export.S1.respects_memRead, @IsaWitness.Export.S1.respects_throwUser,
    @IsaWitness.Export.S1.respects_throwFail, @IsaWitness.Export.S1.respects_writeReg,
    @IsaWitness.Export.S1.respects_writeByte, @IsaWitness.Export.S1.respects_call,
    @IsaWitness.Export.S1.respects_closedCS⟩

theorem s1ProgRespects : S1ProgRespects := @IsaWitness.Export.S1.prog_respects

/-- Form-program quietness predicate used by `Forms.Export.Inventory` for S3 V2. -/
abbrev S3FormV : IsaWitness.Std.Prog → Prop :=
  (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm)

/-- Canonical S3 inventory from the 785/785 `Forms.Export.Inventory` table (D886/D898). -/
noncomputable def s3Canon
    [IsaWitness.Forms.Open @CensusEncQV2 S3FormV]
    [IsaWitness.Forms.Export.Inventory.MissingSysValid @CensusEncQV2 S3FormV] :
    InventoryWitnesses :=
  IsaWitness.Forms.Export.Inventory.canon
    (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := S3FormV)) rfl

/-- The L1 card from the exports; each remaining hypothesis is an open obligation
(no export yet). -/
theorem card_of_exports
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Open]
    [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryLivenessFetchKind.Open]
    [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped.Facts]
    [IsaWitness.Forms.Open @CensusEncQV2 S3FormV]
    [IsaWitness.Forms.Export.Inventory.MissingSysValid @CensusEncQV2 S3FormV]
    [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts s3Canon]
    (c1 : ArchFacts.IdRegMrsTrap) : L1Card :=
  let hTot := IsaWitness.Forms.Export.Inventory.canon_total
    (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := S3FormV)) rfl
  ⟨s1Lattice, s1Rules, s1ProgRespects,
    ⟨s3Canon, hTot, IsaWitness.Export.S3.witnessedRetry s3Canon hTot,
      IsaWitness.Export.S3.s3Classified s3Canon⟩,
    IsaWitness.Export.S4.s4_fetchInstr,
    (by haveI := IsaWitness.Export.S6.spePostFacts; exact IsaWitness.Export.S5.s5_endOfInstruction),
    IsaWitness.Export.S6.s6_exceptionEntry,
    IsaWitness.Export.S7.classifySound, IsaWitness.Export.S7.classifyComplete,
    IsaWitness.Export.S7.classifyDecodeAgrees, IsaWitness.Export.S7c.decoderCoverage, c1,
    IsaWitness.Export.C2.cfgAtControlLocal, IsaWitness.Export.C2.translationStable,
    IsaWitness.Export.C3.walkUpdateIsFlags, IsaWitness.Export.C3.updateBytesFrame,
    IsaWitness.Export.C3.cfgAtSharedWalkControls,
    IsaWitness.Export.C3.walkUpdatePreservesEl0Read⟩

end IsaWitness.Release
end
