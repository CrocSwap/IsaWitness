module
public import IsaWitness.Release.Interface.Card
public import IsaWitness.ModelIface.Core.Export.S1
public import IsaWitness.ModelIface.Arch.Export.C3
public import IsaWitness.Cycle.Export.S7
public import IsaWitness.ModelIface.Arch.Export.S6
public import IsaWitness.ModelIface.Arch.Export.S4
public import IsaWitness.ModelIface.Step.Export.S5
public import IsaWitness.ModelIface.Core.Export.ModelFacts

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

/-- The L1 card from the exports; each remaining hypothesis is an open obligation
(no export yet). -/
theorem card_of_exports
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntrySecurityState.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.S6Frames.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part0]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.EntryAbortRoute.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryLiveness.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryReportRuns.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortTarget.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.TranslateFault.Facts]
    [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames.Facts]
    [IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts]
    [IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped.Facts]
    (s3 : S3CardV2 @LandScopeQ357S)
    (s7c : s7_decoder_coverage_stmt)
    (c1 : ArchFacts.IdRegMrsTrap) (c2a : ArchFacts.CfgAtControlLocal)
    (c2b : ArchFacts.TranslationStable)
    (c3d : ArchFacts.WalkUpdatePreservesEl0Read) : L1Card :=
  ⟨s1Lattice, s1Rules, s1ProgRespects, s3, IsaWitness.Export.S4.s4_fetchInstr,
    (by haveI := IsaWitness.Export.S6.spePostFacts; exact IsaWitness.Export.S5.s5_endOfInstruction),
    IsaWitness.Export.S6.s6_exceptionEntry,
    IsaWitness.Export.S7.classifySound, IsaWitness.Export.S7.classifyComplete,
    IsaWitness.Export.S7.classifyDecodeAgrees, s7c, c1, c2a, c2b,
    IsaWitness.Export.C3.walkUpdateIsFlags, IsaWitness.Export.C3.updateBytesFrame,
    IsaWitness.Export.C3.cfgAtSharedWalkControls, c3d⟩

end IsaWitness.Release
end
