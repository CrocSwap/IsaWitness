module
public import IsaWitness.Release.Export.SvebBtypeEndDefs
public import IsaWitness.Release.Export.CensusSteps
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrameSplitPL
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorOrder
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorQuiet
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ReturnsOfNil
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.FetchReadAgree
public import IsaWitness.Cycle.Export.S3SeeRetryInv
public import IsaWitness.Cycle.Export.UserSysCacheM11
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Cycle.Interface.UserRoutes
public import IsaWitness.Forms.Export.CallArgs
public import IsaWitness.Forms.Export.InstructionData.Api
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Forms.Export.ViewQuiet
public import IsaWitness.ModelIface.Arch.Export.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Core.Export.MemCallAcc
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.CycleKeepsUserSplitPT
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Export.InstructionFacts.MissingSysStep
public import IsaWitness.Release.Export.S3RebuildCfgDefs
public import IsaWitness.Release.Export.S3RebuildDefs
public import IsaWitness.Release.Export.UserSveMatched
public import IsaWitness.Release.Export.WordScope357
public import IsaWitness.Release.Interface.InstructionBytes
public import IsaWitness.UserView.Interface.AbiImage
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.ModelIface.Step.Export.InstructionData.Shims
public import IsaWitness.ModelIface.Step.Interface.Ready

/-!
# The next cycle's `PSTATE.BTYPE` (card v2, BTI sites)

`EndOfInstructionPost.btypeUpdate` sets `BTYPE` to `BTypeNext` at the end of every non-ERET word.
A word whose program avoids `btLocs` (`BTypeNext`, `__ThisInstr`) leaves `BTypeNext` as at the
cycle start (the prefix does not write it), so the next cycle's `BTYPE` is the start's
`BTypeNext` (`btype_end_splitPL`; at a rebuild `Start`: `next_btype`). With `btypeNextZero` of the
previous cycle end this gives `BTYPE = 0`, hence no BTI fault (`SvebSiteMem.site_bti`).
-/

@[expose] public section
open IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.CycleKeepsUserSplitPLWitness
open IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.ExcCallOk
open IsaWitness.Release.Export.S3Rebuild.Start
open IsaWitness.Release.Export.S3RebuildCfg
namespace IsaWitness.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CycleKeepsUserOk IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.S3Rebuild
set_option autoImplicit false

section Frame
variable {canon : InventoryWitnesses} [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [lr : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [hD : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

end Frame

section Start
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}

end Start

/-! ### The per-word obligation over any list (generalizes `formAvoidsOkPL_rebuild_of_check`) -/

theorem form_mem_filter {w : BitVec 32}
    {d : DecodedForm IsaWitness.Release.Export.FormInventory.fullInventory}
    (hd : classify IsaWitness.Release.Export.FormInventory.fullInventory w = some d ∨
      ∃ see, classifyAbove IsaWitness.Release.Export.FormInventory.fullInventory see w = some d) :
    d.form ∈ allForms.filter (matchesForm · w) := by
  rcases hd with hd | ⟨see, hd⟩
  · have h := IsaWitness.Cycle.Proof.User.classify_form hd
    exact List.mem_filter.2 ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  · have h := IsaWitness.Cycle.Proof.User.classifyAbove_form hd
    have hm := List.find?_some h
    simp only [Bool.and_eq_true] at hm
    exact List.mem_filter.2 ⟨List.mem_of_find?_eq_some h, hm.2⟩

/-- `formAvoidsOkPL_rebuild_of_check` over any list `ls`. -/
theorem formAvoidsOkPL_of_checkL {ls : List Loc} {w : BitVec 32} (hw : writesOkL ls w = true)
    (hcalls : ∀ d : DecodedForm IsaWitness.Release.Export.FormInventory.fullInventory,
      (classify IsaWitness.Release.Export.FormInventory.fullInventory w = some d ∨
        ∃ see, classifyAbove IsaWitness.Release.Export.FormInventory.fullInventory see w = some d) →
      ∀ k ∈ d.witness.effects.calls, ∃ ws, (CallFrames k ws ∨ CallOkUnder @scallPT userPcall k ws)
        ∧ ∀ y ∈ ws, ∀ l ∈ ls, y.overlaps l = false) :
    FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.FormInventory.fullInventory ls w := by
  intro d hd
  have hc := List.all_eq_true.1 hw d.form (form_mem_filter hd)
  rw [d.inInv] at hc
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  refine ⟨fun cs hcs real _ _ x => ?_, hcalls d hd⟩
  refine IsaWitness.Cycle.Proof.S3V2.CensusFp.ProgSetsSat.imp' ?_
    (IsaWitness.Cycle.Proof.S3V2.CensusFp.ProgSetsSat.and
      (IsaWitness.Cycle.Proof.S3V2.CensusFp.progSetsSat_of_writes
        (d.witness.effects.writes_ok cs hcs real x))
      (IsaWitness.Release.Export.CycleKeepsUserSplitPLWitness.census_steps d.inInv real cs hcs x))
  rintro _ fp ⟨hw, hcen⟩ y hy l hl
  rcases hc y (hw y hy) l hl with e | e
  · subst e; exact IsaWitness.Release.Export.CycleKeepsUserSplitPLWitness.census_EL hcen y hy
  · exact e

section StartS3
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}

end StartS3

end IsaWitness.Release.Export.SvebM1b
