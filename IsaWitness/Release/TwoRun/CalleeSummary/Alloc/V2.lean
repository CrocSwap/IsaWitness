/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Holds
/-!
# C2 at the v2 signer image `d69f2a75` (D2497 P1)

In the v2 image of record (`d69f2a75`, D2170), `lean_alloc_small_object_core` is at link address
`0x14e1bc` (07fea54d: `0x310cc8`). Its first 32 words (`codeLen` = 128 bytes, the whole warm path
and the generic path's first five words) are byte-identical to `Alloc.words` (objdump of
signer-v2.elf, D2497 step 1); word 32, the generic path's `bl lean_internal_panic_out_of_memory`,
differs (PC-relative) and is outside `codeLen`. Equal bytes are not equal callees: word 30
is the generic path's PC-relative `bl`, so equal bytes give the same OFFSET, whose target in v2
need not be the same function. The summary does not rely on it: the generic path (word 27 on)
is an exit of the warm trace before that call (`OpenGeneric`).

The summary is base-parametric (D2440) with a word-aligned base (`Ent.Ok.hb`), so the v2 function
loaded at base `lb` is `summary α (lb - shiftV2)`: its entry is `lb + 0x14e1bc`
(`summaryV2_entry`), and it holds at every `lb` (`holdsV2`). Nothing here asserts the image bytes:
the pre's `Inv … 0` asks for the code image at the entry (`Step.CodeImg`), so the contract applies
exactly where those 128 bytes are in place.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
set_option linter.unusedSectionVars false
set_option autoImplicit false



/-- The link entry of `lean_alloc_small_object_core` in the v2 image `d69f2a75`. -/
abbrev entryV2 : BitVec 64 := 0x14e1bc#64

/-- `entry - entryV2`: the base shift that moves the 07fea54d link entry onto the v2 one. -/
abbrev shiftV2 : BitVec 64 := 0x1c2b0c#64

/-- C2 for the v2 image loaded at base `lb`. -/
def summaryV2 (α : Type) (lb : BitVec 64) : Summary := summary α (lb - shiftV2)

/-- Its entry is the v2 link entry at `lb`. -/
theorem summaryV2_entry (α : Type) (lb : BitVec 64) : (summaryV2 α lb).entry = lb + entryV2 := by
  show lb - shiftV2 + entry = lb + entryV2
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1

section HM
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases →
        ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws


/-- **C2 at the v2 image** (`d69f2a75`), at every load base `lb`. -/
theorem holdsV2
    (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W) (α : Type) (lb : BitVec 64) :
    Holds I hI real invF (summaryV2 α lb) :=
  holds_any I hI hCL hS4 hP hClean hDraws α hcanon (lb - shiftV2)

end HM
end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
