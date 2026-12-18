/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Tail.Compare
public import IsaWitness.Release.Function.IsCanonical.Tail.Select
public import IsaWitness.Release.Function.IsCanonical.Tail.Pairs
public import IsaWitness.Release.Function.IsCanonical.Tail.Branch
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical.Tail
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false


theorem Ent.pcAt_lt (e : Ent) {k : Nat} (hk : k < lenT) :
    e.pcAt k = e.pc0 + BitVec.ofNat 64 (4 * idx k) := by
  simp only [Ent.pcAt, hk, ↓reduceIte]

theorem Ent.inc (e : Ent) {k : Nat} (hk : k + 1 < lenT) (hn : k ≠ 0) :
    e.pcAt k + 4#64 = e.pcAt (k + 1) := by
  rw [e.pcAt_lt (by omega), e.pcAt_lt hk, BitVec.add_assoc]
  congr 1
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]
  congr 1
  simp only [idx, hn, Nat.succ_ne_zero, ↓reduceIte]
  omega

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
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

theorem hMall (e : Ent) (hok : e.Ok) (s0 : State) (k : Nat) (s t : State)
    (hk : k + 1 < lenT) (hpc : s.regs._PC = e.pcAt k)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) k s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.pcAt (k + 1) ∧ Inv e s0 (k + 1) t := by
  match k, hk with
  | 0, _ => exact hM0 I hI hCL hS4 hP hClean hDraws e hok s0 s t hpc hT hcyc
  | 1, _ =>
    obtain ⟨h1, h2⟩ := hM1 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.inc (by decide) (by decide), h2⟩
  | 2, _ =>
    obtain ⟨h1, h2⟩ := hM2 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.inc (by decide) (by decide), h2⟩
  | 3, _ =>
    obtain ⟨h1, h2⟩ := hM3 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.inc (by decide) (by decide), h2⟩
  | 4, _ =>
    obtain ⟨h1, h2⟩ := hM4 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.inc (by decide) (by decide), h2⟩
  | 5, _ =>
    obtain ⟨h1, h2⟩ := hM5 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.inc (by decide) (by decide), h2⟩
  | 6, _ =>
    obtain ⟨h1, h2⟩ := hM6 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.inc (by decide) (by decide), h2⟩
  | k + 7, hk => simp only [lenT] at hk; omega

end HM
end IsaWitness.Release.Function.IsCanonical.Tail
