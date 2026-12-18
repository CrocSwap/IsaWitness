/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Card.Ordinary
public import IsaWitness.Release.Function.IsCanonical.Main.Prefix
public import IsaWitness.Release.Function.IsCanonical.SegB.Prefix
public import IsaWitness.Release.Function.IsCanonical.RC.Prefix
public import IsaWitness.Release.Function.IsCanonical.Tail.Prefix
public import IsaWitness.Release.Function.IsCanonical.Run
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false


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

open IsaWitness.Std.Translate


open Card IsaWitness.Std.UserView.Abi IsaWitness.Std.Cycle.Call
variable {R : MapRef} {imgs : List (VA × Nat × (Nat → BitVec 8))}
  {calls : List (VA × Σ σ : Type, CallContractW σ)}

namespace Main
theorem ordinaryRun (e : Ent) (hok : e.Ok)
    {Terminal : CardSt (real := real) R e.b imgs → Prop}
    (hi : (entry, codeLen, img) ∈ imgs)
    (s t : CardSt (real := real) R e.b imgs)
    (hpc : s.1.regs._PC = e.pcAt 0)
    (h0 : TInv I hI (real := real) invF words Site (MP e s.1) 0 s.1)
    (m : Nat) (hm : m ≤ 23)
    (r : RunS (StepWithCallsW cardStep cardProj Terminal calls) m s t) :
    RunG (UserCycle real invF) m s.1 t.1 := by
  refine plain ?_ r
  intro k hk v run
  have hp := (toBl I hI hCL hS4 hP hClean hDraws e hok
    s.1 hpc h0 k (by change k < 24; omega) v.1 run).1
  have code := v.2.2.2.2.2.1 (entry, codeLen, img) hi
  refine noCall v.1 e.pc0 (idx k) ?_ ?_ ?_ ?_ ?_ hp code
  all_goals unfold idx; split <;> omega

end Main

namespace SegB
theorem ordinaryRun (e : Ent) (hok : e.Ok)
    (ha : e.blk.toNat % 8 = 0) (hg : e.got.toNat % 8 = 0)
    {Terminal : CardSt (real := real) R e.b imgs → Prop}
    (hi : (entry, codeLen, img) ∈ imgs)
    (s t : CardSt (real := real) R e.b imgs)
    (hpc : s.1.regs._PC = e.pcAt 0)
    (h0 : TInv I hI (real := real) invF words Site (MP e s.1) 0 s.1)
    (m : Nat) (hm : m ≤ 9)
    (r : RunS (StepWithCallsW cardStep cardProj Terminal calls) m s t) :
    RunG (UserCycle real invF) m s.1 t.1 := by
  refine plain ?_ r
  intro k hk v run
  have hp := (toBl I hI hCL hS4 hP hClean hDraws e hok ha hg
    s.1 hpc h0 k (by change k < 10; omega) v.1 run).1
  have code := v.2.2.2.2.2.1 (entry, codeLen, img) hi
  refine noCall v.1 e.pc0 (26 + k) ?_ ?_ ?_ ?_ ?_ hp code
  all_goals omega

end SegB

namespace RC
theorem ordinaryRun (e : Ent) (hok : e.Ok)
    {Terminal : CardSt (real := real) R e.b imgs → Prop}
    (hi : (entry, codeLen, img) ∈ imgs)
    (s t : CardSt (real := real) R e.b imgs)
    (hpc : s.1.regs._PC = e.pcAt 0)
    (h0 : TInv I hI (real := real) invF words Site (MP e s.1) 0 s.1)
    (m : Nat) (hm : m ≤ 5)
    (r : RunS (StepWithCallsW cardStep cardProj Terminal calls) m s t) :
    RunG (UserCycle real invF) m s.1 t.1 := by
  refine plain ?_ r
  intro k hk v run
  have hp := (toBl I hI hCL hS4 hP hClean hDraws e hok
    s.1 hpc h0 k (by change k < 6; omega) v.1 run).1
  have code := v.2.2.2.2.2.1 (entry, codeLen, img) hi
  refine noCall v.1 e.pc0 (36 + k) ?_ ?_ ?_ ?_ ?_ hp code
  all_goals omega

end RC

namespace Tail
theorem ordinaryRun (e : Ent) (hok : e.Ok)
    {Terminal : CardSt (real := real) R e.b imgs → Prop}
    (hi : (entry, codeLen, img) ∈ imgs)
    (s t : CardSt (real := real) R e.b imgs)
    (hpc : s.1.regs._PC = e.pcAt 0)
    (h0 : TInv I hI (real := real) invF words Site (MP e s.1) 0 s.1)
    (m : Nat) (hm : m ≤ 8)
    (r : RunS (StepWithCallsW cardStep cardProj Terminal calls) m s t) :
    RunG (UserCycle real invF) m s.1 t.1 := by
  refine plain ?_ r
  intro k hk v run
  have hp := (toRet I hI hCL hS4 hP hClean hDraws e hok
    s.1 hpc h0 k (by change k < 8; omega) v.1 run).1
  rw [e.pcAt_lt (by change k < 8; omega)] at hp
  have code := v.2.2.2.2.2.1 (entry, codeLen, img) hi
  refine noCall v.1 e.pc0 (idx k) ?_ ?_ ?_ ?_ ?_ hp code
  all_goals unfold idx; split <;> omega

end Tail

variable (hcanon : ∀ f W, invF f = some W →
  (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
include hcanon
theorem ordinaryRun (e : Ent) (hok : e.Ok)
    (hro : e.RetOk)
    {Terminal : CardSt (real := real) R e.b imgs → Prop}
    (hi : (entry, codeLen, img) ∈ imgs)
    (s t : CardSt (real := real) R e.b imgs)
    (hpc : s.1.regs._PC = e.pcAt 0)
    (h0 : TInv I hI (real := real) invF words Site (MP e s.1) 0 s.1)
    (m : Nat) (hm : m ≤ 15)
    (r : RunS (StepWithCallsW cardStep cardProj Terminal calls) m s t) :
    RunG (UserCycle real invF) m s.1 t.1 := by
  refine plain ?_ r
  intro k hk v run
  have hp := (exitRun I hI hCL hS4 hP hClean hDraws hcanon e hok hro s.1 hpc h0).2.2
    k (by change k < 15; omega) v.1 run
  rw [e.pcAt_lt (by change k < 15; omega)] at hp
  have code := v.2.2.2.2.2.1 (entry, codeLen, img) hi
  refine noCall v.1 e.pc0 (k) ?_ ?_ ?_ ?_ ?_ hp code
  all_goals omega

end HM

end IsaWitness.Release.Function.IsCanonical
