/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.MrsKeep
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.TraceNext
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Bytes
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


open IsaWitness.Release
abbrev invF : InventoryWitnesses := IsaWitness.Release.Export.L6Retry.fullInventory

theorem raw_of {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hcyc : UserCycle real inv s t) : Agree rebuildLocs (seeReset s).regs t.regs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.L6Retry.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.L6Retry.fullInstance rfl
  exact rebuild_agree IsaWitness.Export.S4.s4_fetchInstr B.H B.hcs B.hWR B.hRS
    (runScopePT B.H B.hRS) (retryScopePT B.H B.hRT) B.hfetch hav B.hK B.hP hcyc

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

omit hCL hP hClean hDraws in
theorem tls_frame (s t : State)
    (hR : Ready I hI (real := real) invF words Site 3 (seeReset s))
    (hc : UserCycle real invF s t) :
    Agree rebuildLocs (seeReset s).regs t.regs ∧
      t.regs.PSTATE.BTYPE = ArmFull.Register.BTypeNext.get (seeReset s).regs := by
  obtain ⟨c, acc, H, hcs, hWR, hRS, hf, _, hs, -⟩ := hR
  have hend := kit_hend_of (w := words 3) H hcs hWR hRS hc.1
  exact Step.mrsTpidr_frame I hI hS4 H (words 3) (by decide +kernel) 8#5 (by decide)
    (hs.1 _) hs.2 hc hf (by decide) (by decide) hend

theorem hM3 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 3 s)
    (hc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 4 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have raw := (tls_frame I hI hS4 s t hR hc).1
  obtain ⟨_, _, _, B⟩ := start_of_ready I hI invF words Site 3 s hR
  obtain ⟨-, -, -, cfg⟩ := Inv.hops B raw hc
  obtain ⟨c, acc, H, hcs, hWR, hRS, hf, hel, hs, -⟩ := hR
  have hend := kit_hend_of (w := words 3) H hcs hWR hRS hc.1
  obtain ⟨hp, hg, sx, ⟨f, dr, reach⟩, hm⟩ :=
    Step.mrsTpidr_gpr I hI hCL hS4 hP hClean hDraws H hc hel (words 3)
      hf (by decide +kernel) 8#5 (by decide) (hs.1 _) hs.2 hend
  obtain ⟨sp, tls, ro⟩ := mrsKeep I hI hS4 H (words 3) (by decide +kernel) 8#5 (by decide)
    (hs.1 _) hs.2 hc hf hend
  refine ⟨hp, Inv.next hok hInv B raw hc ?_ (sp.trans hInv.sp) tls ro (fun q hq => ?_)
    (fun q _ _ => by
      rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm cfg q, Step.el0ReadByte_seeReset])⟩
  · rw [hg, hInv.tls]
    change s.regs.gpr.setIfInBounds 8 e.tls = _
    rw [hInv.gpr]; rfl
  · rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm cfg q, hInv.view q hq]
    rfl

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
