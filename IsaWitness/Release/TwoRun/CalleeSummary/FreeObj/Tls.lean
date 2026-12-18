/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.RegCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Tls
/-! Step 19 of the Local trace, `mrs x9, tpidr_el0` (as `Alloc.hM3`): `X9 := TPIDR_EL0 = e.tls`,
every other GPR, `SP_EL0` and the view kept. -/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open Alloc (invF mrsKeep)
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


omit hCL hP hClean hDraws in
theorem tls_frame (s t : State)
    (hR : Ready I hI (real := real) invF words Site 19 (seeReset s))
    (hc : UserCycle real invF s t) :
    Agree rebuildLocs (seeReset s).regs t.regs ∧
      t.regs.PSTATE.BTYPE = ArmFull.Register.BTypeNext.get (seeReset s).regs := by
  obtain ⟨c, acc, H, hcs, hWR, hRS, hf, _, hs, -⟩ := hR
  have hend := kit_hend_of (w := words 19) H hcs hWR hRS hc.1
  exact Step.mrsTpidr_frame I hI hS4 H (words 19) (by decide +kernel) 9#5 (by decide)
    (hs.1 _) hs.2 hc hf (by decide) (by decide) hend

/-- **Step 19**, `mrs x9, tpidr_el0`. -/
theorem hM19 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 19 s)
    (hc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 20 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have raw := (tls_frame I hI hS4 s t hR hc).1
  obtain ⟨_, _, _, B⟩ := start_of_ready I hI invF words Site 19 s hR
  obtain ⟨-, -, -, cfg⟩ := Alloc.Inv.hops B raw hc
  obtain ⟨c, acc, H, hcs, hWR, hRS, hf, hel, hs, -⟩ := hR
  have hend := kit_hend_of (w := words 19) H hcs hWR hRS hc.1
  obtain ⟨hp, hg, sx, ⟨f, dr, reach⟩, hm⟩ :=
    Step.mrsTpidr_gpr I hI hCL hS4 hP hClean hDraws H hc hel (words 19)
      hf (by decide +kernel) 9#5 (by decide) (hs.1 _) hs.2 hend
  obtain ⟨sp, tls, ro⟩ := mrsKeep I hI hS4 H (words 19) (by decide +kernel) 9#5 (by decide)
    (hs.1 _) hs.2 hc hf hend
  refine ⟨hp, Inv.next hok hInv B raw hc ?_ (sp.trans hInv.sp) tls ro (fun q _ _ => by
      rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm cfg q, Step.el0ReadByte_seeReset])
    (fun q hq => ?_)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  · rw [hg, hInv.tls]
    change s.regs.gpr.setIfInBounds 9 e.tls = _
    rw [hInv.gpr]; rfl
  · rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm cfg q, hInv.view q hq]
    rfl

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
