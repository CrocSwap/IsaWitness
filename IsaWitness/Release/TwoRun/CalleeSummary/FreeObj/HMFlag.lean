/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.RegCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Tls
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Avoid0
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Avoid1
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Avoid2
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Avoid4
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Flags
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


open DecRef (ne_false_of_flags eq_false_of_flags subsW8Step subsW8_val subsW8_z)
namespace Ent
variable (e : Ent)
theorem g20_8 : (e.gAt 20)[8] = e.own := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g20_9 : (e.gAt 20)[9] = e.tls := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem g26_9 : (e.gAt 26)[9] = e.used.setWidth 64 := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds] <;> simp

theorem stepG_20 (g : Vector (BitVec 64) 31) : e.stepG 20 g = g := rfl

end Ent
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


theorem hM2 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 2 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 3 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := cmp247Step I hI invF words Site hCL hS4 hP hClean hDraws 2 rfl (fun u h => h)
    s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 2 hInv hR hav_2 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    ⟨fun _ => ?_, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
  · rw [Push.set31, hInv.gpr]; exact (e.stepG_2 (e.gAt 2)).symm
  · have hf := cmp247_flags (projRegs s) (e.hi >>> 24)
      (by show s.regs.gpr[8] = _; rw [hInv.gpr, e.g2_8]) hok.tag
    obtain ⟨-, -, ⟨hN, -, -, hV⟩, -⟩ := hout
    exact le_of_flags _ (hN.trans hf.1) (hV.trans hf.2)

theorem hM4 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 4 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 5 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := cmp245Step I hI invF words Site hCL hS4 hP hClean hDraws 4 rfl (fun u h => h)
    s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 4 hInv hR hav_4 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    ⟨fun h => absurd h (by decide), fun _ => ?_,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
  · rw [Push.set31, hInv.gpr]; exact (e.stepG_4 (e.gAt 4)).symm
  · have hf := cmp245_flags (projRegs s) (e.hi >>> 24)
      (by show s.regs.gpr[8] = _; rw [hInv.gpr, e.g4_8]) hok.tag
    obtain ⟨-, -, ⟨-, hZ, -, -⟩, -⟩ := hout
    exact eq_false_of_flags _ (hZ.trans hf)

theorem hM6 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 6 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 7 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := cmp246Step I hI invF words Site hCL hS4 hP hClean hDraws 6 rfl (fun u h => h)
    s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 6 hInv hR hav_6 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ?_, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
  · rw [Push.set31, hInv.gpr]; exact (e.stepG_6 (e.gAt 6)).symm
  · have hf := cmp246_flags (projRegs s) (e.hi >>> 24)
      (by show s.regs.gpr[8] = _; rw [hInv.gpr, e.g6_8]) hok.tag
    obtain ⟨-, -, ⟨-, hZ, -, -⟩, -⟩ := hout
    exact ne_true_of_flags _ (hZ.trans hf)

/-- **Trace step 20** (`cmp x8, x9`, owner = `TPIDR_EL0`). -/
theorem hM20 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 20 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 21 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Push.cmpX8X9Step I hI invF words Site hCL hS4 hP hClean hDraws 20 rfl
    (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 20 hInv hR hav_20 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
  · rw [Push.set31, hInv.gpr]; exact (e.stepG_20 (e.gAt 20)).symm
  · obtain ⟨-, -, ⟨-, hZ, -, -⟩, -⟩ := hout
    apply ne_false_of_flags
    rw [hZ, KitL1.gprVec_projRegs, Push.cmpX8X9_flags, hInv.gpr, e.g20_8, e.g20_9, hok.owner]
    exact Push.subs_eq _

/-- **Trace step 26** (`subs w8, w9, #1`, `used ≥ 2`). -/
theorem hM26 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 26 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 27 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := subsW8Step I hI invF words Site hCL hS4 hP hClean hDraws 26 rfl (fun u h => h)
    s t hR hcyc
  have h9 : (projRegs s).gpr 9 = e.used.setWidth 64 := by
    show s.regs.gpr[9] = _
    rw [hInv.gpr, e.g26_9]
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 26 hInv hR hav_26 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ?_, fun h => absurd h (by decide)⟩⟩
  · rw [subsW8_val, h9, hInv.gpr]
    have hw : (e.used.setWidth 64).setWidth 32 = e.used := by simp
    rw [hw]
    rfl
  · obtain ⟨-, -, ⟨-, hZ, -, -⟩, -⟩ := hout
    apply eq_false_of_flags
    rw [hZ]
    apply subsW8_z
    rw [h9]
    simpa using hok.used2

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
