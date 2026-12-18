/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.RegCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Tls
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Avoid0
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Avoid3
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Avoid4
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Alu
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Adrp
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


open DecRef (lsrX9Step lsrX9_val ubfxX10Step ubfxX10_val movX1Step movX1_val andX9Step)

theorem Ent.g1_9 (e : Ent) : (e.gAt 1)[9] = e.hi.setWidth 64 := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g10_0 (e : Ent) : (e.gAt 10)[0] = e.a := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp

theorem Ent.g11_0 (e : Ent) : (e.gAt 11)[0] = e.a := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp

theorem Ent.g13_0 (e : Ent) : (e.gAt 13)[0] = e.a := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp

theorem Ent.g14_9 (e : Ent) : (e.gAt 14)[9] = e.a >>> 26 := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp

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


theorem hM1 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 1 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 2 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := lsrW8Step I hI invF words Site hCL hS4 hP hClean hDraws 1 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 1 hInv hR hav_1 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [KitL1.gprVec_projRegs, lsrW8_val, hInv.gpr, e.g1_9]
  show _ = (e.gAt 1).setIfInBounds 8 ((e.hi >>> 24).setWidth 64)
  congr 2
  simp

theorem hM9 (e : Ent) (hok : e.Ok) (s0 s t : State) (hpc : s.regs._PC = e.pcAt 9)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 9 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 10 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hpc' : s.regs._PC = e.b + 0x12ecbc#64 := by
    have h9 : 9 < fastLen := by decide
    simp only [hpc, Ent.pcAt, h9, ↓reduceIte]
    rfl
  have hout := adrpX8At I hI invF words Site hCL hS4 hP hClean hDraws 9 rfl (fun u h => h)
    s t hR hcyc e.b hok.bAl hpc'
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 9 hInv hR hav_9 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [hInv.gpr]
  rfl

/-- **Trace step 10**. -/
theorem hM10 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 10 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 11 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := lsrX9Step I hI invF words Site hCL hS4 hP hClean hDraws 10 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 10 hInv hR hav_10 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [KitL1.gprVec_projRegs, lsrX9_val, hInv.gpr, e.g10_0]
  rfl

/-- **Trace step 11**. -/
theorem hM11 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 11 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 12 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := ubfxX10Step I hI invF words Site hCL hS4 hP hClean hDraws 11 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 11 hInv hR hav_11 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [KitL1.gprVec_projRegs, ubfxX10_val, hInv.gpr, e.g11_0]
  rfl

/-- **Trace step 13**. -/
theorem hM13 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 13 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 14 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := movX1Step I hI invF words Site hCL hS4 hP hClean hDraws 13 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 13 hInv hR hav_13 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [KitL1.gprVec_projRegs, movX1_val, hInv.gpr, e.g13_0]
  rfl

/-- **Trace step 14**. -/
theorem hM14 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 14 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 15 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := andX9Step I hI invF words Site hCL hS4 hP hClean hDraws 14 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 14 hInv hR hav_14 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [KitL1.gprVec_projRegs, IsaWitness.ModelIface.SailEq.zeroExtend_eq]
  show s.regs.gpr.setIfInBounds 9 (s.regs.gpr[9] &&& 0x3ffffffff8#64) = _
  rw [hInv.gpr, e.g14_9]
  rfl

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
