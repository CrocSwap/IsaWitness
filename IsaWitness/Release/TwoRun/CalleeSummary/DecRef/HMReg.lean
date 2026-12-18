/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.RegCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Val
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid0
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid1
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid2
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid3
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid6
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Adrp
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Tls
/-!
# `Release.TwoRun.CalleeSummary.DecRef.HMReg`: the Local trace's plain register steps (D2309 C3)

`hM4` (`mov x29, sp`), `hM8` (`mov x19, xzr`), `hM9` (`movz w21`), `hM11` (`lsr w9`),
`hM14` (`lsr x8`), `hM15`
(`and x22`), `hM18` (`adrp x8`, at the load base: takes the step's PC), `hM19` (`lsr x9, x0`),
`hM20` (`ubfx x10`), `hM22` (`mov x1, x0`), `hM23` (`and x9`), `hM39` (`mov x0, x19`): each from
its `Alu*` step lemma through `hM_reg`, the value against `Ent.gAt` (`Val`).
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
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



/-- **Trace step 4**. -/
theorem hM4 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 4 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 5 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Push.movX29Step I hI invF words Site hCL hS4 hP hClean hDraws 4 rfl (fun u h => h)
    s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 4 hInv hR hav_4 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [Push.movX29_val, hInv.gpr]
  show _ = (e.gAt 4).setIfInBounds 29 (e.sp - 64#64)
  congr 1
  exact hInv.sp

/-- **Trace step 8**. -/
theorem hM8 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 8 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 9 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := movX19ZStep I hI invF words Site hCL hS4 hP hClean hDraws 8 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 8 hInv hR hav_8 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [KitL1.gprVec_projRegs, movX19Z_val, hInv.gpr]
  rfl

/-- **Trace step 9**. -/
theorem hM9 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 9 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 10 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := movzW21Step I hI invF words Site hCL hS4 hP hClean hDraws 9 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 9 hInv hR hav_9 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [KitL1.gprVec_projRegs, movzW21_val, hInv.gpr]
  rfl

/-- **Trace step 11**. -/
theorem hM11 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 11 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 12 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := lsrW9Step I hI invF words Site hCL hS4 hP hClean hDraws 11 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 11 hInv hR hav_11 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [KitL1.gprVec_projRegs, lsrW9_val, hInv.gpr, e.g11_8]
  show _ = (e.gAt 11).setIfInBounds 9 ((e.hi >>> 26).setWidth 64)
  congr 2
  simp

/-- **Trace step 14**. -/
theorem hM14 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 14 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 15 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := lsrX8Step I hI invF words Site hCL hS4 hP hClean hDraws 14 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 14 hInv hR hav_14 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [KitL1.gprVec_projRegs, lsrX8_val, hInv.gpr, e.g14_8]
  rfl

/-- **Trace step 15**. -/
theorem hM15 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 15 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 16 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := andX22Step I hI invF words Site hCL hS4 hP hClean hDraws 15 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 15 hInv hR hav_15 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [KitL1.gprVec_projRegs, IsaWitness.ModelIface.SailEq.zeroExtend_eq]
  show s.regs.gpr.setIfInBounds 22 (s.regs.gpr[8] &&& 0x7f8#64) = _
  rw [hInv.gpr, e.g15_8]
  rfl

/-- **Trace step 19**. -/
theorem hM19 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 19 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 20 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := lsrX9Step I hI invF words Site hCL hS4 hP hClean hDraws 19 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 19 hInv hR hav_19 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [KitL1.gprVec_projRegs, lsrX9_val, hInv.gpr, e.g19_0]
  rfl

/-- **Trace step 20**. -/
theorem hM20 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 20 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 21 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := ubfxX10Step I hI invF words Site hCL hS4 hP hClean hDraws 20 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 20 hInv hR hav_20 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [KitL1.gprVec_projRegs, ubfxX10_val, hInv.gpr, e.g20_0]
  rfl

/-- **Trace step 22**. -/
theorem hM22 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 22 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 23 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := movX1Step I hI invF words Site hCL hS4 hP hClean hDraws 22 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 22 hInv hR hav_22 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [KitL1.gprVec_projRegs, movX1_val, hInv.gpr, e.g22_0]
  rfl

/-- **Trace step 23**. -/
theorem hM23 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 23 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 24 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := andX9Step I hI invF words Site hCL hS4 hP hClean hDraws 23 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 23 hInv hR hav_23 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [KitL1.gprVec_projRegs, IsaWitness.ModelIface.SailEq.zeroExtend_eq]
  show s.regs.gpr.setIfInBounds 9 (s.regs.gpr[9] &&& 0x3ffffffff8#64) = _
  rw [hInv.gpr, e.g23_9]
  rfl

/-- **Trace step 39**. -/
theorem hM39 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 39 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 40 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := movX0Step I hI invF words Site hCL hS4 hP hClean hDraws 39 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 39 hInv hR hav_39 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [KitL1.gprVec_projRegs, movX0_val, hInv.gpr, e.g39_19]
  rfl

/-- **Trace step 18** (`adrp x8`): `X8 := b + 0x473000` from the step's PC `b + mfEntry`. -/
theorem hM18 (e : Ent) (hok : e.Ok) (s0 s t : State) (hpc : s.regs._PC = e.pcAt 18)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 18 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 19 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hpc' : s.regs._PC = e.b + 0x2f17c8#64 := by
    have h18 : 18 < fastLen := by decide
    simp only [hpc, Ent.pcAt, h18, ↓reduceIte]
    rw [BitVec.add_assoc]
    rfl
  have hout := Step.adrpX8At I hI invF words Site hCL hS4 hP hClean hDraws 18 rfl (fun u h => h)
    s t hR hcyc e.b hok.bAl hpc'
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 18 hInv hR hav_18 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [hInv.gpr]
  rfl

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
