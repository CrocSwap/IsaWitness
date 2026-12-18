/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.RegCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Flags
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid1
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid2
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid4
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid5
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Tls
/-!
# `Release.TwoRun.CalleeSummary.DecRef.HMFlag`: the Local trace's flag-setting steps (D2309 C3)

`hM6` (`cmp w8, #1`: `Z = 1`, so `b.eq` at 7 holds), `hM12` (`cmp w9, #0x3c`: `HI` false at 13),
`hM29` (`cmp x8, x9`: owner = TPIDR, `NE` false at 30), `hM35` (`subs w8, w9, #1`:
`W8 := used - 1`, `Z = 0`, carried to 37 by `Conds.eq36`).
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



/-- **Trace step 6** (`cmp w8, #1`, `W8 = 1`). -/
theorem hM6 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 6 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 7 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Push.cmpW8Step I hI invF words Site hCL hS4 hP hClean hDraws 6 rfl (fun u h => h)
    s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 6 hInv hR hav_6 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    ⟨fun _ => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
  · rw [Push.set31, hInv.gpr]; exact (e.stepG_6 (e.gAt 6)).symm
  · obtain ⟨-, -, ⟨-, hZ, -, -⟩, -⟩ := hout
    apply Push.eq_of_flags
    rw [hZ]
    apply Push.cmpW8_z
    show s.regs.gpr[8] = _
    rw [hInv.gpr, e.g6_8, hok.rc1]

/-- **Trace step 12** (`cmp w9, #0x3c`, `W9 = hi >>> 26 ≤ 0x3c`). -/
theorem hM12 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 12 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 13 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := cmpW9Step I hI invF words Site hCL hS4 hP hClean hDraws 12 rfl (fun u h => h)
    s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 12 hInv hR hav_12 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    ⟨fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
  · rw [Push.set31, hInv.gpr]; exact (e.stepG_12 (e.gAt 12)).symm
  · obtain ⟨-, -, ⟨-, hZ, hC, -⟩, -⟩ := hout
    apply hi_false_of_flags
    rw [hC, hZ]
    exact cmpW9_hi _ (e.hi >>> 26) (by show s.regs.gpr[9] = _; rw [hInv.gpr, e.g12_9]) hok.tag

/-- **Trace step 29** (`cmp x8, x9`, owner = `TPIDR_EL0`). -/
theorem hM29 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 29 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 30 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Push.cmpX8X9Step I hI invF words Site hCL hS4 hP hClean hDraws 29 rfl
    (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 29 hInv hR hav_29 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
  · rw [Push.set31, hInv.gpr]; exact (e.stepG_29 (e.gAt 29)).symm
  · obtain ⟨-, -, ⟨-, hZ, -, -⟩, -⟩ := hout
    apply ne_false_of_flags
    rw [hZ, KitL1.gprVec_projRegs, Push.cmpX8X9_flags, hInv.gpr, e.g29_8, e.g29_9, hok.owner]
    exact Push.subs_eq _

/-- **Trace step 35** (`subs w8, w9, #1`, `used ≥ 2`). -/
theorem hM35 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 35 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 36 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := subsW8Step I hI invF words Site hCL hS4 hP hClean hDraws 35 rfl (fun u h => h)
    s t hR hcyc
  have h9 : (projRegs s).gpr 9 = e.used.setWidth 64 := by
    show s.regs.gpr[9] = _
    rw [hInv.gpr, e.g35_9]
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 35 hInv hR hav_35 hcyc hout
    ?_ (by simp [Ent.spAt]) (fun _ => rfl)
    ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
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

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
