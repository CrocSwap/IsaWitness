/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.MemCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Branch
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Avoid4
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open Alloc (invF raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false



theorem Ent.viewAt_succ (e : Ent) (k : Nat) : e.viewAt (k + 1) = e.stepV k (e.viewAt k) := rfl

theorem Ent.stepG_24 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 24 g = g := rfl
theorem Ent.stepG_25 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 25 g = g := rfl
theorem Ent.stepG_27 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 27 g = g := rfl
theorem Ent.stepV_24 (e : Ent) (W : BitVec 64 → Option (BitVec 8)) :
    e.stepV 24 W = Push.Ent.wr W (e.pg + 24#64) 8 (Push.Ent.le e.a) := rfl
theorem Ent.stepV_25 (e : Ent) (W : BitVec 64 → Option (BitVec 8)) :
    e.stepV 25 W = Push.Ent.wr W e.a 8 (Push.Ent.le e.head) := rfl
theorem Ent.stepV_27 (e : Ent) (W : BitVec 64 → Option (BitVec 8)) :
    e.stepV 27 W = Push.Ent.wr W (e.pg + 16#64) 4 (Push.Ent.le (e.used - 1#32)) := rfl

theorem Ent.g24_0 (e : Ent) : (e.gAt 24)[0] = e.pg := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g24_1 (e : Ent) : (e.gAt 24)[1] = e.a := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g25_1 (e : Ent) : (e.gAt 25)[1] = e.a := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g25_8 (e : Ent) : (e.gAt 25)[8] = e.head := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g27_0 (e : Ent) : (e.gAt 27)[0] = e.pg := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g27_8 (e : Ent) : (e.gAt 27)[8] = (e.used - 1#32).setWidth 64 := by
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
/-- **Trace step 24** (`str x1, [x0, #24]`): `[pg + 24] := a`. -/
theorem hM24 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 24 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 25 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := Push.cases_str
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  refine hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 24 hInv hR hav_24 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc x24
    enc_24 64 0#5 1#5 24#64 prog_24 (fun u h => h) (e.pg + 24#64)
    (Push.Ent.le e.a) ?_ (by rw [db]; simp [Ent.stores]) (by rw [db]; decide)
    ?_ ((e.gAt_succ 24).trans (e.stepG_24 _)) (by simp [Ent.spAt])
    (fun q => by rw [db, e.viewAt_succ, e.stepV_24])
    (fun _ => Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · show s.regs.gpr[0] + 24#64 = _
    rw [hInv.gpr, e.g24_0]
  · intro j hj
    have hv := e.g24_1
    rw [← hInv.gpr] at hv
    simp [IsaWitness.Forms.Impl.LdstKit.storeData]
    rw [hv]
    rfl

/-- **Trace step 25** (`str x8, [x1]`): `[a] := head`. -/
theorem hM25 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 25 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 26 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := Push.cases_str
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  refine hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 25 hInv hR hav_25 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc x25
    enc_25 64 1#5 8#5 0#64 prog_25 (fun u h => h) (e.a)
    (Push.Ent.le e.head) ?_ (by rw [db]; simp [Ent.stores]) (by rw [db]; decide)
    ?_ ((e.gAt_succ 25).trans (e.stepG_25 _)) (by simp [Ent.spAt])
    (fun q => by rw [db, e.viewAt_succ, e.stepV_25])
    (fun _ => Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · show s.regs.gpr[1] + 0#64 = _
    rw [hInv.gpr, e.g25_1, BitVec.add_zero]
  · intro j hj
    have hv := e.g25_8
    rw [← hInv.gpr] at hv
    simp [IsaWitness.Forms.Impl.LdstKit.storeData]
    rw [hv]
    rfl

/-- **Trace step 27** (`str w8, [x0, #16]`): `[pg + 16] := used - 1`. -/
theorem hM27 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 27 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 28 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := Push.cases_str
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 32 = 4 := by decide
  refine hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 27 hInv hR hav_27 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc x27
    enc_27 32 0#5 8#5 16#64 prog_27 (fun u h => h) (e.pg + 16#64)
    (Push.Ent.le (e.used - 1#32)) ?_ (by rw [db]; simp [Ent.stores]) (by rw [db]; decide)
    ?_ ((e.gAt_succ 27).trans (e.stepG_27 _)) (by simp [Ent.spAt])
    (fun q => by rw [db, e.viewAt_succ, e.stepV_27])
    (fun hk => ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ =>
        (KitBranch.holds_congr 0#4 hk.1.2.2.1 hk.1.2.2.2.1 hk.1.2.2.2.2.1
          hk.1.2.2.2.2.2.1).trans (hInv.conds.eq27 rfl)⟩)
  · show s.regs.gpr[0] + 16#64 = _
    rw [hInv.gpr, e.g27_0]
  · intro j hj
    have hv := e.g27_8
    rw [← hInv.gpr] at hv
    simp [IsaWitness.Forms.Impl.LdstKit.storeData]
    rw [hv]
    apply BitVec.eq_of_toNat_eq
    simp only [Push.Ent.le, BitVec.extractLsb'_toNat]
    rw [IsaWitness.Release.Export.SvebM1b.V.castWidth_toNat _ (by decide)]
    simp [BitVec.extractLsb_toNat]

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
