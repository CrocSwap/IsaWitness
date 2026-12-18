/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.MemCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Branch
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid5
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid6
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Stores`: the Local trace's stores (D2309 C3)

`hM33` (`str x1, [x0, #24]`: `[pg + 24] := a`), `hM34` (`str x8, [x1]`: `[a] := head`), `hM36`
(`str w8, [x0, #16]`: `[pg + 16] := used - 1`, carrying `Z = 0` to the `b.eq`): each through
`hM_st`.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open Alloc (invF raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false



theorem Ent.viewAt_succ (e : Ent) (k : Nat) : e.viewAt (k + 1) = e.stepV k (e.viewAt k) := rfl

theorem Ent.stepG_33 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 33 g = g := rfl
theorem Ent.stepG_34 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 34 g = g := rfl
theorem Ent.stepG_36 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 36 g = g := rfl
theorem Ent.stepV_33 (e : Ent) (W : BitVec 64 → Option (BitVec 8)) :
    e.stepV 33 W = Push.Ent.wr W (e.pg + 24#64) 8 (Push.Ent.le e.a) := rfl
theorem Ent.stepV_34 (e : Ent) (W : BitVec 64 → Option (BitVec 8)) :
    e.stepV 34 W = Push.Ent.wr W e.a 8 (Push.Ent.le e.head) := rfl
theorem Ent.stepV_36 (e : Ent) (W : BitVec 64 → Option (BitVec 8)) :
    e.stepV 36 W = Push.Ent.wr W (e.pg + 16#64) 4 (Push.Ent.le (e.used - 1#32)) := rfl

theorem Ent.g33_0 (e : Ent) : (e.gAt 33)[0] = e.pg := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g33_1 (e : Ent) : (e.gAt 33)[1] = e.a := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g34_1 (e : Ent) : (e.gAt 34)[1] = e.a := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g34_8 (e : Ent) : (e.gAt 34)[8] = e.head := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g36_0 (e : Ent) : (e.gAt 36)[0] = e.pg := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g36_8 (e : Ent) : (e.gAt 36)[8] = (e.used - 1#32).setWidth 64 := by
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
/-- **Trace step 33** (`str x1, [x0, #24]`): `[pg + 24] := a`. -/
theorem hM33 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 33 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 34 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := Push.cases_str
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  refine hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 33 hInv hR hav_33 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc x33
    enc_33 64 0#5 1#5 24#64 prog_33 (fun u h => h) (e.pg + 24#64)
    (Push.Ent.le e.a) ?_ (by rw [db]; simp [Ent.stores]) (by rw [db]; decide)
    ?_ ((e.gAt_succ 33).trans (e.stepG_33 _)) (by simp [Ent.spAt])
    (fun q => by rw [db, e.viewAt_succ, e.stepV_33])
    (fun _ => Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))
  · show s.regs.gpr[0] + 24#64 = _
    rw [hInv.gpr, e.g33_0]
  · intro j hj
    have hv := e.g33_1
    rw [← hInv.gpr] at hv
    simp [IsaWitness.Forms.Impl.LdstKit.storeData]
    rw [hv]
    rfl

/-- **Trace step 34** (`str x8, [x1]`): `[a] := head`. -/
theorem hM34 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 34 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 35 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := Push.cases_str
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  refine hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 34 hInv hR hav_34 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc x34
    enc_34 64 1#5 8#5 0#64 prog_34 (fun u h => h) (e.a)
    (Push.Ent.le e.head) ?_ (by rw [db]; simp [Ent.stores]) (by rw [db]; decide)
    ?_ ((e.gAt_succ 34).trans (e.stepG_34 _)) (by simp [Ent.spAt])
    (fun q => by rw [db, e.viewAt_succ, e.stepV_34])
    (fun _ => Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))
  · show s.regs.gpr[1] + 0#64 = _
    rw [hInv.gpr, e.g34_1, BitVec.add_zero]
  · intro j hj
    have hv := e.g34_8
    rw [← hInv.gpr] at hv
    simp [IsaWitness.Forms.Impl.LdstKit.storeData]
    rw [hv]
    rfl

/-- **Trace step 36** (`str w8, [x0, #16]`): `[pg + 16] := used - 1`. -/
theorem hM36 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 36 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 37 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := Push.cases_str
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 32 = 4 := by decide
  refine hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 36 hInv hR hav_36 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc x36
    enc_36 32 0#5 8#5 16#64 prog_36 (fun u h => h) (e.pg + 16#64)
    (Push.Ent.le (e.used - 1#32)) ?_ (by rw [db]; simp [Ent.stores]) (by rw [db]; decide)
    ?_ ((e.gAt_succ 36).trans (e.stepG_36 _)) (by simp [Ent.spAt])
    (fun q => by rw [db, e.viewAt_succ, e.stepV_36])
    (fun hk => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ =>
        (KitBranch.holds_congr 0#4 hk.1.2.2.1 hk.1.2.2.2.1 hk.1.2.2.2.2.1
          hk.1.2.2.2.2.2.1).trans (hInv.conds.eq36 rfl)⟩)
  · show s.regs.gpr[0] + 16#64 = _
    rw [hInv.gpr, e.g36_0]
  · intro j hj
    have hv := e.g36_8
    rw [← hInv.gpr] at hv
    simp [IsaWitness.Forms.Impl.LdstKit.storeData]
    rw [hv]
    apply BitVec.eq_of_toNat_eq
    simp only [Push.Ent.le, BitVec.extractLsb'_toNat]
    rw [IsaWitness.Release.Export.SvebM1b.V.castWidth_toNat _ (by decide)]
    simp [BitVec.extractLsb_toNat]

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
