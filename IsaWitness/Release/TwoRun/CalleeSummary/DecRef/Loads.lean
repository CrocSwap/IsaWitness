/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.MemCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Branch
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid0
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid1
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid2
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid3
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid4
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid5
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Loads`: the Local trace's immediate-offset loads (D2309 C3)

`hM5` (`ldr w8, [x0]`, `m_rc`), `hM10` (`ldr w8, [x0, #4]`, the header's upper word), `hM21`
(`ldr x8, [x8, #3584]`, the L1 array at `e.b + mapSlot`), `hM27` (`ldr x8, [x0]`, the owner),
`hM31` (`ldr x8, [x0, #24]`, the local free head), `hM32` (`ldr w9, [x0, #16]`, `used`): each
through `hM_ld`, the value from the entry contract's `Reads` (`ldVal_of_reads`).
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



open Push (ldVal rdv_eq)

theorem lo_add {x : BitVec 64} {c n : Nat} (hc : c < 2 ^ 64) (h : x.toNat + c + n ≤ 2 ^ 55) :
    (x + BitVec.ofNat 64 c).toNat + n ≤ 2 ^ 55 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A single load's value from the entry contract's `Reads` at its step. -/
theorem ldVal_of_reads {e : Ent} {s0 s : State} {k : Nat} (hInv : Inv e s0 k s) {n : Nat}
    (hn : 0 < n) (Rn : BitVec 5) (off addr : BitVec 64) (v : BitVec (n * 8))
    (ha : KitLdpPost.baseVal Rn (seeReset s).regs + off = addr) (hr : e.Reads k addr v)
    (hlo : addr.toNat + n ≤ 2 ^ 55) : ldVal n Rn off (seeReset s) = v.setWidth 64 := by
  unfold ldVal
  rw [ha]
  congr 1
  apply rdv_eq
  intro j hj
  rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
  · exact hr j (by rw [Nat.mul_div_cancel _ (by omega)]; exact hj)
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem Ent.g5_0 (e : Ent) : (e.gAt 5)[0] = e.a := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g10_0 (e : Ent) : (e.gAt 10)[0] = e.a := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g21_8 (e : Ent) : (e.gAt 21)[8] = e.b + 0x473000#64 := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g27_0 (e : Ent) : (e.gAt 27)[0] = e.pg := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g31_0 (e : Ent) : (e.gAt 31)[0] = e.pg := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g32_0 (e : Ent) : (e.gAt 32)[0] = e.pg := by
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
/-- **Trace step 5** (`ldr w8, [x0]`): `X8 := m_rc`. -/
theorem hM5 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 5 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 6 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have ha : KitLdpPost.baseVal 0#5 (seeReset s).regs + 0#64 = e.a := by
    rw [Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[0] + 0#64 = _
    rw [hInv.gpr, e.g5_0, BitVec.add_zero]
  have hv := ldVal_of_reads hInv (n := 4) (by decide) 0#5 0#64 (e.a) e.rc ha
    hok.rcR (by have := hok.aLo; omega)
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 5 hInv hR hav_5 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x5
    enc_5 32 32 false 0#5 8#5 0#64 prog_5 (by decide) (ldVal 4 0#5 0#64)
    (fun _ h => h.1) (fun _ h => h.2) (by rw [hv]; exact (e.gAt_succ 5).symm)
    (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))

/-- **Trace step 10** (`ldr w8, [x0, #4]`): `X8 := hi`. -/
theorem hM10 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 10 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 11 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have ha : KitLdpPost.baseVal 0#5 (seeReset s).regs + 4#64 = e.a + 4#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[0] + 4#64 = _
    rw [hInv.gpr, e.g10_0]
  have hv := ldVal_of_reads hInv (n := 4) (by decide) 0#5 4#64 (e.a + 4#64) e.hi ha
    hok.hiR (lo_add (c := 4) (by decide) (by have := hok.aLo; omega))
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 10 hInv hR hav_10 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x10
    enc_10 32 32 false 0#5 8#5 4#64 prog_10 (by decide) (ldVal 4 0#5 4#64)
    (fun _ h => h.1) (fun _ h => h.2) (by rw [hv]; exact (e.gAt_succ 10).symm)
    (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))

/-- **Trace step 21** (`ldr x8, [x8, #3584]`): `X8 := l1`. -/
theorem hM21 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 21 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 22 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have ha : KitLdpPost.baseVal 8#5 (seeReset s).regs + 3584#64 = e.b + mapSlot := by
    rw [Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[8] + 3584#64 = _
    rw [hInv.gpr, e.g21_8, BitVec.add_assoc]
    rfl
  have hv := ldVal_of_reads hInv (n := 8) (by decide) 8#5 3584#64 (e.b + mapSlot) e.l1 ha
    hok.mapR (lo_add (c := 0x473e00) (by decide) (by have := hok.bLo; omega))
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 21 hInv hR hav_21 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x21
    enc_21 64 64 false 8#5 8#5 3584#64 prog_21 (by decide) (ldVal 8 8#5 3584#64)
    (fun _ h => h.1) (fun _ h => h.2) 
    (by rw [hv, BitVec.setWidth_eq]; exact (e.gAt_succ 21).symm)
    (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))

/-- **Trace step 27** (`ldr x8, [x0]`): `X8 := own`. -/
theorem hM27 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 27 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 28 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have ha : KitLdpPost.baseVal 0#5 (seeReset s).regs + 0#64 = e.pg := by
    rw [Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[0] + 0#64 = _
    rw [hInv.gpr, e.g27_0, BitVec.add_zero]
  have hv := ldVal_of_reads hInv (n := 8) (by decide) 0#5 0#64 (e.pg) e.own ha
    hok.ownR (by have := hok.pgLo; omega)
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 27 hInv hR hav_27 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x27
    enc_27 64 64 false 0#5 8#5 0#64 prog_27 (by decide) (ldVal 8 0#5 0#64)
    (fun _ h => h.1) (fun _ h => h.2) 
    (by rw [hv, BitVec.setWidth_eq]; exact (e.gAt_succ 27).symm)
    (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))

/-- **Trace step 31** (`ldr x8, [x0, #24]`): `X8 := head`. -/
theorem hM31 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 31 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 32 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have ha : KitLdpPost.baseVal 0#5 (seeReset s).regs + 24#64 = e.pg + 24#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[0] + 24#64 = _
    rw [hInv.gpr, e.g31_0]
  have hv := ldVal_of_reads hInv (n := 8) (by decide) 0#5 24#64 (e.pg + 24#64) e.head ha
    hok.headR (lo_add (c := 24) (by decide) (by have := hok.pgLo; omega))
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 31 hInv hR hav_31 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x31
    enc_31 64 64 false 0#5 8#5 24#64 prog_31 (by decide) (ldVal 8 0#5 24#64)
    (fun _ h => h.1) (fun _ h => h.2) 
    (by rw [hv, BitVec.setWidth_eq]; exact (e.gAt_succ 31).symm)
    (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))

/-- **Trace step 32** (`ldr w9, [x0, #16]`): `X9 := used`. -/
theorem hM32 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 32 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 33 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have ha : KitLdpPost.baseVal 0#5 (seeReset s).regs + 16#64 = e.pg + 16#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[0] + 16#64 = _
    rw [hInv.gpr, e.g32_0]
  have hv := ldVal_of_reads hInv (n := 4) (by decide) 0#5 16#64 (e.pg + 16#64) e.used ha
    hok.usedR (lo_add (c := 16) (by decide) (by have := hok.pgLo; omega))
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 32 hInv hR hav_32 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x32
    enc_32 32 32 false 0#5 9#5 16#64 prog_32 (by decide) (ldVal 4 0#5 16#64)
    (fun _ h => h.1) (fun _ h => h.2) (by rw [hv]; exact (e.gAt_succ 32).symm)
    (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
