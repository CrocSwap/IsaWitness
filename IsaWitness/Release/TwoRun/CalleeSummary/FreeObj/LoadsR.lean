/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.MemCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Branch
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Avoid4
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.LoadR
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.LdrRegOff
/-!
# `Release.TwoRun.CalleeSummary.FreeObj.LoadsR`: the page-map loads (register offset, D2507)

`hM15` (`ldr x8, [x8, x9]`: `X8 := l2` from `l1Slot`) and `hM16` (`ldr x0, [x8, x10, lsl #3]`:
`X0 := pg` from `l2Slot`), through `hM_ldR` (`Step.loadRStepR`; the offset by
`KitLoadReg.regOff_lsl0` / `regOff_lsl3`, D2458).
-/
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



open Push (rdv rdv_eq)

theorem Ent.g15_8 (e : Ent) : (e.gAt 15)[8] = e.l1 := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g15_9 (e : Ent) : (e.gAt 15)[9] = (e.a >>> 26) &&& 0x3ffffffff8#64 := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g16_8 (e : Ent) : (e.gAt 16)[8] = e.l2 := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g16_10 (e : Ent) : (e.gAt 16)[10] = (e.a >>> 16) &&& 0x1fff#64 := by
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
/-- A register-offset load step of the trace invariant. -/
theorem hM_ldR (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF
      (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (Dp : Bool → D.Fields → Prog) (see : Int) (ks ks' : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.EodCases.cases Dp see ks) (x : D.Fields)
    (hx : D.encode x = words k)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt Rm : BitVec 5) (ext : ExtendType) (sh : Nat)
    (hD : ∀ b, Dp b x = IsaWitness.Forms.Impl.LdstKit.regDecode true b ks'
      (IsaWitness.Forms.Impl.LdstKit.regLoadProg dsz regsz sg Rn Rt Rm ext sh))
    (hRn : Rn.toNat ≠ 31) (hRt : Rt.toNat ≠ 31) (val : State → BitVec 64)
    (hsl : ∀ u, Site k u → Step.siteLoadR (words k) see dsz Rn Rm ext sh u)
    (hbind : ∀ u, Site k u → Step.loadBindsR (words k) see dsz regsz sg Rn Rm ext sh (val u) u)
    (hg : (e.gAt k).setIfInBounds Rt.toNat (val (seeReset s)) = e.gAt (k + 1))
    (hsp : e.spAt (k + 1) = e.spAt k) (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q)
    (hcd : Conds (k + 1) t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t := by
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Alloc.Inv.hops B (raw_of B hav' hcyc) hcyc
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.loadRStepR I hI invF words Site hCL hS4 hP hClean hDraws
    k D hdata hcf Dp see ks ks' hc x hx dsz regsz sg Rn Rt Rm ext sh hD hRn hRt val hsl hbind s t
    hR hcyc hInv.rdd hcfg
  refine ⟨hpc, Inv.next hok hInv B (raw_of B hav' hcyc) hcyc (by rw [hgt, hInv.gpr, hg])
    (by rw [hkV.1.1, hInv.sp, hsp]) hkV.2.2.2.2.1 hkV.2.2.2.2.2
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset])
    (fun q hq => ?_) hcd⟩
  rw [hrd q hq.low, hInv.view q hq, hview]

/-- **Trace step 15** (register-offset `ldr`): `X8 := l2` from `l1Slot`. -/
theorem hM15 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 15 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 16 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have ha : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 8#5 (seeReset s).regs +
      Step.KitLoadReg.regOff 9#5 (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) 0
        (seeReset s).regs = e.l1Slot := by
    rw [Step.KitLoadReg.regOff_lsl0]
    show s.regs.gpr[8] + s.regs.gpr[9] = _
    rw [hInv.gpr, e.g15_8, e.g15_9]
  have hv : ldValR 8#5 9#5 0 (seeReset s) = e.l2 := by
    unfold ldValR
    rw [ha]
    have h8 : rdv 8 (seeReset s) e.l1Slot = e.l2 := rdv_eq fun j hj => by
      rw [hInv.view _ (KitMem.Untagged.of_lt (by
        have := hok.l1Lo
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega))]
      exact hok.l1R j (by omega)
    rw [h8, BitVec.setWidth_eq]
  exact hM_ldR I hI hCL hS4 hP hClean hDraws e hok s0 s t 15 hInv hR hav_15 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrReg.data rfl (by decide +kernel)
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrReg.D _ [] [4548, 4549, 4550] Step.ldrReg_cases
    ⟨1#1, 9#5, 3#3, 0#1, 8#5, 8#5⟩ (Step.enc_f8696908.trans (by decide +kernel)) 64 64 false 8#5
    8#5 9#5 _ 0 (fun b => by rw [Step.ldrReg_D]; rfl) (by decide) (by decide)
    (ldValR 8#5 9#5 0) (fun _ h => h.1) (fun _ h => h.2)
    (by rw [hv]; exact (e.gAt_succ 15).symm)
    (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

/-- **Trace step 16** (register-offset `ldr`): `X0 := pg` from `l2Slot`. -/
theorem hM16 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 16 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 17 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have ha : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 8#5 (seeReset s).regs +
      Step.KitLoadReg.regOff 10#5 (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) 3
        (seeReset s).regs = e.l2Slot := by
    rw [Step.KitLoadReg.regOff_lsl3]
    show s.regs.gpr[8] + s.regs.gpr[10] <<< 3 = _
    rw [hInv.gpr, e.g16_8, e.g16_10]
  have hv : ldValR 8#5 10#5 3 (seeReset s) = e.pg := by
    unfold ldValR
    rw [ha]
    have h8 : rdv 8 (seeReset s) e.l2Slot = e.pg := rdv_eq fun j hj => by
      rw [hInv.view _ (KitMem.Untagged.of_lt (by
        have := hok.l2Lo
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega))]
      exact hok.l2R j (by omega)
    rw [h8, BitVec.setWidth_eq]
  exact hM_ldR I hI hCL hS4 hP hClean hDraws e hok s0 s t 16 hInv hR hav_16 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrReg.data rfl (by decide +kernel)
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrReg.D _ [] [4548, 4549, 4550] Step.ldrReg_cases
    ⟨1#1, 10#5, 3#3, 1#1, 8#5, 0#5⟩ (Step.enc_f86a7900.trans (by decide +kernel)) 64 64 false 8#5
    0#5 10#5 _ 3 (fun b => by rw [Step.ldrReg_D]; rfl) (by decide) (by decide)
    (ldValR 8#5 10#5 3) (fun _ h => h.1) (fun _ h => h.2)
    (by rw [hv]; exact (e.gAt_succ 16).symm)
    (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
