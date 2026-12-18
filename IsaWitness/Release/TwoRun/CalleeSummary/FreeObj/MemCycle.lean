/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.RegCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Load
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Store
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

theorem hM_ld (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF
      (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks) (x : D.Fields)
    (hx : D.encode x = words k)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.loadUProg dsz regsz sg Rn Rt off)
    (hRt : Rt.toNat ≠ 31) (val : State → BitVec 64)
    (hsl : ∀ u, Site k u → siteLoadUB (words k) see dsz Rn off u)
    (hbind : ∀ u, Site k u → loadBindsB (words k) see dsz regsz sg Rn off (val u) u)
    (hg : (e.gAt k).setIfInBounds Rt.toNat (val (seeReset s)) = e.gAt (k + 1))
    (hsp : e.spAt (k + 1) = e.spAt k) (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q)
    (hcd : Conds (k + 1) t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t := by
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Alloc.Inv.hops B (raw_of B hav' hcyc) hcyc
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.loadStepRB I hI invF words Site hCL hS4 hP hClean hDraws k D
    hdata hcf E see ks hc x hx dsz regsz sg Rn Rt off hE hRt val hsl hbind s t hR hcyc hInv.rdd hcfg
  refine ⟨hpc, Inv.next hok hInv B (raw_of B hav' hcyc) hcyc (by rw [hgt, hInv.gpr, hg])
    (by rw [hkV.1.1, hInv.sp, hsp]) hkV.2.2.2.2.1 hkV.2.2.2.2.2
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset])
    (fun q hq => ?_) hcd⟩
  rw [hrd q hq.low, hInv.view q hq, hview]


theorem hM_st (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF
      (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks) (x : D.Fields)
    (hx : D.encode x = words k)
    (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (hsl : ∀ u, Site k u → siteStoreUB (words k) see dsz Rn off u)
    (va : BitVec 64) (fb : Nat → BitVec 8) (hva : KitStore.storeVAB Rn off s.regs = va)
    (hmem : (va, IsaWitness.Forms.Impl.LdstKit.dbytes dsz) ∈ e.stores)
    (hn : IsaWitness.Forms.Impl.LdstKit.dbytes dsz ≤ 2 ^ 64)
    (hbytes : ∀ j < IsaWitness.Forms.Impl.LdstKit.dbytes dsz,
      (Sail.BitVec.castWidth (m := IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)
        (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt s.regs)).extractLsb' (8 * j) 8 = fb j)
    (hg : e.gAt (k + 1) = e.gAt k) (hsp : e.spAt (k + 1) = e.spAt k)
    (hview : ∀ q, e.viewAt (k + 1) q =
      Push.Ent.wr (e.viewAt k) va (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) fb q)
    (hcd : SvebM1b.UserKeptV1 s.regs t.regs → Conds (k + 1) t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t := by
  subst hva
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Alloc.Inv.hops B (raw_of B hav' hcyc) hcyc
  obtain ⟨hpc, hgt, hkV, hfr, hrb⟩ := Step.storeStepB I hI invF words Site hCL hS4 hP hClean
    hDraws k D hdata hcf E see ks hc x hx dsz Rn Rt off hE hsl s t hR hcyc hInv.rdd
    (hInv.wna _ hmem) hcfg
  refine ⟨hpc, Inv.next hok hInv B (raw_of B hav' hcyc) hcyc (by rw [hgt, hInv.gpr, hg])
    (by rw [hkV.1.1, hInv.sp, hsp]) hkV.2.2.2.2.1 hkV.2.2.2.2.2
    (fun q hq hnf => by rw [hfr q hq (hnf _ hmem), Step.el0ReadByte_seeReset])
    (fun q hq => ?_) (hcd hkV)⟩
  rw [hview]
  unfold Push.Ent.wr
  by_cases h :
      (q - KitStore.storeVAB Rn off s.regs).toNat < IsaWitness.Forms.Impl.LdstKit.dbytes dsz
  · simp only [h, ↓reduceIte]
    have hq' : q = KitStore.storeVAB Rn off s.regs +
        BitVec.ofNat 64 (q - KitStore.storeVAB Rn off s.regs).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    conv => lhs; rw [hq']
    rw [hrb _ h, hbytes _ h]
  · simp only [h, ↓reduceIte]
    rw [hfr q hq.low
      (fun hf => h ((Push.Ent.lt_iff_inFoot hn).mpr (e.inFootX_of_inFoot hok hmem hq hf))),
      hInv.view q hq]


end HM

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
