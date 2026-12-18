/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.RC.RegCycle
public import IsaWitness.Release.Function.IsCanonical.Avoid7
public import IsaWitness.Release.Function.IsCanonical.Avoid8
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Load
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Cases
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical.RC
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false
open IsaWitness.Std.Translate
theorem loadFacts0 (e : Ent) (hok : e.Ok) (s0 s : State) (hInv : Inv e s0 0 s) :
    KitLdpPost.baseVal 19#5 (seeReset s).regs + 0#64 = e.blk ∧
    ∀ j < 4, el0ReadByte? (seeReset s) (e.blk + BitVec.ofNat 64 j) =
      some (Push.Ent.le 1#32 j) := by
  have ha : KitLdpPost.baseVal 19#5 (seeReset s).regs + 0#64 = e.blk := by
    rw [Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[19] + 0#64 = _
    rw [hInv.gpr]
    rw [BitVec.add_zero]; rfl
  have hr : ∀ j < 4, el0ReadByte? (seeReset s) (e.blk + BitVec.ofNat 64 j) =
      some (Push.Ent.le 1#32 j) := by
    intro j hj
    rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.rc j hj
    · have := hok.blkLo
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  exact ⟨ha, hr⟩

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

open Push (ldVal rdv rdv_eq)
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
    (hne : k + 1 ≠ 3) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t := by
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B (raw_of B hav' hcyc) hcyc
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.loadStepRB I hI invF words Site hCL hS4 hP hClean hDraws k D
    hdata hcf E see ks hc x hx dsz regsz sg Rn Rt off hE hRt val hsl hbind s t hR hcyc hInv.rdd hcfg
  refine ⟨hpc, Inv.next hok hInv B (raw_of B hav' hcyc) hcyc (by rw [hgt, hInv.gpr, hg])
    (by rw [hkV.1.1, hInv.sp]; rfl) hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset]) (fun h => (hne h).elim)⟩
  rw [hrd q hq.low, hInv.view q hq]; rfl


theorem hM0 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 0 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 1 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ha, hr⟩ := loadFacts0 e hok s0 s hInv
  have hv : rdv 4 (seeReset s) e.blk = 1#32 := rdv_eq hr
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 0 hInv hR hav_36 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x36
    enc_36 32 32 false 19#5 8#5 0#64 prog_36 (by decide) (ldVal 4 19#5 0#64)
    (fun u h => h.1) (fun u h => h.2)
        (by unfold ldVal; rw [ha, hv]; rfl) (by decide)


end HM

end IsaWitness.Release.Function.IsCanonical.RC
