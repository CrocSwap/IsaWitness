/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.SegB.RegCycle
public import IsaWitness.Release.Function.IsCanonical.Avoid5
public import IsaWitness.Release.Function.IsCanonical.Avoid6
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Load
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Cases
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical.SegB
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false


private theorem headerRead (e : Ent) (hok : e.Ok) (j : Nat) (hj : j < 2) :
    e.viewAt 2 (e.blk + 4#64 + BitVec.ofNat 64 j) = some (Push.Ent.le e.h j) := by
  simp only [Ent.viewAt, Ent.stepV]
  refine (Push.Ent.wr_out (by decide) ?_).trans (hok.rh j hj)
  rintro ⟨i, hi, he⟩
  have h := congrArg BitVec.toNat he
  have := hok.blkLo
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
  omega

private theorem imageByte {b a : BitVec 64} {hi i : Nat}
    (hl : KitPie.LowImage b hi) (ha : a.toNat + i < hi) :
    KitMem.Untagged (KitPie.atB b a + BitVec.ofNat 64 i) := by
  apply KitMem.Untagged.of_lt
  rw [KitPie.atB_ofNat_toNat hl (Nat.le_of_lt ha)]
  unfold KitPie.LowImage at hl
  omega

private theorem slotByte (e : Ent) (hok : e.Ok) {i : Nat} (hi : i < 8) :
    KitMem.Untagged (e.gotA + BitVec.ofNat 64 i) :=
  imageByte (a := 0x45ae90#64) hok.hl (Nat.add_lt_add_left hi 0x45ae90)

open IsaWitness.Std.Translate
theorem loadFacts2 (e : Ent) (hok : e.Ok) (s0 s : State) (hInv : Inv e s0 2 s) :
    KitLdpPost.baseVal 0#5 (seeReset s).regs + 4#64 = (e.blk + 4#64) ∧
    ∀ j < 2, el0ReadByte? (seeReset s) ((e.blk + 4#64) + BitVec.ofNat 64 j) =
      some (Push.Ent.le e.h j) := by
  have ha : KitLdpPost.baseVal 0#5 (seeReset s).regs + 4#64 = (e.blk + 4#64) := by
    rw [Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[0] + 4#64 = _
    rw [hInv.gpr, e.g2_0]
  have hr : ∀ j < 2, el0ReadByte? (seeReset s) ((e.blk + 4#64) + BitVec.ofNat 64 j) =
      some (Push.Ent.le e.h j) := by
    intro j hj
    rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
    · exact headerRead e hok j hj
    · have := hok.blkLo
      simp only [ BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  exact ⟨ha, hr⟩

theorem loadFacts3 (e : Ent) (hok : e.Ok) (s0 s : State) (hInv : Inv e s0 3 s) :
    KitLdpPost.baseVal 10#5 (seeReset s).regs + 3728#64 = e.gotA ∧
    ∀ j < 8, el0ReadByte? (seeReset s) (e.gotA + BitVec.ofNat 64 j) =
      some (Push.Ent.le e.got j) := by
  have ha : KitLdpPost.baseVal 10#5 (seeReset s).regs + 3728#64 = e.gotA := by
    rw [Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[10] + 3728#64 = _
    exact (congrArg (· + 3728#64)
        ((congrArg (fun g : Vector (BitVec 64) 31 => g[10]) hInv.gpr).trans e.g3_10)).trans
      (BitVec.add_assoc e.b 0x45a000#64 3728#64)
  have hr : ∀ j < 8, el0ReadByte? (seeReset s) (e.gotA + BitVec.ofNat 64 j) =
      some (Push.Ent.le e.got j) := by
    intro j hj
    exact (hInv.view _ (slotByte e hok hj)).trans
      ((e.viewAt_out 3 (hok.gotOut j hj)).trans (hok.rg j hj))
  exact ⟨ha, hr⟩

theorem loadFacts7 (e : Ent) (hok : e.Ok) (s0 s : State) (hInv : Inv e s0 7 s) :
    KitLdpPost.baseVal 10#5 (seeReset s).regs + 0#64 = e.got ∧
    ∀ j < 8, el0ReadByte? (seeReset s) (e.got + BitVec.ofNat 64 j) =
      some (Push.Ent.le e.nv j) := by
  have ha : KitLdpPost.baseVal 10#5 (seeReset s).regs + 0#64 = e.got := by
    rw [Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[10] + 0#64 = _
    rw [hInv.gpr, e.g7_10]
    rw [BitVec.add_zero]
  have hr : ∀ j < 8, el0ReadByte? (seeReset s) (e.got + BitVec.ofNat 64 j) =
      some (Push.Ent.le e.nv j) := by
    intro j hj
    rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
    · rw [e.viewAt_out _ (hok.nOut j hj)]
      exact hok.rn j hj
    · have := hok.gLo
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
    (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t := by
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B (raw_of B hav' hcyc) hcyc
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.loadStepRB I hI invF words Site hCL hS4 hP hClean hDraws k D
    hdata hcf E see ks hc x hx dsz regsz sg Rn Rt off hE hRt val hsl hbind s t hR hcyc hInv.rdd hcfg
  refine ⟨hpc, Inv.next hok hInv B (raw_of B hav' hcyc) hcyc (by rw [hgt, hInv.gpr, hg])
    (by rw [hkV.1.1, hInv.sp]) hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset])⟩
  rw [hrd q hq.low, hInv.view q hq, hview]


theorem hM2 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 2 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 3 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ha, hr⟩ := loadFacts2 e hok s0 s hInv
  have hv : rdv 2 (seeReset s) (e.blk + 4#64) = e.h := rdv_eq hr
  obtain ⟨ks, hc⟩ := cases_ldrh
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 2 hInv hR hav_28 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrhImmU.data rfl (by decide +kernel) _ _ ks hc x28
    enc_28 16 32 false 0#5 9#5 4#64 prog_28 (by decide) (ldVal 2 0#5 4#64)
    (fun u h => h.1) (fun u h => h.2) (by unfold ldVal; rw [ha, hv]; rfl) (fun _ => rfl)

theorem hM3 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 3 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 4 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ha, hr⟩ := loadFacts3 e hok s0 s hInv
  have hv : rdv 8 (seeReset s) e.gotA = e.got := rdv_eq hr
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 3 hInv hR hav_29 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x29
    enc_29 64 64 false 10#5 10#5 3728#64 prog_29 (by decide) (ldVal 8 10#5 3728#64)
    (fun u h => h.1) (fun u h => h.2)
        (by unfold ldVal; rw [ha, hv, BitVec.setWidth_eq]; rfl) (fun _ => rfl)

theorem hM7 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 7 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 8 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ha, hr⟩ := loadFacts7 e hok s0 s hInv
  have hv : rdv 8 (seeReset s) e.got = e.nv := rdv_eq hr
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 7 hInv hR hav_33 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x33
    enc_33 64 64 false 10#5 1#5 0#64 prog_33 (by decide) (ldVal 8 10#5 0#64)
    (fun u h => h.1) (fun u h => h.2)
        (by unfold ldVal; rw [ha, hv, BitVec.setWidth_eq]; rfl) (fun _ => rfl)


end HM

end IsaWitness.Release.Function.IsCanonical.SegB
