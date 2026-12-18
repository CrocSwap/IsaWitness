/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Sites
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.RetBT
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Keeps
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.NextCode
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.NextAtW
public import IsaWitness.Release.Export.S3RebuildMem
/-!
# `Release.Function.IsCanonical.Return`: the early exit's return (D2496 Ph1)

`Ent.RetOk` (the caller's return address), `MH` (`MP` and what the hops keep), `FinR` (what the
15-cycle run returns with), `lastR` (the `ret` step gives `FinR`), `hMH` (the other steps keep
    `MH`).
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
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

open IsaWitness.Std.Translate
open IsaWitness.Release.Export.CardNoRetry IsaWitness.Release.Export.CardNoRetryG
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)

/-- The caller's return address: 4-aligned and low (the early exit writes no memory). -/
def Ent.RetOk (e : Ent) : Prop :=
  e.g0[30].toNat % 4 = 0 ∧ e.g0[30].toNat + 4 ≤ 2 ^ 55

omit I hI hCL hS4 hP hClean hDraws in
theorem Ent.RetOk.untagged {e : Ent} (h : e.RetOk) (j : Nat) (hj : j < 4) :
    KitMem.Untagged (e.g0[30] + BitVec.ofNat 64 j) := by
  obtain ⟨-, h2⟩ := h
  show _ < _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit I hI hCL hS4 hP hClean hDraws in
theorem Ent.RetOk.low {e : Ent} (h : e.RetOk) (j : Nat) (hj : j < 4) :
    (e.g0[30] + BitVec.ofNat 64 j).getLsbD 55 = false := by
  apply Push.bit55_of_lt
  obtain ⟨-, h2⟩ := h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `MP` and what the hops keep from the entry `s0`. -/
def MH (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop :=
  MP e s0 k s ∧ Step.Keeps (seeReset s0) (seeReset s)

/-- What a 15-cycle run from the entry `s0` returns with. -/
def FinR (e : Ent) (s0 t : State) : Prop :=
  t.regs._PC = e.g0[30] ∧ Inv e s0 15 t ∧ QuietPend t.regs ∧ t.regs.PSTATE.BTYPE = 0#2 ∧
    Resumes real invF s0 t

omit hCL hS4 hP hClean hDraws in
theorem tinv_mh {e : Ent} {s0 : State} {k : Nat} {s : State}
    (h : TInv I hI (real := real) invF words Site (MH e s0) k s) : TInv I hI (real := real) invF
        words Site (MP e s0) k s :=
  ⟨h.1.1, h.2⟩

/-- The last step (`ret`). -/
theorem lastR (e : Ent) (hok : e.Ok) (hro : e.RetOk) (s0 : State) (h00 : Inv e s0 0 s0)
    (s t : State) (hT : TInv I hI (real := real) invF words Site (MH e s0) 14 s) (hc : UserCycle
        real invF s t) : FinR e s0 t := by
  have hT' := (tinv_mp I hI (tinv_mh I hI hT)).2
  obtain ⟨hpc, hInv⟩ := hM14 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT' hc
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, -, hsite, -⟩ := hT.2.1
  have hend := kit_hend_of (w := words 14) H hcs hWR hRS hc.1
  have hbt := Step.ret_btype_K I hI hCL hS4 hP hClean hDraws H hc (words 14) hf
    (by decide +kernel) x14 enc_14 hsite.1 (hti_of_s3 hS4 H (words 14)) (by decide +kernel) hend
  obtain ⟨_, _, _, B0⟩ := start_of_ready I hI invF words Site 14 s hT.2.1
  have hq := Step.quiet_of_frame B0 (raw_of B0 hav_14 hc) hc hT.2.2
  refine ⟨hpc, hInv, hq, hbt,
      next_btypeNext hc,
    fun e0 e1 e2 e3 hst hca hfb => ?_⟩
  have hg30 : s0.regs.gpr[30] = e.g0[30] := by rw [h00.gpr]; rfl
  rw [hg30] at hca hfb
  obtain ⟨c, acc', sF, B⟩ := start_of_ready I hI invF words Site 14 s hT.2.1
  have hav : FormAvoidsOkPL @scallPT userPcall invF
      IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid (words 14) :=
    hav_14
  obtain ⟨sX, h1, h2⟩ := Step.cycle_hops B hav hc
  have hK : Step.Keeps (seeReset s0) (seeReset t) :=
    hT.1.2.trans ((Step.Keeps.of_hop h1).trans (Step.Keeps.of_hop h2))
  have hci : Step.CodeImg (seeReset t) e.g0[30] 4 (Step.img4 e0 e1 e2 e3) :=
    Step.CodeImg.keepK hK (fun i hi => by
      rw [hInv.view _ (hro.untagged i hi), h00.view _ (hro.untagged i hi),
        ]
      rfl) (Step.codeImg4 hca hfb)
  have hcfg : ∀ x, cfgAt (seeReset t) x = cfgAt (seeReset s) x := fun x => (h2.2 x).trans (h1.2 x)
  have hpcT : (seeReset t).regs._PC = e.g0[30] + BitVec.ofNat 64 0 := by
    rw [show (seeReset t).regs._PC = t.regs._PC from rfl, hpc]
    simp
  have hpcS : (seeReset s).regs._PC = e.pc0 + BitVec.ofNat 64 56 := by
    rw [show (seeReset s).regs._PC = s.regs._PC from rfl, hT.1.1.1, e.pcAt_lt (by decide)]
  have hrange : (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 := by
    rw [hpcT, hpcS, code_low e hok 56 (by decide)]
    exact hro.low 0 (by decide)
  obtain ⟨hcode, hdesc⟩ := Step.next_code hci hcfg (k := 0) (by decide) hpcT hrange
  have hal : t.regs._PC.toNat % 4 = 0 := by rw [hpc]; exact hro.1
  have N := Step.nextWordFacts_atW I hI invF words Site (fun _ _ h => h) 14 s t hT.2.1 hav hc hal
    hst hrange hcode hdesc
  exact ⟨IsaWitness.Release.Export.S3RebuildMem.s3RebuildFull B hav hc N, N⟩

theorem hMH (e : Ent) (hok : e.Ok) (s0 : State) (k : Nat) (s t : State) (hk : k + 1 < exitLen)
    (hpc : s.regs._PC = e.pcAt k) (hT : TInv I hI (real := real) invF words Site (MH e s0) k s)
        (hc : UserCycle real invF s t) :
    t.regs._PC = e.pcAt (k + 1) ∧ MH e s0 (k + 1) t := by
  have h := hMall I hI hCL hS4 hP hClean hDraws e hok s0 k s t hk hpc (tinv_mp I hI (tinv_mh I hI
      hT)).2 hc
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI invF words Site k s hT.2.1
  have raw := (frame I hI hCL hS4 hP hClean hDraws k s t (by omega) hT.2.1 hc).1
  obtain ⟨-, sX, h1, h2⟩ := Step.hops_of_frame B raw hc
  exact ⟨h.1, ⟨h.1, h.2⟩,
    hT.1.2.trans ((Step.Keeps.of_hop h1).trans (Step.Keeps.of_hop h2))⟩

end HM

end IsaWitness.Release.Function.IsCanonical
