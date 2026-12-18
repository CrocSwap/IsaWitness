/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.SitesAll
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.ArmsB
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.RetBT
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Keeps
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.NextCode
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.NextAtW
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.FramePrefix
public import IsaWitness.Release.Export.S3RebuildMem
/-!
# `Release.TwoRun.CalleeSummary.FreeObj.Run`: the Local fast path as a framed run (D2507)

`lastR`: the final `ret` (step 29) returns to `X30` with the trace invariant at 30, quiet, `BTYPE =
    0`
and the caller's next word resumable (as `Alloc.lastR`). `localRun`: from the entry, the 30-cycle
run exists, every such run ends in `FinR`, and each prefix is at `pcAt m` (`trace_framed_run`).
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



open IsaWitness.Std.Translate
open IsaWitness.Release.Export.CardNoRetry IsaWitness.Release.Export.CardNoRetryG
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)

/-- The caller's return address: 4-aligned, low, and its word outside the trace's writes. -/
def Ent.RetOk (e : Ent) : Prop :=
  e.g0[30].toNat % 4 = 0 ∧ e.g0[30].toNat + 4 ≤ 2 ^ 55 ∧
    ∀ j < 4, ¬ e.foot (e.g0[30] + BitVec.ofNat 64 j)

theorem Ent.RetOk.untagged {e : Ent} (h : e.RetOk) (j : Nat) (hj : j < 4) :
    KitMem.Untagged (e.g0[30] + BitVec.ofNat 64 j) := by
  obtain ⟨-, h2, -⟩ := h
  show _ < _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Ent.RetOk.low {e : Ent} (h : e.RetOk) (j : Nat) (hj : j < 4) :
    (e.g0[30] + BitVec.ofNat 64 j).getLsbD 55 = false := by
  apply Push.bit55_of_lt
  obtain ⟨-, h2, -⟩ := h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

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
/-- `MP` and what the hops keep from the entry `s0`. -/
def MH (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop :=
  MP e s0 k s ∧ Step.Keeps (seeReset s0) (seeReset s)

/-- What a 30-cycle run from the entry `s0` returns with. -/
def FinR (e : Ent) (s0 t : State) : Prop :=
  t.regs._PC = e.g0[30] ∧ Inv e s0 30 t ∧ QuietPend t.regs ∧ t.regs.PSTATE.BTYPE = 0#2 ∧
    Resumes real invF s0 t

omit hCL hS4 hP hClean hDraws in
theorem tinv_mh {e : Ent} {s0 : State} {k : Nat} {s : State}
    (h : TInv I hI (real := real) invF words Site (MH e s0) k s) : TInv I hI (real := real) invF
        words Site (MP e s0) k s :=
  ⟨h.1.1, h.2⟩

/-- The last step (`RET`). -/
theorem lastR (e : Ent) (hok : e.Ok) (hro : e.RetOk) (s0 : State) (h00 : Inv e s0 0 s0)
    (s t : State) (hT : TInv I hI (real := real) invF words Site (MH e s0) 29 s)
    (hc : UserCycle real invF s t) : FinR e s0 t := by
  have hT' := (tinv_mp I hI (tinv_mh I hI hT)).2
  obtain ⟨hpc, hInv⟩ := hM29 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT' hc
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, -, hsite, -⟩ := hT.2.1
  have hend := kit_hend_of (w := words 29) H hcs hWR hRS hc.1
  have hbt := Step.ret_btype_K I hI hCL hS4 hP hClean hDraws H hc (words 29) hf
    (by decide +kernel) ⟨30#5⟩ (by decide +kernel) hsite.1 (hti_of_s3 hS4 H (words 29))
    (by decide +kernel) hend
  obtain ⟨_, _, _, B0⟩ := start_of_ready I hI invF words Site 29 s hT.2.1
  have hq := Step.quiet_of_frame B0 (raw_of B0 hav_29 hc) hc hT.2.2
  refine ⟨hpc, hInv, hq, hbt,
      next_btypeNext hc,
    fun e0 e1 e2 e3 hst hca hfb => ?_⟩
  have hg30 : s0.regs.gpr[30] = e.g0[30] := by rw [h00.gpr]; rfl
  rw [hg30] at hca hfb
  obtain ⟨c, acc', sF, B⟩ := start_of_ready I hI invF words Site 29 s hT.2.1
  have hav : FormAvoidsOkPL @scallPT userPcall invF
      IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid (words 29) :=
    hav_29
  obtain ⟨sX, h1, h2⟩ := Step.cycle_hops B hav hc
  have hK : Step.Keeps (seeReset s0) (seeReset t) :=
    hT.1.2.trans ((Step.Keeps.of_hop h1).trans (Step.Keeps.of_hop h2))
  have hci : Step.CodeImg (seeReset t) e.g0[30] 4 (Step.img4 e0 e1 e2 e3) :=
    Step.CodeImg.keepK hK (fun i hi => by
      rw [hInv.view _ (hro.untagged i hi), h00.view _ (hro.untagged i hi),
        e.viewAt_out 30 (hro.2.2 i hi)]
      rfl) (Step.codeImg4 hca hfb)
  have hcfg : ∀ x, cfgAt (seeReset t) x = cfgAt (seeReset s) x := fun x => (h2.2 x).trans (h1.2 x)
  have hpcT : (seeReset t).regs._PC = e.g0[30] + BitVec.ofNat 64 0 := by
    rw [show (seeReset t).regs._PC = t.regs._PC from rfl, hpc]
    simp
  have hpcS : (seeReset s).regs._PC = e.pcAt 29 := hT.1.1.1
  obtain ⟨-, -, -, -, -, -, -, hlo29, -⟩ := pcAt_code hok hT'.1 29 (by decide)
  have hrange : (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 := by
    rw [hpcT, hpcS, hlo29]
    exact hro.low 0 (by decide)
  obtain ⟨hcode, hdesc⟩ := Step.next_code hci hcfg (k := 0) (by decide) hpcT hrange
  have hal : t.regs._PC.toNat % 4 = 0 := by rw [hpc]; exact hro.1
  have N := Step.nextWordFacts_atW I hI invF words Site (fun _ _ h => h) 29 s t hT.2.1 hav hc hal
    hst hrange hcode hdesc
  exact ⟨IsaWitness.Release.Export.S3RebuildMem.s3RebuildFull B hav hc N, N⟩

theorem hMH (e : Ent) (hok : e.Ok) (s0 : State) (k : Nat) (s t : State) (hk : k + 1 < fastLen)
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

/-- **The Local fast path runs** (`lean_free_object` + `mi_free`, 30 cycles) from its entry. -/
theorem localRun
    (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (e : Ent) (hok : e.Ok) (hro : e.RetOk) (s : State)
    (hpc : s.regs._PC = e.pcAt 0) (h0 : TInv I hI (real := real) invF words Site (MP e s) 0 s) :
    (∃ t, RunG (UserCycle real invF) fastLen s t ∧ FinR e s t) ∧
      (∀ t, RunG (UserCycle real invF) fastLen s t → FinR e s t) ∧
      (∀ m, m < fastLen → ∀ t, RunG (UserCycle real invF) m s t →
        t.regs._PC = e.pcAt m) := by
  have hret : e.g0[30].toNat < 2 ^ 55 := by have := hro.2.1; omega
  have h0' : TInv I hI (real := real) invF words Site (MH e s) 0 s :=
    ⟨⟨h0.1, Step.Keeps.refl _⟩, h0.2⟩
  have hN : ∀ (k : Nat) (u t : State), k + 1 < fastLen →
      TInv I hI (real := real) invF words Site (MH e s) k u →
      UserCycle real invF u t → ∃ e0 e1 e2 e3 : BitVec 8,
        CodeFetchView.codeWord e0 e1 e2 e3 = words (k + 1) ∧
        NextWordFacts invF (seeReset t) e0 e1 e2 e3 := fun k u t hk hT hc =>
    hN_at I hI hCL hS4 hP hClean hDraws e hok s k u t hk (tinv_mh I hI hT) hc
  have hS : ∀ (k : Nat) (u t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < fastLen →
      TInv I hI (real := real) invF words Site (MH e s) k u → UserCycle real invF u t →
      Start real invF t c acc (words (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site (k + 1) (seeReset t) :=
    fun k u t c acc sF hk hT hc B hbt =>
      hSall I hI hCL hS4 hP hClean hDraws e hok hret s k u t c acc sF hk (tinv_mh I hI hT) hc B hbt
  have R := trace_framed_run I hI invF words Site e.pcAt fastLen (by decide) (MH e s) (FinR e s)
    (fun k hk => harmAll I hI hS4 hcanon k hk) nonRaiser
    (fun k u t hk hT hc => frame I hI hCL hS4 hP hClean hDraws k u t hk hT.2.1 hc)
    hN hS (hMH I hI hCL hS4 hP hClean hDraws e hok s)
    (fun u t _ hT hc => lastR I hI hCL hS4 hP hClean hDraws e hok hro s h0.1.2 u t hT hc) s hpc h0'
  refine ⟨R.1, R.2, fun m hm t r => ?_⟩
  exact (trace_framed_prefix I hI invF words Site e.pcAt fastLen (MH e s)
    (fun k u t hk hT hc => frame I hI hCL hS4 hP hClean hDraws k u t hk hT.2.1 hc)
    hN hS (hMH I hI hCL hS4 hP hClean hDraws e hok s) s hpc h0' m hm t r).1

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
