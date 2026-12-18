/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.RegCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Avoid1
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Avoid2
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Avoid4
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.RetF
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Branch
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open Alloc (invF mrsKeep raw_of)
open IsaWitness.Release.Export.KitBranch
set_option linter.unusedSectionVars false
set_option autoImplicit false


theorem pcAt_split (e : Ent) (k : Nat) (hk : k < fastLen) :
    e.pcAt k = e.b + (pcOf (idx k)) := by
  simp only [Ent.pcAt, hk, ↓reduceIte]

/-- A conditional branch's target from an in-trace step. -/
theorem tgtC_split (e : Ent) (k : Nat) (hk : k < fastLen) (s : State)
    (hpc : s.regs._PC = e.pcAt k) (imm : BitVec 19) :
    IsaWitness.Forms.Impl.Forms.Branch.Cond.target imm s.regs =
      e.b + (pcOf (idx k) + sign_extend (imm +++ 0#2) 64) := by
  show s.regs._PC + _ = _
  rw [hpc, pcAt_split e k hk, BitVec.add_assoc]

/-- A compare-and-branch target from an in-trace step. -/
theorem tgtZ_split (e : Ent) (k : Nat) (hk : k < fastLen) (s : State)
    (hpc : s.regs._PC = e.pcAt k) (imm : BitVec 19) :
    IsaWitness.Forms.Impl.Forms.Branch.Compare.target imm s.regs =
      e.b + (pcOf (idx k) + sign_extend (imm +++ 0#2) 64) := by
  show s.regs._PC + _ = _
  rw [hpc, pcAt_split e k hk, BitVec.add_assoc]

/-- A `B` target from an in-trace step. -/
theorem tgtL_split (e : Ent) (k : Nat) (hk : k < fastLen) (s : State)
    (hpc : s.regs._PC = e.pcAt k) (imm : BitVec 26) :
    IsaWitness.Forms.Impl.Forms.Branch.B.target imm s.regs =
      e.b + (pcOf (idx k) + sign_extend (imm +++ 0#2) 64) := by
  show s.regs._PC + _ = _
  rw [hpc, pcAt_split e k hk, BitVec.add_assoc]

/-- `e.b` plus an image offset is low. -/
theorem low_of (e : Ent) (hok : e.Ok) (C : BitVec 64) (hC : C.toNat < 0x473dc8) :
    (e.b + C).toNat < 2 ^ 55 := by
  have hb := hok.bLo
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Ent.gAt_succ (e : Ent) (k : Nat) : e.gAt (k + 1) = e.stepG k (e.gAt k) := rfl
theorem Ent.stepG_3 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 3 g = g := rfl
theorem Ent.stepG_5 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 5 g = g := rfl
theorem Ent.stepG_7 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 7 g = g := rfl
theorem Ent.stepG_8 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 8 g = g := rfl
theorem Ent.stepG_17 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 17 g = g := rfl
theorem Ent.stepG_21 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 21 g = g := rfl
theorem Ent.stepG_28 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 28 g = g := rfl
theorem Ent.stepG_29 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 29 g = g := rfl
theorem Ent.g17_0 (e : Ent) : (e.gAt 17)[0] = e.pg := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g29_30 (e : Ent) : (e.gAt 29)[30] = e.g0[30] := by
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




/-- A `B.cond` step of the trace invariant. -/
theorem hM_bc (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (x : IsaWitness.Forms.Impl.Forms.Branch.BCond.Fields)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.Branch.BCond.form)
    (hx : IsaWitness.Forms.Impl.Forms.Branch.BCond.encode x = words k)
    (hsb : ∀ u, Site k u → Step.siteBcond (words k) u)
    (hlow : (IsaWitness.Forms.Impl.Forms.Branch.Cond.target x.imm19 s.regs).toNat < 2 ^ 55)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF
      (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    (hg : e.gAt (k + 1) = e.gAt k) (hsp : e.spAt (k + 1) = e.spAt k)
    (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q) (hc : Conds (k + 1) t) :
    t.regs._PC = (if IsaWitness.Forms.Impl.Forms.Conditional.holds x.cond s.regs.PSTATE then
        IsaWitness.Forms.Impl.Forms.Branch.Cond.target x.imm19 s.regs else s.regs._PC + 4#64) ∧
      Inv e s0 (k + 1) t := by
  obtain ⟨hpc, hgt, hkV, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    Step.bcondStepF I hI invF words Site hCL hS4 hP hClean hDraws k x s t hcf hx hsb hlow hR hcyc
  obtain ⟨_, _, H, -⟩ := id hR
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Alloc.Inv.hops B raw hcyc
  refine ⟨hpc, Inv.next hok hInv B raw hcyc (by rw [hgt, hInv.gpr, hg])
    (by rw [hkV.1.1, hInv.sp, hsp]) hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q _ _ => by
      rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])
    (fun q hq => ?_) hc⟩
  rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq, hview]

/-- A `CBZ` step of the trace invariant. -/
theorem hM_cb (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (x : IsaWitness.Forms.Impl.Forms.Branch.CBZ.Fields)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.Branch.CBZ.form)
    (hx : IsaWitness.Forms.Impl.Forms.Branch.CBZ.encode x = words k)
    (hsb : ∀ u, Site k u → Step.siteCbz (words k) u)
    (hlow : (IsaWitness.Forms.Impl.Forms.Branch.Compare.target x.imm19 s.regs).toNat < 2 ^ 55)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF
      (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    (hg : e.gAt (k + 1) = e.gAt k) (hsp : e.spAt (k + 1) = e.spAt k)
    (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q) (hc : Conds (k + 1) t) :
    t.regs._PC = (if IsZero (IsaWitness.Forms.Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat
        s.regs) then IsaWitness.Forms.Impl.Forms.Branch.Compare.target x.imm19 s.regs
        else s.regs._PC + 4#64) ∧
      Inv e s0 (k + 1) t := by
  obtain ⟨c0, acc0, H0, hcs, hWR, hRS, hf, hel, hsite, -⟩ := id hR
  have hend := kit_hend_of (w := words k) H0 hcs hWR hRS hcyc.1
  obtain ⟨hpc, hgt, -, sExec, ⟨sF, drawn, reach⟩, hm⟩ := cbz_gpr_K I hI hCL hS4 hP hClean hDraws
    H0 hcyc hel (words k) hf hcf x hx (hsb _ hsite) hlow hend
  have hkV := cbz_userV1_K I hI hCL hS4 hP hClean hDraws H0 hcyc hel (words k) hf hcf x hx
    (hsb _ hsite) hend
  obtain ⟨_, _, H, -⟩ := id hR
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Alloc.Inv.hops B raw hcyc
  refine ⟨hpc, Inv.next hok hInv B raw hcyc (by rw [hgt]; exact hInv.gpr.trans hg.symm)
    (by rw [hkV.1.1]; exact hInv.sp.trans hsp.symm) hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q _ _ => by
      rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])
    (fun q hq => ?_) hc⟩
  rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq, hview]

theorem hM3 (e : Ent) (hok : e.Ok) (s0 s t : State) (hpc : s.regs._PC = e.pcAt 3)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 3 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.pcAt 4 ∧ Inv e s0 4 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg := tgtC_split e 3 (by decide) s hpc 17#19
  have h := hM_bc I hI hCL hS4 hP hClean hDraws e hok s0 s t 3 hInv ⟨17#19, 13#4⟩
    (by decide +kernel) (by decide +kernel) (fun _ h => h)
    (by rw [htg]; exact low_of e hok _ (by decide +kernel)) hR hav_3 hcyc
    (e.stepG_3 (e.gAt 3))
    (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨?_, h.2⟩
  rw [h.1, pcAt_split e 4 (by decide)]
  refine (ite_eq_left (hInv.conds.le3 rfl)).trans ?_
  rw [htg]
  exact congrArg (e.b + ·) (by decide +kernel)

theorem hM5 (e : Ent) (hok : e.Ok) (s0 s t : State) (hpc : s.regs._PC = e.pcAt 5)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 5 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 6 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg := tgtC_split e 5 (by decide) s hpc 16#19
  have h := hM_bc I hI hCL hS4 hP hClean hDraws e hok s0 s t 5 hInv ⟨16#19, 0#4⟩
    (by decide +kernel) (by decide +kernel) (fun _ h => h)
    (by rw [htg]; exact low_of e hok _ (by decide +kernel)) hR hav_5 hcyc
    (e.stepG_5 (e.gAt 5)) (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hf := hInv.conds.eq5 rfl
  exact ⟨h.1.trans (ite_eq_right (fun h' => Bool.noConfusion (h'.symm.trans hf))), h.2⟩

theorem hM7 (e : Ent) (hok : e.Ok) (s0 s t : State) (hpc : s.regs._PC = e.pcAt 7)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 7 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.pcAt 8 ∧ Inv e s0 8 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg := tgtC_split e 7 (by decide) s hpc 5#19
  have h := hM_bc I hI hCL hS4 hP hClean hDraws e hok s0 s t 7 hInv ⟨5#19, 1#4⟩
    (by decide +kernel) (by decide +kernel) (fun _ h => h)
    (by rw [htg]; exact low_of e hok _ (by decide +kernel)) hR hav_7 hcyc
    (e.stepG_7 (e.gAt 7))
    (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨?_, h.2⟩
  rw [h.1, pcAt_split e 8 (by decide)]
  refine (ite_eq_left (hInv.conds.ne7 rfl)).trans ?_
  rw [htg]
  exact congrArg (e.b + ·) (by decide +kernel)

theorem hM_b (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (x : BitVec 26)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.Branch.B.form)
    (hx : IsaWitness.Forms.Impl.Forms.Branch.B.encode x = words k)
    (hsb : ∀ u, Site k u → Step.siteB (words k) u)
    (hlow : (IsaWitness.Forms.Impl.Forms.Branch.B.target x s.regs).toNat < 2 ^ 55)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF
      (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    (hg : e.gAt (k + 1) = e.gAt k) (hsp : e.spAt (k + 1) = e.spAt k)
    (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q) (hc : Conds (k + 1) t) :
    t.regs._PC = IsaWitness.Forms.Impl.Forms.Branch.B.target x s.regs ∧
      Inv e s0 (k + 1) t := by
  obtain ⟨c0, acc0, H0, hcs, hWR, hRS, hf, hel, hsite, -⟩ := id hR
  have hend := kit_hend_of (w := words k) H0 hcs hWR hRS hcyc.1
  obtain ⟨hpc, hgt, -, sExec, ⟨sF, drawn, reach⟩, hm⟩ := b_gpr_K I hI hCL hS4 hP hClean hDraws
    H0 hcyc hel (words k) hf hcf x hx (hsb _ hsite) hlow hend
  have hkV := b_userV1_K I hI hCL hS4 hP hClean hDraws H0 hcyc hel (words k) hf hcf x hx
    (hsb _ hsite) hend
  obtain ⟨_, _, H, -⟩ := id hR
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Alloc.Inv.hops B raw hcyc
  refine ⟨hpc, Inv.next hok hInv B raw hcyc (by rw [hgt]; exact hInv.gpr.trans hg.symm)
    (by rw [hkV.1.1]; exact hInv.sp.trans hsp.symm) hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q _ _ => by
      rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])
    (fun q hq => ?_) hc⟩
  rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq, hview]

theorem hM8 (e : Ent) (hok : e.Ok) (s0 s t : State) (hpc : s.regs._PC = e.pcAt 8)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 8 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.pcAt 9 ∧ Inv e s0 9 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg := tgtL_split e 8 (by decide) s hpc 0x3f9263c#26
  have h := hM_b I hI hCL hS4 hP hClean hDraws e hok s0 s t 8 hInv 0x3f9263c#26
    (by decide +kernel) (by decide +kernel) (fun _ h => h)
    (by rw [htg]; exact low_of e hok _ (by decide +kernel)) hR hav_8 hcyc
    (e.stepG_8 (e.gAt 8))
    (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨?_, h.2⟩
  rw [h.1, pcAt_split e 9 (by decide)]
  rw [htg]
  exact congrArg (e.b + ·) (by decide +kernel)

theorem hM17 (e : Ent) (hok : e.Ok) (s0 s t : State) (hpc : s.regs._PC = e.pcAt 17)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 17 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 18 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg := tgtZ_split e 17 (by decide) s hpc 12#19
  have h := hM_cb I hI hCL hS4 hP hClean hDraws e hok s0 s t 17 hInv ⟨1#1, 12#19, 0#5⟩
    (by decide +kernel) (by decide +kernel) (fun _ h => h)
    (by rw [htg]; exact low_of e hok _ (by decide +kernel)) hR hav_17 hcyc
    (e.stepG_17 (e.gAt 17)) (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨h.1.trans (ite_eq_right ?_), h.2⟩
  change ¬ (s.regs.gpr[0] == 0#64) = true
  rw [hInv.gpr, e.g17_0, beq_iff_eq]
  exact hok.pgNz

theorem hM21 (e : Ent) (hok : e.Ok) (s0 s t : State) (hpc : s.regs._PC = e.pcAt 21)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 21 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 22 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg := tgtC_split e 21 (by decide) s hpc 9#19
  have h := hM_bc I hI hCL hS4 hP hClean hDraws e hok s0 s t 21 hInv ⟨9#19, 1#4⟩
    (by decide +kernel) (by decide +kernel) (fun _ h => h)
    (by rw [htg]; exact low_of e hok _ (by decide +kernel)) hR hav_21 hcyc
    (e.stepG_21 (e.gAt 21)) (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hf := hInv.conds.ne21 rfl
  exact ⟨h.1.trans (ite_eq_right (fun h' => Bool.noConfusion (h'.symm.trans hf))), h.2⟩

theorem hM28 (e : Ent) (hok : e.Ok) (s0 s t : State) (hpc : s.regs._PC = e.pcAt 28)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 28 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 29 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg := tgtC_split e 28 (by decide) s hpc 6#19
  have h := hM_bc I hI hCL hS4 hP hClean hDraws e hok s0 s t 28 hInv ⟨6#19, 0#4⟩
    (by decide +kernel) (by decide +kernel) (fun _ h => h)
    (by rw [htg]; exact low_of e hok _ (by decide +kernel)) hR hav_28 hcyc
    (e.stepG_28 (e.gAt 28)) (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hf := hInv.conds.eq28 rfl
  exact ⟨h.1.trans (ite_eq_right (fun h' => Bool.noConfusion (h'.symm.trans hf))), h.2⟩

theorem hM_ret (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.Branch.RET.form)
    (hx : IsaWitness.Forms.Impl.Forms.Branch.RET.encode ⟨30#5⟩ = words k)
    (hsr : ∀ u, Site k u → siteRet (words k) u)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF
      IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid (words k))
    (hcyc : UserCycle real invF s t)
    (hg : e.gAt (k + 1) = e.gAt k) (hsp : e.spAt (k + 1) = e.spAt k)
    (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q) (hc : Conds (k + 1) t) :
    t.regs._PC = (e.gAt k)[30] ∧ Inv e s0 (k + 1) t := by
  obtain ⟨hpc, hgt, hkV, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    Step.retStepF I hI invF words Site hCL hS4 hP hClean hDraws k ⟨30#5⟩ s t hcf hx rfl hsr hR
      hcyc
  obtain ⟨_, _, H, -⟩ := id hR
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have raw := raw_of B hav hcyc
  obtain ⟨-, -, -, hcfg⟩ := Alloc.Inv.hops B raw hcyc
  refine ⟨by rw [hpc, hInv.gpr], Inv.next hok hInv B raw hcyc (by rw [hgt, hInv.gpr, hg])
    (by rw [hkV.1.1, hInv.sp, hsp]) hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q _ _ => by
      rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])
    (fun q hq => ?_) hc⟩
  rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq, hview]

theorem hM29 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 29 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.g0[30] ∧ Inv e s0 30 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have h := hM_ret I hI hCL hS4 hP hClean hDraws e hok s0 s t 29 hInv (by decide +kernel)
    (by decide +kernel) (fun _ h => h) hR hav_29 hcyc ((e.gAt_succ 29).trans (e.stepG_29 _))
    (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact ⟨h.1.trans e.g29_30, h.2⟩

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
