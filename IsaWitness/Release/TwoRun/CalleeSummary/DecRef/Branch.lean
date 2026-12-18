/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.RegCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Val
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid1
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid2
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid4
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid6
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid7
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.RetF
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Branch
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Branch`: the Local trace's branches (D2309 C3)

`hM7` (`b.eq`, taken: `m_rc = 1`), `hM13` (`b.hi`, not taken), `hM16` (`cbz w22`, taken: no
field count), `hM26` (`cbz x0`, not taken: the page), `hM30` (`b.ne`, not taken: owner),
`hM37` (`b.eq`, not taken: `used - 1 ≠ 0`), `hM40` (`cbz x19`, taken). Each takes the step's PC
(`Ent.pcAt`, at the load base `e.b`); a taken branch lands at `Ent.pcAt (k + 1)`, the others at
`PC + 4`. `hM17` (`bl mi_free`): to `mi_free`, `X30 := e.b + retMf`. `hM38`, `hM45`: the `ret`s.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open Alloc (invF mrsKeep raw_of)
open IsaWitness.Release.Export.KitBranch
set_option linter.unusedSectionVars false
set_option autoImplicit false


/-- The PC of an in-trace step: `e.b` plus a constant. -/
theorem pcAt_split (e : Ent) (k : Nat) (hk : k < fastLen) :
    e.pcAt k = e.b + (entry + BitVec.ofNat 64 (4 * idx k)) := by
  simp only [Ent.pcAt, hk, ↓reduceIte]
  rw [BitVec.add_assoc]

/-- A conditional branch's target from an in-trace step. -/
theorem tgtC_split (e : Ent) (k : Nat) (hk : k < fastLen) (s : State)
    (hpc : s.regs._PC = e.pcAt k) (imm : BitVec 19) :
    IsaWitness.Forms.Impl.Forms.Branch.Cond.target imm s.regs =
      e.b + (entry + BitVec.ofNat 64 (4 * idx k) + sign_extend (imm +++ 0#2) 64) := by
  show s.regs._PC + _ = _
  rw [hpc, pcAt_split e k hk, BitVec.add_assoc]

/-- A compare-and-branch target from an in-trace step. -/
theorem tgtZ_split (e : Ent) (k : Nat) (hk : k < fastLen) (s : State)
    (hpc : s.regs._PC = e.pcAt k) (imm : BitVec 19) :
    IsaWitness.Forms.Impl.Forms.Branch.Compare.target imm s.regs =
      e.b + (entry + BitVec.ofNat 64 (4 * idx k) + sign_extend (imm +++ 0#2) 64) := by
  show s.regs._PC + _ = _
  rw [hpc, pcAt_split e k hk, BitVec.add_assoc]

/-- A `BL` target from an in-trace step. -/
theorem tgtL_split (e : Ent) (k : Nat) (hk : k < fastLen) (s : State)
    (hpc : s.regs._PC = e.pcAt k) (imm : BitVec 26) :
    IsaWitness.Forms.Impl.Forms.Branch.BL.target imm s.regs =
      e.b + (entry + BitVec.ofNat 64 (4 * idx k) + sign_extend (imm +++ 0#2) 64) := by
  show s.regs._PC + _ = _
  rw [hpc, pcAt_split e k hk, BitVec.add_assoc]

/-- `e.b` plus an image offset is low. -/
theorem low_of (e : Ent) (hok : e.Ok) (C : BitVec 64) (hC : C.toNat < 0x473e08) :
    (e.b + C).toNat < 2 ^ 55 := by
  have hb := hok.bLo
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Ent.gAt_succ (e : Ent) (k : Nat) : e.gAt (k + 1) = e.stepG k (e.gAt k) := rfl
theorem Ent.stepG_7 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 7 g = g := rfl
theorem Ent.stepG_13 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 13 g = g := rfl
theorem Ent.stepG_16 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 16 g = g := rfl
theorem Ent.stepG_17 (e : Ent) (g : Vector (BitVec 64) 31) :
    e.stepG 17 g = g.set 30 (e.b + retMf) (by decide) := by
  show g.setIfInBounds 30 (e.b + retMf) = _
  ext i hi
  simp only [Vector.getElem_setIfInBounds, Vector.getElem_set]
theorem Ent.stepG_26 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 26 g = g := rfl
theorem Ent.stepG_30 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 30 g = g := rfl
theorem Ent.stepG_37 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 37 g = g := rfl
theorem Ent.stepG_38 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 38 g = g := rfl
theorem Ent.stepG_45 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 45 g = g := rfl
theorem Ent.stepG_40 (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 40 g = g := rfl

theorem Ent.g16_22 (e : Ent) : (e.gAt 16)[22] = (e.hi.setWidth 64 >>> 13) &&& 0x7f8#64 := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g26_0 (e : Ent) : (e.gAt 26)[0] = e.pg := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g38_30 (e : Ent) : (e.gAt 38)[30] = e.b + retMf := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g45_30 (e : Ent) : (e.gAt 45)[30] = e.g0[30] := by
  simp only [Ent.gAt, Ent.stepG, Vector.getElem_setIfInBounds] <;> simp
theorem Ent.g40_19 (e : Ent) : (e.gAt 40)[19] = 0#64 := by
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

/-- **Trace step 7** (`b.eq`, taken: `m_rc = 1`): to `dec + 24`. -/
theorem hM7 (e : Ent) (hok : e.Ok) (s0 s t : State) (hpc : s.regs._PC = e.pcAt 7)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 7 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.pcAt 8 ∧ Inv e s0 8 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg := tgtC_split e 7 (by decide) s hpc 17#19
  have h := hM_bc I hI hCL hS4 hP hClean hDraws e hok s0 s t 7 hInv ⟨17#19, 0#4⟩
    (by decide +kernel) (by decide +kernel) (fun _ h => h)
    (by rw [htg]; exact low_of e hok _ (by decide +kernel)) hR hav_7 hcyc
    (e.stepG_7 (e.gAt 7))
    (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨?_, h.2⟩
  rw [h.1, pcAt_split e 8 (by decide)]
  refine (ite_eq_left (hInv.conds.eq7 rfl)).trans ?_
  rw [htg]
  exact congrArg (e.b + ·) (by decide +kernel)

/-- **Trace step 13** (`b.hi`, not taken: tag `≤ 0x3c`). -/
theorem hM13 (e : Ent) (hok : e.Ok) (s0 s t : State) (hpc : s.regs._PC = e.pcAt 13)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 13 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 14 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg := tgtC_split e 13 (by decide) s hpc 46#19
  have h := hM_bc I hI hCL hS4 hP hClean hDraws e hok s0 s t 13 hInv ⟨46#19, 8#4⟩
    (by decide +kernel) (by decide +kernel) (fun _ h => h)
    (by rw [htg]; exact low_of e hok _ (by decide +kernel)) hR hav_13 hcyc
    (e.stepG_13 (e.gAt 13)) (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))
  have hf := hInv.conds.hi13 rfl
  exact ⟨h.1.trans (ite_eq_right (fun h' => Bool.noConfusion (h'.symm.trans hf))), h.2⟩

/-- **Trace step 16** (`cbz w22`, taken: no field count): to `bl mi_free`. -/
theorem hM16 (e : Ent) (hok : e.Ok) (s0 s t : State) (hpc : s.regs._PC = e.pcAt 16)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 16 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.pcAt 17 ∧ Inv e s0 17 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg := tgtZ_split e 16 (by decide) s hpc 34#19
  have h := hM_cb I hI hCL hS4 hP hClean hDraws e hok s0 s t 16 hInv ⟨0#1, 34#19, 22#5⟩
    (by decide +kernel) (by decide +kernel) (fun _ h => h)
    (by rw [htg]; exact low_of e hok _ (by decide +kernel)) hR hav_16 hcyc
    (e.stepG_16 (e.gAt 16)) (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨?_, h.2⟩
  rw [h.1, pcAt_split e 17 (by decide)]
  refine (ite_eq_left ?_).trans ?_
  · change (BitVec.setWidth 32 s.regs.gpr[22] == 0#32) = true
    rw [hInv.gpr, e.g16_22, hok.noObjs]
    rfl
  · rw [htg]
    exact congrArg (e.b + ·) (by decide +kernel)

/-- **Trace step 26** (`cbz x0`, not taken: the page). -/
theorem hM26 (e : Ent) (hok : e.Ok) (s0 s t : State) (hpc : s.regs._PC = e.pcAt 26)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 26 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 27 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg := tgtZ_split e 26 (by decide) s hpc 12#19
  have h := hM_cb I hI hCL hS4 hP hClean hDraws e hok s0 s t 26 hInv ⟨1#1, 12#19, 0#5⟩
    (by decide +kernel) (by decide +kernel) (fun _ h => h)
    (by rw [htg]; exact low_of e hok _ (by decide +kernel)) hR hav_26 hcyc
    (e.stepG_26 (e.gAt 26)) (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨h.1.trans (ite_eq_right ?_), h.2⟩
  change ¬ (s.regs.gpr[0] == 0#64) = true
  rw [hInv.gpr, e.g26_0, beq_iff_eq]
  exact hok.pgNz

/-- **Trace step 30** (`b.ne`, not taken: owner = `TPIDR_EL0`). -/
theorem hM30 (e : Ent) (hok : e.Ok) (s0 s t : State) (hpc : s.regs._PC = e.pcAt 30)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 30 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 31 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg := tgtC_split e 30 (by decide) s hpc 9#19
  have h := hM_bc I hI hCL hS4 hP hClean hDraws e hok s0 s t 30 hInv ⟨9#19, 1#4⟩
    (by decide +kernel) (by decide +kernel) (fun _ h => h)
    (by rw [htg]; exact low_of e hok _ (by decide +kernel)) hR hav_30 hcyc
    (e.stepG_30 (e.gAt 30)) (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))
  have hf := hInv.conds.ne30 rfl
  exact ⟨h.1.trans (ite_eq_right (fun h' => Bool.noConfusion (h'.symm.trans hf))), h.2⟩

/-- **Trace step 37** (`b.eq`, not taken: `used - 1 ≠ 0`). -/
theorem hM37 (e : Ent) (hok : e.Ok) (s0 s t : State) (hpc : s.regs._PC = e.pcAt 37)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 37 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 38 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg := tgtC_split e 37 (by decide) s hpc 6#19
  have h := hM_bc I hI hCL hS4 hP hClean hDraws e hok s0 s t 37 hInv ⟨6#19, 0#4⟩
    (by decide +kernel) (by decide +kernel) (fun _ h => h)
    (by rw [htg]; exact low_of e hok _ (by decide +kernel)) hR hav_37 hcyc
    (e.stepG_37 (e.gAt 37)) (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))
  have hf := hInv.conds.eq37 rfl
  exact ⟨h.1.trans (ite_eq_right (fun h' => Bool.noConfusion (h'.symm.trans hf))), h.2⟩

/-- **Trace step 40** (`cbz x19`, taken: `x19 = 0`): to `dec + 19`. -/
theorem hM40 (e : Ent) (hok : e.Ok) (s0 s t : State) (hpc : s.regs._PC = e.pcAt 40)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 40 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.pcAt 41 ∧ Inv e s0 41 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg := tgtZ_split e 40 (by decide) s hpc 0x7ffcf#19
  have h := hM_cb I hI hCL hS4 hP hClean hDraws e hok s0 s t 40 hInv
    ⟨1#1, 0x7ffcf#19, 19#5⟩
    (by decide +kernel) (by decide +kernel) (fun _ h => h)
    (by rw [htg]; exact low_of e hok _ (by decide +kernel)) hR hav_40 hcyc
    (e.stepG_40 (e.gAt 40)) (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨?_, h.2⟩
  rw [h.1, pcAt_split e 41 (by decide)]
  refine (ite_eq_left ?_).trans ?_
  · change (s.regs.gpr[19] == 0#64) = true
    rw [hInv.gpr, e.g40_19]
    rfl
  · rw [htg]
    exact congrArg (e.b + ·) (by decide +kernel)

/-- A `BL` step of the trace invariant: `X30 := PC + 4`. -/
theorem hM_bl (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (x : BitVec 26)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.Branch.BL.form)
    (hx : IsaWitness.Forms.Impl.Forms.Branch.BL.encode x = words k)
    (hsb : ∀ u, Site k u → siteBl (words k) u)
    (hlow : (IsaWitness.Forms.Impl.Forms.Branch.BL.target x s.regs).toNat < 2 ^ 55)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF
      (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    (hg : s.regs.gpr.set 30 (s.regs._PC + 4#64) (by decide) = e.gAt (k + 1))
    (hsp : e.spAt (k + 1) = e.spAt k)
    (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q) (hc : Conds (k + 1) t) :
    t.regs._PC = IsaWitness.Forms.Impl.Forms.Branch.BL.target x s.regs ∧
      Inv e s0 (k + 1) t := by
  obtain ⟨c0, acc0, H0, hcs, hWR, hRS, hf, hel, hsite, -⟩ := id hR
  have hend := kit_hend_of (w := words k) H0 hcs hWR hRS hcyc.1
  obtain ⟨hpc, hgt, -, sExec, ⟨sF, drawn, reach⟩, hm⟩ := bl_gpr_K I hI hCL hS4 hP hClean
    hDraws H0 hcyc hel (words k) hf hcf x hx (hsb _ hsite) hlow hend
  have hkV := bl_userV1_K I hI hCL hS4 hP hClean hDraws H0 hcyc hel (words k) hf hcf x hx
    (hsb _ hsite) hend
  obtain ⟨_, _, H, -⟩ := id hR
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Alloc.Inv.hops B raw hcyc
  refine ⟨hpc, Inv.next hok hInv B raw hcyc (by rw [hgt]; exact hg)
    (by rw [hkV.1.1]; exact hInv.sp.trans hsp.symm) hkV.2.2.2.2.1 hkV.2.2.2.2.2
    (fun q _ _ => by
      rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])
    (fun q hq => ?_) hc⟩
  rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq, hview]

/-- **Trace step 17** (`bl mi_free`): to `mi_free`, `X30 := e.b + retMf`. -/
theorem hM17 (e : Ent) (hok : e.Ok) (s0 s t : State) (hpc : s.regs._PC = e.pcAt 17)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 17 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.pcAt 18 ∧ Inv e s0 18 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have htg := tgtL_split e 17 (by decide) s hpc 0xc607#26
  have hp := hpc.trans (pcAt_split e 17 (by decide))
  have hv : e.b + (entry + BitVec.ofNat 64 (4 * idx 17)) + 4#64 = e.b + retMf := by
    rw [BitVec.add_assoc]
    exact congrArg (e.b + ·) (by decide +kernel)
  have h := hM_bl I hI hCL hS4 hP hClean hDraws e hok s0 s t 17 hInv 0xc607#26
    (by decide +kernel) (by decide +kernel) (fun _ h => h)
    (by rw [htg]; exact low_of e hok _ (by decide +kernel)) hR hav_17 hcyc
    (by rw [hInv.gpr, hp, hv]
        exact (e.stepG_17 (e.gAt 17)).symm) (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨?_, h.2⟩
  rw [h.1, htg, pcAt_split e 18 (by decide)]
  exact congrArg (e.b + ·) (by decide +kernel)

/-- A `RET` (`X30`) step of the trace invariant. -/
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

/-- **Trace step 38** (`mi_free`'s `ret`): back to `lean_dec_ref_cold`, `e.b + retMf`. -/
theorem hM38 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 38 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.pcAt 39 ∧ Inv e s0 39 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have h := hM_ret I hI hCL hS4 hP hClean hDraws e hok s0 s t 38 hInv (by decide +kernel)
    (by decide +kernel) (fun _ h => h) hR hav_38 hcyc ((e.gAt_succ 38).trans (e.stepG_38 _))
    (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨?_, h.2⟩
  rw [h.1, e.g38_30, pcAt_split e 39 (by decide)]
  exact congrArg (e.b + ·) (by decide +kernel)

/-- **Trace step 45** (the last `ret`): to the caller, `e.g0[30]`. -/
theorem hM45 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 45 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.g0[30] ∧ Inv e s0 46 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have h := hM_ret I hI hCL hS4 hP hClean hDraws e hok s0 s t 45 hInv (by decide +kernel)
    (by decide +kernel) (fun _ h => h) hR hav_45 hcyc ((e.gAt_succ 45).trans (e.stepG_45 _))
    (by simp [Ent.spAt]) (fun _ => rfl)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))
  exact ⟨h.1.trans e.g45_30, h.2⟩

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
