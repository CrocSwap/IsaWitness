/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Cycle.Interface.S3.CensusDefs

/-!
# `BttNotReset` preservation for all 19 `Forms.Branch` forms (D1009)

Proves `ProgSetsSat (fun g _ => ∀ s r, BttNotReset r → BttNotReset (g s r))` for every case
program of all 19 forms in `Forms/Branch/Table0.lean`. Combined with `p.Writes censusLocs`
and `CensusFullData.censusLocs_disj`, this discharges `ProgSetsSat (CensusSet _)`.
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Table.CensusBranchReady
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface IsaWitness.ModelIface.Model IsaWitness.Std.UserView

public abbrev BttOk : (State → Regs → Regs) → Footprint → Prop :=
  fun g _ => ∀ s r, BttNotReset r → BttNotReset (g s r)

private theorem btt_id {g : State → Regs → Regs} {fp : Footprint}
    (h : ∀ s r, (g s r).Branchtypetaken = r.Branchtypetaken) : BttOk g fp :=
  fun s r hr => by unfold BttNotReset; rw [h]; exact hr

private theorem decodePrefix_btt {see : Int} {sites : List Nat} {p : Prog}
    (hp : ProgSetsSat BttOk p) :
    ProgSetsSat BttOk (Forms.Impl.BtiStep.decodePrefix see sites p) := by
  unfold Forms.Impl.BtiStep.decodePrefix
  refine .setRegs (btt_id fun _ _ => rfl) ?_
  induction sites with
  | nil => exact hp
  | cons _ _ ih => exact .bump ih

private theorem eodW_btt {bti : Bool} {p : Prog} (hp : ProgSetsSat BttOk p) :
    ProgSetsSat BttOk (Std.EodCases.eodW bti p) := by
  cases bti with
  | false => exact hp
  | true => exact .test (.call fun _ => hp) hp

private theorem eodCases_btt {f : Form} {d : FormData f}
    {body : Bool → d.Fields → Prog} {see : Int} {sites : List Nat}
    (hc : d.cases = Std.EodCases.cases body see sites)
    (hp : ∀ b x, ProgSetsSat BttOk (body b x)) :
    d.AllProgs (ProgSetsSat BttOk) := by
  intro c hmem real _ x
  rw [hc] at hmem
  simp only [Std.EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> exact decodePrefix_btt (hp _ x)

private theorem btiStep_cases_btt {f : Form} {d : FormData f}
    {exec : Forms.Impl.BtiStep.ExecSpec d.Fields} {see : Int} {sites : List Nat}
    (hc : d.cases = Forms.Impl.BtiStep.cases exec see sites)
    (hp : ∀ x, ProgSetsSat BttOk (exec.prog x)) :
    d.AllProgs (ProgSetsSat BttOk) := by
  intro c hmem real _ x
  rw [hc] at hmem
  simp only [Forms.Impl.BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact decodePrefix_btt (hp x)
  · exact decodePrefix_btt (.test (.call fun _ => hp x) (hp x))

private theorem testRegs_btt {c : Regs → Bool} {t e : Prog}
    (ht : ProgSetsSat BttOk t) (he : ProgSetsSat BttOk e) :
    ProgSetsSat BttOk (Forms.Impl.SimdAccess.testRegs c t e) :=
  .test ht he

private theorem writeTarget_btt (addr : BitVec 64) :
    ProgSetsSat BttOk (Forms.Impl.Forms.Branch.writeTarget addr) :=
  .setRegs (btt_id fun _ _ => rfl) .done

private theorem profileTarget_btt (target addr : BitVec 64) (kind : BranchType)
    (cond : Bool) :
    ProgSetsSat BttOk (Forms.Impl.Forms.Branch.profileTarget target addr kind cond) := by
  unfold Forms.Impl.Forms.Branch.profileTarget
  have hnext : ProgSetsSat BttOk
      (Forms.Impl.SimdAccess.testRegs (fun r => featureAt r .FEAT_SPE)
        (.call (fun _ => .profile (.speBranch target kind cond true))
          (fun _ => Forms.Impl.Forms.Branch.writeTarget addr))
        (Forms.Impl.Forms.Branch.writeTarget addr)) :=
    testRegs_btt (.call fun _ => writeTarget_btt addr) (writeTarget_btt addr)
  dsimp only; exact testRegs_btt (.call fun _ => hnext) hnext

private theorem branchProg_btt (target : BitVec 64) (kind : BranchType) (cond : Bool)
    (hk : kind ≠ .BranchType_RESET) :
    ProgSetsSat BttOk (Forms.Impl.Forms.Branch.branchProg target kind cond) := by
  unfold Forms.Impl.Forms.Branch.branchProg
  exact .setRegs (fun _ _ _ => hk)
    (.skip (.peek fun addr => profileTarget_btt target addr kind cond))

private theorem notTaken_btt : ProgSetsSat BttOk Forms.Impl.Forms.Branch.Cond.notTaken :=
  testRegs_btt (.choose fun _ => .call fun _ => .done) .done

private theorem setNext_btt (bt : BitVec 2) {k : Prog} (hk : ProgSetsSat BttOk k) :
    ProgSetsSat BttOk (Forms.Impl.Forms.Branch.Indirect.setNext bt k) :=
  .setRegs (btt_id fun _ _ => rfl) hk

private theorem pushRecord_btt {k : Prog} (hk : ProgSetsSat BttOk k) :
    ProgSetsSat BttOk (Forms.Impl.Forms.Branch.BL.pushRecord k) :=
  .peek fun _ => .call fun _ => hk

private theorem advanceEl0Gcs_btt {k : Prog} (hk : ProgSetsSat BttOk k) :
    ProgSetsSat BttOk (Forms.Impl.Memory.advanceEl0Gcs k) :=
  .bump (.setRegs (btt_id fun _ _ => rfl) hk)

private theorem linkTarget_btt (addr : BitVec 64) :
    ProgSetsSat BttOk (Forms.Impl.Forms.Branch.Indirect.linkTarget addr) :=
  .peek fun _ => .setRegs (btt_id fun _ _ => rfl)
    (setNext_btt 2#2 (branchProg_btt addr .BranchType_INDCALL false (by intro h; cases h)))

private theorem takeTarget_btt (rn : BitVec 5) (addr : BitVec 64) :
    ProgSetsSat BttOk (Forms.Impl.Forms.Branch.Indirect.takeTarget rn addr) :=
  .peek fun bt => setNext_btt bt (branchProg_btt addr .BranchType_INDIR false (by intro h; cases h))

private theorem pushThenLink_btt (addr : BitVec 64) :
    ProgSetsSat BttOk (Forms.Impl.Forms.Branch.Indirect.pushThenLink addr) :=
  .skip (testRegs_btt (pushRecord_btt (linkTarget_btt addr)) (linkTarget_btt addr))

private theorem returnTail_btt (target : BitVec 64) :
    ProgSetsSat BttOk (Forms.Impl.Forms.Branch.Return.tail target) :=
  .setRegs (btt_id fun _ _ => rfl)
    (branchProg_btt target .BranchType_RET false (by intro h; cases h))

private theorem targetCheck_btt (target : BitVec 64) (kind : GCSInstruction) :
    ProgSetsSat BttOk (Forms.Impl.Forms.Branch.Return.targetCheck target kind) :=
  .skip (testRegs_btt (.call fun addr => advanceEl0Gcs_btt (returnTail_btt addr))
    (returnTail_btt target))

private theorem pauth_btt (op : Bool → BitVec 64 → BitVec 64 → Call (BitVec 64))
    (kind : Forms.Impl.Forms.Branch.PAuth.Kind) (rn rm : BitVec 5) (fromSp keyA : Bool) :
    ProgSetsSat BttOk (Forms.Impl.Forms.Branch.PAuth.program op kind rn rm fromSp keyA) := by
  refine .bump (.peek fun _ => .peek fun _ => .call fun addr => ?_)
  cases kind with
  | jump => exact takeTarget_btt rn addr
  | call => exact pushThenLink_btt addr
  | ret => exact targetCheck_btt addr _

private theorem condProgram_btt (cond : BitVec 4) (imm : BitVec 19) :
    ProgSetsSat BttOk (Forms.Impl.Forms.Branch.Cond.program cond imm) :=
  .bump (testRegs_btt
    (.peek fun addr => branchProg_btt addr .BranchType_DIR true (by intro h; cases h))
    notTaken_btt)

public section

theorem B.btt_ok : Forms.Impl.Forms.Branch.B.data.AllProgs (ProgSetsSat BttOk) :=
  btiStep_cases_btt rfl fun _ =>
    .peek fun addr => branchProg_btt addr .BranchType_DIR false (by intro h; cases h)

theorem ERETA.btt_ok : Forms.Impl.Forms.Branch.ERETA.data.AllProgs (ProgSetsSat BttOk) :=
  eodCases_btt rfl fun _ _ => eodW_btt .raise

theorem RETA.btt_ok : Forms.Impl.Forms.Branch.RETA.data.AllProgs (ProgSetsSat BttOk) :=
  eodCases_btt rfl fun _ _ => .test (eodW_btt (pauth_btt _ _ _ _ _ _)) (eodW_btt .raise)

theorem BL.btt_ok : Forms.Impl.Forms.Branch.BL.data.AllProgs (ProgSetsSat BttOk) :=
  btiStep_cases_btt rfl fun _ =>
    let h := .peek fun _ => .setRegs (btt_id fun _ _ => rfl)
      (.peek fun addr => branchProg_btt addr .BranchType_DIRCALL false (by intro h; cases h))
    .skip (testRegs_btt (pushRecord_btt h) h)

theorem BLRA.btt_ok : Forms.Impl.Forms.Branch.BLRA.data.AllProgs (ProgSetsSat BttOk) :=
  eodCases_btt rfl fun _ _ => .test (eodW_btt (pauth_btt _ _ _ _ _ _)) (eodW_btt .raise)

theorem TBNZ.btt_ok : Forms.Impl.Forms.Branch.TBNZ.data.AllProgs (ProgSetsSat BttOk) :=
  btiStep_cases_btt rfl fun _ => by
    unfold Forms.Impl.Forms.Branch.TBNZ.exec Forms.Impl.Forms.Branch.BitTest.program
    dsimp only; exact testRegs_btt
      (.peek fun addr => branchProg_btt addr .BranchType_DIR true (by intro h; cases h))
      notTaken_btt

theorem CBNZ.btt_ok : Forms.Impl.Forms.Branch.CBNZ.data.AllProgs (ProgSetsSat BttOk) :=
  btiStep_cases_btt rfl fun _ => by
    unfold Forms.Impl.Forms.Branch.CBNZ.exec Forms.Impl.Forms.Branch.Compare.program
    dsimp only; exact testRegs_btt
      (.peek fun addr => branchProg_btt addr .BranchType_DIR true (by intro h; cases h))
      notTaken_btt

theorem ERET.btt_ok : Forms.Impl.Forms.Branch.ERET.data.AllProgs (ProgSetsSat BttOk) :=
  eodCases_btt rfl fun _ _ => eodW_btt .raise

theorem BR.btt_ok : Forms.Impl.Forms.Branch.BR.data.AllProgs (ProgSetsSat BttOk) :=
  btiStep_cases_btt rfl fun x => .bump (.peek fun addr => takeTarget_btt x.Rn addr)

theorem CBZ.btt_ok : Forms.Impl.Forms.Branch.CBZ.data.AllProgs (ProgSetsSat BttOk) :=
  btiStep_cases_btt rfl fun _ => by
    unfold Forms.Impl.Forms.Branch.CBZ.exec Forms.Impl.Forms.Branch.Compare.program
    dsimp only; exact testRegs_btt
      (.peek fun addr => branchProg_btt addr .BranchType_DIR true (by intro h; cases h))
      notTaken_btt

theorem BCond.btt_ok : Forms.Impl.Forms.Branch.BCond.data.AllProgs (ProgSetsSat BttOk) :=
  btiStep_cases_btt rfl fun x => condProgram_btt x.cond x.imm19

theorem RET.btt_ok : Forms.Impl.Forms.Branch.RET.data.AllProgs (ProgSetsSat BttOk) :=
  btiStep_cases_btt rfl fun _ => .bump (.peek fun target => targetCheck_btt target _)

theorem TBZ.btt_ok : Forms.Impl.Forms.Branch.TBZ.data.AllProgs (ProgSetsSat BttOk) :=
  btiStep_cases_btt rfl fun _ => by
    unfold Forms.Impl.Forms.Branch.TBZ.exec Forms.Impl.Forms.Branch.BitTest.program
    dsimp only; exact testRegs_btt
      (.peek fun addr => branchProg_btt addr .BranchType_DIR true (by intro h; cases h))
      notTaken_btt

theorem GCSB.btt_ok : Forms.Impl.Forms.Branch.GCSB.data.AllProgs (ProgSetsSat BttOk) :=
  eodCases_btt rfl fun _ _ => .test (eodW_btt .done) (eodW_btt .raise)

theorem BRA.btt_ok : Forms.Impl.Forms.Branch.BRA.data.AllProgs (ProgSetsSat BttOk) :=
  eodCases_btt rfl fun _ _ => .test (eodW_btt (pauth_btt _ _ _ _ _ _)) (eodW_btt .raise)

theorem BTI.btt_ok : Forms.Impl.Forms.Branch.BTI.data.AllProgs (ProgSetsSat BttOk) :=
  eodCases_btt rfl fun _ _ => .setRegs (btt_id fun _ _ => rfl)
    (eodW_btt (.setRegs (btt_id fun _ _ => rfl) .done))

theorem BCCond.btt_ok : Forms.Impl.Forms.Branch.BCCond.data.AllProgs (ProgSetsSat BttOk) :=
  eodCases_btt rfl fun _ x => .test (eodW_btt (condProgram_btt x.cond x.imm19)) (eodW_btt .raise)

theorem DRPS.btt_ok : Forms.Impl.Forms.Branch.DRPS.data.AllProgs (ProgSetsSat BttOk) :=
  eodCases_btt rfl fun _ _ => eodW_btt .raise

theorem BLR.btt_ok : Forms.Impl.Forms.Branch.BLR.data.AllProgs (ProgSetsSat BttOk) :=
  btiStep_cases_btt rfl fun _ => .bump (.peek fun addr => pushThenLink_btt addr)

end

end IsaWitness.Forms.Table.CensusBranchReady
