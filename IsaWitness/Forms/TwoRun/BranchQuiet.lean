/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.Quiet
public import IsaWitness.Forms.Branch.Data

/-!
# `Forms.TwoRun.BranchQuiet`: direct branches under the branch invariant (D1634)

`BrInv`: `PSTATE.BTYPE` clear (so `btiFault` is false), and SPE and BRBE not implemented. Under it
the direct-branch programs (B, B.cond, CBZ, CBNZ, TBZ, TBNZ) are `Quiet`: no model call and no
value draw is reachable. `quietForm_decode_pair` then relates the decoder's runs with no premise
on calls or draws. `BrInv` is preserved by every write these forms make, and it implies `NoBti`,
the invariant of the ALU rules, so the rules chain.
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms.Impl
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

/-- The branch invariant: BTYPE clear; SPE and BRBE not implemented. -/
@[expose] def BrInv (r : Regs) : Prop :=
  r.PSTATE.BTYPE = 0#2 ∧ featureAt r .FEAT_SPE = false ∧ featureAt r .FEAT_BRBE = false

theorem brInv_noBti {r : Regs} (h : BrInv r) : NoBti r := by
  intro s hs
  subst hs
  simp [btiFault, h.1]

section quiet
variable {I : Regs → Prop} (hI : ∀ r, I r → BrInv r)
include hI

theorem quiet_profileTarget (target address : BitVec 64) (kind : Model.BranchType)
    (conditional : Bool) : Quiet I (Forms.Branch.profileTarget target address kind conditional) :=
  .testF (fun s h => by simp [(hI _ h).2.2])
    (.testF (fun s h => by simp [(hI _ h).2.1]) (.setRegs .done))

theorem quiet_branchProg (target : BitVec 64) (kind : Model.BranchType) (conditional : Bool) :
    Quiet I (Forms.Branch.branchProg target kind conditional) :=
  .setRegs (.skip (.peek fun _ => quiet_profileTarget hI _ _ _ _))

theorem quiet_notTaken : Quiet I Forms.Branch.Cond.notTaken :=
  .testF (fun s h => by simp [(hI _ h).2.1]) .done

theorem quiet_B (x : BitVec 26) : Quiet I (Forms.Branch.B.exec.prog x) :=
  .peek fun _ => quiet_branchProg hI _ _ _

theorem quiet_BCond (x : Forms.Branch.BCond.Fields) : Quiet I (Forms.Branch.BCond.exec.prog x) :=
  .bump (.test (.peek fun _ => quiet_branchProg hI _ _ _) (quiet_notTaken hI))

theorem quiet_Compare (z : Bool) (sf : BitVec 1) (rt : BitVec 5) (imm : BitVec 19) :
    Quiet I (Forms.Branch.Compare.program z sf rt imm) :=
  .test (.peek fun _ => quiet_branchProg hI _ _ _) (quiet_notTaken hI)

theorem quiet_BitTest (v b5 : BitVec 1) (b40 rt : BitVec 5) (imm : BitVec 14) :
    Quiet I (Forms.Branch.BitTest.program v b5 b40 rt imm) :=
  .test (.peek fun _ => quiet_branchProg hI _ _ _) (quiet_notTaken hI)

omit hI in
theorem quiet_bumps (ks : List Nat) {p : Prog} (hp : Quiet I p) : Quiet I (BtiStep.bumps ks p) := by
  induction ks with
  | nil => exact hp
  | cons k ks ih => exact .bump ih

/-- Both BTI cases of a quiet execution are quiet: the BTI exception is unreachable. -/
theorem quiet_btiCases {F : Type} (E : BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (hE : ∀ x, Quiet I (E.prog x)) :
    ∀ c ∈ BtiStep.cases E see ks, ∀ (real : Type) [SailReal real] (x : F),
      Quiet I (c.prog real x) := by
  intro c hc real _ x
  simp only [BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact .setRegs (quiet_bumps _ (hE x))
  · exact .setRegs (quiet_bumps _ (.testF (fun s h => brInv_noBti (hI _ h) s rfl) (hE x)))
end quiet

variable [A : Facts]

/-- `BrInv` depends only on `PSTATE.BTYPE` and `FeatureImpl`. -/
theorem brInv_frames {fp : Footprint} {g : Regs → Regs} (fr : fp.Frames g)
    (hb : ∀ w ∈ fp, w.overlaps (.pstate .BTYPE) = false)
    (hf : ∀ w ∈ fp, w.overlaps (.field .FeatureImpl) = false) {r : Regs} (h : BrInv r) :
    BrInv (g r) := by
  have eb := A.agree_of_frames fr hb r
  have ef := A.agree_of_frames fr hf r
  have hbt : r.PSTATE.BTYPE = (g r).PSTATE.BTYPE := by
    have := congrArg (fun q : Regs => q.PSTATE.BTYPE) (eb _ (List.mem_singleton_self _))
    simpa [Loc.copy, PField.set, PField.get] using this
  have hfe := fun f => FeatureGate.feature_agree f ef (List.mem_singleton_self _)
  exact ⟨hbt ▸ h.1, (hfe _) ▸ h.2.1, (hfe _) ▸ h.2.2⟩

variable {er : Event → Event}

/-- The decoder rule for any inventory form with a public read set whose programs are quiet under
the label's invariant: no premise on calls or draws. -/
theorem quietForm_decode_pair (f : Form) (d : FormData f) (hd : Export.data f = some d)
    (hl : d.lawful = false) (hstep : d.Step) {L : Lab}
    (hR : ∀ l ∈ d.reads, l ∈ L.pub)
    (hclosed : ∀ l ∈ L.pub, ∀ w ∈ d.writes, w.overlaps l = true → w = l)
    (hinv : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g → (∀ w ∈ fp, w ∈ d.writes) →
      ∀ r, L.inv r → L.inv (g r))
    (hq : ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields),
      Quiet L.inv (c.prog real x))
    (hctx : ∀ c ∈ d.cases, ∀ s s' : State, Low L s s' → c.ctx.Holds s.regs →
      c.ctx.Holds s'.regs)
    (real : Type) [SailReal real] (x : d.Fields) (pc : Int) {s s' : State}
    (hu : UserReady f s) (hu' : UserReady f s') (hs : Low L s s') :
    PairAt er L L (fun _ _ => True) (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' :=
  decode_pair d hl hstep (Export.covers f d hd) hctx real x
    (fun c hc => pair_quiet hR hclosed hinv
      (Export.reads_ok f d hd c hc real x) (Export.framesOk f d hd c hc real x)
      (Export.writes_ok f d hd c hc real x) (hq c hc real x))
    pc hu hu' hs

/-- The branch label: policy `pub`, `pubMem`; invariant `BrInv`. -/
@[expose] def brLab (pub : List Loc) (pubMem : Nat → Prop) : Lab := {pub, pubMem, inv := BrInv}

end IsaWitness.Forms.TwoRun
