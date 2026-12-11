/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBranchInputs
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleFormPremises
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleFormPremises
import all IsaWitness.Std.UserView.Leak.Internal.Leak.FormClass
import all IsaWitness.Std.Forms.Branch.B
import all IsaWitness.Std.Forms.Branch.BL
import all IsaWitness.Std.Forms.Branch.IndirectCall
import all IsaWitness.Std.Forms.Branch.ReturnCore
import all IsaWitness.Std.Forms.Branch.GcsPlan
import all IsaWitness.Std.Forms.Branch.IndirectCore
import all IsaWitness.Std.UserView.Leak.Internal.Leak
import all IsaWitness.Std.Forms.Branch.Address
import all IsaWitness.Std.Forms.Branch.ConditionalCore

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Branch IsaWitness.Std.SimdAccess
set_option autoImplicit false

/-- Both successful runs preserve paired state and append no events. -/
private structure BranchPairRun (p : Prog) : Prop where
  paired : ∀ {D : Nat → Prop} {s1 s2 t1 t2 : State},
    LowEq D s1 s2 → p.run s1 = .ok () t1 → p.run s2 = .ok () t2 →
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2

private theorem pairRun_done : BranchPairRun .done := by
  refine ⟨?_⟩
  intro D s1 s2 t1 t2 low h1 h2
  rw [Prog.run_done] at h1 h2
  cases h1; cases h2
  exact ⟨rfl, rfl, low⟩

private theorem pairRun_setRegs {g : State → Regs → Regs} {fp : Footprint}
    {frames : ∀ s, fp.Frames (g s)} {k : Prog}
    (update : ∀ s1 s2, UserContentRegsEq s1.regs s2.regs →
      UserContentRegsEq (g s1 s1.regs) (g s2 s2.regs))
    (tail : BranchPairRun k) : BranchPairRun (.setRegs g fp frames k) := by
  refine ⟨?_⟩
  intro D s1 s2 t1 t2 low h1 h2
  simp only [Prog.run_setRegs] at h1 h2
  have sameRest := low.rest
  have next : LowEq D { s1 with regs := g s1 s1.regs } { s2 with regs := g s2 s2.regs } :=
    ⟨update s1 s2 low.regs, low.mem, by cases s1; cases s2; cases sameRest; rfl⟩
  exact tail.paired (s1 := {s1 with regs := g s1 s1.regs})
    (s2 := {s2 with regs := g s2 s2.regs}) next h1 h2

private theorem lowEq_bump {D : Nat → Prop} {s1 s2 : State} (site : Nat)
    (low : LowEq D s1 s2) : LowEq D (bumpState site s1) (bumpState site s2) := by
  have sameRest := low.rest
  exact ⟨low.regs, low.mem, by cases s1; cases s2; cases sameRest; rfl⟩

private theorem pairRun_bump {site : Nat} {k : Prog} (tail : BranchPairRun k) :
    BranchPairRun (.bump site k) := by
  refine ⟨?_⟩
  intro D s1 s2 t1 t2 low h1 h2
  simp only [Prog.run_bump] at h1 h2
  exact tail.paired (s1 := bumpState site s1) (s2 := bumpState site s2)
    (lowEq_bump site low) h1 h2

private theorem pairRun_skip {sites : Regs → List Nat} {k : Prog}
    (publicSites : ∀ r1 r2, UserContentRegsEq r1 r2 → sites r1 = sites r2)
    (tail : BranchPairRun k) : BranchPairRun (.skip sites k) := by
  refine ⟨?_⟩
  intro D s1 s2 t1 t2 low h1 h2
  have same := publicSites s1.regs s2.regs low.regs
  simp only [Prog.run_skip] at h1 h2
  rw [← same] at h2
  let ks := sites s1.regs
  have stepped (s : State) : skipSites ks s = .ok () (skipState ks s) := skipSites_run ks s
  obtain ⟨regs, rest⟩ := skipSites_preserves_public ks s1 s2 _ _ low.regs low.rest (stepped s1) (stepped s2)
  have mem : ∀ pa, ¬ D pa → (skipState ks s1).mem.get? pa = (skipState ks s2).mem.get? pa := by
    intro pa publicByte
    rw [skipSites_mem ks s1 _ (stepped s1), skipSites_mem ks s2 _ (stepped s2)]
    exact low.mem pa publicByte
  have unchanged (s : State) : (skipState ks s).events = s.events := by
    induction ks generalizing s with
    | nil => rfl
    | cons site sites ih => exact ih (bumpState site s)
  obtain ⟨events1, events2, finish⟩ := tail.paired ⟨regs, mem, rest⟩ h1 h2
  exact ⟨events1.trans (unchanged s1), events2.trans (unchanged s2), finish⟩

private theorem pairRun_peek {α : Type} {f : Regs → α} {k : α → Prog}
    (publicRead : ∀ r1 r2, UserContentRegsEq r1 r2 → f r1 = f r2)
    (tail : ∀ a, BranchPairRun (k a)) : BranchPairRun (.peek f k) := by
  refine ⟨?_⟩
  intro D s1 s2 t1 t2 low h1 h2
  simp only [Prog.run_peek] at h1 h2
  rw [← publicRead s1.regs s2.regs low.regs] at h2
  exact (tail _).paired low h1 h2

private theorem pairRun_test {test : State → Bool} {yes no : Prog}
    (publicTest : ∀ s1 s2, UserContentRegsEq s1.regs s2.regs → test s1 = test s2)
    (hit : BranchPairRun yes) (miss : BranchPairRun no) : BranchPairRun (.test test yes no) := by
  refine ⟨?_⟩
  intro D s1 s2 t1 t2 low h1 h2
  simp only [Prog.run_test] at h1 h2
  rw [← publicTest s1 s2 low.regs] at h2
  cases h : test s1
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at h1 h2
    exact miss.paired low h1 h2
  · simp only [h, ↓reduceIte] at h1 h2
    exact hit.paired low h1 h2

private theorem pairRun_profile (prof : ProfOp) {k : Prog} (profile : ProfileCallPairSound)
    (tail : BranchPairRun k) :
    BranchPairRun (.call (fun _ => .profile prof) (fun _ => k)) := by
  refine ⟨?_⟩
  intro D s1 s2 t1 t2 low h1 h2
  simp only [Prog.run_call, Call.run] at h1 h2
  cases outcome1 : prof.run s1 with
  | error e u => rw [outcome1] at h1; cases h1
  | ok answer1 u1 =>
    cases answer1
    cases outcome2 : prof.run s2 with
    | error e u => rw [outcome2] at h2; cases h2
    | ok answer2 u2 =>
      cases answer2
      rw [outcome1] at h1
      rw [outcome2] at h2
      obtain ⟨e1, e2, related⟩ := profile prof prof D s1 s2 u1 u2 low outcome1 outcome2
      obtain ⟨out1, out2, final⟩ := tail.paired related h1 h2
      exact ⟨out1.trans e1, out2.trans e2, final⟩

private theorem branchPublic_agree {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    Agree branchReads r1 r2 := by
  intro l found
  simp only [branchReads, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl <;>
    rw [h] <;>
    simp (config := {decide := true}) only [Loc.copy, userContentOf, Register.TPIDR_EL0,
      Register.TPIDR2_EL0, Register.SPSR_EL1, Register.SPSR_EL2, Regs.ref_BitVec_64]
  all_goals first | rfl | congr 1 <;> apply regmap_set_self

private theorem branchFeature_public (feature : Feature) {r1 r2 : Regs}
    (h : UserContentRegsEq r1 r2) : featureAt r1 feature = featureAt r2 feature :=
  featureAt_congr (agree_features (branchPublic_agree h) (by decide)) feature

private theorem pairRun_writeTarget (address : BitVec 64) : BranchPairRun (writeTarget address) := by
  unfold writeTarget
  apply pairRun_setRegs _ pairRun_done
  intro s1 s2 same
  unfold UserContentRegsEq at same ⊢
  exact (congrArg (fun r : Regs => {r with _PC := address, __BranchTaken := true}) same).trans
    (by unfold userContentOf; rfl)

private theorem pairRun_profileTarget (target address : BitVec 64) (kind : BranchType)
    (conditional : Bool) (profile : ProfileCallPairSound) :
    BranchPairRun (profileTarget target address kind conditional) := by
  have spe := pairRun_profile (.speBranch target kind conditional true) profile (pairRun_writeTarget address)
  have tail : BranchPairRun (testRegs (fun r => featureAt r .FEAT_SPE)
      (.call (fun _ => .profile (.speBranch target kind conditional true)) (fun _ => writeTarget address))
      (writeTarget address)) :=
    pairRun_test (fun _ _ h => branchFeature_public .FEAT_SPE h) spe (pairRun_writeTarget address)
  unfold profileTarget testRegs
  exact pairRun_test (fun _ _ h => congrArg (fun supported => supported && recordsBranch kind)
      (branchFeature_public .FEAT_BRBE h)) (pairRun_profile _ profile tail) tail

private theorem pairRun_branch (target : BitVec 64) (kind : BranchType) (conditional : Bool)
    (profile : ProfileCallPairSound) : BranchPairRun (branchProg target kind conditional) := by
  unfold branchProg
  apply pairRun_setRegs
  · intro s1 s2 same
    unfold UserContentRegsEq at same ⊢
    exact (congrArg (Register.Branchtypetaken.set kind) same).trans (by unfold userContentOf; rfl)
  · apply pairRun_skip (fun _ _ h => addressSites_reads (fun _ h => h) _ _ (branchPublic_agree h))
    exact pairRun_peek (fun _ _ h => normalizedAddress_reads (fun _ h => h) target _ _ (branchPublic_agree h))
      (fun address => pairRun_profileTarget target address kind conditional profile)


private theorem pairRun_bits {width site : Nat} {k : BitVec width → Prog}
    (tail : ∀ value, BranchPairRun (k value)) : BranchPairRun (.choose site (.bits width) k) := by
  refine ⟨?_⟩
  intro D s1 s2 t1 t2 low h1 h2
  have rest := low.rest
  have label : nextLabel site s1 = nextLabel site s2 := by
    cases s1; cases s2; cases rest; rfl
  have choice : (bumpState site s1).choiceState = (bumpState site s2).choiceState := by
    cases s1; cases s2; cases rest; rfl
  let value := (bumpState site s1).choiceState.1 (nextLabel site s1) (.bitvector width)
  have left : (Undef.bits width).run (nextLabel site s1) (bumpState site s1) =
      .ok value (bumpState site s1) := rfl
  have right : (Undef.bits width).run (nextLabel site s2) (bumpState site s2) =
      .ok value (bumpState site s2) := by
    change EStateM.Result.ok ((bumpState site s2).choiceState.1 (nextLabel site s2) (.bitvector width))
      (bumpState site s2) = _
    rw [← choice, ← label]
  rw [Prog.run_choose, left] at h1
  rw [Prog.run_choose, right] at h2
  exact (tail value).paired (s1 := bumpState site s1) (s2 := bumpState site s2)
    (lowEq_bump site low) h1 h2

private theorem pairRun_notTaken (profile : ProfileCallPairSound) : BranchPairRun Cond.notTaken := by
  unfold Cond.notTaken testRegs
  exact pairRun_test (fun _ _ h => branchFeature_public .FEAT_SPE h)
    (pairRun_bits (fun value => pairRun_profile (.speBranch value .BranchType_DIR true false)
      profile pairRun_done)) pairRun_done

private theorem targetCond_public (imm : BitVec 19) {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    Cond.target imm r1 = Cond.target imm r2 := by
  unfold Cond.target
  exact congrArg (fun pc => pc + sign_extend (imm +++ 0#2) 64) (userContentRegsEq_pc h)

private theorem targetBitTest_public (imm : BitVec 14) {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    BitTest.target imm r1 = BitTest.target imm r2 := by
  unfold BitTest.target
  exact congrArg (fun pc => pc + sign_extend (imm +++ 0#2) 64) (userContentRegsEq_pc h)

theorem conditionalBranch_runPair (profile : ProfileCallPairSound) (cond : BitVec 4) (imm : BitVec 19)
    {D : Nat → Prop} {s1 s2 t1 t2 : State}
    (gate : PublicBranchInputs (fun r => Forms.Conditional.holds cond r.PSTATE) s1 s2)
    (low : LowEq D s1 s2) (h1 : (Cond.program cond imm).run s1 = .ok () t1)
    (h2 : (Cond.program cond imm).run s2 = .ok () t2) :
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2 := by
  rw [cond_run_of_publicInputs cond imm s1 s1 (PublicBranchInputs.intro rfl)] at h1
  rw [cond_run_of_publicInputs cond imm s1 s2 gate] at h2
  have next := lowEq_bump 669 low
  cases decision : Forms.Conditional.holds cond s1.regs.PSTATE
  · simp only [decision, Bool.false_eq_true, ↓reduceIte] at h1 h2
    exact (pairRun_notTaken profile).paired (s1 := bumpState 669 s1) (s2 := bumpState 669 s2) next h1 h2
  · simp only [decision, ↓reduceIte] at h1 h2
    exact (pairRun_peek (fun _ _ => targetCond_public imm)
      (fun target => pairRun_branch target .BranchType_DIR true profile)).paired (s1 := bumpState 669 s1) (s2 := bumpState 669 s2) next h1 h2

theorem compareBranch_runPair (profile : ProfileCallPairSound) (iszero : Bool) (sf : BitVec 1)
    (rt : BitVec 5) (imm : BitVec 19) {D : Nat → Prop} {s1 s2 t1 t2 : State}
    (gate : PublicBranchInputs (Compare.operand sf rt.toNat) s1 s2)
    (low : LowEq D s1 s2) (h1 : (Compare.program iszero sf rt imm).run s1 = .ok () t1)
    (h2 : (Compare.program iszero sf rt imm).run s2 = .ok () t2) :
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2 := by
  rw [compare_run_of_publicInputs iszero sf rt imm s1 s1 (PublicBranchInputs.intro rfl)] at h1
  rw [compare_run_of_publicInputs iszero sf rt imm s1 s2 gate] at h2
  cases decision : IsZero (Compare.operand sf rt.toNat s1.regs) == iszero
  · simp only [decision, Bool.false_eq_true, ↓reduceIte] at h1 h2
    exact (pairRun_notTaken profile).paired low h1 h2
  · simp only [decision, ↓reduceIte] at h1 h2
    exact (pairRun_peek (fun _ _ => targetCond_public imm)
      (fun target => pairRun_branch target .BranchType_DIR true profile)).paired low h1 h2

theorem bitTestBranch_runPair (profile : ProfileCallPairSound) (value b5 : BitVec 1)
    (b40 rt : BitVec 5) (imm : BitVec 14) {D : Nat → Prop} {s1 s2 t1 t2 : State}
    (gate : PublicBranchInputs (fun r => BitTest.bitMatches value b5 b40 (Compare.operand b5 rt.toNat r)) s1 s2)
    (low : LowEq D s1 s2) (h1 : (BitTest.program value b5 b40 rt imm).run s1 = .ok () t1)
    (h2 : (BitTest.program value b5 b40 rt imm).run s2 = .ok () t2) :
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2 := by
  rw [bitTest_run_of_publicInputs value b5 b40 rt imm s1 s1 (PublicBranchInputs.intro rfl)] at h1
  rw [bitTest_run_of_publicInputs value b5 b40 rt imm s1 s2 gate] at h2
  cases decision : BitTest.bitMatches value b5 b40 (Compare.operand b5 rt.toNat s1.regs)
  · simp only [decision, Bool.false_eq_true, ↓reduceIte] at h1 h2
    exact (pairRun_notTaken profile).paired low h1 h2
  · simp only [decision, ↓reduceIte] at h1 h2
    exact (pairRun_peek (fun _ _ => targetBitTest_public imm)
      (fun target => pairRun_branch target .BranchType_DIR true profile)).paired low h1 h2


private theorem pairRun_indirectTarget (profile : ProfileCallPairSound) (rn : BitVec 5)
    (address : BitVec 64) : BranchPairRun (Indirect.takeTarget rn address) := by
  unfold Indirect.takeTarget
  apply pairRun_peek
  · intro r1 r2 related
    unfold Indirect.jumpType
    rw [userContentRegsEq_bank_Bool related]
  · intro targetType
    unfold Indirect.setNext
    apply pairRun_setRegs
    · intro s1 s2 same
      unfold UserContentRegsEq at same ⊢
      exact (congrArg (Register.BTypeNext.set targetType) same).trans
        (by unfold userContentOf; rfl)
    · exact pairRun_branch address .BranchType_INDIR false profile

theorem indirectBranch_runPair (profile : ProfileCallPairSound) (rn : BitVec 5)
    {D : Nat → Prop} {s1 s2 t1 t2 : State}
    (gate : PublicBranchInputs (Indirect.target rn) s1 s2)
    (low : LowEq D s1 s2) (h1 : (Indirect.program rn).run s1 = .ok () t1)
    (h2 : (Indirect.program rn).run s2 = .ok () t2) :
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2 := by
  rw [indirect_run_of_publicInputs rn s1 s1 (PublicBranchInputs.intro rfl)] at h1
  rw [indirect_run_of_publicInputs rn s1 s2 gate] at h2
  exact (pairRun_indirectTarget profile rn _).paired (s1 := bumpState 4004 s1)
    (s2 := bumpState 4004 s2) (lowEq_bump 4004 low) h1 h2

private theorem b_pair (profile : ProfileCallPairSound) (imm : BitVec 26) :
    BranchPairRun (B.program imm) := by
  unfold B.program
  apply pairRun_peek
  · intro r1 r2 h
    unfold B.target
    exact congrArg (fun pc => pc + sign_extend (imm +++ 0#2) 64) (userContentRegsEq_pc h)
  · exact fun address => pairRun_branch address .BranchType_DIR false profile


theorem immediateBranch_runPair (profile : ProfileCallPairSound) (imm : BitVec 26)
    {D : Nat → Prop} {s1 s2 t1 t2 : State}
    (low : LowEq D s1 s2) (left : (B.program imm).run s1 = .ok () t1)
    (right : (B.program imm).run s2 = .ok () t2) :
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2 :=
  (b_pair profile imm).paired low left right

private theorem lowEq_decodePrefix {D : Nat → Prop} {s1 s2 : State}
    (see : Int) (sites : List Nat) (h : LowEq D s1 s2) :
    LowEq D
      (BtiStep.bumpsState sites { s1 with regs := Register.SEE.set see s1.regs })
      (BtiStep.bumpsState sites { s2 with regs := Register.SEE.set see s2.regs }) := by
  have initial : LowEq D { s1 with regs := Register.SEE.set see s1.regs }
      { s2 with regs := Register.SEE.set see s2.regs } := by
    have rest := h.rest
    exact ⟨userContentRegsEq_SEE_set see h.regs, h.mem, by cases s1; cases s2; cases rest; rfl⟩
  have bumps (a b : State) (rel : LowEq D a b) :
      LowEq D (BtiStep.bumpsState sites a) (BtiStep.bumpsState sites b) := by
    induction sites generalizing a b with
    | nil => exact rel
    | cons site sites ih => exact ih _ _ (lowEq_bump site rel)
  exact bumps _ _ initial

private theorem prefix_events (see : Int) (sites : List Nat) (s : State) :
    (BtiStep.bumpsState sites { s with regs := Register.SEE.set see s.regs }).events = s.events := by
  have unchanged (t : State) : (BtiStep.bumpsState sites t).events = t.events := by
    induction sites generalizing t with
    | nil => rfl
    | cons site sites ih => exact ih (bumpState site t)
  exact unchanged _

private theorem btiTail_of_success (p : Prog) (s t : State)
    (h : (Prog.test btiFault
      (.call (fun s => .exc (.branchTargetException (pcBits s))) (fun _ => p)) p).run s = .ok () t) :
    p.run s = .ok () t := by
  cases fault : btiFault s
  · simpa only [Prog.run_test, fault, Bool.false_eq_true, ↓reduceIte] using h
  · simp only [Prog.run_test, fault, ↓reduceIte, Prog.run_call] at h
    cases branch : (Call.exc (.branchTargetException (pcBits s))).run s with
    | error e failed =>
      rw [branch] at h
      cases h
    | ok a u =>
      have guard : isEntryGuardCall (Call.exc (.branchTargetException (pcBits s))).kind = true := by
        change isEntryGuardCall .branchTargetException = true
        rfl
      exact False.elim (entryGuardCall_noOk _ guard s a u branch)


theorem gcsOff_decodePrefix (see : Int) (sites : List Nat) {s : State}
    (off : featureAt s.regs .FEAT_GCS = false) :
    featureAt (BtiStep.bumpsState sites {s with regs := Register.SEE.set see s.regs}).regs .FEAT_GCS =
      false := by
  rw [BtiStep.bumpsState_regs]
  exact off

private theorem gcsGate_run_of_off (yes no : Prog) (s : State)
    (off : featureAt s.regs .FEAT_GCS = false) :
    (Prog.skip gcsPushSites (testRegs gcsPushAt yes no)).run s = no.run s := by
  have empty : gcsPushSites s.regs = [] := by
    simp only [gcsPushSites, gcsSelected, off, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have disabled : gcsPushAt s.regs = false := by
    simp only [gcsPushAt, gcsSelected, off, Bool.false_and]
  simp only [Prog.run_skip, empty, skipState, List.foldl, testRegs, Prog.run_test,
    disabled, Bool.false_eq_true, ↓reduceIte]

private theorem pairRun_link {k : Prog} (returnAddress : BitVec 64) (tail : BranchPairRun k) :
    BranchPairRun (.setRegs (fun _ => Register.R30.set returnAddress)
      [.gpr 30] (fun _ => BL.linkFrames returnAddress) k) :=
  pairRun_setRegs (fun _ _ h => frames_userContent_preserves
    (BL.linkFrames returnAddress) (BL.linkFrames returnAddress)
    (by intro l mem; rcases List.mem_singleton.mp mem with rfl; exact isUserContentFootprintLoc_gpr _) h)
    tail

private theorem pairRun_setBranchType {k : Prog} (kind : BitVec 2) (tail : BranchPairRun k) :
    BranchPairRun (Indirect.setNext kind k) := by
  unfold Indirect.setNext
  apply pairRun_setRegs _ tail
  intro s1 s2 same
  unfold UserContentRegsEq at same ⊢
  exact (congrArg (Register.BTypeNext.set kind) same).trans (by unfold userContentOf; rfl)

private theorem pairRun_directLink (profile : ProfileCallPairSound) (imm : BitVec 26) :
    BranchPairRun (BL.linkAndBranch imm) := by
  unfold BL.linkAndBranch
  refine pairRun_peek ?_ fun address => pairRun_link address (pairRun_peek ?_ fun target =>
    pairRun_branch target .BranchType_DIRCALL false profile)
  · intro r1 r2 h
    unfold BL.returnAddress
    exact congrArg (fun pc => BitVec.addInt pc 4) (userContentRegsEq_pc h)
  · intro r1 r2 h
    unfold BL.target
    exact congrArg (fun pc => pc + sign_extend (imm +++ 0#2) 64) (userContentRegsEq_pc h)

private theorem pairRun_indirectLink (profile : ProfileCallPairSound) (target : BitVec 64) :
    BranchPairRun (Indirect.linkTarget target) := by
  unfold Indirect.linkTarget
  refine pairRun_peek ?_ fun address => pairRun_link address (pairRun_setBranchType 2#2
    (pairRun_branch target .BranchType_INDCALL false profile))
  intro r1 r2 h
  unfold BL.returnAddress
  exact congrArg (fun pc => BitVec.addInt pc 4) (userContentRegsEq_pc h)

private theorem pairRun_returnTail (profile : ProfileCallPairSound) (target : BitVec 64) :
    BranchPairRun (Return.tail target) :=
  pairRun_setBranchType 0#2 (pairRun_branch target .BranchType_RET false profile)

theorem branchLink_runPair_of_gcsOff (profile : ProfileCallPairSound) (imm : BitVec 26)
    {D : Nat → Prop} {s1 s2 t1 t2 : State}
    (off : featureAt s1.regs .FEAT_GCS = false)
    (low : LowEq D s1 s2) (left : (BL.program imm).run s1 = .ok () t1)
    (right : (BL.program imm).run s2 = .ok () t2) :
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2 := by
  have off2 := (branchFeature_public .FEAT_GCS low.regs).symm.trans off
  unfold BL.program at left right
  rw [gcsGate_run_of_off _ _ s1 off] at left
  rw [gcsGate_run_of_off _ _ s2 off2] at right
  exact (pairRun_directLink profile imm).paired low left right

theorem indirectLink_runPair_of_gcsOff (profile : ProfileCallPairSound) (rn : BitVec 5)
    {D : Nat → Prop} {s1 s2 t1 t2 : State}
    (off : featureAt s1.regs .FEAT_GCS = false)
    (gate : PublicBranchInputs (Indirect.target rn) s1 s2)
    (low : LowEq D s1 s2) (left : (Indirect.callProgram rn).run s1 = .ok () t1)
    (right : (Indirect.callProgram rn).run s2 = .ok () t2) :
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2 := by
  have off2 := (branchFeature_public .FEAT_GCS low.regs).symm.trans off
  rw [indirectCall_run_of_publicInputs rn s1 s1 (PublicBranchInputs.intro rfl)] at left
  rw [indirectCall_run_of_publicInputs rn s1 s2 gate] at right
  unfold Indirect.pushThenLink at left right
  rw [gcsGate_run_of_off _ _ (bumpState 4004 s1) off] at left
  rw [gcsGate_run_of_off _ _ (bumpState 4004 s2) off2] at right
  exact (pairRun_indirectLink profile _).paired (s1 := bumpState 4004 s1)
    (s2 := bumpState 4004 s2) (lowEq_bump 4004 low) left right

theorem returnBranch_runPair_of_gcsOff (profile : ProfileCallPairSound) (rn : BitVec 5)
    {D : Nat → Prop} {s1 s2 t1 t2 : State}
    (off : featureAt s1.regs .FEAT_GCS = false)
    (gate : PublicBranchInputs (Compare.gprValue rn.toNat) s1 s2)
    (low : LowEq D s1 s2) (left : (Return.program rn).run s1 = .ok () t1)
    (right : (Return.program rn).run s2 = .ok () t2) :
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2 := by
  have off2 := (branchFeature_public .FEAT_GCS low.regs).symm.trans off
  rw [return_run_of_publicInputs rn s1 s1 (PublicBranchInputs.intro rfl)] at left
  rw [return_run_of_publicInputs rn s1 s2 gate] at right
  unfold Return.targetCheck at left right
  rw [gcsGate_run_of_off _ _ (bumpState 4004 s1) off] at left
  rw [gcsGate_run_of_off _ _ (bumpState 4004 s2) off2] at right
  exact (pairRun_returnTail profile _).paired (s1 := bumpState 4004 s1)
    (s2 := bumpState 4004 s2) (lowEq_bump 4004 low) left right

theorem branchBtiStep_formStepSoundOnEntry {form : Form} (W : FormWitness form)
    (exec : BtiStep.ExecSpec W.spec.Fields) (sites : List Nat)
    (casesEq : W.spec.cases = BtiStep.cases exec form.seeIndex sites)
    (entry : W.spec.Fields → State → State → Prop)
    (prefixKeeps : ∀ x {s1 s2}, entry x s1 s2 →
      entry x
        (BtiStep.bumpsState sites {s1 with regs := Register.SEE.set form.seeIndex s1.regs})
        (BtiStep.bumpsState sites {s2 with regs := Register.SEE.set form.seeIndex s2.regs}))
    (body : ∀ x {D s1 s2 t1 t2},
      entry x s1 s2 → LowEq D s1 s2 →
      (exec.prog x).run s1 = .ok () t1 → (exec.prog x).run s2 = .ok () t2 →
      t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2) :
    FormStepSoundOn (classifyForm W) W entry := by
  refine ⟨rfl, ?_⟩
  intro c hc real _ x D s1 s2 t1 t2 _ _ gate low h1 h2 _ _ _ _
  rw [casesEq] at hc
  let a1 := BtiStep.bumpsState sites {s1 with regs := Register.SEE.set form.seeIndex s1.regs}
  let a2 := BtiStep.bumpsState sites {s2 with regs := Register.SEE.set form.seeIndex s2.regs}
  have inputs := prefixKeeps x gate
  have relatedEntry := lowEq_decodePrefix form.seeIndex sites low
  have paired : t1.events = a1.events ∧ t2.events = a2.events ∧ LowEq D t1 t2 := by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact body x inputs relatedEntry
        (by simpa only [BtiStep.caseOff, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] using h1)
        (by simpa only [BtiStep.caseOff, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] using h2)
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [BtiStep.caseOn, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] at h1 h2
      exact body x inputs relatedEntry (btiTail_of_success _ a1 _ h1) (btiTail_of_success _ a2 _ h2)
    cases hc
  obtain ⟨events1, events2, hfinal⟩ := paired
  have empty1 : eventDelta s1 t1 = [] := by
    simp [eventDelta, events1.trans (prefix_events form.seeIndex sites s1)]
  have empty2 : eventDelta s2 t2 = [] := by
    simp [eventDelta, events2.trans (prefix_events form.seeIndex sites s2)]
  refine ⟨by rw [empty1, empty2], ⟨hfinal.regs, ?_, hfinal.rest⟩⟩
  exact fun pa outside => hfinal.mem pa (fun secret => outside (Or.inl secret))


theorem branchBtiStep_formStepSoundOn {form : Form} (W : FormWitness form)
    {α : W.spec.Fields → Type}
    (exec : BtiStep.ExecSpec W.spec.Fields) (sites : List Nat)
    (casesEq : W.spec.cases = BtiStep.cases exec form.seeIndex sites)
    (read : (x : W.spec.Fields) → Regs → α x)
    (seeKeeps : ∀ x r, read x (Register.SEE.set form.seeIndex r) = read x r)
    (body : ∀ x {D s1 s2 t1 t2},
      PublicBranchInputs (read x) s1 s2 → LowEq D s1 s2 →
      (exec.prog x).run s1 = .ok () t1 → (exec.prog x).run s2 = .ok () t2 →
      t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2) :
    FormStepSoundOn (classifyForm W) W (fun x => PublicBranchInputs (read x)) :=
  branchBtiStep_formStepSoundOnEntry W exec sites casesEq _
    (fun x _ _ => PublicBranchInputs.decodePrefix form.seeIndex sites (seeKeeps x)) body

end IsaWitness.Std.Leak
end
