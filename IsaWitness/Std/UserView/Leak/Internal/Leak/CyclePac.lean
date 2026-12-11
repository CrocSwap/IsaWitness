/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.System.PacHint
public import IsaWitness.Std.Forms.System.PaciaHint
public import IsaWitness.Std.Forms.System.PacibHint
public import IsaWitness.Std.Forms.System.XpacHint
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleFormPremises
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FormClassTable
import all IsaWitness.Std.Forms.System.PacHint
import all IsaWitness.Std.Forms.System.PaciaHint
import all IsaWitness.Std.Forms.System.PacibHint
import all IsaWitness.Std.Forms.System.XpacHint
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePacCalls
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSystemPrefix
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePure
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part01

/-! Paired step certificates (`FormStepSoundOn`) for the pointer-authentication
hint forms: `AUTIA`, `AUTIB` (release projection) and `PACIA*`, `PACIB*`,
`XPACLRI` (EL0 hint-alias retry paths), scoped by `PublicPointerOperand`. -/

section
namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Forms.System
open IsaWitness.Std.Forms.IntegerPac.RegisterPac
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1200000

/-- Per-form hypothesis for pointer-authentication instructions: the pointer
register operand agrees across the two runs at step entry. Required because
bit 55 of the pointer selects different model walk sites (1253 vs 1254,
TG0 vs TG1 granule decode). -/
public def PublicPointerOperand (read : Regs → BitVec 64) (s1 s2 : State) : Prop :=
  read s1.regs = read s2.regs

public def pacHintPointer (mode : Option PacHint.Mode) (r : Regs) : BitVec 64 :=
  match mode with
  | some m => PacHint.target m r
  | none => 0#64

public def autiaPointer (x : Autia.Fields) (r : Regs) : BitVec 64 :=
  pacHintPointer (PacHint.select x.link x.second) r

public def autibPointer (x : Autib.Fields) (r : Regs) : BitVec 64 :=
  pacHintPointer (PacHint.select x.link x.second) r

public def paciaHintPointer (x : PaciaHint.Fields) (r : Regs) : BitVec 64 :=
  pacHintPointer (PacHint.select x.link x.second) r

public def pacibHintPointer (x : PacibHint.Fields) (r : Regs) : BitVec 64 :=
  pacHintPointer (PacHint.select x.link x.second) r

public def xpacHintPointer (_ : XpacHint.Fields) (r : Regs) : BitVec 64 :=
  Forms.AddSubShift.rd64 30#5 r

private theorem actionLeakOn_of_noEvent {entry : State → State → Prop} {act : SailM Unit}
    (h : ∀ {D : Nat → Prop} {s1 s2 t1 t2 : State},
      entry s1 s2 → LowEq D s1 s2 → act s1 = .ok () t1 → act s2 = .ok () t2 →
      t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2) :
    ActionLeakPreservedOn entry act := by
  intro D s1 s2 t1 t2 hent hlow h1 h2 _ _ _ _
  obtain ⟨e1, e2, hlow'⟩ := h hent hlow h1 h2
  have d1 : eventDelta s1 t1 = [] := by simp [eventDelta, e1]
  have d2 : eventDelta s2 t2 = [] := by simp [eventDelta, e2]
  refine ⟨by simp [d1, d2], ⟨hlow'.regs, ?_, hlow'.rest⟩⟩
  intro pa hpa
  apply hlow'.mem
  simpa only [d1, contentWrittenBytes, List.flatMap_nil, List.not_mem_nil, or_false] using hpa

private theorem prefix_actionLeakPreservedOn {entry : State → State → Prop}
    (see : Int) (sites : List Nat) (p : Prog)
    (hinv : ∀ s1 s2, entry s1 s2 →
      entry (BtiStep.bumpsState sites { s1 with regs := Register.SEE.set see s1.regs })
            (BtiStep.bumpsState sites { s2 with regs := Register.SEE.set see s2.regs }))
    (body : ActionLeakPreservedOn entry p.run) :
    ActionLeakPreservedOn entry (BtiStep.decodePrefix see sites p).run := by
  intro D s t a b hent low left right publicReads va maint pc
  let pref (before : State) :=
    BtiStep.bumpsState sites { before with regs := Register.SEE.set see before.regs }
  have doneLeft : p.run (pref s) = .ok () a := by
    simpa only [pref, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] using left
  have doneRight : p.run (pref t) = .ok () b := by
    simpa only [pref, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps] using right
  have delta (before after : State) : eventDelta (pref before) after = eventDelta before after := by
    unfold eventDelta
    rw [prefix_events see sites before]
  rw [← delta s a] at publicReads va maint ⊢
  rw [← delta t b] at va maint ⊢
  exact body D (pref s) (pref t) a b (hinv s t hent) (lowEq_decodePrefix see sites low)
    doneLeft doneRight publicReads va maint pc

private theorem eod_actionLeakPreservedOn {entry : State → State → Prop}
    (bti : Bool) (p : Prog) (body : ActionLeakPreservedOn entry p.run) :
    ActionLeakPreservedOn entry (EodCases.eodW bti p).run := by
  cases bti
  · exact body
  · intro D s t a b hent low left right publicReads va maint pc
    exact body D s t a b hent low (btiTail_of_success p s a left)
      (btiTail_of_success p t b right) publicReads va maint pc

private theorem bumpsState_regs (sites : List Nat) (s : State) :
    (BtiStep.bumpsState sites s).regs = s.regs := by
  induction sites generalizing s with
  | nil => rfl
  | cons site rest ih => exact ih _

private theorem publicPointer_see_inv {read : Regs → BitVec 64}
    (hsee : ∀ see r, read (Register.SEE.set see r) = read r)
    (see : Int) (sites : List Nat) (s1 s2 : State)
    (h : PublicPointerOperand read s1 s2) :
    PublicPointerOperand read
      (BtiStep.bumpsState sites { s1 with regs := Register.SEE.set see s1.regs })
      (BtiStep.bumpsState sites { s2 with regs := Register.SEE.set see s2.regs }) := by
  unfold PublicPointerOperand at h ⊢
  rw [bumpsState_regs, bumpsState_regs]
  simpa only [hsee] using h

private theorem rd64_see (reg : BitVec 5) (see : Int) (r : Regs) :
    Forms.AddSubShift.rd64 reg (Register.SEE.set see r) = Forms.AddSubShift.rd64 reg r := rfl

private theorem pacHintPointer_see (mode : Option PacHint.Mode) (see : Int) (r : Regs) :
    pacHintPointer mode (Register.SEE.set see r) = pacHintPointer mode r := by
  cases mode <;> rfl

private theorem lowEq_setGpr {D : Nat → Prop} {s1 s2 : State} (d : Fin 31) (v1 v2 : BitVec 64)
    (hlow : LowEq D s1 s2) :
    LowEq D { s1 with regs := PacHint.output d v1 s1.regs }
            { s2 with regs := PacHint.output d v2 s2.regs } := by
  refine ⟨?_, hlow.mem, ?_⟩
  · change { s2.regs with gpr := s2.regs.gpr.setIfInBounds d.val v2 } =
      userContentOf { s1.regs with gpr := s1.regs.gpr.setIfInBounds d.val v1 }
        { s2.regs with gpr := s2.regs.gpr.setIfInBounds d.val v2 }
    have he : userContentOf { s1.regs with gpr := s1.regs.gpr.setIfInBounds d.val v1 }
        { s2.regs with gpr := s2.regs.gpr.setIfInBounds d.val v2 } =
        { userContentOf s1.regs s2.regs with gpr := s2.regs.gpr.setIfInBounds d.val v2 } := rfl
    rw [he, ← hlow.regs]
  · have hr := hlow.rest
    cases s1; cases s2; cases hr; rfl

private theorem lowEq_writeX64 {D : Nat → Prop} {s1 s2 : State} (d : BitVec 5) (v1 v2 : BitVec 64)
    (hlow : LowEq D s1 s2) :
    LowEq D { s1 with regs := Forms.AddSubShift.writeX64 d v1 s1.regs }
            { s2 with regs := Forms.AddSubShift.writeX64 d v2 s2.regs } := by
  refine ⟨?_, hlow.mem, ?_⟩
  · unfold Forms.AddSubShift.writeX64
    split
    · exact hlow.regs
    · change { s2.regs with gpr := s2.regs.gpr.setIfInBounds d.toNat v2 } =
        userContentOf { s1.regs with gpr := s1.regs.gpr.setIfInBounds d.toNat v1 }
          { s2.regs with gpr := s2.regs.gpr.setIfInBounds d.toNat v2 }
      have he : userContentOf { s1.regs with gpr := s1.regs.gpr.setIfInBounds d.toNat v1 }
          { s2.regs with gpr := s2.regs.gpr.setIfInBounds d.toNat v2 } =
          { userContentOf s1.regs s2.regs with gpr := s2.regs.gpr.setIfInBounds d.toNat v2 } := rfl
      rw [he, ← hlow.regs]
  · have hr := hlow.rest
    cases s1; cases s2; cases hr; rfl

private theorem lowEq_setBTypeCompatible {D : Nat → Prop} {s1 s2 : State} (compat : Bool)
    (hlow : LowEq D s1 s2) :
    LowEq D { s1 with regs := Register.BTypeCompatible.set compat s1.regs }
            { s2 with regs := Register.BTypeCompatible.set compat s2.regs } := by
  refine ⟨?_, hlow.mem, ?_⟩
  · have he : userContentOf (Register.BTypeCompatible.set compat s1.regs)
        (Register.BTypeCompatible.set compat s2.regs) =
        Register.BTypeCompatible.set compat (userContentOf s1.regs s2.regs) := rfl
    change Register.BTypeCompatible.set compat s2.regs = _
    rw [he, ← hlow.regs]
  · have hr := hlow.rest
    cases s1; cases s2; cases hr; rfl

private theorem skipState_props {D : Nat → Prop} (sites : List Nat) {s1 s2 : State}
    (hlow : LowEq D s1 s2) :
    (skipState sites s1).regs = s1.regs ∧ (skipState sites s2).regs = s2.regs ∧
    (skipState sites s1).events = s1.events ∧ (skipState sites s2).events = s2.events ∧
    LowEq D (skipState sites s1) (skipState sites s2) := by
  induction sites generalizing s1 s2 with
  | nil => exact ⟨rfl, rfl, rfl, rfl, hlow⟩
  | cons site rest ih =>
    have hlow' : LowEq D (bumpState site s1) (bumpState site s2) := by
      refine ⟨hlow.regs, hlow.mem, ?_⟩
      have hr := hlow.rest
      cases s1; cases s2; cases hr; rfl
    exact ih hlow'

private theorem pacHint_program_paired (keyA : Bool) (mode : PacHint.Mode) :
    ActionLeakPreservedOn (PublicPointerOperand (PacHint.target mode)) (PacHint.program keyA mode).run := by
  apply actionLeakOn_of_noEvent
  intro D s1 s2 t1 t2 hptr hlow h1 h2
  have hf : featureAt s1.regs .FEAT_PAuth = featureAt s2.regs .FEAT_PAuth :=
    (congrArg (fun r => featureAt r .FEAT_PAuth) hlow.regs).symm
  unfold PacHint.program at h1 h2
  simp only [Prog.run_test, ← hf] at h1 h2
  split at h1
  · rename_i hen
    rw [ite_eq_left hen] at h2
    unfold PacHint.enabled at h1 h2
    simp only [Prog.run_peek, Prog.run_call, Call.run, PacOp.run, Prog.run_setRegs, Prog.run_done] at h1 h2
    have hpeq : PacHint.target mode s1.regs = PacHint.target mode s2.regs := hptr
    rw [hpeq] at h1
    cases keyA
    · simp only [PacHint.key, Bool.false_eq_true, ↓reduceIte] at h1 h2
      cases r1 : AuthIB (PacHint.target mode s2.regs) (PacHint.modifier mode s1.regs) false s1 with
      | error e u => rw [r1] at h1; cases h1
      | ok v1 u1 =>
        rw [r1] at h1; cases h1
        cases r2 : AuthIB (PacHint.target mode s2.regs) (PacHint.modifier mode s2.regs) false s2 with
        | error e u => rw [r2] at h2; cases h2
        | ok v2 u2 =>
          rw [r2] at h2; cases h2
          obtain ⟨e1, e2, hlow'⟩ := authIB_oblivious _ _ _ false hlow r1 r2
          exact ⟨e1, e2, lowEq_setGpr (PacHint.destination mode) v1 v2 hlow'⟩
    · simp only [PacHint.key, ↓reduceIte] at h1 h2
      cases r1 : AuthIA (PacHint.target mode s2.regs) (PacHint.modifier mode s1.regs) false s1 with
      | error e u => rw [r1] at h1; cases h1
      | ok v1 u1 =>
        rw [r1] at h1; cases h1
        cases r2 : AuthIA (PacHint.target mode s2.regs) (PacHint.modifier mode s2.regs) false s2 with
        | error e u => rw [r2] at h2; cases h2
        | ok v2 u2 =>
          rw [r2] at h2; cases h2
          obtain ⟨e1, e2, hlow'⟩ := authIA_oblivious _ _ _ false hlow r1 r2
          exact ⟨e1, e2, lowEq_setGpr (PacHint.destination mode) v1 v2 hlow'⟩
  · rename_i hdis
    rw [ite_eq_right hdis] at h2
    rw [Prog.run_done] at h1 h2
    cases h1; cases h2
    exact ⟨rfl, rfl, hlow⟩

private theorem pacHint_body_paired (keyA bti : Bool) (mode : Option PacHint.Mode) :
    ActionLeakPreservedOn (PublicPointerOperand (pacHintPointer mode)) (PacHint.body keyA bti mode).run := by
  cases mode with
  | none =>
    apply actionLeakOn_of_noEvent
    intro _ _ _ _ _ _ _ h1 _
    unfold PacHint.body Prog.run at h1
    cases h1
  | some m =>
    exact eod_actionLeakPreservedOn bti _ (pacHint_program_paired keyA m)

/-- Paired step certificate for `AUTIA` (hint form), scoped by `PublicPointerOperand`. -/
public theorem autia_formStepSoundOn :
    FormStepSoundOn (classifyForm Autia.witness) Autia.witness
      (fun x => PublicPointerOperand (autiaPointer x)) := by
  apply FormStepSoundOn.of_action rfl
  intro c hc real _ x
  change c ∈ EodCases.cases Autia.body Autia.form.seeIndex [] at hc
  unfold EodCases.cases at hc
  rcases List.mem_cons.mp hc with rfl | ht
  · exact prefix_actionLeakPreservedOn _ _ _
      (publicPointer_see_inv (pacHintPointer_see _) _ _) (pacHint_body_paired true false _)
  · obtain rfl := List.mem_singleton.mp ht
    exact prefix_actionLeakPreservedOn _ _ _
      (publicPointer_see_inv (pacHintPointer_see _) _ _) (pacHint_body_paired true true _)

open IsaWitness.Std.UserView in
/-- The exact `AUTIA` entry in the release projection. -/
public theorem autia_releaseFormStepSoundOn :
    ∃ entry ∈ releaseFormInputs,
      entry = ⟨Autia.form, ⟨Autia.witness, by decide +kernel⟩⟩ ∧
      FormStepSoundOn (classifyForm Autia.witness) Autia.witness
        (fun x => PublicPointerOperand (autiaPointer x)) := by
  let entry : Σ f : Form,
      { w : FormWitness f // liftable systemProfile w.spec w.effects = true } :=
    ⟨Autia.form, ⟨Autia.witness, by decide +kernel⟩⟩
  have inPart : entry ∈ projectionInputs01 :=
    List.mem_iff_getElem.mpr ⟨3, by decide +kernel, rfl⟩
  refine ⟨entry, ?_, rfl, autia_formStepSoundOn⟩
  simp only [releaseFormInputs_eq, List.mem_append, inPart, true_or, or_true]

/-- Paired step certificate for `AUTIB` (hint form), scoped by `PublicPointerOperand`. -/
public theorem autib_formStepSoundOn :
    FormStepSoundOn (classifyForm Autib.witness) Autib.witness
      (fun x => PublicPointerOperand (autibPointer x)) := by
  apply FormStepSoundOn.of_action rfl
  intro c hc real _ x
  change c ∈ EodCases.cases Autib.body Autib.form.seeIndex [] at hc
  unfold EodCases.cases at hc
  rcases List.mem_cons.mp hc with rfl | ht
  · exact prefix_actionLeakPreservedOn _ _ _
      (publicPointer_see_inv (pacHintPointer_see _) _ _) (pacHint_body_paired false false _)
  · obtain rfl := List.mem_singleton.mp ht
    exact prefix_actionLeakPreservedOn _ _ _
      (publicPointer_see_inv (pacHintPointer_see _) _ _) (pacHint_body_paired false true _)

open IsaWitness.Std.UserView in
/-- The exact `AUTIB` entry in the release projection. -/
public theorem autib_releaseFormStepSoundOn :
    ∃ entry ∈ releaseFormInputs,
      entry = ⟨Autib.form, ⟨Autib.witness, by decide +kernel⟩⟩ ∧
      FormStepSoundOn (classifyForm Autib.witness) Autib.witness
        (fun x => PublicPointerOperand (autibPointer x)) := by
  let entry : Σ f : Form,
      { w : FormWitness f // liftable systemProfile w.spec w.effects = true } :=
    ⟨Autib.form, ⟨Autib.witness, by decide +kernel⟩⟩
  have inPart : entry ∈ projectionInputs01 :=
    List.mem_iff_getElem.mpr ⟨4, by decide +kernel, rfl⟩
  refine ⟨entry, ?_, rfl, autib_formStepSoundOn⟩
  simp only [releaseFormInputs_eq, List.mem_append, inPart, true_or, or_true]

private theorem prepareSP_paired {read : Regs → BitVec 64}
    (hbc : ∀ c r, read (Register.BTypeCompatible.set c r) = read r)
    {rest : Prog} (hrest : ActionLeakPreservedOn (PublicPointerOperand read) rest.run) :
    ActionLeakPreservedOn (PublicPointerOperand read) (PacAddHint.prepareSP rest).run := by
  intro D s1 s2 t1 t2 hptr hlow h1 h2 pub va maint pc
  have hbtype : s1.regs.PSTATE.BTYPE = s2.regs.PSTATE.BTYPE :=
    (congrArg (fun r => r.PSTATE.BTYPE) hlow.regs).symm
  have hlowB : LowEq D (bumpState 1346 s1) (bumpState 1346 s2) := by
    refine ⟨hlow.regs, hlow.mem, ?_⟩
    have hr := hlow.rest
    cases s1; cases s2; cases hr; rfl
  unfold PacAddHint.prepareSP at h1 h2
  simp only [Prog.run_bump, Prog.run_test] at h1 h2
  change (if (s1.regs.PSTATE.BTYPE == 3#2) = true then Prog.run _ (bumpState 1346 s1) else Prog.run _ (bumpState 1346 s1)) = .ok () t1 at h1
  change (if (s2.regs.PSTATE.BTYPE == 3#2) = true then Prog.run _ (bumpState 1346 s2) else Prog.run _ (bumpState 1346 s2)) = .ok () t2 at h2
  rw [hbtype] at h1
  split at h1
  · rename_i hb3
    rw [ite_eq_left hb3] at h2
    have hreg : IsaWitness.Std.LdstKit.regime0Sites s1.regs = IsaWitness.Std.LdstKit.regime0Sites s2.regs := by
      have hr := hlow.regs
      rw [hr]
      rfl
    have hsctlr : IsaWitness.Std.LdstKit.sctlr0 s1.regs = IsaWitness.Std.LdstKit.sctlr0 s2.regs := by
      have hr := hlow.regs
      rw [hr]
      rfl
    simp only [Prog.run_skip] at h1 h2
    have hsk1 : IsaWitness.Std.LdstKit.regime0Sites (bumpState 1346 s1).regs =
        IsaWitness.Std.LdstKit.regime0Sites (bumpState 1346 s2).regs := hreg
    rw [hsk1] at h1
    let u1 := skipState (IsaWitness.Std.LdstKit.regime0Sites s2.regs ++ [667]) (bumpState 1346 s1)
    let u2 := skipState (IsaWitness.Std.LdstKit.regime0Sites s2.regs ++ [667]) (bumpState 1346 s2)
    obtain ⟨ur1, ur2, ue1, ue2, hlowU⟩ := skipState_props (IsaWitness.Std.LdstKit.regime0Sites s2.regs ++ [667]) hlowB
    change (Prog.peek _ _).run u1 = .ok () t1 at h1
    change (Prog.peek _ _).run u2 = .ok () t2 at h2
    simp only [Prog.run_peek] at h1 h2
    have hcompat : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Std.LdstKit.sctlr0 u1.regs) 35]) == 0#1) =
        (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Std.LdstKit.sctlr0 u2.regs) 35]) == 0#1) := by
      have hr1 : u1.regs = s1.regs := ur1
      have hr2 : u2.regs = s2.regs := ur2
      rw [hr1, hr2, hsctlr]
    change rest.run { u1 with regs := Register.BTypeCompatible.set (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Std.LdstKit.sctlr0 u1.regs) 35]) == 0#1) u1.regs } = .ok () t1 at h1
    change rest.run { u2 with regs := Register.BTypeCompatible.set (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Std.LdstKit.sctlr0 u2.regs) 35]) == 0#1) u2.regs } = .ok () t2 at h2
    rw [hcompat] at h1
    have hptr' : PublicPointerOperand read
        { u1 with regs := Register.BTypeCompatible.set (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Std.LdstKit.sctlr0 u2.regs) 35]) == 0#1) u1.regs }
        { u2 with regs := Register.BTypeCompatible.set (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Std.LdstKit.sctlr0 u2.regs) 35]) == 0#1) u2.regs } := by
      unfold PublicPointerOperand at hptr ⊢
      have hr1 : u1.regs = s1.regs := ur1
      have hr2 : u2.regs = s2.regs := ur2
      rw [hbc, hbc, hr1, hr2]
      exact hptr
    have d1 : eventDelta { u1 with regs := Register.BTypeCompatible.set (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Std.LdstKit.sctlr0 u2.regs) 35]) == 0#1) u1.regs } t1 = eventDelta s1 t1 := by
      have he1 : u1.events = s1.events := ue1; unfold eventDelta; simp only [he1]
    have d2 : eventDelta { u2 with regs := Register.BTypeCompatible.set (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Std.LdstKit.sctlr0 u2.regs) 35]) == 0#1) u2.regs } t2 = eventDelta s2 t2 := by
      have he2 : u2.events = s2.events := ue2; unfold eventDelta; simp only [he2]
    rw [← d1] at pub va maint ⊢
    rw [← d2] at va maint ⊢
    exact hrest D _ _ t1 t2 hptr' (lowEq_setBTypeCompatible _ hlowU) h1 h2 pub va maint pc
  · rename_i hnb3
    rw [ite_eq_right hnb3] at h2
    simp only [Prog.run_peek] at h1 h2
    have hcompat : ((s1.regs.PSTATE.BTYPE == 1#2) || (s1.regs.PSTATE.BTYPE == 2#2)) =
        ((s2.regs.PSTATE.BTYPE == 1#2) || (s2.regs.PSTATE.BTYPE == 2#2)) := by rw [hbtype]
    change rest.run { bumpState 1346 s1 with regs := Register.BTypeCompatible.set ((s1.regs.PSTATE.BTYPE == 1#2) || (s1.regs.PSTATE.BTYPE == 2#2)) s1.regs } = .ok () t1 at h1
    change rest.run { bumpState 1346 s2 with regs := Register.BTypeCompatible.set ((s2.regs.PSTATE.BTYPE == 1#2) || (s2.regs.PSTATE.BTYPE == 2#2)) s2.regs } = .ok () t2 at h2
    rw [hcompat] at h1
    have hptr' : PublicPointerOperand read
        { bumpState 1346 s1 with regs := Register.BTypeCompatible.set ((s2.regs.PSTATE.BTYPE == 1#2) || (s2.regs.PSTATE.BTYPE == 2#2)) s1.regs }
        { bumpState 1346 s2 with regs := Register.BTypeCompatible.set ((s2.regs.PSTATE.BTYPE == 1#2) || (s2.regs.PSTATE.BTYPE == 2#2)) s2.regs } := by
      unfold PublicPointerOperand at hptr ⊢
      rw [hbc, hbc]
      exact hptr
    exact hrest D
      { bumpState 1346 s1 with regs := Register.BTypeCompatible.set ((s2.regs.PSTATE.BTYPE == 1#2) || (s2.regs.PSTATE.BTYPE == 2#2)) s1.regs }
      { bumpState 1346 s2 with regs := Register.BTypeCompatible.set ((s2.regs.PSTATE.BTYPE == 1#2) || (s2.regs.PSTATE.BTYPE == 2#2)) s2.regs }
      t1 t2 hptr' (lowEq_setBTypeCompatible ((s2.regs.PSTATE.BTYPE == 1#2) || (s2.regs.PSTATE.BTYPE == 2#2)) hlowB) h1 h2 pub va maint pc

private theorem pacAddHint_execute_paired (keyA : Bool) (mode : PacHint.Mode) :
    ActionLeakPreservedOn (PublicPointerOperand (PacHint.target mode))
      (PacAddHint.executeProg (fun ptr m => .add (if keyA then .ia else .ib) ptr m) mode).run := by
  apply actionLeakOn_of_noEvent
  intro D s1 s2 t1 t2 hptr hlow h1 h2
  have hf : featureAt s1.regs .FEAT_PAuth = featureAt s2.regs .FEAT_PAuth :=
    (congrArg (fun r => featureAt r .FEAT_PAuth) hlow.regs).symm
  unfold PacAddHint.executeProg at h1 h2
  simp only [Prog.run_test, ← hf] at h1 h2
  split at h1
  · rename_i hen
    rw [ite_eq_left hen] at h2
    unfold output at h1 h2
    simp only [Prog.run_peek, Prog.run_call, Call.run, PacOp.run] at h1 h2
    have hpeq : Forms.AddSubShift.rd64 (BitVec.ofNat 5 (PacHint.destination mode).val) s1.regs =
        Forms.AddSubShift.rd64 (BitVec.ofNat 5 (PacHint.destination mode).val) s2.regs := hptr
    rw [hpeq] at h1
    cases keyA
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
      cases r1 : AddPACIB _ _ s1 with
      | error e u => rw [r1] at h1; cases h1
      | ok v1 u1 =>
        rw [r1] at h1
        cases r2 : AddPACIB _ _ s2 with
        | error e u => rw [r2] at h2; cases h2
        | ok v2 u2 =>
          rw [r2] at h2
          cases h1; cases h2
          obtain ⟨e1, e2, hlow'⟩ := addPACIB_oblivious _ _ _ hlow r1 r2
          exact ⟨e1, e2, lowEq_writeX64 _ v1 v2 hlow'⟩
    · simp only [↓reduceIte] at h1 h2
      cases r1 : AddPACIA _ _ s1 with
      | error e u => rw [r1] at h1; cases h1
      | ok v1 u1 =>
        rw [r1] at h1
        cases r2 : AddPACIA _ _ s2 with
        | error e u => rw [r2] at h2; cases h2
        | ok v2 u2 =>
          rw [r2] at h2
          cases h1; cases h2
          obtain ⟨e1, e2, hlow'⟩ := addPACIA_oblivious _ _ _ hlow r1 r2
          exact ⟨e1, e2, lowEq_writeX64 _ v1 v2 hlow'⟩
  · rename_i hdis
    rw [ite_eq_right hdis] at h2
    rw [Prog.run_done] at h1 h2
    cases h1; cases h2
    exact ⟨rfl, rfl, hlow⟩

private theorem pacAddHint_program_paired (keyA bti : Bool) (mode : Option PacHint.Mode) :
    ActionLeakPreservedOn (PublicPointerOperand (pacHintPointer mode))
      (PacAddHint.program (fun ptr m => .add (if keyA then .ia else .ib) ptr m) bti mode).run := by
  cases mode with
  | none =>
    apply actionLeakOn_of_noEvent
    intro _ _ _ _ _ _ _ h1 _
    unfold PacAddHint.program Option.elim Prog.run at h1
    cases h1
  | some m =>
    unfold PacAddHint.program Option.elim
    dsimp only
    split
    · exact prepareSP_paired (fun _ _ => rfl)
        (eod_actionLeakPreservedOn bti _ (pacAddHint_execute_paired keyA m))
    · exact eod_actionLeakPreservedOn bti _ (pacAddHint_execute_paired keyA m)

/-- Paired step certificate for `PACIA*` hint forms (`PACIASP`/`PACIAZ`/`PACIA1716`
on the EL0 hint-alias retry path), scoped by `PublicPointerOperand`. -/
public theorem paciaHint_formStepSoundOn :
    FormStepSoundOn (classifyForm PaciaHint.witness) PaciaHint.witness
      (fun x => PublicPointerOperand (paciaHintPointer x)) := by
  apply FormStepSoundOn.of_action rfl
  intro c hc real _ x
  change c ∈ EodCases.cases PaciaHint.program PaciaHint.form.seeIndex [] at hc
  unfold EodCases.cases at hc
  rcases List.mem_cons.mp hc with rfl | ht
  · exact prefix_actionLeakPreservedOn _ _ _
      (publicPointer_see_inv (pacHintPointer_see _) _ _) (pacAddHint_program_paired true false _)
  · obtain rfl := List.mem_singleton.mp ht
    exact prefix_actionLeakPreservedOn _ _ _
      (publicPointer_see_inv (pacHintPointer_see _) _ _) (pacAddHint_program_paired true true _)

/-- Paired step certificate for `PACIB*` hint forms (`PACIBSP`/`PACIBZ`/`PACIB1716`
on the EL0 hint-alias retry path), scoped by `PublicPointerOperand`. -/
public theorem pacibHint_formStepSoundOn :
    FormStepSoundOn (classifyForm PacibHint.witness) PacibHint.witness
      (fun x => PublicPointerOperand (pacibHintPointer x)) := by
  apply FormStepSoundOn.of_action rfl
  intro c hc real _ x
  change c ∈ EodCases.cases PacibHint.program PacibHint.form.seeIndex [] at hc
  unfold EodCases.cases at hc
  rcases List.mem_cons.mp hc with rfl | ht
  · exact prefix_actionLeakPreservedOn _ _ _
      (publicPointer_see_inv (pacHintPointer_see _) _ _) (pacAddHint_program_paired false false _)
  · obtain rfl := List.mem_singleton.mp ht
    exact prefix_actionLeakPreservedOn _ _ _
      (publicPointer_see_inv (pacHintPointer_see _) _ _) (pacAddHint_program_paired false true _)

private theorem xpacHint_exec_paired :
    ActionLeakPreservedOn (PublicPointerOperand (Forms.AddSubShift.rd64 30#5))
      (XpacHint.exec.prog ()).run := by
  apply actionLeakOn_of_noEvent
  intro D s1 s2 t1 t2 hptr hlow h1 h2
  have hf : featureAt s1.regs .FEAT_PAuth = featureAt s2.regs .FEAT_PAuth :=
    (congrArg (fun r => featureAt r .FEAT_PAuth) hlow.regs).symm
  unfold XpacHint.exec at h1 h2
  simp only [Prog.run_test, ← hf] at h1 h2
  split at h1
  · rename_i hen
    rw [ite_eq_left hen] at h2
    unfold XpacHint.resultProg output at h1 h2
    simp only [Prog.run_peek, Prog.run_call, Call.run, PacOp.run] at h1 h2
    have hpeq : Forms.AddSubShift.rd64 30#5 s1.regs = Forms.AddSubShift.rd64 30#5 s2.regs := hptr
    rw [hpeq] at h1
    cases r1 : Strip (Forms.AddSubShift.rd64 30#5 s2.regs) false s1 with
    | error e u => rw [r1] at h1; cases h1
    | ok v1 u1 =>
      rw [r1] at h1
      cases r2 : Strip (Forms.AddSubShift.rd64 30#5 s2.regs) false s2 with
      | error e u => rw [r2] at h2; cases h2
      | ok v2 u2 =>
        rw [r2] at h2
        cases h1; cases h2
        obtain ⟨_, e1, e2, hlow'⟩ := strip_syncPair _ false hlow r1 r2
        exact ⟨e1, e2, lowEq_writeX64 30#5 v1 v2 hlow'⟩
  · rename_i hdis
    rw [ite_eq_right hdis] at h2
    rw [Prog.run_done] at h1 h2
    cases h1; cases h2
    exact ⟨rfl, rfl, hlow⟩

/-- Paired step certificate for `XPACLRI` (on the EL0 hint-alias retry path),
scoped by `PublicPointerOperand`. -/
public theorem xpacHint_formStepSoundOn :
    FormStepSoundOn (classifyForm XpacHint.witness) XpacHint.witness
      (fun x => PublicPointerOperand (xpacHintPointer x)) := by
  apply FormStepSoundOn.of_action rfl
  intro c hc real _ x
  cases x
  change c ∈ [BtiStep.caseOff XpacHint.exec 1033 [], BtiStep.caseOn XpacHint.exec 1033 []] at hc
  rcases List.mem_cons.mp hc with rfl | ht
  · exact prefix_actionLeakPreservedOn _ _ _
      (publicPointer_see_inv (rd64_see 30#5) _ _) xpacHint_exec_paired
  · obtain rfl := List.mem_singleton.mp ht
    exact prefix_actionLeakPreservedOn _ _ _
      (publicPointer_see_inv (rd64_see 30#5) _ _)
      (eod_actionLeakPreservedOn true _ xpacHint_exec_paired)

end IsaWitness.Std.Leak
end
