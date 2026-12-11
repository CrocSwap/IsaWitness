/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.System.Registers
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleFormPremises
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FormClassTable
public import IsaWitness.Std.Arch.SysTableCatalog
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Forms.System.ImmediateComplete
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBranchPair
import all IsaWitness.Std.UserView.Leak.Internal.LeakKey
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePacCompute
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePacCalls
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysRegFrames.F01
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysRegFrames.F02
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysRegFrames.F03
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkNoExplicit
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part08
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part09

/-! Paired EL0 cycle certificates for the MRS and MSR (register) release forms
restricted to the six approved user system registers (`UserSysReg`). -/

section
namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Forms.System

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

/-- Approved EL0 entry scope for MRS and MSR (register): the instruction selects
one of the six approved user system registers (`UserSysReg`), both states enter at EL0,
and both states satisfy the keyed system-register table's readiness (`SysTable.writeReady`:
EL0 AArch64 with no AArch32 at EL1-3, FEAT_TME off, PMU counter count in range). -/
public def SysRegEl0Entry {Fields : Type} (sel : Fields → BitVec 16)
    (x : Fields) (s1 s2 : State) : Prop :=
  (∃ r : UserSysReg, userRegister (sel x) = some r) ∧
    s1.regs.PSTATE.EL = EL0 ∧ s2.regs.PSTATE.EL = EL0 ∧
    SysTable.writeReady s1.regs = true ∧ SysTable.writeReady s2.regs = true

/-! ### Prefix, EOD, and access-check wrappers for `ActionLeakPreservedOn` -/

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

private theorem bumpsState_regs (sites : List Nat) (s : State) :
    (BtiStep.bumpsState sites s).regs = s.regs := by
  induction sites generalizing s with
  | nil => rfl
  | cons site rest ih => exact ih _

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

private theorem accessCheck_actionLeakPreservedOn {entry : State → State → Prop}
    (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3)
    (rt : BitVec 5) (dir : BitVec 1) (tail : SailM Unit) (rest : ActionLeakPreservedOn entry tail) :
    ActionLeakPreservedOn entry (do AArch64_CheckSystemAccess op0 op1 crn crm op2 rt dir; tail) := by
  have continuation {s t : State}
      (actual : (do AArch64_CheckSystemAccess op0 op1 crn crm op2 rt dir; tail) s = .ok () t) :
      tail s = .ok () t := by
    simp only [Bind.bind, EStateM.bind] at actual
    cases guard : AArch64_CheckSystemAccess op0 op1 crn crm op2 rt dir s with
    | error err u => rw [guard] at actual; cases actual
    | ok value u =>
      cases value
      have unchanged := MsrImmediate.checkSystemAccess_frame op0 op1 crn crm op2 rt dir s () u guard
      change u = s at unchanged
      simpa only [guard, unchanged] using actual
  intro D s t a b hent low left right reads va maint pc
  exact rest D s t a b hent low (continuation left) (continuation right) reads va maint pc
private theorem sysRegEl0Entry_see_inv {Fields : Type} (sel : Fields → BitVec 16) (x : Fields)
    (see : Int) (sites : List Nat) (s1 s2 : State)
    (h : SysRegEl0Entry sel x s1 s2) :
    SysRegEl0Entry sel x
      (BtiStep.bumpsState sites { s1 with regs := Register.SEE.set see s1.regs })
      (BtiStep.bumpsState sites { s2 with regs := Register.SEE.set see s2.regs }) := by
  obtain ⟨hr, e1, e2, w1, w2⟩ := h
  rw [SysRegEl0Entry, bumpsState_regs, bumpsState_regs]
  exact ⟨hr, e1, e2, w1, w2⟩

/-! ### Keyed table rows: result shapes under readiness -/

open IsaWitness.Std.SysTable

private theorem trap_noOk {sites : List Nat} {el : BitVec 2} {ec : Int} {s u : State}
    (h : (trapProg sites el ec).run s = .ok () u) : False := by
  rw [trapProg_run] at h
  exact Exception.Never.systemAccessTrap el ec _ _ _ h

private theorem fpResolved_ok {g : FpGate} {sites : List Nat} {s w u : State}
    (h : fpResolved g sites s w = .ok () u) : u = w := by
  cases g with
  | pass => cases h; rfl
  | undefined => simp only [fpResolved, Prog.run_skip, Prog.run_raise] at h; cases h
  | trap el ec => exact (trap_noOk h).elim

/-- Every `.ok` run of a ready read row is its read effect. -/
private def ReadShape (row : SysRow) : Prop :=
  ∀ (t : BitVec 5) (s u : State), writeReady s.regs = true → row.run t s = .ok () u →
    u = readEffect row t s

/-- Every `.ok` run of a ready write row is its write effect. -/
private def WriteShape (row : SysRow) : Prop :=
  ∀ (t : BitVec 5) (s u : State), writeReady s.regs = true → row.run t s = .ok () u →
    u = writeEffect row t s

private theorem readShape_fgt {row : SysRow} {bit : Regs → BitVec 1}
    (hc : ∀ (t : BitVec 5) (s : State), accessReady s.regs = true → row.run t s =
      if fgtAt s.regs (bit s.regs) then (trapProg (fgtReadSites s.regs) EL2 24).run s
      else .ok () (readEffect row t s)) : ReadShape row := by
  intro t s u hr h
  rw [hc t s (writeReady_fields _ hr).1] at h
  split at h
  · exact (trap_noOk h).elim
  · cases h; rfl

private theorem readShape_fp {row : SysRow}
    (hc : ∀ (t : BitVec 5) (s : State), accessReady s.regs = true → row.run t s =
      fpResolved (fpGateAt s.regs).2 (fpReadSites s.regs) s (readEffect row t s)) : ReadShape row :=
  fun t s _ hr h => fpResolved_ok ((hc t s (writeReady_fields _ hr).1).symm.trans h)

private theorem writeShape_fp {row : SysRow}
    (hc : ∀ (t : BitVec 5) (s : State), writeReady s.regs = true → row.run t s =
      fpResolved (fpGateAt s.regs).2 (fpWriteSites s.regs) s (writeEffect row t s)) : WriteShape row :=
  fun t s _ hr h => fpResolved_ok ((hc t s hr).symm.trans h)

private theorem readShape_nzcv : ReadShape nzcvRead := by
  intro t s u hr h
  have hp : nzcvRead.pre s.regs = true := (writeReady_fields _ hr).1
  rw [nzcvRead_sound t s hp] at h
  simp only [SysRow.prog, Prog.run_test, hp, ite_true, Prog.run_skip,
    LdstKit.setX] at h
  cases h
  simp only [readEffect, skipState_regs]

private theorem writeShape_nzcv : WriteShape nzcvWrite := by
  intro t s u hr h
  rw [nzcvWrite_sound t s hr] at h
  simp only [SysRow.prog, Prog.run_test, show nzcvWrite.pre s.regs = true from hr, ite_true,
    Prog.run_skip] at h
  cases h
  simp only [writeEffect, skipState_regs]

private theorem writeShape_tpidr : WriteShape tpidrWriteRow := by
  intro t s u hr h
  rw [tpidrWrite_cases t s hr] at h
  split at h
  · exact (trap_noOk h).elim
  · cases h; rfl

/-- The read row of each approved register. -/
private def readRowOf : UserSysReg → SysRow
  | .tpidr_el0 => tpidrReadRow
  | .tpidrro_el0 => tpidrroReadRow
  | .nzcv => nzcvRead
  | .fpcr => fpcrReadRow
  | .fpsr => fpsrReadRow
  | .dczid_el0 => dczidReadRow

private theorem readRowOf_run (r : UserSysReg) (t : BitVec 5) :
    (readRowOf r).run t = r.access t true := by
  cases r <;> rfl

private theorem readRowOf_shape (r : UserSysReg) : ReadShape (readRowOf r) := by
  cases r
  · exact readShape_fgt tpidrRead_cases
  · exact readShape_fgt tpidrroRead_cases
  · exact readShape_nzcv
  · exact readShape_fp fpcrRead_cases
  · exact readShape_fp fpsrRead_cases
  · exact readShape_fgt dczidRead_cases

/-! ### Public (non-user-content) register functions -/

/-- `f` ignores EL0 user content. -/
private def Pub {α : Type} (f : Regs → α) : Prop := ∀ r1 r2 : Regs, f (userContentOf r1 r2) = f r1

private theorem Pub.eq {α : Type} {f : Regs → α} (hf : Pub f) {r1 r2 : Regs}
    (h : UserContentRegsEq r1 r2) : f r1 = f r2 :=
  (hf r1 r2).symm.trans (congrArg f (Eq.symm h))

private theorem readRowOf_pub (r : UserSysReg) : Pub (readRowOf r).sites := by
  cases r <;> exact fun _ _ => rfl

/-! ### User-content register updates -/

open IsaWitness.Std.Forms.AddSubShift

private theorem lowEq_write_userRegs {D : Nat → Prop} {s1 s2 : State}
    (h : LowEq D s1 s2) {r1 r2 : Regs}
    (hregs : UserContentRegsEq r1 r2) :
    LowEq D { s1 with regs := r1 } { s2 with regs := r2 } := by
  refine ⟨hregs, h.mem, ?_⟩
  cases s1; cases s2
  dsimp only at *
  have hrest := h.rest
  cases hrest
  rfl

private theorem userContentRegsEq_write_TPIDR_EL0 {r1 r2 : Regs} (h : UserContentRegsEq r1 r2)
    (v1 v2 : BitVec 64) :
    UserContentRegsEq (Register.TPIDR_EL0.set v1 r1) (Register.TPIDR_EL0.set v2 r2) := by
  apply userContentRegsEq_of_key (d := default)
  have hk := key_of_userContentRegsEq h default
  have hset (r : Regs) (v : BitVec 64) :
      userContentOf (Register.TPIDR_EL0.set v r) default = userContentOf r default := by
    unfold userContentOf
    simp only [Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1, Register.SPSR_EL2,
      Regs.ref_BitVec_64_get, Regs.ref_BitVec_64_set]
    congr 1
    funext k
    simp only [RegMap.set]
    repeat' split
    all_goals simp_all
  rw [hset r1 v1, hset r2 v2]
  exact hk

private theorem uc_writeX64 (t : BitVec 5) (v1 v2 : BitVec 64) {r1 r2 : Regs}
    (h : UserContentRegsEq r1 r2) : UserContentRegsEq (writeX64 t v1 r1) (writeX64 t v2 r2) := by
  apply userContentRegsEq_of_key (d := default)
  unfold writeX64
  split
  · exact key_of_userContentRegsEq h default
  · exact key_of_userContentRegsEq h default

/-- `put` writes only EL0 user content. -/
private def PutPub (put : BitVec 64 → Regs → Regs) : Prop :=
  ∀ (v1 v2 : BitVec 64) {r1 r2 : Regs}, UserContentRegsEq r1 r2 → UserContentRegsEq (put v1 r1) (put v2 r2)

private theorem putPub_tpidr : PutPub Register.TPIDR_EL0.set :=
  fun v1 v2 _ _ h => userContentRegsEq_write_TPIDR_EL0 h v1 v2

private theorem putPub_nzcv : PutPub nzcvUpdate :=
  fun _ _ _ _ h => userContentRegsEq_of_key (d := default) (key_of_userContentRegsEq h default)

private theorem putPub_fpcr : PutPub fpcrPut :=
  fun _ _ _ _ h => userContentRegsEq_of_key (d := default) (key_of_userContentRegsEq h default)

private theorem putPub_fpsr : PutPub fpsrPut :=
  fun _ _ _ _ h => userContentRegsEq_of_key (d := default) (key_of_userContentRegsEq h default)

/-! ### Paired effects -/

private theorem lowEq_bump {D : Nat → Prop} (k : Nat) {s1 s2 : State} (hlow : LowEq D s1 s2) :
    LowEq D (bumpState k s1) (bumpState k s2) := by
  have hr := hlow.rest
  cases s1; cases s2; cases hr
  exact ⟨hlow.regs, hlow.mem, rfl⟩

private theorem lowEq_skipState {D : Nat → Prop} (ks : List Nat) {s1 s2 : State}
    (hlow : LowEq D s1 s2) : LowEq D (skipState ks s1) (skipState ks s2) := by
  induction ks generalizing s1 s2 with
  | nil => exact hlow
  | cons k ks ih => exact ih (lowEq_bump k hlow)

private theorem skipState_events (ks : List Nat) (s : State) : (skipState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem effect_pair {D : Nat → Prop} {s1 s2 : State} (low : LowEq D s1 s2)
    {ks1 ks2 : List Nat} (hks : ks1 = ks2) {r1 r2 : Regs} (hr : UserContentRegsEq r1 r2) :
    ({ skipState ks1 s1 with regs := r1 } : State).events = s1.events ∧
    ({ skipState ks2 s2 with regs := r2 } : State).events = s2.events ∧
    LowEq D { skipState ks1 s1 with regs := r1 } { skipState ks2 s2 with regs := r2 } := by
  subst hks
  exact ⟨skipState_events ks1 s1, skipState_events ks1 s2,
    lowEq_write_userRegs (lowEq_skipState ks1 low) hr⟩

private theorem read_pair {row : SysRow} (shape : ReadShape row) (pub : Pub row.sites)
    (t : BitVec 5) {D : Nat → Prop} {s1 s2 t1 t2 : State}
    (w1 : writeReady s1.regs = true) (w2 : writeReady s2.regs = true) (low : LowEq D s1 s2)
    (h1 : row.run t s1 = .ok () t1) (h2 : row.run t s2 = .ok () t2) :
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2 := by
  obtain rfl := shape t s1 t1 w1 h1
  obtain rfl := shape t s2 t2 w2 h2
  exact effect_pair low (pub.eq low.regs) (uc_writeX64 t _ _ low.regs)

private theorem write_pair {row : SysRow} (shape : WriteShape row) (pub : Pub row.sites)
    (put : PutPub row.put) (t : BitVec 5) {D : Nat → Prop} {s1 s2 t1 t2 : State}
    (w1 : writeReady s1.regs = true) (w2 : writeReady s2.regs = true) (low : LowEq D s1 s2)
    (h1 : row.run t s1 = .ok () t1) (h2 : row.run t s2 = .ok () t2) :
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2 := by
  obtain rfl := shape t s1 t1 w1 h1
  obtain rfl := shape t s2 t2 w2 h2
  exact effect_pair low (pub.eq low.regs) (put _ _ low.regs)

/-! ### Read-only selectors written at EL0 never complete -/

private theorem rawWrite_noOk (t : BitVec 5) (body : BitVec 2 → SailM Unit) {s u : State}
    (w : writeReady s.regs = true)
    (hb : ∀ v : State, v.regs.PSTATE.EL = EL0 → body EL0 v ≠ .ok () u)
    (h : rawWrite t body s = .ok () u) : False := by
  obtain ⟨ha, hp⟩ := writeReady_fields s.regs w
  obtain ⟨hel, nrw, aa64, h32, _⟩ := accessReady_fields s.regs ha
  obtain ⟨m, hm⟩ := pmuMask_run (bumpState 2897 s) hel nrw h32 aa64 hp
  rw [rawWrite_run _ _ _ (pmuMaskSites s.regs) m hm, hel] at h
  exact hb _ ((congrArg (·.PSTATE.EL) (skipState_regs _ s)).trans hel) h

private theorem tpidrroWrap (t : BitVec 5) :
    AArch64_SysRegWrite 3 3 13 0 3 t.toNat =
      rawWrite t (fun el => AArch64_AutoGen_SysRegWrite el 3#2 3#3 13#4 3#3 0#4 t.toNat) := by
  simp only [AArch64_SysRegWrite, Int.reduceBEq, Int.reduceEq,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
    Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, pure_bind]
  rfl

private theorem dczidWrap (t : BitVec 5) :
    AArch64_SysRegWrite 3 3 0 0 7 t.toNat =
      rawWrite t (fun el => AArch64_AutoGen_SysRegWrite el 3#2 3#3 0#4 7#3 0#4 t.toNat) := by
  simp only [AArch64_SysRegWrite, Int.reduceBEq, Int.reduceEq,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
    Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, pure_bind]
  rfl

private abbrev NoOk {α : Type} (m : SailM α) : Prop :=
  ∀ s a t, m s ≠ .ok a t

private theorem sailThrow_noOk' {α : Type} (e : exception) : NoOk (sailThrow e : SailM α) := by
  intro s a t h
  unfold sailThrow at h
  cases h


private theorem sailME_run_pure {α : Type} (a : α) :
    ArmFull.SailME.run (pure a : ArmFull.SailME α α) = pure a := by
  funext s; rfl

private theorem sailME_run_lift {α : Type} (m : SailM α) :
    ArmFull.SailME.run (liftM m : ArmFull.SailME α α) = m := by
  funext s
  simp only [ArmFull.SailME.run, PreSail.PreSailME.run, liftM, monadLift, MonadLift.monadLift,
    ExceptT.lift, ExceptT.run, ExceptT.mk, bind, EStateM.bind, Functor.map, EStateM.map]
  cases m s <;> rfl

private theorem sailME_run_bind_lift {α β : Type} (m : SailM α) (k : α → ArmFull.SailME β β) :
    ArmFull.SailME.run ((liftM m : ArmFull.SailME β α) >>= k) = (m >>= fun a => ArmFull.SailME.run (k a)) := by
  funext s
  simp only [ArmFull.SailME.run, PreSail.PreSailME.run, liftM, monadLift, MonadLift.monadLift,
    ExceptT.lift, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
    bind, EStateM.bind, Functor.map, EStateM.map]
  cases m s <;> rfl

private theorem sailME_run_bind_pure {α β : Type} (a : α) (k : α → ArmFull.SailME β β) :
    ArmFull.SailME.run ((pure a : ArmFull.SailME β α) >>= k) = ArmFull.SailME.run (k a) := by
  funext s; rfl

private theorem sailME_run_if {α : Type} (c : Bool) (t e : ArmFull.SailME α α) :
    ArmFull.SailME.run (if c then t else e) =
      if c then ArmFull.SailME.run t else ArmFull.SailME.run e := by
  cases c <;> rfl

private theorem sailM_bind_pure_unit (m : SailM Unit) : (m >>= fun _ => pure ()) = m := by
  funext s; simp only [bind, EStateM.bind, pure, EStateM.pure]; cases m s <;> rfl

private theorem sailME_bind_if {ρ α β : Type} (c : Bool) (t e : ArmFull.SailME ρ α)
    (k : α → ArmFull.SailME ρ β) :
    ((if c then t else e) >>= k) = (if c then (t >>= k) else (e >>= k)) := by
  cases c <;> rfl

private theorem dczid_unalloc_write_noOk (t : Int) {s u : State} {a : Unit}
    (hel : s.regs.PSTATE.EL = EL0)
    (h : AArch64_UnallocatedSysRegAccess 3#2 3#3 0#4 7#3 0#4 false t s = .ok a u) : False := by
  obtain ⟨b, hb⟩ := undef_pure .bool trivial (nextLabel 2888 s) (bumpState 2888 s)
  simp only [Undef.run] at hb
  have hel' : (Register.PSTATE.get (bumpState 2888 s).regs).EL = 0#2 := hel
  have hlift : ∀ {α : Type} (m : SailM α) (k : α → ArmFull.SailME Unit Unit) (st : State),
      ArmFull.SailME.run (ExceptT.bind (liftM m) k) st =
        (match m st with | .ok x st' => ArmFull.SailME.run (k x) st' | .error e st' => .error e st') := by
    intro α m k st
    simp only [ArmFull.SailME.run, PreSail.PreSailME.run, liftM, monadLift, MonadLift.monadLift,
      ExceptT.lift, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
      bind, EStateM.bind, Functor.map, EStateM.map]
    cases m st <;> rfl
  have hthrow : ∀ (e : exception) (st st' : State) (x : Unit),
      ArmFull.SailME.run (sailThrow e : ArmFull.SailME Unit Unit) st ≠ .ok x st' := by
    intro e st st' x hc; cases hc
  unfold AArch64_UnallocatedSysRegAccess at h
  simp only [HaveIDSExt, HaveFeatTIDCP1, EL0, EL1, EL2, EL3,
    show (Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb 0#4 3 3)) = 0#1 from rfl,
    show (Sail.BitVec.castWidth (m := 2) (BitVec.slice 3#2 0 2)) = 3#2 from rfl,
    show (Sail.BitVec.castWidth (m := 4) (BitVec.slice 0#4 0 4)) = 0#4 from rfl,
    BitVec.reduceBEq, Bool.and_false, Bool.false_and, Bool.or_false,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    sailME_bind_if, sailME_run_bind_lift, bind_assoc, pure_bind] at h
  simp only [bind, EStateM.bind, occLabel_run, undefined_bool_at, hb,
    PreSail.readReg_apply, hel', BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h
  simp only [hlift, PreSail.readReg_apply, hel', BitVec.reduceBEq,
    Bool.false_eq_true, ↓reduceIte, feature_run] at h
  cases hf2 : (featureAt (bumpState 2888 s).regs .FEAT_TIDCP1) <;>
    simp only [hf2, Bool.false_eq_true, ↓reduceIte, hlift, PreSail.readReg_apply, hel',
      BitVec.reduceBEq] at h
  all_goals
    cases hel2 : EL2Enabled () (bumpState 2888 s) with
    | error e v => rw [hel2] at h; cases h
    | ok b2 v =>
      rw [hel2] at h; dsimp only at h
      cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte, hlift, PreSail.readReg_apply] at h
      all_goals exact hthrow _ _ _ _ h

/-! ### `AArch64_AutoGen_SysRegRead` dispatch for the 6 approved `UserSysReg`s -/

private theorem autoGenWrite_tpidrro (el : BitVec 2) (t : Int) (s : State) :
    AArch64_AutoGen_SysRegWrite el 3#2 3#3 13#4 3#3 0#4 t s =
      TPIDRRO_EL0_SysRegWrite_7203698352c87d5e el 3#2 3#3 13#4 3#3 0#4 t s := by
  have hs0 : AArch64_AutoGen_SysRegWrite__seg0 el 3#2 3#3 13#4 3#3 0#4 t s = .ok true s := rfl
  have hs1 : AArch64_AutoGen_SysRegWrite__seg1 el 3#2 3#3 13#4 3#3 0#4 t s = .ok true s := rfl
  have hs2 : AArch64_AutoGen_SysRegWrite__seg2 el 3#2 3#3 13#4 3#3 0#4 t s = .ok true s := rfl
  have hs3 : AArch64_AutoGen_SysRegWrite__seg3 el 3#2 3#3 13#4 3#3 0#4 t s = .ok true s := rfl
  have hs4 : AArch64_AutoGen_SysRegWrite__seg4 el 3#2 3#3 13#4 3#3 0#4 t s =
      (do TPIDRRO_EL0_SysRegWrite_7203698352c87d5e el 3#2 3#3 13#4 3#3 0#4 t; pure false) s := by
    unfold AArch64_AutoGen_SysRegWrite__seg4; rfl
  unfold AArch64_AutoGen_SysRegWrite
  simp only [bind, EStateM.bind, hs0, hs1, hs2, hs3, hs4, ↓reduceIte]
  cases TPIDRRO_EL0_SysRegWrite_7203698352c87d5e el 3#2 3#3 13#4 3#3 0#4 t s <;> rfl


private theorem discardUnit (m : SailM Unit) : (m >>= fun _ => pure ()) = m := by
  funext s
  cases h : m s with
  | ok u t => cases u; simp [Bind.bind, EStateM.bind, h, pure, EStateM.pure]
  | error e t => simp [Bind.bind, EStateM.bind, h]

private theorem autoGenWrite_dczid (el : BitVec 2) (t : Int) (s : State) :
    AArch64_AutoGen_SysRegWrite el 3#2 3#3 0#4 7#3 0#4 t s =
      AArch64_UnallocatedSysRegAccess 3#2 3#3 0#4 7#3 0#4 false t s := by
  simp only [AArch64_AutoGen_SysRegWrite,
    AArch64_AutoGen_SysRegWrite__seg0, AArch64_AutoGen_SysRegWrite__seg1,
    AArch64_AutoGen_SysRegWrite__seg2, AArch64_AutoGen_SysRegWrite__seg3,
    AArch64_AutoGen_SysRegWrite__seg4, AArch64_AutoGen_SysRegWrite__seg5,
    AArch64_AutoGen_SysRegWrite__seg6, AArch64_AutoGen_SysRegWrite__seg7,
    BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc, discardUnit,
    show BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb (0#4) 3 3) = 0#1 from rfl]

private theorem tpidrroBody_noOk (el : BitVec 2) (t : Int) (v u : State) (hel : v.regs.PSTATE.EL = EL0) :
    TPIDRRO_EL0_SysRegWrite_7203698352c87d5e el 3#2 3#3 13#4 3#3 0#4 t v ≠ .ok () u := by
  intro h
  have h' : (Register.PSTATE.get v.regs).EL = EL0 := hel
  simp only [TPIDRRO_EL0_SysRegWrite_7203698352c87d5e, Bind.bind, EStateM.bind, PreSail.readReg_apply,
    h', beq_self_eq_true, ↓reduceIte] at h
  exact sailThrow_noOk' _ _ _ _ h

private theorem tpidrroWrite_noOk (t : BitVec 5) {s u : State} (w : writeReady s.regs = true)
    (h : UserSysReg.tpidrro_el0.access t false s = .ok () u) : False := by
  have htme := (accessReady_fields s.regs (writeReady_fields s.regs w).1).2.2.2.2
  unfold UserSysReg.access at h
  rw [Regime.bind_okS (checkSystemAccess_off _ _ _ _ _ _ _ s htme)] at h
  change AArch64_SysRegWrite 3 3 13 0 3 t.toNat s = _ at h
  rw [tpidrroWrap] at h
  refine rawWrite_noOk t _ w (fun v hv hb => ?_) h
  rw [autoGenWrite_tpidrro] at hb
  exact tpidrroBody_noOk _ _ _ _ hv hb

private theorem dczidWrite_noOk (t : BitVec 5) {s u : State} (w : writeReady s.regs = true)
    (h : UserSysReg.dczid_el0.access t false s = .ok () u) : False := by
  have htme := (accessReady_fields s.regs (writeReady_fields s.regs w).1).2.2.2.2
  unfold UserSysReg.access at h
  rw [Regime.bind_okS (checkSystemAccess_off _ _ _ _ _ _ _ s htme)] at h
  change AArch64_SysRegWrite 3 3 0 0 7 t.toNat s = _ at h
  rw [dczidWrap] at h
  refine rawWrite_noOk t _ w (fun v hv hb => ?_) h
  rw [autoGenWrite_dczid] at hb
  exact dczid_unalloc_write_noOk _ hv hb

/-! ### Keyed MRS / MSR pairs -/

private theorem mrs_pair (r : UserSysReg) (t : BitVec 5) {D : Nat → Prop} {s1 s2 t1 t2 : State}
    (w1 : writeReady s1.regs = true) (w2 : writeReady s2.regs = true) (low : LowEq D s1 s2)
    (h1 : r.access t true s1 = .ok () t1) (h2 : r.access t true s2 = .ok () t2) :
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2 := by
  rw [← readRowOf_run] at h1 h2
  exact read_pair (readRowOf_shape r) (readRowOf_pub r) t w1 w2 low h1 h2

private theorem msr_pair (r : UserSysReg) (t : BitVec 5) {D : Nat → Prop} {s1 s2 t1 t2 : State}
    (w1 : writeReady s1.regs = true) (w2 : writeReady s2.regs = true) (low : LowEq D s1 s2)
    (h1 : r.access t false s1 = .ok () t1) (h2 : r.access t false s2 = .ok () t2) :
    t1.events = s1.events ∧ t2.events = s2.events ∧ LowEq D t1 t2 := by
  cases r
  · exact write_pair writeShape_tpidr (fun _ _ => rfl) putPub_tpidr t w1 w2 low h1 h2
  · exact (tpidrroWrite_noOk t w1 h1).elim
  · exact write_pair writeShape_nzcv (fun _ _ => rfl) putPub_nzcv t w1 w2 low h1 h2
  · exact write_pair (writeShape_fp fpcrWrite_cases) (fun _ _ => rfl) putPub_fpcr t w1 w2 low h1 h2
  · exact write_pair (writeShape_fp fpsrWrite_cases) (fun _ _ => rfl) putPub_fpsr t w1 w2 low h1 h2
  · exact (dczidWrite_noOk t w1 h1).elim

/-! ### `FormStepSoundOn` certificates for `Mrs.fullWitness` and `Msr.fullWitness` -/

private theorem mrs_fullBody_paired (bti : Bool) (x : Mrs.Fields) :
    ActionLeakPreservedOn (SysRegEl0Entry Mrs.selector x) (Mrs.fullBody bti x).run := by
  unfold Mrs.fullBody
  apply eod_actionLeakPreservedOn
  apply actionLeakOn_of_noEvent
  intro D s1 s2 t1 t2 hent hlow h1 h2
  obtain ⟨⟨r, hr⟩, _, _, w1, w2⟩ := hent
  have hrun : (Mrs.fullExec.prog x).run = r.access x.rt true := by
    funext s
    rw [Mrs.fullExec_run, ← Mrs.keyed_access r x (userRegister_selector hr)]
  rw [hrun] at h1 h2
  exact mrs_pair r x.rt w1 w2 hlow h1 h2

private theorem msr_fullBody_paired (bti : Bool) (x : Msr.Fields) :
    ActionLeakPreservedOn (SysRegEl0Entry Msr.selector x) (Msr.fullBody bti x).run := by
  unfold Msr.fullBody
  apply eod_actionLeakPreservedOn
  apply actionLeakOn_of_noEvent
  intro D s1 s2 t1 t2 hent hlow h1 h2
  obtain ⟨⟨r, hr⟩, _, _, w1, w2⟩ := hent
  have hrun : (Msr.fullExec.prog x).run = r.access x.rt false := by
    funext s
    rw [Msr.fullExec_run, ← Msr.keyed_access r x (userRegister_selector hr)]
  rw [hrun] at h1 h2
  exact msr_pair r x.rt w1 w2 hlow h1 h2

/-- Paired EL0 step certificate for `MRS` (`Mrs.fullWitness`), restricted to the
six approved `UserSysReg` selectors. -/
public theorem mrs_formStepSoundOn :
    FormStepSoundOn (classifyForm Mrs.fullWitness) Mrs.fullWitness
      (SysRegEl0Entry Mrs.selector) := by
  apply FormStepSoundOn.of_action rfl
  intro c hc real _ x
  change c ∈ EodCases.cases Mrs.fullBody Mrs.form.seeIndex [] at hc
  unfold EodCases.cases at hc
  rcases List.mem_cons.mp hc with rfl | ht
  · exact prefix_actionLeakPreservedOn _ _ _
      (sysRegEl0Entry_see_inv Mrs.selector x _ _) (mrs_fullBody_paired false x)
  · obtain rfl := List.mem_singleton.mp ht
    exact prefix_actionLeakPreservedOn _ _ _
      (sysRegEl0Entry_see_inv Mrs.selector x _ _) (mrs_fullBody_paired true x)

/-- Paired EL0 step certificate for `MSR (register)` (`Msr.fullWitness`),
restricted to the six approved `UserSysReg` selectors. -/
public theorem msr_formStepSoundOn :
    FormStepSoundOn (classifyForm Msr.fullWitness) Msr.fullWitness
      (SysRegEl0Entry Msr.selector) := by
  apply FormStepSoundOn.of_action rfl
  intro c hc real _ x
  change c ∈ EodCases.cases Msr.fullBody Msr.form.seeIndex [] at hc
  unfold EodCases.cases at hc
  rcases List.mem_cons.mp hc with rfl | ht
  · exact prefix_actionLeakPreservedOn _ _ _
      (sysRegEl0Entry_see_inv Msr.selector x _ _) (msr_fullBody_paired false x)
  · obtain rfl := List.mem_singleton.mp ht
    exact prefix_actionLeakPreservedOn _ _ _
      (sysRegEl0Entry_see_inv Msr.selector x _ _) (msr_fullBody_paired true x)

end IsaWitness.Std.Leak
end

public section
namespace IsaWitness.Std.Leak
open ArmFull IsaWitness.Std IsaWitness.Std.Forms.System IsaWitness.Std.UserView

/-- Release-projection certificate for `MRS` (`projectionInputs08`), scoped to EL0
and the six approved `UserSysReg` selectors. -/
theorem mrs_releaseFormStepSoundOn :
    ∃ entry ∈ releaseFormInputs, entry.1 = Mrs.form ∧
      ∃ h : entry.2.val.spec.Fields = Mrs.Fields,
        FormStepSoundOn (classifyForm entry.2.val) entry.2.val
          (fun x => SysRegEl0Entry Mrs.selector (h ▸ x)) := by
  let entry : Σ form : Form,
      { witness : FormWitness form // liftable systemProfile witness.spec witness.effects = true } :=
    ⟨Mrs.form, ⟨Mrs.fullWitness, by decide +kernel⟩⟩
  have inPart : entry ∈ projectionInputs08 :=
    List.mem_iff_getElem.mpr ⟨15, by decide +kernel, rfl⟩
  refine ⟨entry, ?_, rfl, rfl, mrs_formStepSoundOn⟩
  simp only [releaseFormInputs_eq, List.mem_append, inPart, true_or, or_true]

/-- Release-projection certificate for `MSR (register)` (`projectionInputs09`),
scoped to EL0 and the six approved `UserSysReg` selectors. -/
theorem msr_releaseFormStepSoundOn :
    ∃ entry ∈ releaseFormInputs, entry.1 = Msr.form ∧
      ∃ h : entry.2.val.spec.Fields = Msr.Fields,
        FormStepSoundOn (classifyForm entry.2.val) entry.2.val
          (fun x => SysRegEl0Entry Msr.selector (h ▸ x)) := by
  let entry : Σ form : Form,
      { witness : FormWitness form // liftable systemProfile witness.spec witness.effects = true } :=
    ⟨Msr.form, ⟨Msr.fullWitness, by decide +kernel⟩⟩
  have inPart : entry ∈ projectionInputs09 :=
    List.mem_iff_getElem.mpr ⟨1, by decide +kernel, rfl⟩
  refine ⟨entry, ?_, rfl, rfl, msr_formStepSoundOn⟩
  simp only [releaseFormInputs_eq, List.mem_append, inPart, true_or, or_true]


end IsaWitness.Std.Leak
end
