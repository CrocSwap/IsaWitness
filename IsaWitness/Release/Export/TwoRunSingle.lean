/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.SingleAccessDefs
import IsaWitness.Release.TwoRun.StorePairOp
import IsaWitness.Release.TwoRun.StoreDecode
import IsaWitness.Release.Export.DrawsPure
import IsaWitness.Release.Export.FormsStepLoadStoreSingle
import IsaWitness.ModelIface.Core.Export.RealCarrier
import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.Forms.Export.TwoRun

/-! Scalar loads and stores without writeback. Both sides prepare the same address
and access descriptor. The caller relates the two actual memory calls, including
any fault observations. On success a load may taint its destination. The possible
SPE update is removed from the public set on either instruction kind. -/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun
open IsaWitness.Std (Loc Form State UserReady featureAt btiFault Prog FormData Footprint)
open IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun LdstKit Forms.LoadStore
open IsaWitness.Release.TwoRun.Store IsaWitness.Release.FormsStep.LoadStoreSingle
open IsaWitness.Release.TwoRun.SingleAccess
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
namespace IsaWitness.Release.Export.TwoRunSingle

/-- A synthetic input with a real descriptor draw and an empty observation history.
The memory call may return or fault. Its complete self-relation covers either outcome. -/
private theorem actual (a : Transfer) (op : MemOp) (hi : -1 < a.form.seeIndex)
    (hf : a.form.seeFloor = none) (hn : a.rn.toNat ≠ 31) :
    ∃ (s : State) (d : AccessDescriptor) (va : BitVec 64) (acc : AccessDescriptor),
      Prepared a op s d va acc ∧
      ∀ {α : Type} (m : SailM α), PairAt id (policy [.field .FeatureImpl] (fun _ => True))
        (policy [.field .FeatureImpl] (fun _ => True)) (fun _ _ => True)
        m m (a.before s) (a.before s) := by
  let u := BtiStep.readyState true
  let s := { u with events := #[] }
  have h := ReadyState.readyState_ready a.form hi hf true
  obtain ⟨d, hd⟩ : ∃ d, draw (a.start s) d :=
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor _ _
  refine ⟨s, d, base a.rn (a.start s) + a.off,
    Mem.accGPR0 op false false (a.rn.toNat != 31) d (a.start s).regs,
    ⟨⟨h.el0, h.aarch64, h.aa64el0, h.seeLt, h.seeGe, h.noAArch32Above,
      h.implementationParameters, h.securityEncoding, h.census⟩, ?_,
      fun e => (hn e).elim, hd, rfl, rfl⟩, ?_⟩
  · change btiFault u = false
    rfl
  · have init : (a.before s).events.toList = [] := by
      simp only [Transfer.before, frontEvents, Transfer.start, advEvents, seen, s,
          Array.toList_empty]
    have obs (t : State) : SameObs id (a.before s) t (a.before s) t :=
      ⟨t.events.toList, t.events.toList, by rw [init, List.nil_append],
        by rw [init, List.nil_append], rfl⟩
    have low (t : State) : Low (policy [.field .FeatureImpl] (fun _ => True)) t t := by
      refine ⟨?_, rfl, rfl, fun _ _ => rfl, trivial, trivial⟩
      intro l hl
      obtain rfl := List.mem_singleton.mp hl
      rfl
    intro α m
    unfold PairAt
    cases m (a.before s) with
    | ok _ t => exact ⟨trivial, obs t, low t⟩
    | error _ t => exact ⟨rfl, obs t, low t⟩

theorem ldrimmu_example : ∃ (er : Event → Event) (le : Lab) (pub : List Loc) (mem : Nat → Prop)
    (x : LdrImmU.Fields) (_ : Int) (s u : State) (d d' : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor) (real : Type), Exists fun [SailReal real] =>
    Prepared (ldrimmu x) .MemOp_LOAD s d va acc ∧ Prepared (ldrimmu x) .MemOp_LOAD u d' va acc ∧
    PairAt er le (policy pub mem) (fun _ _ => True)
      ((ldrimmu x).read va acc) ((ldrimmu x).read va acc)
      ((ldrimmu x).before s) ((ldrimmu x).before u) := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  let x : LdrImmU.Fields := ⟨1, 5, 7, 8⟩
  obtain ⟨s, d, va, acc, h, calls⟩ :=
    actual (ldrimmu x) .MemOp_LOAD (by decide) rfl (by decide)
  exact ⟨id, _, [.field .FeatureImpl], fun _ => True, x, 0, s, s, d, d, va, acc, R, inst,
    h, h, calls ((ldrimmu x).read va acc)⟩

theorem ldrhimmu_example : ∃ (er : Event → Event) (le : Lab) (pub : List Loc) (mem : Nat → Prop)
    (x : LdrhImmU.Fields) (_ : Int) (s u : State) (d d' : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor) (real : Type), Exists fun [SailReal real] =>
    Prepared (ldrhimmu x) .MemOp_LOAD s d va acc ∧ Prepared (ldrhimmu x) .MemOp_LOAD u d' va acc ∧
    PairAt er le (policy pub mem) (fun _ _ => True)
      ((ldrhimmu x).read va acc) ((ldrhimmu x).read va acc)
      ((ldrhimmu x).before s) ((ldrhimmu x).before u) := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  let x : LdrhImmU.Fields := ⟨5, 7, 8⟩
  obtain ⟨s, d, va, acc, h, calls⟩ :=
    actual (ldrhimmu x) .MemOp_LOAD (by decide) rfl (by decide)
  exact ⟨id, _, [.field .FeatureImpl], fun _ => True, x, 0, s, s, d, d, va, acc, R, inst,
    h, h, calls ((ldrhimmu x).read va acc)⟩

theorem ldur_example : ∃ (er : Event → Event) (le : Lab) (pub : List Loc) (mem : Nat → Prop)
    (x : Ldur.Fields) (_ : Int) (s u : State) (d d' : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor) (real : Type), Exists fun [SailReal real] =>
    Prepared (ldur x) .MemOp_LOAD s d va acc ∧ Prepared (ldur x) .MemOp_LOAD u d' va acc ∧
    PairAt er le (policy pub mem) (fun _ _ => True)
      ((ldur x).read va acc) ((ldur x).read va acc)
      ((ldur x).before s) ((ldur x).before u) := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  let x : Ldur.Fields := ⟨1, 511, 7, 8⟩
  obtain ⟨s, d, va, acc, h, calls⟩ :=
    actual (ldur x) .MemOp_LOAD (by decide) rfl (by decide)
  exact ⟨id, _, [.field .FeatureImpl], fun _ => True, x, 0, s, s, d, d, va, acc, R, inst,
    h, h, calls ((ldur x).read va acc)⟩

theorem strimmu_example : ∃ (er : Event → Event) (le : Lab) (pub : List Loc) (mem : Nat → Prop)
    (x : StrImmU.Fields) (_ : Int) (s u : State) (d d' : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor) (real : Type), Exists fun [SailReal real] =>
    Prepared (strimmu x) .MemOp_STORE s d va acc ∧ Prepared (strimmu x) .MemOp_STORE u d' va acc ∧
    PairAt er le (policy pub mem) (fun _ _ => True)
      ((strimmu x).write va acc s) ((strimmu x).write va acc u)
      ((strimmu x).before s) ((strimmu x).before u) := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  let x : StrImmU.Fields := ⟨1, 5, 7, 8⟩
  obtain ⟨s, d, va, acc, h, calls⟩ :=
    actual (strimmu x) .MemOp_STORE (by decide) rfl (by decide)
  exact ⟨id, _, [.field .FeatureImpl], fun _ => True, x, 0, s, s, d, d, va, acc, R, inst,
    h, h, calls ((strimmu x).write va acc s)⟩

private theorem loadAccess (a : Transfer) (s : State) (d : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor) (h : Prepared a .MemOp_LOAD s d va acc)
    (k : AccessDescriptor → BitVec 64 → Prog) :
    (Mem.accGPRProg .MemOp_LOAD false false (a.rn.toNat != 31) fun ad =>
      baseProg a.rn fun r => k ad (r + a.off)).run (a.start s) =
    (k acc va).run (a.before s) := by
  have hd := h.drawn
  change (IsaWitness.Std.Undef.model .AccessDescriptor).run
    (IsaWitness.Std.nextLabel 769 (a.start s)) (IsaWitness.Std.bumpState 769 (a.start s)) =
    .ok d (advance [769] (a.start s)) at hd
  rw [Mem.accGPRProg, IsaWitness.Std.Prog.run_choose, hd]
  have ha := h.address
  have hc := h.access
  have hs := h.sp
  simp only [skipRun, peekRun, advRegs, hc]
  unfold Transfer.before front baseProg
  unfold base at ha
  by_cases eq : a.rn.toNat = 31
  · simp only [eq, ↓reduceIte] at ha
    simp only [eq, ↓reduceIte, spCheckProg, bumpRun, skipRun, testRun, advRegs, hs eq,
      Bool.false_eq_true, peekRun, ha]
  · simp only [eq, ↓reduceIte] at ha
    simp only [eq, ↓reduceIte, peekRun, advRegs, ha]

private theorem ldrimmuStep (x : LdrImmU.Fields) (s : State) (d : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor)
    (h : Prepared (ldrimmu x) .MemOp_LOAD s d va acc)
    {real : Type} [SailReal real] (pc : Int) :
    (__DecodeA64 (real := real) pc (LdrImmU.data.encode x) : SailM Unit) s =
      (do let v ← (ldrimmu x).read va acc
          (setX x.Rt (loadVal (LdrImmU.dsz x) (LdrImmU.regsz x) false
            (Sail.BitVec.castWidth v)) speTail).run : SailM Unit) ((ldrimmu x).before s) := by
  refine Eq.trans (decodeWithBumps [4471, 4472, 4473] LdrImmU.data
    (fun b y => EodCases.eodW b (LdrImmU.execSpec.prog y)) rfl rfl step_LdrImmU
    real x pc s h.ready) ?_
  change (EodCases.eodW _ (LdrImmU.execSpec.prog x)).run _ = _
  have hb : btiFault (advance [4471, 4472, 4473] (seen LdrImmU.form s)) = false := h.bti
  rw [eodRun _ _ _ hb]
  unfold LdrImmU.execSpec
  dsimp only
  unfold loadUProg
  rw [bumpRun, bumpRun]
  have cut := loadAccess (ldrimmu x) s d va acc h (fun ad addr =>
    .call (fun _ => .mem (.read addr (dbytes (LdrImmU.dsz x)) ad)) (fun v =>
      setX x.Rt (loadVal (LdrImmU.dsz x) (LdrImmU.regsz x) false
        (Sail.BitVec.castWidth v)) speTail))
  erw [cut]
  rfl

private theorem ldrhimmuStep (x : LdrhImmU.Fields) (s : State) (d : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor)
    (h : Prepared (ldrhimmu x) .MemOp_LOAD s d va acc)
    {real : Type} [SailReal real] (pc : Int) :
    (__DecodeA64 (real := real) pc (LdrhImmU.data.encode x) : SailM Unit) s =
      (do let v ← (ldrhimmu x).read va acc
          (setX x.Rt (loadVal (LdrhImmU.dsz x) (LdrhImmU.regsz x) false
            (Sail.BitVec.castWidth v)) speTail).run : SailM Unit) ((ldrhimmu x).before s) := by
  refine Eq.trans (decodeWithBumps [4489, 4490, 4491] LdrhImmU.data
    (fun b y => EodCases.eodW b (LdrhImmU.execSpec.prog y)) rfl rfl step_LdrhImmU
    real x pc s h.ready) ?_
  change (EodCases.eodW _ (LdrhImmU.execSpec.prog x)).run _ = _
  have hb : btiFault (advance [4489, 4490, 4491] (seen LdrhImmU.form s)) = false := h.bti
  rw [eodRun _ _ _ hb]
  unfold LdrhImmU.execSpec
  dsimp only
  unfold loadUProg
  rw [bumpRun, bumpRun]
  have cut := loadAccess (ldrhimmu x) s d va acc h (fun ad addr =>
    .call (fun _ => .mem (.read addr (dbytes (LdrhImmU.dsz x)) ad)) (fun v =>
      setX x.Rt (loadVal (LdrhImmU.dsz x) (LdrhImmU.regsz x) false
        (Sail.BitVec.castWidth v)) speTail))
  erw [cut]
  rfl

private theorem ldurStep (x : Ldur.Fields) (s : State) (d : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor)
    (h : Prepared (ldur x) .MemOp_LOAD s d va acc)
    {real : Type} [SailReal real] (pc : Int) :
    (__DecodeA64 (real := real) pc (Ldur.data.encode x) : SailM Unit) s =
      (do let v ← (ldur x).read va acc
          (setX x.Rt (loadVal (Ldur.dsz x) (Ldur.regsz x) false
            (Sail.BitVec.castWidth v)) speTail).run : SailM Unit) ((ldur x).before s) := by
  refine Eq.trans (decodeWithBumps [4616, 4617, 4618] Ldur.data
    Ldur.D rfl rfl step_Ldur
    real x pc s h.ready) ?_
  change (EodCases.eodW _ (loadProg 4614 4615 (Ldur.dsz x) (Ldur.regsz x) false
    x.Rn x.Rt (Ldur.offset x) false false false (Ldur.tc x))).run _ = _
  have hb : btiFault (advance [4616, 4617, 4618] (seen Ldur.form s)) = false := h.bti
  rw [eodRun _ _ _ hb]
  unfold loadProg
  rw [bumpRun, bumpRun]
  have cut := loadAccess (ldur x) s d va acc h (fun ad addr =>
    .call (fun _ => .mem (.read addr (dbytes (Ldur.dsz x)) ad)) (fun v =>
      setX x.Rt (loadVal (Ldur.dsz x) (Ldur.regsz x) false
        (Sail.BitVec.castWidth v)) speTail))
  erw [cut]
  rfl

private theorem strimmuStep (x : StrImmU.Fields) (s : State) (d : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor)
    (h : Prepared (strimmu x) .MemOp_STORE s d va acc)
    {real : Type} [SailReal real] (pc : Int) :
    (__DecodeA64 (real := real) pc (StrImmU.data.encode x) : SailM Unit) s =
      (do let _ ← (strimmu x).write va acc s
          speTail.run : SailM Unit) ((strimmu x).before s) := by
  refine Eq.trans (decodeWithBumps [4525, 4526, 4527] StrImmU.data
    (fun b y => EodCases.eodW b (StrImmU.execSpec.prog y)) rfl rfl step_StrImmU
    real x pc s h.ready) ?_
  change (EodCases.eodW _ (StrImmU.execSpec.prog x)).run _ = _
  have hb : btiFault (advance [4525, 4526, 4527] (seen StrImmU.form s)) = false := h.bti
  rw [eodRun _ _ _ hb]
  unfold StrImmU.execSpec
  dsimp only
  unfold storeUProg
  rw [bumpRun, bumpRun]
  erw [accessRun x.Rn (x.Rn.toNat != 31) ((strimmu x).start s) d h.drawn h.sp]
  rw [peekRun]
  have ha : base x.Rn ((strimmu x).start s) + StrImmU.offset x = va := h.address
  have hc : descriptor (x.Rn.toNat != 31) d ((strimmu x).start s) = acc := h.access
  rw [ha, hc]
  rfl

private theorem preserve {er : Event → Event} {le : Lab} {pub : List Loc} {mem : Nat → Prop} :
    ProgPair er (policy pub mem) le ((policy pub mem).drop speFp) speTail speTail := by
  let g := fun s : State => if Register.SPESampleInFlight.get s.regs then speGPR else id
  have fr : ∀ s, Footprint.Frames speFp (g s) := by
    intro s
    unfold g
    split
    · exact spe_frames
    · intro r
      simp [Footprint.restore, speFp, Loc.copy, regmap_set_self]
  have run (s : State) : speTail.run s = .ok () { s with regs := g s s.regs } := by
    unfold g speTail
    rw [testRun]
    split <;> rfl
  intro s s' h
  unfold PairAt
  rw [run, run]
  exact ⟨trivial, SameObs.nil rfl rfl,
    low_setRegs (L := policy pub mem) (M := (policy pub mem).drop speFp) fr fr
        (fun _ h => mem_drop h) (fun _ h => h)
      (fun _ _ => trivial) (fun _ _ => trivial) s s' h⟩

private theorem loadTail {er : Event → Event} {le : Lab} {pub : List Loc} {mem : Nat → Prop}
    (t : BitVec 5) (x y : BitVec 64) :
    ProgPair er (policy pub mem) le (((policy pub mem).drop (xFp t)).drop speFp)
      (setX t x speTail) (setX t y speTail) :=
  pair_setRegs (M := (policy pub mem).drop (xFp t))
    (low_setRegs (fun _ => x_frames t x) (fun _ => x_frames t y)
      (fun _ h => mem_drop h) (fun _ h => h) (fun _ _ => trivial) (fun _ _ => trivial))
    (preserve (pub := ((policy pub mem).drop (xFp t)).pub) (mem := mem))

private theorem back {er : Event → Event} {le l : Lab} (a : Transfer)
    {m n p q : SailM Unit} {s u : State} (h : m s = p (a.before s)) (k : n u = q (a.before u))
    (r : PairAt er le l (fun _ _ => True) p q (a.before s) (a.before u)) :
    PairAt er le l (fun _ _ => True) m n s u := by
  unfold PairAt at r ⊢
  rw [h, k]
  cases e : p (a.before s) <;> cases e' : q (a.before u) <;>
    rw [e, e'] at r <;>
    simp only [IsaWitness.Std.TwoRun.ResRel, SameObs, Transfer.before, frontEvents,
      Transfer.start, advEvents, seen] at r ⊢ <;> exact r

theorem ldrimmu_decode_pair (er : Event → Event) (le : Lab) (pub : List Loc) (mem : Nat → Prop)
    (x : LdrImmU.Fields) (pc : Int) (s u : State) (d d' : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor) {real : Type} [SailReal real]
    (h : Prepared (ldrimmu x) .MemOp_LOAD s d va acc)
    (k : Prepared (ldrimmu x) .MemOp_LOAD u d' va acc)
    (calls : PairAt er le (policy pub mem) (fun _ _ => True)
      ((ldrimmu x).read va acc) ((ldrimmu x).read va acc)
      ((ldrimmu x).before s) ((ldrimmu x).before u)) :
    PairAt er le (((policy pub mem).drop (xFp x.Rt)).drop speFp) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (LdrImmU.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (LdrImmU.data.encode x)) s u := by
  refine back (ldrimmu x) (ldrimmuStep x s d va acc h pc) (ldrimmuStep x u d' va acc k pc) ?_
  refine PairAt.bind calls ?_
  intro v v' t t' _ low
  exact loadTail x.Rt _ _ t t' low

theorem ldrhimmu_decode_pair (er : Event → Event) (le : Lab) (pub : List Loc) (mem : Nat → Prop)
    (x : LdrhImmU.Fields) (pc : Int) (s u : State) (d d' : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor) {real : Type} [SailReal real]
    (h : Prepared (ldrhimmu x) .MemOp_LOAD s d va acc)
    (k : Prepared (ldrhimmu x) .MemOp_LOAD u d' va acc)
    (calls : PairAt er le (policy pub mem) (fun _ _ => True)
      ((ldrhimmu x).read va acc) ((ldrhimmu x).read va acc)
      ((ldrhimmu x).before s) ((ldrhimmu x).before u)) :
    PairAt er le (((policy pub mem).drop (xFp x.Rt)).drop speFp) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (LdrhImmU.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (LdrhImmU.data.encode x)) s u := by
  refine back (ldrhimmu x) (ldrhimmuStep x s d va acc h pc) (ldrhimmuStep x u d' va acc k pc) ?_
  refine PairAt.bind calls ?_
  intro v v' t t' _ low
  exact loadTail x.Rt _ _ t t' low

theorem ldur_decode_pair (er : Event → Event) (le : Lab) (pub : List Loc) (mem : Nat → Prop)
    (x : Ldur.Fields) (pc : Int) (s u : State) (d d' : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor) {real : Type} [SailReal real]
    (h : Prepared (ldur x) .MemOp_LOAD s d va acc)
    (k : Prepared (ldur x) .MemOp_LOAD u d' va acc)
    (calls : PairAt er le (policy pub mem) (fun _ _ => True)
      ((ldur x).read va acc) ((ldur x).read va acc)
      ((ldur x).before s) ((ldur x).before u)) :
    PairAt er le (((policy pub mem).drop (xFp x.Rt)).drop speFp) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Ldur.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Ldur.data.encode x)) s u := by
  refine back (ldur x) (ldurStep x s d va acc h pc) (ldurStep x u d' va acc k pc) ?_
  refine PairAt.bind calls ?_
  intro v v' t t' _ low
  exact loadTail x.Rt _ _ t t' low

theorem strimmu_decode_pair (er : Event → Event) (le : Lab) (pub : List Loc) (mem : Nat → Prop)
    (x : StrImmU.Fields) (pc : Int) (s u : State) (d d' : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor) {real : Type} [SailReal real]
    (h : Prepared (strimmu x) .MemOp_STORE s d va acc)
    (k : Prepared (strimmu x) .MemOp_STORE u d' va acc)
    (calls : PairAt er le (policy pub mem) (fun _ _ => True)
      ((strimmu x).write va acc s) ((strimmu x).write va acc u)
      ((strimmu x).before s) ((strimmu x).before u)) :
    PairAt er le ((policy pub mem).drop speFp) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (StrImmU.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (StrImmU.data.encode x)) s u := by
  refine back (strimmu x) (strimmuStep x s d va acc h pc) (strimmuStep x u d' va acc k pc) ?_
  refine PairAt.bind calls ?_
  intro v v' t t' _ low
  exact preserve t t' low

end IsaWitness.Release.Export.TwoRunSingle
