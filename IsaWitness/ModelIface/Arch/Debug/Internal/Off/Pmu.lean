/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Defs.Off.Pmu
import IsaWitness.ModelIface.Arch.Debug.Defs.Off.Pmu
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Base
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S10P01
public import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopOk
public import IsaWitness.ModelIface.Core.Tools.FootprintProjection

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # Debug/profiling off: `PMUEvent` is quiet (O1, `pmuEvent`), with the PMU possibly enabled.

Statement correction (Doug, 2026-12-04 23:16Z): `Off` has no PMU-off field. With the counters
enabled `PMUEvent`
updates the event accumulator (one `PMUEvent__2` per implemented counter) and, for INST_RETIRED with
FEAT_PMUv3_ICNTR, the instruction counter and its overflow flags (`IncrementInstructionCounter`).
All of these are
in `CycleAmbient` (v2.5b): EL0 cannot read them, and an overflow interrupt is an L4 irq visit.

Proof plan. Frames come from `source_footprint_frame` / `source_projection_frame` (all results).
Success, and the
register frame of `CountPMUEvents`, whose source has a lazy `NUM_BREAKPOINTS` initialisation on
paths the user
context rules out, come from decision-tree walks under the user-context facts (`PmuFacts`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.CS IsaWitness.Std.Kit.StepRuntime
    IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
set_option pilot.evalCompositionalNative false in
-- the per-counter update, the instruction counter and the SPE sample event stay opaque: each has
-- its own lemma
set_option pilot.evalOpaqueCallees
    "ArmFull.Functions.SPEEvent,ArmFull.Functions.PMUEvent__2,ArmFull.Functions.IncrementInstructi\
    onCounter" in
drive_interface pmu_native, pmu_eq, pmu_spec : fun (s : State) (ev : BitVec 16) => PMUEvent ev s

set_option maxHeartbeats 4000000 in
set_option pilot.evalCompositionalNative false in
drive_interface pmuIdx_native, pmuIdx_eq, pmuIdx_spec : fun (s : State) (ev : BitVec 16) (idx : Int)
    (hrw : s.regs.PSTATE.nRW = 0#1) (hi0 : 0 ≤ idx) (hi : idx < 31) =>
  PMUEvent__2 ev 1 idx s

set_option maxHeartbeats 4000000 in
set_option pilot.evalCompositionalNative false in
set_option pilot.evalOpaqueCallees "ArmFull.Functions.CountPMUEvents" in
drive_interface icntw_native, icntw_eq, icntw_spec : fun (s : State) =>
    IncrementInstructionCounter 1 s

set_option maxHeartbeats 4000000 in
set_option pilot.evalCompositionalNative false in
drive_interface cnt_native, cnt_eq, cnt_spec : fun (s : State) (hel : s.regs.PSTATE.EL = 0#2)
    (h1 : s.regs.FeatureImpl[1] = false) (h2 : s.regs.FeatureImpl[2] = false) (h3 :
        s.regs.FeatureImpl[3] = false) =>
  CountPMUEvents 32 s

/-! ## Frames -/

section
set_option maxHeartbeats 8000000
source_footprint_frame pmu2_amb : fun (ev : BitVec 16) (n idx : Int) =>
    PMUEvent__2 ev n idx using ambOut
source_projection_frame pmu2_mem : fun (ev : BitVec 16) (n idx : Int) =>
    PMUEvent__2 ev n idx using memOut
source_projection_frame cnt_mem : fun (n : Nat) => CountPMUEvents n using memOut
source_projection_frame pmu2_facts : fun (ev : BitVec 16) (n idx : Int) =>
    PMUEvent__2 ev n idx using factsOut
end

-- CORE: `CycleAmbient` locations are pairwise disjoint, so footprint restores compose.
theorem cycleAmbient_pairwise :
    CycleAmbient.Pairwise (fun l l' => UserView.LocAlg.overlap l l' = false) := by decide

-- CORE
theorem restore_trans {s t u : Regs} (h1 : Footprint.restore CycleAmbient s t = s)
    (h2 : Footprint.restore CycleAmbient t u = t) : Footprint.restore CycleAmbient s u = s := by
  rw [← Exception.restore_restore CycleAmbient cycleAmbient_pairwise s t u, h2, h1]

-- CORE
theorem quietAt_refl (s : State) : QuietAt s s := ⟨rfl, rfl, rfl, Exception.restore_self _ _⟩

-- CORE
theorem quietAt_trans {s u v : State} (h1 : QuietAt s u) (h2 : QuietAt u v) : QuietAt s v :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, restore_trans h1.2.2.2 h2.2.2.2⟩

-- CORE: the two frames give `QuietAt` (restores of the same footprint keep only the last source).
theorem quietAt_of_frames {u v : State} (ha : ambOut v = ambOut u) (hm : memOut v = memOut u) :
    QuietAt u v := by
  have hp := cycleAmbient_pairwise
  unfold ambOut at ha
  unfold memOut at hm
  refine ⟨congrArg Prod.fst hm, congrArg (fun x => x.2.1) hm, congrArg (fun x => x.2.2) hm, ?_⟩
  rw [← Exception.restore_restore CycleAmbient hp u.regs default v.regs, ha,
    Exception.restore_restore CycleAmbient hp, Exception.restore_self]

-- CORE
theorem quietAt_ite {s : State} {c : Prop} [Decidable c] {a b : State} (ha : QuietAt s a) (hb :
    QuietAt s b) :
    QuietAt s (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

-- CORE
theorem qr_of_qre_unit {P : State → Prop} {r : EStateM.Result (Sail.Error ArmFull.exception) State
    Unit}
    (h : QRE (fun _ t => P t) r) : QR P r () := by
  obtain ⟨b, t, rfl, h⟩ := h
  exact ⟨t, rfl, h⟩

-- CORE: a native IntRange loop whose iterations keep `P` and succeed, continued under `P`.
theorem qre_loop {β : Type} {K : β → State → Prop} (P : State → Prop) {range : IntRange} {init : β}
    {body : (i : Int) → i ∈ range → β → SailM (ForInStep β)} {st : State} (hs : P st)
    (hb : ∀ i m v t, P t → QRE (fun _ t' => P t') (body i m v t)) (hk : ∀ b t, P t → K b t) :
    QRE K (nativeIntRangeLoop range init body st) := by
  obtain ⟨r, f, hr, hf⟩ := nativeIntRangeLoop_ok P range init body
    (fun i m v t hp => by obtain ⟨b, t', h, h'⟩ := hb i m v t hp; exact ⟨b, t', h, h'⟩) st hs
  exact ⟨r, f, hr, hk r f hf⟩

/-! ## User-context facts, and their transport along footprint-only changes -/

theorem PmuFacts.of_userCtx {s : State} (hu : UserCtx s) : PmuFacts s.regs :=
  ⟨hu.el0, hu.aarch64, hu.noAArch32Above.1, hu.noAArch32Above.2.1, hu.noAArch32Above.2.2,
      hu.aa64el0,
   hu.pmuCounters.1, hu.pmuCounters.2, hu.securityEncoding⟩

-- CORE: `PmuFacts` reads only `factsOut`.
theorem PmuFacts.congr {u v : State} (h : factsOut v = factsOut u) (hu : PmuFacts u.regs) : PmuFacts
    v.regs := by
  unfold factsOut at h
  have hp : v.regs.PSTATE = u.regs.PSTATE := congrArg Prod.fst h
  have hfe : v.regs.FeatureImpl = u.regs.FeatureImpl := congrArg (fun x => x.2.1) h
  have hb : v.regs.bank_Int = u.regs.bank_Int := congrArg (fun x => x.2.2.1) h
  have hs : Register.SCR_EL3.get v.regs = Register.SCR_EL3.get u.regs := congrArg (fun x => x.2.2.2)
      h
  obtain ⟨e0, r0, f1, f2, f3, f4, c0, c1, sec⟩ := hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (rw [hp]; assumption) | (rw [hfe]; assumption) | (rw [hb]; assumption) | skip
  simp only [SecurityEncodingValid, effectiveSCR_EL3_NS, rmeEL3, featureAt, hs, hfe] at sec ⊢
  exact sec

/-! ## The per-counter update -/

set_option maxHeartbeats 0 in
theorem pmu2_ok (u : State) (ev : BitVec 16) (idx : Int) (hf : PmuFacts u.regs) (hi0 : 0 ≤ idx) (hi
    : idx < 31) :
    QRE (fun _ _ => True) (PMUEvent__2 ev 1 idx u) := by
  rw [pmuIdx_spec u ev idx hf.rw hi0 hi]
  have h4 := hf.f4
  repeat' (first
    | apply qre_resume
    | (apply qre_dite <;> intro _) | (apply qre_ite <;> intro _)
    | (apply qre_ok; trivial))
  all_goals (exfalso; first | omega | (simp_all; done))

theorem pmu2_quiet (u : State) (ev : BitVec 16) (idx : Int) (hf : PmuFacts u.regs) (hi0 : 0 ≤ idx)
    (hi : idx < 31) : QRE (fun _ v => QuietAt u v ∧ PmuFacts v.regs) (PMUEvent__2 ev 1 idx u) := by
  obtain ⟨b, v, hr, -⟩ := pmu2_ok u ev idx hf hi0 hi
  have ha := pmu2_amb ev 1 idx u
  have hm := pmu2_mem ev 1 idx u
  have hc := pmu2_facts ev 1 idx u
  rw [hr] at ha hm hc
  exact ⟨b, v, hr, quietAt_of_frames ha hm, PmuFacts.congr hc hf⟩

/-! ## The instruction counter -/

set_option maxHeartbeats 0 in
theorem cnt_regs (t : State) (hf : PmuFacts t.regs) (h202 : t.regs.FeatureImpl[202] = true) :
    QRE (fun _ u => u.regs = t.regs) (CountPMUEvents 32 t) := by
  rw [cnt_spec t hf.el0 hf.f1 hf.f2 hf.f3]
  have hs := sec_bits t hf.sec
  have h1 := hf.f1
  have h2 := hf.f2
  have h3 := hf.f3
  have h4 := hf.f4
  have hpc0 := hf.cnt0
  have hpc := hf.cnt
  repeat' (first
    | apply qre_resume
    | (apply qre_dite <;> intro _) | (apply qre_ite <;> intro _)
    | (refine qre_loop (fun u => u.regs = t.regs) (by with_reducible rfl) (fun i m v u hu => ?_)
         (fun b u hu => ?_)
       all_goals (try simp only [Membership.mem] at m)
       all_goals (try dsimp only at m)
       all_goals (try simp only [show (1:Int) > 0 from by decide, ite_true, Int.sub_zero,
                        Int.emod_one, and_true] at m))
    | (apply qre_ok; try dsimp only))
  all_goals try (first | with_reducible rfl | with_reducible exact hu)
  all_goals try (exfalso; omega)
  all_goals try (exfalso; (simp_all; done))
  all_goals try (exfalso; cases h7 : t.regs.FeatureImpl[7] <;> simp_all; done)
  -- RME with an encoding the model rejects: split the NSE bit
  all_goals (exfalso
             have bv1 : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1 := by decide
             rcases bv1
               (Sail.BitVec.extractLsb (t.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) 62 62) with
                   hb | hb <;>
             cases h7 : t.regs.FeatureImpl[7] <;> simp_all (config := {decide := true}))

-- CORE: the instruction-counter writes stay inside the footprint.
theorem restore_cntw (r : Regs) (z : BitVec 64) :
    Footprint.restore CycleAmbient r (Register.PMICNTR_EL0.set z r) = r := by footprint_frame_ext

-- CORE: restoring a (pairwise disjoint) footprint undoes a write to one of its locations.
theorem restore_copy_mem {fp : List Loc} (hp : fp.Pairwise (fun l l' =>
    UserView.LocAlg.overlap l l' = false))
    {l : Loc} (hl : l ∈ fp) (a b r : Regs) : Footprint.restore fp a (l.copy b r) = Footprint.restore
        fp a r := by
  induction fp generalizing r with
  | nil => cases hl
  | cons l' fp ih =>
    obtain ⟨hl', hp'⟩ := List.pairwise_cons.mp hp
    rw [Exception.restore_cons, Exception.restore_cons]
    rcases List.mem_cons.mp hl with rfl | hm
    · rw [UserView.LocAlg.copy_dst]
    · rw [UserView.LocAlg.copy_comm l' l (hl' l hm)]
      exact ih hp' hm _

theorem restore_ovfs (r : Regs) (y : BitVec 64) :
    Footprint.restore CycleAmbient r (Register.PMOVSSET_EL0.set y r) = r := by
  have e : Register.PMOVSSET_EL0.set y r =
      (Loc.bBitVec_64 .PMOVSSET_EL0).copy (Register.PMOVSSET_EL0.set y r) r := by rfl
  rw [e, restore_copy_mem cycleAmbient_pairwise (by decide), Exception.restore_self]

theorem restore_ovfc (r : Regs) (x : BitVec 64) :
    Footprint.restore CycleAmbient r (Register.PMOVSCLR_EL0.set x r) = r := by
  have e : Register.PMOVSCLR_EL0.set x r =
      (Loc.bBitVec_64 .PMOVSCLR_EL0).copy (Register.PMOVSCLR_EL0.set x r) r := by rfl
  rw [e, restore_copy_mem cycleAmbient_pairwise (by decide), Exception.restore_self]

theorem restore_ovf (r : Regs) (x y z : BitVec 64) :
    Footprint.restore CycleAmbient r
      (Register.PMOVSCLR_EL0.set x (Register.PMOVSSET_EL0.set y (Register.PMICNTR_EL0.set z r))) = r
          :=
  restore_trans (restore_trans (restore_cntw r z) (restore_ovfs _ y)) (restore_ovfc _ x)

set_option maxHeartbeats 4000000 in
theorem icnt_quiet (t : State) (hf : PmuFacts t.regs) (h202 : t.regs.FeatureImpl[202] = true) :
    QRE (fun _ v => QuietAt t v) (IncrementInstructionCounter 1 t) := by
  rw [icntw_spec t]
  obtain ⟨b, u, hr, hu⟩ := cnt_regs t hf h202
  have hm := cnt_mem 32 t
  replace hr : CountPMUEvents INSTRUCTION_COUNTER_ID t = .ok b u := hr
  rw [show CountPMUEvents 32 t = .ok b u from hr] at hm
  unfold memOut at hm
  have hm1 := congrArg Prod.fst hm
  have hm2 := congrArg (fun x => x.2.1) hm
  have hm3 := congrArg (fun x => x.2.2) hm
  dsimp only at hm1 hm2 hm3
  rw [hr]
  apply qre_resume
  apply qre_ok
  try dsimp only
  apply qre_ok
  repeat' with_reducible apply quietAt_ite
  all_goals
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;>
      first | exact hm1 | exact hm2 | exact hm3
            | (rw [hu]; first | with_reducible exact restore_ovf _ _ _ _
                              | with_reducible exact restore_cntw _ _
                              | with_reducible exact Exception.restore_self _ _)

/-! ## `PMUEvent` -/

set_option maxHeartbeats 4000000 in
theorem pmu_quiet (s : State) (h : Off s) (hu : UserCtx s) (ev : BitVec 16) : Quiet (PMUEvent ev) s
    () := by
  have hf := PmuFacts.of_userCtx hu
  have hi : s.regs.bank_Bool Bank_Bool.SPESampleInFlight = false := h.speIdle
  have hr := pmu_spec s ev
  simp only [hi, Bool.false_eq_true, ↓reduceIte] at hr
  refine quiet_of_qr hr (CsAuto.ArmFull.Functions.PMUEvent ev) ?_
  apply qr_of_qre_unit
  repeat' (first
    | with_reducible apply qre_resume_e
    | with_reducible apply qre_resume
    | (with_reducible apply qre_ite <;> intro hc)
    | (refine qre_loop (fun u => QuietAt s u ∧ PmuFacts u.regs) ⟨quietAt_refl s, hf⟩
         (fun i m v u hq => ?_) (fun b u hq => ?_)
       all_goals (try simp only [Membership.mem] at m)
       all_goals (try dsimp only at m)
       all_goals (try simp only [show (1:Int) > 0 from by decide, ite_true, Int.sub_zero,
                        Int.emod_one, and_true] at m))
    | (with_reducible apply qre_ok; try dsimp only))
  -- leaves: `QuietAt s s`, `QuietAt s u` (loop exit), the counter update, the instruction counter
  all_goals try exact quietAt_refl s
  all_goals try exact hq.1
  all_goals try (refine qre_mono (pmu2_quiet u ev i hq.2 (by omega) (by have := hf.cnt; omega)) ?_
                 intro _ v hv; exact qre_ok ⟨quietAt_trans hq.1 hv.1, hv.2⟩)
  all_goals try (refine qre_mono (icnt_quiet u hq.2 ?_) (fun _ v hv => quietAt_trans hq.1 hv);
                   simp_all; done)
  all_goals try (refine qre_mono (icnt_quiet s hf ?_) (fun _ v hv => hv); simp_all; done)
  -- the enabled-counter branch: accumulator loop, then the instruction counter
  all_goals
    apply qre_resume
    apply qre_resume
    refine qre_loop (fun u => QuietAt s u ∧ PmuFacts u.regs) ⟨quietAt_refl s, hf⟩
      (fun i m v u hq => ?_) (fun b u hq => ?_)
    · simp only [Membership.mem] at m
      try dsimp only at m
      try simp only [show (1:Int) > 0 from by decide, ite_true, Int.emod_one, and_true] at m
      apply qre_resume
      refine qre_mono (pmu2_quiet u ev i hq.2 (by omega) (by have := hf.cnt; omega)) ?_
      intro _ v hv
      exact qre_ok ⟨quietAt_trans hq.1 hv.1, hv.2⟩
    · apply qre_ok
      try dsimp only
      apply qre_ite
      · intro hc
        exact qre_mono (icnt_quiet u hq.2 hc.2.1) (fun _ v hv => quietAt_trans hq.1 hv)
      · intro _
        exact qre_ok hq.1

end IsaWitness.Std.Debug.Off
