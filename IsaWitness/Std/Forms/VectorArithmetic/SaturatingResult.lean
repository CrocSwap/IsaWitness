/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.LongReduce
public import IsaWitness.Std.Kit.UserView.SimdEffectsAuto
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingResult.Defs
import all IsaWitness.Std.Forms.VectorArithmetic.SaturatingResult.Defs

@[expose] public section

-- CORE: a saturating lane contributes a fixed draw trace and a sticky FPSR.QC bit.

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorArithmetic.SaturatingResult

theorem signedSat_run (w : Nat) (x : Int) (s : State) :
    SignedSatQ x w s = .ok (clip w false x) (BtiStep.bumpsState (bareSites false) s) := by
  simp only [SignedSatQ, occLabel_run, PreSail.undefined_int_at, PreSail.undefined_bool_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, bind, EStateM.bind,
    clip, BtiStep.bumpsState, bareSites, Bool.false_eq_true, ↓reduceIte, List.foldl]
  by_cases h : ((2 : Int) ^ ((w : Int) - 1) - 1) < x
  · simp [h, lowBits, GT.gt]
  · by_cases l : x < -(2 : Int) ^ ((w : Int) - 1) <;> simp [h, l, lowBits, GT.gt]

theorem unsignedSat_run (w : Nat) (x : Int) (s : State) :
    UnsignedSatQ x w s = .ok (clip w true x) (BtiStep.bumpsState (bareSites true) s) := by
  simp only [UnsignedSatQ, occLabel_run, PreSail.undefined_int_at, PreSail.undefined_bool_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, bind, EStateM.bind,
    clip, BtiStep.bumpsState, bareSites, Bool.true_eq, ↓reduceIte, List.foldl]
  by_cases h : ((2 : Int) ^ (w : Int) - 1) < x
  · simp [h, lowBits, GT.gt]
  · by_cases l : x < 0 <;> simp [h, l, lowBits, GT.gt]

theorem sat_run {w : Nat} (positive : 0 < w) (unsigned : Bool) (x : Int) (s : State) :
    SatQ x w unsigned s = .ok (clip w unsigned x) (BtiStep.bumpsState (satSites unsigned) s) := by
  have good : (0 ≤b (w -i 1)) = true := by
    apply decide_eq_true
    change 0 ≤ (w : Int) - 1
    omega
  cases unsigned <;>
    simp only [SatQ, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, good, ArmFull.assert, PreSail.assert,
      bind, EStateM.bind, Functor.map, EStateM.map, pure, EStateM.pure, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, signedSat_run, unsignedSat_run,
      Sail.BitVec.castWidth_eq, BtiStep.bumpsState, satSites, bareSites, List.cons_append,
      List.nil_append, List.foldl] <;>
    cases clip w _ x <;> rfl

theorem roundRight_run {width : Nat} (positive : 0 < width) (x : Int)
    (rounding : Bool) (s : State) :
    RShr x width rounding s = .ok (roundRight x width rounding) s := by
  have ok : ((width : Int) >b 0) = true := decide_eq_true (by exact_mod_cast positive)
  cases rounding <;>
    simp only [RShr, roundRight, ok, ArmFull.assert, PreSail.assert, bind, EStateM.bind,
      Bool.true_eq, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]

theorem mark_mark (a b : Bool) (s : State) : mark b (mark a s) = mark (a || b) s := by
  have idem (x : BitVec 64) :
      Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange x 27 27 1#1) 27 27 1#1 =
        Sail.BitVec.updateSubrange x 27 27 1#1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.getLsbD_or,
      BitVec.getLsbD_and]
    generalize (~~~(BitVec.zeroExtend 64 (BitVec.allOnes 1) <<< 27)).getLsbD i = m
    generalize ((BitVec.zeroExtend 64 (1#1)) <<< 27).getLsbD i = b
    cases m <;> cases b <;> simp
  cases a <;> cases b <;> try rfl
  simp only [mark, Bool.true_eq, ↓reduceIte, setQC, idem, Bool.true_or]

theorem mark_run_bump (sat : Bool) (site : Nat) (s : State) :
    bumpState site (mark sat s) = mark sat (bumpState site s) := by
  cases sat <;> rfl

theorem mark_run_bumps (sat : Bool) (sites : List Nat) (s : State) :
    BtiStep.bumpsState sites (mark sat s) = mark sat (BtiStep.bumpsState sites s) := by
  induction sites generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change BtiStep.bumpsState xs (bumpState x (mark sat s)) = mark sat (BtiStep.bumpsState xs (bumpState x s))
    rw [mark_run_bump, ih]

theorem bumps_append (a b : List Nat) (s : State) :
    BtiStep.bumpsState (a ++ b) s = BtiStep.bumpsState b (BtiStep.bumpsState a s) :=
  List.foldl_append

/-- A fixed trace and a sticky QC side effect for every lane of a bounded model loop. -/
theorem forIn_run {C : Type} (n : Nat) (sites : List Nat)
    (body : Int → C → SailM (ForInStep C)) (step : C → Nat → C) (saturated : Nat → Bool)
    (eqn : ∀ (i : Nat), i < n → ∀ c s, body i c s =
      .ok (.yield (step c i)) (mark (saturated i) (BtiStep.bumpsState sites s))) (seed : C) (s : State) :
    (forIn (m := SailM) (RangeFold.bounds n) seed body) s =
      .ok ((List.range' 0 n).foldl step seed)
        (mark ((List.range' 0 n).any saturated) (BtiStep.bumpsState (List.replicate n sites).flatten s)) := by
  have aux (remaining start : Nat) (range : start + remaining = n) (c : C) (t : State)
      (modular : (↑start - (RangeFold.bounds n).start) % (RangeFold.bounds n).step = 0) :
      IntRange.forIn'.loop (RangeFold.bounds n) (fun i _ b => body i b) c start modular t =
        .ok ((List.range' start remaining).foldl step c)
          (mark ((List.range' start remaining).any saturated)
            (BtiStep.bumpsState (List.replicate remaining sites).flatten t)) := by
    induction remaining generalizing start c t with
    | zero =>
      have outside : ¬ (start : Int) ∈ RangeFold.bounds n := by rw [RangeFold.mem_bounds]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right outside]
      rfl
    | succ k ih =>
      have inside : start < n := by omega
      have mem : (start : Int) ∈ RangeFold.bounds n := RangeFold.mem_bounds.mpr ⟨by omega, by omega⟩
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
      simp only [bind, EStateM.bind, eqn start inside, List.range'_succ, List.foldl_cons,
        List.any_cons, List.replicate_succ, List.flatten_cons]
      have next := ih (start + 1) (by omega) (step c start)
        (mark (saturated start) (BtiStep.bumpsState sites t)) (by simp [RangeFold.bounds])
      rw [mark_run_bumps, mark_mark, ← bumps_append] at next
      exact next
  exact aux n 0 (Nat.zero_add n) seed s (by simp [RangeFold.bounds])

structure LaneShape (w : Nat) where
  bits : Nat
  lanes : Nat
  positive : 0 < bits
  covers : lanes * bits = w
  legal : SimdReg.Width w

namespace LaneShape

def scalar (size : BitVec 2) : LaneShape (8 <<< size.toNat) where
  bits := 8 <<< size.toNat
  lanes := 1
  positive := by
    rcases Regime.bit2_cases size with rfl | rfl | rfl | rfl <;> decide
  covers := Nat.one_mul _
  legal := by
    unfold SimdReg.Width
    rcases Regime.bit2_cases size with rfl | rfl | rfl | rfl <;> decide

def vector {q : Bool} (l : Layout q) : LaneShape (dataSize q) where
  bits := l.bits
  lanes := l.lanes
  positive := l.width_pos
  covers := l.covers
  legal := dataSize_legal q

theorem inBounds {w : Nat} (g : LaneShape w) (i : Nat) (hi : i < g.lanes) :
    (i + 1) * g.bits ≤ w := by
  have h := Nat.mul_le_mul_right g.bits (Nat.succ_le_of_lt hi)
  exact Nat.le_trans h (by simp only [g.covers]; exact Nat.le_refl _)

end LaneShape

def pack {w : Nat} (g : LaneShape w) (lane : Nat → BitVec g.bits × Bool) : BitVec w × Bool :=
  let indices := List.range' 0 g.lanes
  (indices.foldl (fun acc i => insert acc i g.bits (lane i).1) 0,
    indices.any (fun i => (lane i).2))

theorem pack_project {w : Nat} (g : LaneShape w) {C : Type}
    (project : C → BitVec w) (step : C → Nat → C) (lane : Nat → BitVec g.bits × Bool)
    (agrees : ∀ b i, project (step b i) = insert (project b) i g.bits (lane i).1) (seed : C) :
    project ((List.range' 0 g.lanes).foldl step seed) = (pack g lane).1 := by
  rw [fold_project _ project step (fun acc i => insert acc i g.bits (lane i).1) agrees]
  simp only [pack, insert_aligned _ _ _ g.positive]
  exact fold_seed (fun i => (lane i).1) g.positive g.covers (project seed) 0

theorem cover (l : Loc) (h : l ∈ VectorResult.reads) : l ∈ reads :=
  List.mem_cons_of_mem _ h

theorem qc_frames : Footprint.Frames [.field .FPSR] setQC := by
  intro r
  rfl

def store {w : Nat} (dst : Fin 32) (result : BitVec w × Bool) : Prog :=
  let tail := SimdReg.writeV dst (fun _ => result.1)
  if result.2 then .setRegs (fun _ => setQC) [.field .FPSR] (fun _ => qc_frames) tail else tail

def prog {w : Nat} (sites : List Nat) (dst : Fin 32) (value : Regs → BitVec w × Bool) : Prog :=
  checkAdvSimd (BtiStep.bumps sites (.peek value (store dst)))

theorem prog_reads {w : Nat} (sites : List Nat) (dst : Fin 32)
    (value : Regs → BitVec w × Bool) (h : ReadsRegs VectorResult.reads value) :
    (prog sites dst value).Reads reads := by
  apply checkAdvSimd_reads (fun l hl => cover l (by simp [VectorResult.reads, hl]))
  apply BtiStep.bumps_reads
  refine .peek (fun a b hab => h a b (fun l hl => hab l (cover l hl))) ?_
  intro pair
  have tail : (SimdReg.writeV dst (fun _ => pair.1)).Reads reads := by
    apply SimdReg.writeV_reads
    · intro l hl; exact cover l (by simp [VectorResult.reads, hl])
    · intro l hl; exact cover l (by simp [VectorResult.reads, hl])
    · intro l hl; exact cover l (by simp [VectorResult.reads, hl])
    · exact cover _ (VectorResult.reads_z _)
    · intro _ _ _; rfl
  unfold store
  split
  · refine .setRegs (fun _ _ a b _ agree => ?_) tail
    have same : a.FPSR = b.FPSR := by
      have eq := congrArg (fun r : Regs => r.FPSR) (agree (.field .FPSR) (by simp [reads]))
      exact eq
    intro l hl
    simp only [List.mem_singleton] at hl
    subst l
    simp only [Loc.copy, setQC, same]
  · exact tail

def exec {F : Type} {n : F → Nat} (sites : F → List Nat) (dst : F → Fin 32)
    (value : (x : F) → Regs → BitVec (n x) × Bool)
    (h : ∀ x, ReadsRegs VectorResult.reads (value x)) : BtiStep.ExecSpec F where
  prog x := prog (sites x) (dst x) (value x)
  reads := reads
  prog_reads x := prog_reads (sites x) (dst x) (value x) (h x)
  bti_reads l hl := cover l (by simp [VectorResult.reads, hl])

private theorem config_mark (sat : Bool) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    ReadyBtiStep.ExecutionConfig (mark sat s).regs := by
  cases sat
  · exact cfg
  · exact ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩

theorem result_run {w : Nat} (legal : SimdReg.Width w) {model : SailM Unit} {sites : List Nat}
    {dst : Fin 32} {value : Regs → BitVec w × Bool}
    (h : ResultEquation model sites dst value) (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model s = (prog sites dst value).run s := by
  rw [h s, prog, ← checkAdvSimd_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  cases hx : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [EStateM.bind, hx]
  | ok v t =>
    cases v
    have hr := checkAdvSimd_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 hx
    let out := BtiStep.bumpsState sites t
    have ho : out.regs = t.regs := BtiStep.bumpsState_regs _ _
    have cfg : ReadyBtiStep.ExecutionConfig out.regs := by rwa [ho, hr]
    have hv := SimdReg.writeV_run dst legal (fun _ => (value t.regs).1)
      (mark (value t.regs).2 out) (config_mark _ _ cfg)
    simp only [EStateM.bind, hx, BtiStep.run_bumps, Prog.run_peek, BtiStep.bumpsState_regs]
    change V_set dst.val w (value t.regs).1 (mark (value t.regs).2 out) = (store dst (value t.regs)).run out
    unfold store
    by_cases hh : (value t.regs).2 = true
    · rw [ite_eq_left hh, Prog.run_setRegs]
      rw [show mark (value t.regs).2 out = {out with regs := setQC out.regs} by simp [mark, hh]] at hv ⊢
      exact hv
    · rw [ite_eq_right hh]
      rw [show mark (value t.regs).2 out = out by simp [mark, hh]] at hv ⊢
      exact hv

def guardedExec {F : Type} {G : F → Type} {n : F → Nat} (geometry : (x : F) → Option (G x))
    (dst : F → Fin 32) (sites : (x : F) → G x → List Nat)
    (value : (x : F) → G x → Regs → BitVec (n x) × Bool)
    (h : ∀ x g, ReadsRegs VectorResult.reads (value x g)) : BtiStep.ExecSpec F where
  prog x := match geometry x with
    | none => .raise (fun _ => .Error_Undefined ())
    | some g => prog (sites x g) (dst x) (value x g)
  reads := reads
  prog_reads x := by
    cases eq : geometry x with
    | none => simp only [eq]; exact .raise (fun _ _ _ => rfl)
    | some g => simp only [eq]; exact prog_reads (sites x g) (dst x) (value x g) (h x g)
  bti_reads l hl := cover l (by simp [VectorResult.reads, hl])

end IsaWitness.Std.Forms.VectorArithmetic.SaturatingResult
