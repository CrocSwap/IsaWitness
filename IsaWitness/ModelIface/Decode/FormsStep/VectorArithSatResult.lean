/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore

/-! # Shared `SaturatingResult` helpers for `FormsStep.VectorArithSat*` (D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatResult

def extendedLane {n : Nat} (unsigned : Bool) (x : BitVec n) : Int :=
  if unsigned then x.toNat else x.toInt

theorem extendedLane_run {n : Nat} (pos : 0 < n) (unsigned : Bool) (x : BitVec n) (s : State) :
    asl_Int x unsigned s = .ok (extendedLane unsigned x) s := by
  cases unsigned <;>
    simp [asl_Int, extendedLane, bind, EStateM.bind, pure, EStateM.pure, ArmFull.assert,
      PreSail.assert, Sail.BitVec.length, pos] <;> rfl

def clip (w : Nat) (unsigned : Bool) (x : Int) : BitVec w × Bool :=
  let limit : Int := (2 : Int) ^ (if unsigned then (w : Int) else (w : Int) - 1)
  let lower := if unsigned then 0 else -limit
  let upper := limit - 1
  if upper < x then (lowBits w upper, true)
  else if x < lower then (lowBits w lower, true)
  else (lowBits w x, false)

def bareSites (unsigned : Bool) : List Nat :=
  if unsigned then [823, 824] else [821, 822]

def satSites (unsigned : Bool) : List Nat := [825, 826] ++ bareSites unsigned

def roundRight (x : Int) (width : Nat) (rounding : Bool) : Int :=
  let adjusted :=
    if rounding then x + Int.shiftl 1 (Sail.Int.toNatChecked ((width : Int) - 1)) else x
  Int.shiftr adjusted (Sail.Int.toNatChecked (width : Int))

def setQC (r : Regs) : Regs :=
  { r with FPSR := Sail.BitVec.updateSubrange r.FPSR 27 27 1#1 }

def mark (sat : Bool) (s : State) : State :=
  if sat then { s with regs := setQC s.regs } else s

def SatResultEquation {w : Nat} (model : SailM Unit) (sites : List Nat) (dst : Fin 32)
    (value : Regs → BitVec w × Bool) : Prop :=
  ∀ s : State, model s =
    match AArch64_CheckFPAdvSIMDEnabled () s with
    | .ok _ t =>
      let result := value t.regs
      V_set dst.val w result.1 (mark result.2 (BtiStep.bumpsState sites t))
    | .error e t => .error e t

theorem signedSat_run (w : Nat) (x : Int) (s : State) :
    SignedSatQ x w s = .ok (clip w false x) (BtiStep.bumpsState (bareSites false) s) := by
  simp only [SignedSatQ, occLabel_run, PreSail.undefined_int_at, PreSail.undefined_bool_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, bind,
    EStateM.bind, clip, BtiStep.bumpsState, bareSites, Bool.false_eq_true, ↓reduceIte, List.foldl]
  by_cases h : ((2 : Int) ^ ((w : Int) - 1) - 1) < x
  · simp [h, lowBits, GT.gt]
  · by_cases l : x < -(2 : Int) ^ ((w : Int) - 1) <;> simp [h, l, lowBits, GT.gt]

theorem unsignedSat_run (w : Nat) (x : Int) (s : State) :
    UnsignedSatQ x w s = .ok (clip w true x) (BtiStep.bumpsState (bareSites true) s) := by
  simp only [UnsignedSatQ, occLabel_run, PreSail.undefined_int_at, PreSail.undefined_bool_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, bind,
    EStateM.bind, clip, BtiStep.bumpsState, bareSites, Bool.true_eq, ↓reduceIte, List.foldl]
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
    simp only [SatQ, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, good, ArmFull.assert,
      PreSail.assert, bind, EStateM.bind, Functor.map, EStateM.map, pure, EStateM.pure,
      occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_bool_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, signedSat_run, unsignedSat_run,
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
    change BtiStep.bumpsState xs (bumpState x (mark sat s)) =
      mark sat (BtiStep.bumpsState xs (bumpState x s))
    rw [mark_run_bump, ih]

theorem bumps_append (a b : List Nat) (s : State) :
    BtiStep.bumpsState (a ++ b) s = BtiStep.bumpsState b (BtiStep.bumpsState a s) :=
  List.foldl_append

theorem satForIn_run [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    {C : Type} (n : Nat) (sites : List Nat)
    (body : Int → C → SailM (ForInStep C)) (step : C → Nat → C) (saturated : Nat → Bool)
    (eqn : ∀ (i : Nat), i < n → ∀ c s, body i c s =
      .ok (.yield (step c i)) (mark (saturated i) (BtiStep.bumpsState sites s)))
    (seed : C) (s : State) :
    (forIn (m := SailM) (RangeFold.bounds n) seed body) s =
      .ok ((List.range' 0 n).foldl step seed)
        (mark ((List.range' 0 n).any saturated)
          (BtiStep.bumpsState (List.replicate n sites).flatten s)) := by
  have aux (remaining start : Nat) (range : start + remaining = n) (c : C) (t : State)
      (modular : (↑start - (RangeFold.bounds n).start) % (RangeFold.bounds n).step = 0) :
      IntRange.forIn'.loop (RangeFold.bounds n) (fun i _ b => body i b) c start modular t =
        .ok ((List.range' start remaining).foldl step c)
          (mark ((List.range' start remaining).any saturated)
            (BtiStep.bumpsState (List.replicate remaining sites).flatten t)) := by
    induction remaining generalizing start c t with
    | zero =>
      have outside : ¬ (start : Int) ∈ RangeFold.bounds n := by
        rw [hRF.mem_bounds]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right outside]
      rfl
    | succ k ih =>
      have inside : start < n := by omega
      have mem : (start : Int) ∈ RangeFold.bounds n :=
        hRF.mem_bounds.mpr ⟨by omega, by omega⟩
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

theorem bit1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have h : x.toNat < 2 := x.isLt
  rcases (by omega : x.toNat = 0 ∨ x.toNat = 1) with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

theorem bit2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have h : x.toNat < 4 := x.isLt
  rcases (by omega : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3) with h | h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
  · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))

namespace LaneShape

def scalar (size : BitVec 2) : LaneShape (8 <<< size.toNat) where
  bits := 8 <<< size.toNat
  lanes := 1
  positive := by rcases bit2_cases size with rfl | rfl | rfl | rfl <;> decide
  covers := Nat.one_mul _
  legal := by
    unfold SimdReg.Width
    rcases bit2_cases size with rfl | rfl | rfl | rfl <;> decide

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

theorem pack_project [IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (g : LaneShape w) {C : Type}
    (project : C → BitVec w) (step : C → Nat → C) (lane : Nat → BitVec g.bits × Bool)
    (agrees : ∀ b i, project (step b i) = insert (project b) i g.bits (lane i).1) (seed : C) :
    project ((List.range' 0 g.lanes).foldl step seed) = (pack g lane).1 := by
  rw [fold_project _ project step (fun acc i => insert acc i g.bits (lane i).1) agrees]
  simp only [pack, insert_aligned _ _ _ g.positive]
  exact fold_seed (fun i => (lane i).1) g.positive g.covers (project seed) 0

def satStore {w : Nat} (dst : Fin 32) (result : BitVec w × Bool) : Prog :=
  let tail := SimdReg.writeV dst (fun _ => result.1)
  if result.2 then .setRegs (fun _ => setQC) [.field .FPSR] tail else tail

def satProg {w : Nat} (sites : List Nat) (dst : Fin 32)
    (value : Regs → BitVec w × Bool) : Prog :=
  checkAdvSimd (BtiStep.bumps sites (.peek value (satStore dst)))

private theorem config_mark (sat : Bool) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    ReadyBtiStep.ExecutionConfig (mark sat s).regs := by
  cases sat
  · exact cfg
  · exact ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩

theorem bumpsState_regs (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).regs = s.regs := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private def Preserves (p : Prog) : Prop :=
  ∀ s t, p.run s = .ok () t → t.regs = s.regs

private theorem testRegs_preserves (c : Regs → Bool) {y n : Prog}
    (hy : Preserves y) (hn : Preserves n) : Preserves (testRegs c y n) := by
  intro s t h
  simp only [testRegs, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get] at h
  split at h
  · exact hy s t h
  · exact hn s t h

private theorem askEL2_preserves [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    {k : Bool → Prog} (hk : ∀ b, Preserves (k b)) : Preserves (askEL2 k) := by
  intro s t h
  rw [hSA.askEL2_run] at h
  exact (hk _ _ _ h).trans (bumpsState_regs _ _)

private theorem askHost_preserves [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    {k : Bool → Prog} (hk : ∀ b, Preserves (k b)) : Preserves (askHost k) := by
  intro s t h
  rw [hSA.askHost_run] at h
  exact (hk _ _ _ h).trans (bumpsState_regs _ _)

private theorem enterStreamingTrap_preserves
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    (el : BitVec 2) : Preserves (enterStreamingTrap el) := by
  intro s t h
  simp only [enterStreamingTrap, Prog.run, bind, EStateM.bind, PreSail.occLabel,
    modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, get, getThe, MonadStateOf.get,
        EStateM.get, Call.run, Exc.run] at h
  split at h
  · split at h
    · split at h
      · obtain ⟨e, u, he⟩ := (hAE.ae_take el _ _ _).err _
        rw [he] at h; cases h
      · cases h
    · cases h
  · cases h

private theorem checkAdvSimd_regs
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    (s t : State) (h0 : s.regs.PSTATE.EL = EL0) (h32 : IsaWitness.Std.Regime.noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (h : AArch64_CheckFPAdvSIMDEnabled () s = .ok () t) : t.regs = s.regs := by
  have h1 := hSA.checkAdvSimd_run .done s h0 h32 h64
  have hrun : (checkAdvSimd .done).run s = .ok () t := by
    rw [← h1]; simp [EStateM.bind, h, Prog.run, pure, EStateM.pure]
  unfold checkAdvSimd at hrun
  rw [← hSA.checkFpen_run _ s h0 h32 h64] at hrun
  cases hf : AArch64_CheckFPEnabled () s with
  | error e u => simp [EStateM.bind, hf] at hrun
  | ok v u =>
    cases v
    simp only [EStateM.bind, hf] at hrun
    have hu := hSA.checkFPEnabled_regs s u h0 h32 h64 hf
    have hdone : Preserves .done := fun _ _ h => by cases h; rfl
    have htrap : Preserves streamingTrap :=
      askEL2_preserves fun b => by
        cases b
        · exact enterStreamingTrap_preserves EL1
        · exact testRegs_preserves _
            (enterStreamingTrap_preserves EL2) (enterStreamingTrap_preserves EL1)
    have hfull : Preserves (askFullA64 fun full => if full then .done else streamingTrap) := by
      unfold askFullA64
      have hc3 : Preserves (testRegs (fun r => !hasEL3 r || fullA64El3 r) .done streamingTrap) :=
        testRegs_preserves _ hdone htrap
      have hc2 : Preserves (askEL2 fun en =>
          if en then testRegs fullA64El2
            (testRegs (fun r => !hasEL3 r || fullA64El3 r) .done streamingTrap) streamingTrap
          else testRegs (fun r => !hasEL3 r || fullA64El3 r) .done streamingTrap) :=
        askEL2_preserves fun b => by
          cases b
          · exact hc3
          · exact testRegs_preserves _ hc3 htrap
      exact testRegs_preserves _
        (askHost_preserves fun b => by cases b with | false =>
           exact testRegs_preserves _ hc2 htrap | true => exact hc2)
        htrap
    have hcs : Preserves (checkStreaming .done) := testRegs_preserves _ hfull hdone
    exact (hcs u t hrun).trans hu

theorem satResult_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hSVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    {w : Nat} (legal : SimdReg.Width w) {model : SailM Unit} {sites : List Nat}
    {dst : Fin 32} {value : Regs → BitVec w × Bool}
    (h : SatResultEquation model sites dst value) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model s = (satProg sites dst value).run s := by
  rw [h s, satProg, ← hSA.checkAdvSimd_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  cases hx : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [EStateM.bind, hx]
  | ok v t =>
    cases v
    have hr := checkAdvSimd_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 hx
    let out := BtiStep.bumpsState sites t
    have ho : out.regs = t.regs := bumpsState_regs _ _
    have cfg : ReadyBtiStep.ExecutionConfig out.regs := by rwa [ho, hr]
    have hv := hSVS.writeV_run dst legal (fun _ => (value t.regs).1)
      (mark (value t.regs).2 out) (config_mark _ _ cfg)
    simp only [EStateM.bind, hx, bumps_run, Prog.run, bind, EStateM.bind, get, getThe,
      MonadStateOf.get, EStateM.get, bumpsState_regs]
    change V_set dst.val w (value t.regs).1 (mark (value t.regs).2 out) =
      (satStore dst (value t.regs)).run out
    unfold satStore
    by_cases hh : (value t.regs).2 = true
    · rw [ite_eq_left hh]
      rw [show mark (value t.regs).2 out = { out with regs := setQC out.regs } by
        simp [mark, hh]] at hv ⊢
      simpa only [Prog.run, bind, EStateM.bind, modify, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet, get, getThe, MonadStateOf.get, EStateM.get, set, MonadStateOf.set,
        EStateM.set] using hv
    · rw [ite_eq_right hh]
      rw [show mark (value t.regs).2 out = out by simp [mark, hh]] at hv ⊢
      exact hv

theorem satResultStep
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hSVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    {real : Type} [Sail.SailReal real]
    {form : Form} {word : BitVec 32} {pc : Int} {s : State}
    {preSites sites : List Nat} {w : Nat} {dst : Fin 32}
    {value : Regs → BitVec w × Bool} {m : SailM Unit} {bti : Bool}
    (ready : UserReady form s) (hbti : featureAt s.regs .FEAT_BTI = bti)
    (hwidth : SimdReg.Width w)
    (hdec : (__DecodeA64 (real := real) pc word : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => m)
        (BtiStep.bumpsState preSites { s with regs := Register.SEE.set form.seeIndex s.regs }))
    (heq : SatResultEquation m sites dst value) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set form.seeIndex r) [.bInt .SEE]
        (BtiStep.bumps preSites (EodCases.eodW bti (satProg sites dst value)))).run s :=
  eodStep ready hbti hdec
    (satResult_run hwidth heq _ (hRdy.preparedConfig ready form.seeIndex preSites))

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatResult
