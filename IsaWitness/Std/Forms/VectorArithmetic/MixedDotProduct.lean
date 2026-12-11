/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.DotProduct
public import IsaWitness.Std.Forms.VectorArithmetic.MixedDotProduct.Defs
import all IsaWitness.Std.Forms.VectorArithmetic.MixedDotProduct.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute

namespace IsaWitness.Std.Forms.VectorArithmetic.MixedDotProduct
set_option autoImplicit false
set_option maxRecDepth 1024

private theorem Source.legal (src : Source) (wide : Bool) : Width (src.width wide) := by
  cases src
  · exact dataSize_legal wide
  · exact dataSize_legal true

private theorem lanes_cover (wide : Bool) : DotProduct.lanes wide * 32 = dataSize wide := by
  cases wide <;> decide

private noncomputable def byteBody {w v : Nat} (src : Source) (a : BitVec w) (b : BitVec v)
    (e k : Int) (acc : BitVec 32) : SailM (ForInStep (BitVec 32)) := do
  let out ← match src with
    | .uniform => do
      let x ← Elem_read a (4 * e + k) 8
      let xv : Int := x.toNat
      let y ← Elem_read b (4 * e + k) 8
      let yv : Int := y.toInt
      pure (BitVec.addInt acc (xv * yv))
    | .indexed unsignedA group => do
      let x ← Elem_read a (4 * e + k) 8
      let xv ← asl_Int x unsignedA
      let y ← Elem_read b (4 * (group.val : Int) + k) 8
      let yv ← asl_Int y (!unsignedA)
      pure (BitVec.addInt acc (xv * yv))
  pure (.yield out)

private theorem byteBody_run {w v : Nat} (src : Source) (a : BitVec w) (b : BitVec v)
    (e : Nat) (ha : (e + 1) * 32 ≤ w) (hb : (src.group e + 1) * 32 ≤ v)
    (k : Nat) (hk : k < 4) (acc : BitVec 32) (s : State) :
    byteBody src a b e k acc s =
      .ok (.yield (BitVec.addInt acc
        (extendedLane src.unsignedA (element a (4 * e + k) 8) *
          extendedLane (!src.unsignedA) (element b (4 * src.group e + k) 8)))) s := by
  have ra := element_run a (4 * e + k) 8 (by omega) s
  have rb := element_run b (4 * src.group e + k) 8 (by omega) s
  have eqA : 4 * (e : Int) + k = ((4 * e + k : Nat) : Int) := Int.ofNat_add_ofNat (4 * e) k
  have eqB : 4 * (src.group e : Int) + k = ((4 * src.group e + k : Nat) : Int) :=
    Int.ofNat_add_ofNat (4 * src.group e) k
  cases src <;>
    simp only [Source.group] at rb eqB ⊢
  · simp only [byteBody, eqA, bind, EStateM.bind, ra, rb, Source.unsignedA,
      extendedLane, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
  · simp only [byteBody, eqA, eqB, bind, EStateM.bind, ra, rb, Source.unsignedA,
      extendedLane_run (by decide : 0 < 8), pure, EStateM.pure]

private noncomputable def byteLoop {w v : Nat} (src : Source) (a : BitVec w) (b : BitVec v)
    (e : Int) (acc : BitVec 32) : SailM (BitVec 32) :=
  EStateM.bind (forIn (m := SailM) (RangeFold.bounds 4) acc (byteBody src a b e)) pure

private theorem byteLoop_run {w v : Nat} (src : Source) (a : BitVec w) (b : BitVec v)
    (e : Nat) (ha : (e + 1) * 32 ≤ w) (hb : (src.group e + 1) * 32 ≤ v)
    (acc : BitVec 32) (s : State) :
    byteLoop src a b e acc s = .ok (lane src a b e acc) s := by
  simp only [byteLoop, EStateM.bind, RangeFold.run _ _ _ (byteBody_run src a b e ha hb),
    lane, pure, EStateM.pure]

private noncomputable def laneBody (src : Source) (wide : Bool)
    (a c : BitVec (dataSize wide)) (b : BitVec (src.width wide))
    (e : Int) (seed : BitVec (dataSize wide)) : SailM (ForInStep (BitVec (dataSize wide))) := do
  let out ← do
    let res ← Elem_read c e 32
    let res ← byteLoop src a b e res
    Elem_set seed e 32 res
  pure (.yield out)

private theorem laneBody_run (src : Source) (wide : Bool)
    (a c : BitVec (dataSize wide)) (b : BitVec (src.width wide))
    (e : Nat) (inside : e < DotProduct.lanes wide) (seed : BitVec (dataSize wide)) (s : State) :
    laneBody src wide a c b e seed s = .ok (.yield (insert seed e 32 (laneValue src wide a c b e))) s := by
  have fits : (e + 1) * 32 ≤ dataSize wide := by have := lanes_cover wide; omega
  have groupFits : (src.group e + 1) * 32 ≤ src.width wide := by
    cases src with
    | uniform => exact fits
    | indexed _ g =>
      change (g.val + 1) * 32 ≤ 128
      have := g.isLt
      omega
  simp only [laneBody, laneValue, bind, EStateM.bind, element_run c e 32 fits,
    byteLoop_run src a b e fits groupFits, insert_run seed e 32 _ fits, pure, EStateM.pure]

private noncomputable def laneLoop (src : Source) (wide : Bool)
    (a c : BitVec (dataSize wide)) (b : BitVec (src.width wide))
    (seed : BitVec (dataSize wide)) : SailM (BitVec (dataSize wide)) :=
  EStateM.bind (forIn (m := SailM) (RangeFold.bounds (DotProduct.lanes wide)) seed
    (laneBody src wide a c b)) pure

private theorem laneLoop_run (src : Source) (wide : Bool)
    (a c : BitVec (dataSize wide)) (b : BitVec (src.width wide))
    (seed : BitVec (dataSize wide)) (s : State) :
    laneLoop src wide a c b seed s = .ok (result src wide a c b) s := by
  simp only [laneLoop, EStateM.bind, RangeFold.run _ _ _ (laneBody_run src wide a c b),
    pure, EStateM.pure, result, insert_aligned _ _ _ (by decide : 0 < 32)]
  exact congrArg (fun x => EStateM.Result.ok x s)
    (fold_seed (laneValue src wide a c b) (by decide : 0 < 32) (lanes_cover wide) seed 0)

theorem value_reads (src : Source) (wide : Bool) (d n m : Fin 32) :
    ReadsRegs VectorResult.reads (value src wide d n m) := by
  intro r other agree
  have hd := agree_Z agree d (VectorResult.reads_z d)
  have hn := agree_Z agree n (VectorResult.reads_z n)
  have hm := agree_Z agree m (VectorResult.reads_z m)
  simp [value, readV, hd, hn, hm]

private noncomputable def readSource (src : Source) (wide : Bool) (m : Fin 32) :
    SailM (BitVec (src.width wide)) :=
  match src with
  | .uniform => Sail.BitVec.castWidth <$> V_read m.val (dataSize wide)
  | .indexed _ _ => V_read m.val 128

private noncomputable def phases (src : Source) (wide : Bool) (d n m : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← Sail.BitVec.castWidth <$> V_read n.val (dataSize wide)
  let b ← readSource src wide m
  let c ← Sail.BitVec.castWidth <$> V_read d.val (dataSize wide)
  let seed ← Sail.BitVec.castWidth <$> undefined_bitvector_at (← occLabel src.site)
    (Sail.Int.toNatChecked (dataSize wide : Int))
  let out ← laneLoop src wide a c b seed
  V_set d.val (dataSize wide) (Sail.BitVec.castWidth out)

private noncomputable def uniformLoop (w elements : Nat) (operand1 operand2 operand3 result : BitVec w) : SailM (BitVec w) := (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Nat := (Sail.Int.toNatChecked ((elements -i 1)))
    (do
      let mut loop_vars := result
      for e in [loop_e_lower:loop_e_upper:1]i do
        let result := loop_vars
        loop_vars ← do
          let res ← (( do (Elem_read operand3 e 32) ) : SailM (BitVec 32) )
          let res ← (( do
            let loop_b_lower : Nat := 0
            let loop_b_upper : Nat := 3
            (do
              let mut loop_vars_1 := res
              for b in [loop_b_lower:loop_b_upper:1]i do
                let res := loop_vars_1
                loop_vars_1 ← do
                  let w__0 ← (( do (Elem_read operand1 ((4 *i e) +i b) 8) ) : SailM (BitVec 8) )
                  let element1 : Int := (BitVec.toNat w__0)
                  let w__1 ← (( do (Elem_read operand2 ((4 *i e) +i b) 8) ) : SailM (BitVec 8) )
                  let element2 : Int := (BitVec.toInt w__1)
                  let res : (BitVec 32) := (BitVec.addInt res (element1 *i element2))
                  (pure (res))
              (pure loop_vars_1)) ) : SailM (BitVec 32) )
          (Elem_set result e 32 res)
      (pure loop_vars)) ) : SailM (BitVec w))

private noncomputable def indexedLoop (w elements i : Nat) (op1_unsigned op2_unsigned : Bool) (operand1 : BitVec w)
    (operand2 : BitVec 128) (operand3 result : BitVec w) : SailM (BitVec w) := (( do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Nat := (Sail.Int.toNatChecked ((elements -i 1)))
    (do
      let mut loop_vars := result
      for e in [loop_e_lower:loop_e_upper:1]i do
        let result := loop_vars
        loop_vars ← do
          let res ← (( do (Elem_read operand3 e 32) ) : SailM (BitVec 32) )
          let res ← (( do
            let loop_b_lower : Nat := 0
            let loop_b_upper : Nat := 3
            (do
              let mut loop_vars_1 := res
              for b in [loop_b_lower:loop_b_upper:1]i do
                let res := loop_vars_1
                loop_vars_1 ← do
                  let w__0 ← (( do (Elem_read operand1 ((4 *i e) +i b) 8) ) : SailM (BitVec 8) )
                  let element1 ← (( do (asl_Int w__0 op1_unsigned) ) : SailM Int )
                  let w__1 ← (( do (Elem_read operand2 ((4 *i i) +i b) 8) ) : SailM (BitVec 8) )
                  let element2 ← (( do (asl_Int w__1 op2_unsigned) ) : SailM Int )
                  let res : (BitVec 32) := (BitVec.addInt res (element1 *i element2))
                  (pure (res))
              (pure loop_vars_1)) ) : SailM (BitVec 32) )
          (Elem_set result e 32 res)
      (pure loop_vars)) ) : SailM (BitVec w))

private theorem uniformLoop_eq (wide : Bool) (a b c seed : BitVec (dataSize wide)) :
    uniformLoop (dataSize wide) (DotProduct.lanes wide) a b c seed =
      laneLoop .uniform wide a c b seed := by
  cases wide <;> unfold uniformLoop laneLoop laneBody byteLoop byteBody RangeFold.bounds <;> rfl

private theorem indexedLoop_eq (wide unsignedA : Bool) (g : Fin 4)
    (a c seed : BitVec (dataSize wide)) (b : BitVec 128) :
    indexedLoop (dataSize wide) (DotProduct.lanes wide) g.val unsignedA (!unsignedA) a b c seed =
      laneLoop (.indexed unsignedA g) wide a c b seed := by
  cases wide <;> unfold indexedLoop laneLoop laneBody byteLoop byteBody RangeFold.bounds <;> rfl

private theorem model_eq (src : Source) (wide : Bool) (d n m : Fin 32) :
    model src wide d n m = phases src wide d n m := by
  cases src with
  | uniform =>
    let w := dataSize wide
    change (do
      CheckFPAdvSIMDEnabled64 ()
      let a ← Sail.BitVec.castWidth <$> V_read n.val w
      let b ← Sail.BitVec.castWidth <$> V_read m.val w
      let c ← Sail.BitVec.castWidth <$> V_read d.val w
      let seed ← Sail.BitVec.castWidth <$> undefined_bitvector_at (← occLabel 5028)
        (Sail.Int.toNatChecked (w : Int))
      let out ← uniformLoop w (DotProduct.lanes wide) a b c seed
      V_set d.val w (Sail.BitVec.castWidth out) : SailM Unit) = _
    simp only [uniformLoop_eq, phases, readSource, Source.site, w] <;> rfl
  | indexed unsignedA group =>
    let w := dataSize wide
    change (do
      CheckFPAdvSIMDEnabled64 ()
      let a ← Sail.BitVec.castWidth <$> V_read n.val w
      let b ← V_read m.val 128
      let c ← Sail.BitVec.castWidth <$> V_read d.val w
      let seed ← Sail.BitVec.castWidth <$> undefined_bitvector_at (← occLabel 5012)
        (Sail.Int.toNatChecked (w : Int))
      let out ← indexedLoop w (DotProduct.lanes wide) group.val unsignedA (!unsignedA) a b c seed
      V_set d.val w (Sail.BitVec.castWidth out) : SailM Unit) = _
    simp only [indexedLoop_eq, phases, readSource, Source.site, w] <;> rfl

theorem model_run (src : Source) (wide : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (model src wide d n m) [src.site] d (value src wide d n m) := by
  intro s
  rw [model_eq]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [phases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok op t =>
    have read (reg : Fin 32) := readV_run reg _ (dataSize_legal wide) t
    have read128 := readV_run m 128 (dataSize_legal true) t
    cases src <;>
      simp only [phases, readSource, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
        Functor.map, EStateM.map, read, read128, Sail.BitVec.castWidth_eq, Source.site,
        occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
        MonadStateOf.get, EStateM.get, pure, EStateM.pure, BtiStep.bumpsState,
        List.foldl, value, Source.width] <;>
      rw [laneLoop_run]

end IsaWitness.Std.Forms.VectorArithmetic.MixedDotProduct
