/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.SimdSegments
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorLanes.Defs

/-!
# Shared SIMD/FP step helpers for `ModelIface.Decode.FormsStep` (D934)

Combines `SimdSegments.decodeCertified` / `decodeCertifiedWith` with `EodCases.Facts`,
`ReadyBtiStep.Facts`, and `VectorResult.Facts` so SIMD/FP family step modules need no
per-form binding files or boilerplate.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments
set_option autoImplicit false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdKit

/-- `PreSail.occLabel site` evaluates to `nextLabel site s` and `bumpState site s`. -/
theorem occLabel_run (site : Nat) (s : State) :
    (PreSail.occLabel site : SailM ChoiceLabel) s = .ok (nextLabel site s) (bumpState site s) := rfl

/-- Reading a SIMD register `V_read` evaluates to `SimdReg.readV`. -/
theorem readV_run (i : Fin 32) (n : Nat) (hn : SimdReg.Width n) (s : State) :
    V_read i.val n s = .ok (SimdReg.readV i n s.regs) s := by
  have hi : (i.val : Int) ≤ 31 := by omega
  unfold SimdReg.Width at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    simp [V_read, SimdReg.readV, ArmFull.assert, PreSail.assert, hi, bind, EStateM.bind, pure,
      EStateM.pure, PreSail.readReg_apply, Sail.Int.toNatChecked, Int.toNatChecked, i.isLt]

/-- `Elem_read` evaluates to `VectorLanes.element`. -/
theorem element_run {w : Nat} (x : BitVec w) (lane size : Nat) (h : (lane + 1) * size ≤ w)
    (s : State) :
    Elem_read x lane size s = .ok (VectorLanes.element x lane size) s := by
  have sizeBound : ((lane : Int) + 1) * size ≤ w := by exact_mod_cast h
  simp [Elem_read, VectorLanes.element, Sail.BitVec.length, sizeBound, ArmFull.assert,
    PreSail.assert, bind, EStateM.bind, pure, EStateM.pure]

/-- `Elem_set` evaluates to `VectorLanes.insert`. -/
theorem insert_run {w : Nat} (x : BitVec w) (lane size : Nat) (value : BitVec size)
    (h : (lane + 1) * size ≤ w) (s : State) :
    Elem_set x lane size value s = .ok (VectorLanes.insert x lane size value) s := by
  have nonneg : 0 ≤ (lane : Int) := by omega
  have sizeBound : ((lane : Int) + 1) * size ≤ w := by exact_mod_cast h
  simp [Elem_set, VectorLanes.insert, Sail.BitVec.length, nonneg, sizeBound, ArmFull.assert,
    PreSail.assert, bind, EStateM.bind, pure, EStateM.pure, Sail.BitVec.castWidth_eq]

/-- Unindexed `RangeFold.run` derived from `RangeFold.Facts.runIndexed`. -/
theorem rangeFold_run [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    {β : Type} (n : Nat) (body : Int → β → SailM (ForInStep β)) (step : Nat → β → β)
    (init : β) (s : State)
    (ok : ∀ (i : Nat), i < n → ∀ a, body i a s = .ok (.yield (step i a)) s) :
    (forIn (m := SailM) (RangeFold.bounds n) init body) s =
      .ok ((List.range' 0 n).foldl (fun a i => step i a) init) s :=
  hRF.runIndexed n body (fun a i => step i a) (fun _ a => a) init s ok

/-- `BtiStep.bumps` runs by folding `bumpState` over the site list. -/
theorem bumps_run (ks : List Nat) (p : Prog) (s : State) :
    (BtiStep.bumps ks p).run s = p.run (BtiStep.bumpsState ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih =>
    change (PreSail.occLabel k >>= fun _ => (BtiStep.bumps ks p).run) s =
      p.run (BtiStep.bumpsState ks (bumpState k s))
    rw [← ih]
    rfl

/-- Setting `SEE` and bumping sites preserves all register fields other than `SEE`. -/
private theorem bumpsState_regs (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).regs = s.regs := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih =>
    change (BtiStep.bumpsState ks (bumpState k s)).regs = s.regs
    rw [ih]
    rfl

/-- Lift a decode-to-`__ArmCertEndOfDecode` equation plus a body `Prog.run` equation to a full
`__DecodeA64 = Prog.run` step equation for `BtiStep.caseB` / `FieldReadyBtiStep` programs. -/
theorem eodStep [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    {real : Type} [Sail.SailReal real]
    {form : Form} {word : BitVec 32} {pc : Int} {s : State}
    {preSites : List Nat} {m : SailM Unit} {k : Prog} {bti : Bool}
    (ready : UserReady form s) (hbti : featureAt s.regs .FEAT_BTI = bti)
    (hdec : (__DecodeA64 (real := real) pc word : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => m)
        (BtiStep.bumpsState preSites { s with regs := Register.SEE.set form.seeIndex s.regs }))
    (hm : m (BtiStep.bumpsState preSites
      { s with regs := Register.SEE.set form.seeIndex s.regs }) =
      k.run (BtiStep.bumpsState preSites
        { s with regs := Register.SEE.set form.seeIndex s.regs })) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set form.seeIndex r) [.bInt .SEE]
        (BtiStep.bumps preSites (EodCases.eodW bti k))).run s := by
  rw [hdec]
  have hregs :
      (BtiStep.bumpsState preSites
        { s with regs := Register.SEE.set form.seeIndex s.regs }).regs =
        Register.SEE.set form.seeIndex s.regs := bumpsState_regs preSites _
  have hnrw :
      (BtiStep.bumpsState preSites
        { s with regs := Register.SEE.set form.seeIndex s.regs }).regs.PSTATE.nRW = 0#1 := by
    rw [hregs]; exact ready.aarch64
  have haa64 :
      featureAt (BtiStep.bumpsState preSites
        { s with regs := Register.SEE.set form.seeIndex s.regs }).regs .FEAT_AA64EL0 = true := by
    rw [hregs]; exact ready.aa64el0
  have hb :
      featureAt (BtiStep.bumpsState preSites
        { s with regs := Register.SEE.set form.seeIndex s.regs }).regs .FEAT_BTI = bti := by
    rw [hregs]; exact hbti
  rw [hEod.eod_bind bti m k _ hb hnrw haa64 hm, ← bumps_run]
  rfl

/-- Specialize `eodStep` for any `VectorResult` SIMD form. -/
theorem vectorResultStep
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    {real : Type} [Sail.SailReal real]
    {form : Form} {word : BitVec 32} {pc : Int} {s : State}
    {preSites sites : List Nat} {n : Nat} {dst : Fin 32} {value : Regs → BitVec n}
    {m : SailM Unit} {bti : Bool}
    (ready : UserReady form s) (hbti : featureAt s.regs .FEAT_BTI = bti)
    (hwidth : SimdReg.Width n)
    (hdec : (__DecodeA64 (real := real) pc word : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => m)
        (BtiStep.bumpsState preSites { s with regs := Register.SEE.set form.seeIndex s.regs }))
    (heq : VectorResult.ResultEquation m sites dst value) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set form.seeIndex r) [.bInt .SEE]
        (BtiStep.bumps preSites
          (EodCases.eodW bti (VectorResult.prog sites dst value)))).run s :=
  eodStep ready hbti hdec
    (hVR.result_run hwidth heq _ (hRdy.preparedConfig ready form.seeIndex preSites))

/-- Plain SIMD certified decode (no excluded guards), taking `UserReady form s` directly. -/
theorem simdDecodePlain {real : Type} [Sail.SailReal real]
    {form : Form} (pc : Int) {word : BitVec 32} (s : State)
    (index : Nat) (inside : index < (blocks (real := real) pc word).length)
    (arm : Arm) (pinned : word &&& form.mask = form.value)
    (hInc : form.mask &&& topMask = topMask) (hSel : form.value &&& topMask = topMask)
    (ready : UserReady form s)
    (certificate :
      certifiedSegment catalog index form.mask form.value form.seeFloor form.seeIndex = true)
    (winner : (blocks (real := real) pc word)[index].find?
      (fun row => row.route.see == form.seeIndex) = some arm) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      arm.execute { s with regs := Register.SEE.set arm.route.see s.regs } :=
  decodeCertified (real := real) pc s index inside form.seeFloor form.seeIndex arm pinned
    (restrictTop pinned hInc hSel) ready.seeGe ready.seeLt certificate winner

end IsaWitness.ModelIface.Decode.FormsStep.SimdKit
