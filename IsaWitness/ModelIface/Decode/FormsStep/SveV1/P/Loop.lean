/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.Interface.SveV1.P.Whilelo
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Fill
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Access
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1.Whilelo
open SimdAccess SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.ModelIface.Decode.FormsStep
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
variable [hRun : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
variable [hSimd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hBti : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hTrap : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts]
variable [hLen : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
variable [hGprRes : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]

variable [hProg : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

theorem runBumps {β : Type} (n site : Nat) (f : Int → β → SailM (ForInStep β))
    (step : Nat → β → β)
    (ok : ∀ (i : Nat), i < n → ∀ b s, f i b s = .ok (.yield (step i b)) (bumpState site s))
    (init : β) (s : State) :
    (forIn (m := SailM) (RangeFold.bounds n) init f) s =
      .ok ((List.range' 0 n).foldl (fun b i => step i b) init)
        (BtiStep.bumpsState (List.replicate n site) s) := by
  have aux (remaining start : Nat) (h : start + remaining = n) (b : β) (t : State)
      (modular : (↑start - (RangeFold.bounds n).start) % (RangeFold.bounds n).step = 0) :
      IntRange.forIn'.loop (RangeFold.bounds n) (fun i _ b => f i b) b start modular t =
        .ok ((List.range' start remaining).foldl (fun b i => step i b) b)
          (BtiStep.bumpsState (List.replicate remaining site) t) := by
    induction remaining generalizing start b t with
    | zero =>
      have hn : ¬ (start : Int) ∈ RangeFold.bounds n := by rw [hRF.mem_bounds]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right hn]
      rfl
    | succ k ih =>
      have hend : start < n := by omega
      have hm : (start : Int) ∈ RangeFold.bounds n := hRF.mem_bounds.mpr ⟨by omega, by omega⟩
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left hm]
      simp only [bind, EStateM.bind, ok start hend, List.range'_succ, List.foldl_cons,
        List.replicate_succ]
      exact ih (start + 1) (by omega) (step start b) (bumpState site t) (by simp [RangeFold.bounds])
  exact aux n 0 (by omega) init s (by simp [RangeFold.bounds])

noncomputable def modelLoop {n r : Nat} (lanes size : Nat) (lhs rhs : BitVec r) (init : BitVec n) :
    SailM (Bool × BitVec r × BitVec n) := do
  let mut acc := (true, lhs, init)
  for i in [0:lanes -i 1:1]i do
    let (last, a, bits) := acc
    acc ← do
      let _ ← undefined_bool_at (← occLabel 5233) ()
      let cond ← do
        let x ← asl_Int a true
        let y ← asl_Int rhs true
        pure (x <b y)
      let active := last && cond
      let bit := if active then 1#1 else 0#1
      let out ← Elem_set bits i size (Sail.BitVec.castWidth (Sail.BitVec.zeroExtend bit size))
      pure (active, BitVec.addInt a 1, out)
  pure acc

theorem loop_run {n r : Nat} (lanes size : Nat) (lhs rhs : BitVec r) (init : BitVec n)
    (s : State) (bound : lanes * size ≤ n) :
    modelLoop lanes size lhs rhs init s =
      .ok ((List.range' 0 lanes).foldl (fun b i => step size rhs i b) (true, lhs, init))
        (BtiStep.bumpsState (List.replicate lanes 5233) s) := by
  unfold modelLoop
  simp only [bind, EStateM.bind]
  erw [runBumps lanes 5233 _ (step size rhs)]
  · rfl
  intro i hi b t
  obtain ⟨last, a, bits⟩ := b
  obtain ⟨_, hd⟩ := hDraw.undef_pure .bool trivial (nextLabel 5233 t) (bumpState 5233 t)
  simp only [Undef.run] at hd
  have lim := Nat.le_trans (Nat.mul_le_mul_right size hi) bound
  simp only [bind, EStateM.bind, hRun.occLabel_run, hd, asl_Int, ite_true,
    pure, EStateM.pure, Fill.put_run i _ bits _ lim]
  rfl

end IsaWitness.Std.SveV1.Whilelo
