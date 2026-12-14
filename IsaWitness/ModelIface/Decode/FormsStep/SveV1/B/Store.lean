/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Walk
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Model

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.Bytes
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable [hProg : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
variable [hRange : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]

private theorem elem_run {vl : Nat} (src : BitVec vl) (w i : Nat) (s : State)
    (lim : (i + 1) * w ≤ vl) :
    Elem_read src i w s = .ok (Sail.BitVec.castWidth (Sail.BitVec.extractLsb src
      (Sail.Int.toNatChecked ((((i : Int) *i w) +i w) -i 1)) (Sail.Int.toNatChecked ((i
          : Int) *i w)))) s := by
  have h : ((i : Int) + 1) * w ≤ (vl : Int) := by exact_mod_cast lim
  simp [Elem_read, Sail.BitVec.length, h, ArmFull.assert, PreSail.assert, bind, EStateM.bind,
    pure, EStateM.pure]

theorem store_run {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (s : State)
    (valid : w ∈ [8,16,32,64]) (bound : lanes * w ≤ vl)
    (bits : lanes * Sail.Int.toNatChecked (Int.ediv w 8) ≤ p) :
    modelStore mask src w lanes addr acc s = (store mask src w lanes addr acc).run s := by
  unfold modelStore store
  refine walk_run lanes (fun _ => True) (modelStoreStep mask src w addr acc) _
    (fun v => pure v) _ (by intro b t _; cases b; rfl) ?_ () s trivial
  intro i hi b m k ih t _
  have lim := Nat.le_trans (Nat.mul_le_mul_right w hi) bound
  have active := active_run mask w i t valid (Nat.le_trans (Nat.mul_le_mul_right _ hi) bits)
  cases h : Mask.active mask w i <;>
    simp only [modelStoreStep, storeStep, bind, EStateM.bind, active, h, Bool.false_eq_true,
      ite_false, ite_true, pure, EStateM.pure, Functor.map, EStateM.map,
      elem_run src w i t lim, Sail.BitVec.castWidth_eq, hProg.run_call, Call.run, Mem.Call.run]
  · exact ih () t trivial
  cases hmem : Mem_set (addr i) 1 acc (lowByte src w i) t with
  | ok v u =>
    erw [hmem]
    exact ih v u trivial
  | error e u =>
    erw [hmem]

end IsaWitness.Std.SveV1.Bytes
