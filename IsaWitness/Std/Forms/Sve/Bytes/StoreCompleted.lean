/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.TransferFault
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Bytes.Store
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Memory.Call

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false

/-- On success, all and only active stores have completed in lane order.
The final state is that of the last such write, or the input for an empty list. -/
public theorem store_completed {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (s t : State) :
    (store mask src w lanes addr acc).run s = .ok () t ↔
      Completed (fun i => Mem_set (addr i) 1 acc (lowByte src w i))
        ((List.range' 0 lanes).filter fun i => Mask.active mask w i) s t := by
  unfold store
  generalize (0 : Nat) = start
  induction lanes generalizing start s with
  | zero =>
    simp only [walk, List.range', List.filter_nil, Prog.run_done, EStateM.Result.ok.injEq, true_and]
    constructor
    · rintro rfl; exact .nil _
    · intro h; cases h; rfl
  | succ n ih =>
    rw [walk, List.range', List.filter_cons, storeStep]
    cases h : Mask.active mask w start
    · simp only [Bool.false_eq_true, ite_false]
      exact ih _ _
    · simp only [ite_true, completed_cons, Prog.run_call, Call.run, Mem.Call.run]
      cases hm : Mem_set (addr start) 1 acc (lowByte src w start) s with
      | error => simp
      | ok v u =>
        cases v
        constructor
        · intro h; exact ⟨(), u, rfl, (ih u (start + 1)).mp h⟩
        · rintro ⟨v, u', eq, done⟩
          cases eq
          exact (ih u (start + 1)).mpr done

end IsaWitness.Std.Forms.Sve.Bytes
