/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Faults.StoreAccessOrder
public import IsaWitness.Cycle.Proof.User.Faults.SingleFaultOrder

@[expose] public noncomputable section

/-! # L5B (`M3`): `SimdSingleFault` — SIMD single-register load/store `ErrorOrder` (314) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- Any SIMD single-register load guarded by `checkAdvSimd` -> bumps -> `Mem.Call.read` ->
vector register write + `speSIMDFPTail`/writeback (`BranchTail`) satisfies `ErrorOrder`. -/
theorem simdSingleLoad_errorOrder (sites : List Nat) (rn : BitVec 5) (tag : Bool)
    {n : Nat} {tail : AccessDescriptor → BitVec 64 → BitVec (n * 8) → Prog}
    (htail : ∀ acc base v, BranchTail (tail acc base v)) :
    ErrorOrder (structureBaseProg sites true rn tag fun acc base =>
      .call (fun _ => Call.mem (.read base n acc)) (tail acc base)) :=
  errorOrder_structureBaseProg sites true rn tag fun acc base =>
    errorOrder_call_nonterm (fun _ h => h) fun v => (htail acc base v).errorOrder

/-- Any SIMD single-register store guarded by `checkAdvSimd` -> bumps -> `Mem.Call.write` ->
`structureExitProg` (`BranchTail`) satisfies `ErrorOrder`. -/
theorem simdSingleStore_errorOrder (sites : List Nat) (rn : BitVec 5) (tag : Bool)
    (post : Option (BitVec 5)) (stride : BitVec 64) {n : Nat}
    {val : AccessDescriptor → BitVec 64 → Regs → BitVec (n * 8)} :
    ErrorOrder (structureBaseProg sites false rn tag fun acc base =>
      .peek (val acc base) fun v =>
        .call (fun _ => Call.mem (.write base n acc v)) fun _ =>
          LdstKit.structureExitProg rn post base stride) :=
  errorOrder_structureBaseProg sites false rn tag fun _ base =>
    errorOrder_peek fun _ =>
      errorOrder_call_nonterm (fun _ h => h) fun _ =>
        errorOrder_structureExitProg rn post base stride

end IsaWitness.Cycle.Proof.User.Faults
