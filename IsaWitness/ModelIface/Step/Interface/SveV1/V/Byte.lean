/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.V.Trap
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields
public import IsaWitness.Cycle.Interface.Kit

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions Bytes Cycle.Proof
set_option autoImplicit false

inductive Completed {α : Type} (call : Nat → SailM α) : List Nat → State → State → Prop where
  | nil (s) : Completed call [] s s
  | cons {i is s v u t} : call i s = .ok v u → Completed call is u t → Completed call (i :: is) s t

def Ld1bLaneAbort {p : Nat} (mask : BitVec p) (start lanes : Nat) (addr : Int → BitVec 64)
    (acc : AccessDescriptor) (r : Regs) (t : State) : Prop :=
  ∃ (i : Nat) (before : State), start ≤ i ∧ i < start + lanes ∧ Mask.active mask 8 i = true ∧
    before.regs = r ∧ Mem_read (addr i) 1 acc before =
      .error (.User (.Error_ExceptionTaken ())) t ∧
    SveAbortTrace (addr i) acc r t

def St1bWalkTrace {p vl : Nat} (mask : BitVec p) (src : BitVec vl)
    (w lanes : Nat) (addr : Int → BitVec 64) (acc : AccessDescriptor) (s z : State) : Prop :=
  ∃ (done : List Nat) (i : Nat) (rest : List Nat) (u : State),
    ((List.range' 0 lanes).filter fun i : Nat => Mask.active mask w i) = done ++ i :: rest ∧
    Completed (fun j : Nat => Mem_set (addr j) 1 acc (lowByte src w j)) done s u ∧
    u.regs = s.regs ∧ ExecInvW [] s u ∧
    Mem_set (addr i) 1 acc (lowByte src w i) u =
      .error (.User (.Error_ExceptionTaken ())) z ∧
    SveAbortTrace (addr i) acc s.regs z

namespace Ld1bBi

def AbortTrace (x : Fields) (vl : Nat) (t z : State) : Prop :=
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let m := pValue (pg x) n t.regs
  let addr := address x.imm4.toInt n (Bytes.base x.rn t.regs)
  ∃ (v : State) (seed : AccessDescriptor) (d : BitVec 8) (i : BitVec vl),
    let acc := accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed t.regs
    v.regs = t.regs ∧ v.mem = t.mem ∧
    (load m (zt x) n addr acc d i).run v =
      .error (.User (.Error_ExceptionTaken ())) z ∧
    Ld1bLaneAbort m 0 n addr acc t.regs z

end Ld1bBi

namespace St1bBi

def St1bBiFault (x : Fields) (vl : Nat) (s z : State) : Prop :=
  let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  let src := zValue (zt x) vl s.regs
  let addr := address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs)
  Mask.anyActive m (width x) = true ∧
  ∃ (v : State) (seed : AccessDescriptor),
    let acc := accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed s.regs
    v.regs = s.regs ∧ v.mem = s.mem ∧ v.events = s.events ∧
    (Bytes.store m src (width x) (lanes x vl) addr acc).run v =
      .error (.User (.Error_ExceptionTaken ())) z ∧
    St1bWalkTrace m src (width x) (lanes x vl) addr acc v z

end St1bBi

end IsaWitness.Std.SveV1
