/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.LoadCompleted
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Memory.Call
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery

public import IsaWitness.Chip.GB10.Ld1bRegistryLoad
import all IsaWitness.Chip.GB10.Ld1bBrLane
import all IsaWitness.Chip.GB10.Ld1bBrByte
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.LoadCompleted
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.Forms.Sve.Bytes
namespace IsaWitness.Chip.GB10.Ld1bRegistry.Pair
open IsaWitness.Chip.GB10.Ld1bBrRegistry
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000


private theorem pair_fill (x : BitVec 128) :
    (List.range' 3 13).foldl (fun r i => Fill.put i 0#8 r)
      (Fill.put 2 0x91#8 (Fill.put 1 0#8 (Fill.put 0 0#8 x))) = 0x910000#128 := by
  have factor (js : List Nat) (small : ∀ i ∈ js, i < 16) (a : BitVec 128) :
      js.foldl (fun r i => Fill.put i 0#8 r) a =
        js.foldl (fun r i => Fill.put i 0#8 r) (BitVec.allOnes 128) &&& a := by
    induction js generalizing a with
    | nil => simp only [List.foldl_nil, BitVec.allOnes_and]
    | cons i js ih =>
      have sm := small i List.mem_cons_self
      have tail := ih (fun j hj => small j (List.mem_cons_of_mem _ hj))
      rw [List.foldl_cons, List.foldl_cons, tail, tail (Fill.put i 0#8 (BitVec.allOnes 128)),
        zero_step i sm a, BitVec.and_assoc]
  have base : (List.range' 3 13).foldl (fun r i => Fill.put i 0#8 r) (BitVec.allOnes 128) =
      0xffffff#128 := by decide +kernel

  rw [factor _ (by decide +kernel) (Fill.put 2 _ _), base, zero_step 1 (by decide), zero_step 0 (by decide)]
  have put (a : BitVec 128) : Fill.put 2 0x91#8 a = (0x91#128 <<< 16) ||| (0xffffffffffffffffffffffffff00ffff#128 &&& a) := by
    simp only [Fill.put,Sail.BitVec.castWidth_eq,Sail.BitVec.updateSubrange,Sail.BitVec.updateSubrange']
    rw [BitVec.or_comm]
    rfl
  rw [put,BitVec.and_or_distrib_left,← BitVec.and_assoc,← BitVec.and_assoc,← BitVec.and_assoc]
  change 0x910000#128 ||| (0#128 &&& x) = _
  rw [BitVec.zero_and,BitVec.or_zero]

private theorem idle (addr : Int → BitVec 64) (n k : Nat) (acc : AccessDescriptor) (b : BitVec 8 × BitVec 128)
    (off : ∀ i ∈ List.range' k n, Mask.active 5#16 8 i = false) :
    walk (loadStep 5#16 (addr) acc) (fun r => Write.writeZ 0 r.2) n k b =
      Write.writeZ 0 ((List.range' k n).foldl (fun r i => Fill.put i 0#8 r) b.2) := by
  induction n generalizing k b with
  | zero => rfl
  | succ n ih =>
    rw [List.range'] at off
    rw [walk,loadStep,ite_eq_right (by rw [off k (by simp)]; decide),List.range',List.foldl_cons]
    exact ih (k+1) _ (fun i hi => off i (List.mem_cons_of_mem _ hi))


private theorem pair_lane {u r w : State} {acc : AccessDescriptor}
    (a : Mem_read 1#64 1 acc u = .ok 0#8 r) (b : Mem_read 3#64 1 acc r = .ok 0x91#8 w)
    (data : BitVec 8) (init : BitVec 128) :
    ∃ t, (load 5#16 0 16 (address 0 16 1) acc data init).run u = .ok () t ∧
      t.events = w.events ∧ t.regs._Z[0].extractLsb' 0 128 = 0x910000#128 := by
  obtain ⟨t,hw,ev,low⟩ := write_ok 0x910000#128 w
  refine ⟨t,?_,ev,low⟩
  rw [load,walk,loadStep,ite_eq_left (by decide +kernel)]
  have z : address 0 16 1 (↑(0 : Nat)) = 1#64 := by decide +kernel
  have y : address 0 16 1 (↑(2 : Nat)) = 3#64 := by decide +kernel
  simp only [Prog.run_call,Call.run,Mem.Call.run,z,a,Nat.zero_add]
  rw [walk,loadStep,ite_eq_right (by decide +kernel),walk,loadStep,ite_eq_left (by decide +kernel)]
  simp only [Prog.run_call,Call.run,Mem.Call.run,y,b]
  rw [idle _ 13 3 acc _ (by decide +kernel)]
  change (Write.writeZ 0 ((List.range' 3 13).foldl (fun r i => Fill.put i 0#8 r)
    (Fill.put 2 0x91#8 (Fill.put 1 0#8 (Fill.put 0 0#8 init))))).run w = _
  rw [pair_fill]
  exact hw

end IsaWitness.Chip.GB10.Ld1bRegistry.Pair
