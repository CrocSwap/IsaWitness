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
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.LoadCompleted
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.Forms.Sve.Bytes
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

private theorem zero_step (i : Nat) (hi : i < 16) (x : BitVec 128) :
    Fill.put i 0#8 x = Fill.put i 0#8 (BitVec.allOnes 128) &&& x := by
  have h : Fill.put i 0#8 0#128 = 0#128 :=
    (by decide +kernel : ∀ j : Fin 16, Fill.put j.val 0#8 0#128 = 0#128) ⟨i,hi⟩
  simp only [Fill.put, Sail.BitVec.castWidth_eq, Sail.BitVec.updateSubrange,
    Sail.BitVec.updateSubrange', BitVec.and_zero, BitVec.zero_or] at h ⊢
  rw [h, BitVec.or_zero, BitVec.or_zero, BitVec.and_allOnes]

private theorem zero_fill (x : BitVec 128) :
    (List.range' 0 16).foldl (fun r i => Fill.put i 0#8 r) x = 0#128 := by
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
  have base : (List.range' 0 16).foldl (fun r i => Fill.put i 0#8 r) (BitVec.allOnes 128) =
      0#128 := by decide +kernel
  rw [factor _ (by decide +kernel) x, base, BitVec.zero_and]

private theorem write_zero (s : State) :
    ∃ t, (Write.writeZ 0 0#128).run s = .ok () t ∧ t.events = s.events ∧
      t.regs._Z[0].extractLsb' 0 128 = 0#128 := by
  cases hs : SimdAccess.streaming s.regs <;>
    simp [Write.writeZ, SimdAccess.testRegs, hs, SimdLength.lengthSetup_run, SimdReg.store,
      SimdReg.storeWith, Prog.run_choose, Prog.run_setRegs, Undef.run, undefined_bool_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      bind, EStateM.bind, pure, EStateM.pure, SimdReg.updateZ,
      SimdReg.updatedZValue_vlow _ _ 128 (by decide)] <;> exact Bytes.bumpsState_events _ s
private theorem idle_zero (n k : Nat) (addr : Int → BitVec 64) (acc : AccessDescriptor) (b : BitVec 8 × BitVec 128)
    (off : ∀ i ∈ List.range' k n, Mask.active 0#16 8 i = false) :
    walk (loadStep 0#16 addr acc) (fun r => Write.writeZ 0 r.2) n k b =
      Write.writeZ 0 ((List.range' k n).foldl (fun r i => Fill.put i 0#8 r) b.2) := by
  induction n generalizing k b with
  | zero => rfl
  | succ n ih =>
    rw [List.range'] at off
    rw [walk,loadStep,ite_eq_right (by rw [off k (by simp)]; decide),List.range',List.foldl_cons]
    exact ih (k+1) _ (fun i hi => off i (List.mem_cons_of_mem _ hi))

public theorem empty_load (s : State) (addr : Int → BitVec 64) (acc : AccessDescriptor)
    (data : BitVec 8) (init : BitVec 128) :
    ∃ t, (load 0#16 0 16 addr acc data init).run s = .ok () t ∧ t.events = s.events ∧
      t.regs._Z[0].extractLsb' 0 128 = 0#128 := by
  rw [load, idle_zero 16 0 addr acc _ (by decide +kernel), zero_fill]
  exact write_zero s

end IsaWitness.Chip.GB10.Ld1bRegistry
