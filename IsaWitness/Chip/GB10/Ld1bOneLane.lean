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

private theorem write_ok (v : BitVec 128) (s : State) :
    ∃ t, (Write.writeZ 0 v).run s = .ok () t ∧ t.events = s.events := by
  cases hs : SimdAccess.streaming s.regs <;>
    simp [Write.writeZ, SimdAccess.testRegs, hs, SimdLength.lengthSetup_run, SimdReg.store,
      SimdReg.storeWith, Prog.run_choose, Prog.run_setRegs, Undef.run, undefined_bool_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      bind, EStateM.bind, pure, EStateM.pure] <;> exact Bytes.bumpsState_events _ s

private theorem idle (n k : Nat) (acc : AccessDescriptor) (b : BitVec 8 × BitVec 128)
    (off : ∀ i ∈ List.range' k n, Mask.active 1#16 8 i = false) :
    walk (loadStep 1#16 (address 0 16 0) acc) (fun r => Write.writeZ 0 r.2) n k b =
      Write.writeZ 0 ((List.range' k n).foldl (fun r i => Fill.put i 0#8 r) b.2) := by
  induction n generalizing k b with
  | zero => rfl
  | succ n ih =>
    rw [List.range'] at off
    rw [walk,loadStep,if_neg (by rw [off k (by simp)]; decide),List.range',List.foldl_cons]
    exact ih (k+1) _ (fun i hi => off i (List.mem_cons_of_mem _ hi))

public theorem one_lane {u r : State} {v : BitVec 8} {acc : AccessDescriptor}
    (ok : Mem_read 0#64 1 acc u = .ok v r) (data : BitVec 8) (init : BitVec 128) :
    ∃ t, (load 1#16 0 16 (address 0 16 0) acc data init).run u = .ok () t ∧
      t.events = r.events ∧
      (Write.writeZ 0 ((List.range' 1 15).foldl (fun a i => Fill.put i 0#8 a)
        (Fill.put 0 v init))).run r = .ok () t ∧
      ∃ w, Completed (fun i => Mem_read (address 0 16 0 i) 1 acc) [0] u w ∧
        t.events = w.events := by
  obtain ⟨t,hw,ev⟩ := write_ok ((List.range' 1 15).foldl (fun a i => Fill.put i 0#8 a)
    (Fill.put 0 v init)) r
  have h : (load 1#16 0 16 (address 0 16 0) acc data init).run u = .ok () t := by
    rw [load,walk,loadStep,if_pos (by decide +kernel)]
    have a : address 0 16 0 (↑(0 : Nat)) = 0#64 := by decide +kernel
    simp only [Prog.run_call,Call.run,Mem.Call.run,a,ok,Nat.zero_add]
    rw [idle 15 1 acc _ (by decide +kernel)]
    exact hw
  refine ⟨t,h,ev,hw,?_⟩
  have c := load_completed _ _ _ _ _ _ _ _ _ h
  rw [show ((List.range' 0 16).filter fun (i : Nat) => Mask.active 1#16 8 i) = [0] by decide +kernel] at c
  exact c

end IsaWitness.Chip.GB10.Ld1bRegistry
