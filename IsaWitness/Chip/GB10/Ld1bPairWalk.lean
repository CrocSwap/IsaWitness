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

public import IsaWitness.Chip.GB10.Ld1bPairFill
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.LoadCompleted
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.Forms.Sve.Bytes
namespace IsaWitness.Chip.GB10.Ld1bBrRegistry
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

private theorem write_ok (v : BitVec 128) (s : State) :
    ∃ t, (Write.writeZ 0 v).run s = .ok () t ∧ t.events = s.events ∧
      t.regs._Z[0].extractLsb' 0 128 = v := by
  cases hs : SimdAccess.streaming s.regs <;>
    simp [Write.writeZ, SimdAccess.testRegs, hs, SimdLength.lengthSetup_run, SimdReg.store,
      SimdReg.storeWith, Prog.run_choose, Prog.run_setRegs, Undef.run, undefined_bool_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      bind, EStateM.bind, pure, EStateM.pure, SimdReg.updateZ,
      SimdReg.updatedZValue_vlow _ _ 128 (by decide)] <;> exact Bytes.bumpsState_events _ s

private theorem idle (addr : Int → BitVec 64) (n k : Nat) (acc : AccessDescriptor) (b : BitVec 8 × BitVec 128)
    (off : ∀ i ∈ List.range' k n, Mask.active 5#16 8 i = false) :
    walk (loadStep 5#16 (addr) acc) (fun r => Write.writeZ 0 r.2) n k b =
      Write.writeZ 0 ((List.range' k n).foldl (fun r i => Fill.put i 0#8 r) b.2) := by
  induction n generalizing k b with
  | zero => rfl
  | succ n ih =>
    rw [List.range'] at off
    rw [walk,loadStep,if_neg (by rw [off k (by simp)]; decide),List.range',List.foldl_cons]
    exact ih (k+1) _ (fun i hi => off i (List.mem_cons_of_mem _ hi))

public theorem two_lanes (addr : Int → BitVec 64) {u r s : State} {v w : BitVec 8}
    {acc : AccessDescriptor} (first : Mem_read (addr 0) 1 acc u = .ok v r)
    (second : Mem_read (addr 2) 1 acc r = .ok w s) (data : BitVec 8) (init : BitVec 128) :
    ∃ t, (load 5#16 0 16 addr acc data init).run u = .ok () t ∧
      t.events = s.events ∧
      t.regs._Z[0].extractLsb' 0 128 = v.zeroExtend 128 ||| (w.zeroExtend 128 <<< 16) := by
  obtain ⟨t,hw,ev,low⟩ := write_ok (v.zeroExtend 128 ||| (w.zeroExtend 128 <<< 16)) s
  refine ⟨t,?_,ev,low⟩
  rw [load,walk,loadStep,if_pos (by decide +kernel)]
  change Mem_read (addr (↑(0 : Nat))) 1 acc u = _ at first
  simp only [Prog.run_call,Call.run,Mem.Call.run,first,Nat.zero_add]
  rw [walk,loadStep,if_neg (by decide +kernel),walk,loadStep,if_pos (by decide +kernel)]
  change Mem_read (addr (↑(1+1 : Nat))) 1 acc r = _ at second
  simp only [Prog.run_call,Call.run,Mem.Call.run,second]
  rw [idle addr 13 3 acc _ (by decide +kernel)]
  change (Write.writeZ 0 ((List.range' 3 13).foldl (fun r i => Fill.put i 0#8 r)
    (Fill.put 2 w (Fill.put 1 0#8 (Fill.put 0 v init))))).run s = _
  rw [pair_fill]
  exact hw

end IsaWitness.Chip.GB10.Ld1bBrRegistry
