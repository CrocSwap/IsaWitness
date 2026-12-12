/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.WalkFault
public import IsaWitness.Std.Forms.Sve.Bytes.LoadRun
public import IsaWitness.Std.Forms.Sve.Bytes.StoreRun
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Bytes.Store
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Memory.Call
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false

private theorem writeZ_ok {vl : Nat} (zt : Fin 32) (v : BitVec vl) (s : State)
    (e : Sail.Error exception) (t : State) : (Write.writeZ zt v).run s ≠ .error e t := by
  cases hs : SimdAccess.streaming s.regs <;>
    simp [Write.writeZ, SimdAccess.testRegs, hs, SimdLength.lengthSetup_run, SimdReg.store,
      SimdReg.storeWith, Prog.run_choose, Prog.run_setRegs, Undef.run, undefined_bool_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind, pure, EStateM.pure]

variable {p vl : Nat} (mask : BitVec p)

/-- On failure the returned state is exactly that of the first failed
read. No instruction-level Z update follows, even after earlier reads. -/
public theorem load_fault (zt : Fin 32) (lanes : Nat) (addr : Int → BitVec 64)
    (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl) (s : State)
    (e : Sail.Error exception) (t : State) :
    (load mask zt lanes addr acc data result).run s = .error e t ↔
      FirstFault (fun i => Mem_read (addr i) 1 acc)
        ((List.range' 0 lanes).filter fun i => Mask.active mask 8 i) s e t := by
  unfold load
  refine walk_fault (α := BitVec 8) _ _ _ _
    (fun i b v => (v, Fill.put i v b.2)) (fun i b => (b.1, Fill.put i 0#8 b.2))
    (fun _ => writeZ_ok zt _) ?_ _ _ _ _ _ _
  intro i b k u
  cases h : Mask.active mask 8 i <;>
    simp only [loadStep, h, Bool.false_eq_true, ite_false, ite_true, Prog.run_call,
      Call.run, Mem.Call.run, bind, EStateM.bind]
  cases Mem_read (addr i) 1 acc u <;> rfl

/-- The first failing byte write retains the exact state reached from
the completed prefix. The mask stride is the encoded element width. -/
public theorem store_fault (src : BitVec vl) (w lanes : Nat) (addr : Int → BitVec 64)
    (acc : AccessDescriptor) (s : State) (e : Sail.Error exception) (t : State) :
    (store mask src w lanes addr acc).run s = .error e t ↔
      FirstFault (fun i => Mem_set (addr i) 1 acc (lowByte src w i))
        ((List.range' 0 lanes).filter fun i => Mask.active mask w i) s e t := by
  unfold store
  refine walk_fault _ _ _ _ (fun _ _ _ => ()) (fun _ _ => ())
    (by intros; simp) ?_ _ _ _ _ _ _
  intro i b k u
  cases h : Mask.active mask w i <;>
    simp only [storeStep, h, Bool.false_eq_true, ite_false, ite_true, Prog.run_call,
      Call.run, Mem.Call.run, bind, EStateM.bind]
  cases Mem_set (addr i) 1 acc (lowByte src w i) u <;> rfl

end IsaWitness.Std.Forms.Sve.Bytes
