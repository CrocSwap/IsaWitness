/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.LoadCompleted
import all IsaWitness.Std.Forms.Sve.Bytes.LoadCompleted
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Base.Draw
public import IsaWitness.Std.Forms.Sve.Bytes.TransferFault
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Memory.Call
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Bytes
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 560000

private theorem exact_write {vl : Nat} (zt : Fin 32) (result : BitVec vl) (u t : State)
    (h : (Write.writeZ zt result).run u = .ok () t) :
    ∃ upper : Bool, t.regs = SimdReg.updateZ zt
      (SimdReg.updatedZValue u.regs._Z[zt] result vl upper) u.regs := by
  have store (ks : List Nat)
      (ok : (SimdReg.store zt (fun _ => result) vl).run (BtiStep.bumpsState ks u) = .ok () t) :
      ∃ upper : Bool, t.regs = SimdReg.updateZ zt
      (SimdReg.updatedZValue u.regs._Z[zt] result vl upper) u.regs := by
    let q := BtiStep.bumpsState ks u
    obtain ⟨upper, took⟩ := undef_pure .bool trivial (nextLabel 514 q) (bumpState 514 q)
    change (SimdReg.store zt (fun _ => result) vl).run q = .ok () t at ok
    simp only [SimdReg.store,SimdReg.storeWith,Prog.run_choose,took] at ok
    cases ok
    refine ⟨upper,?_⟩
    rw [← BtiStep.bumpsState_regs ks u]
    rfl
  simp only [Write.writeZ, SimdAccess.testRegs, Prog.run_test] at h
  split at h <;> rw [SimdLength.lengthSetup_run] at h <;> exact store _ h

private theorem walk_reads {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (init : BitVec vl)
    (s t : State) (start : Nat)
    (h : (walk (loadStep mask addr acc) (fun b => Write.writeZ zt b.2) lanes start (data,init)).run s = .ok () t) :
    ∃ (u : State) (result : BitVec vl), Completed (fun i => Mem_read (addr i) 1 acc)
      ((List.range' start lanes).filter fun i => Mask.active mask 8 i) s u ∧ t.events = u.events ∧
      ((List.range' start lanes).foldlM (m := SailM) (fun a (i : Nat) =>
        if Mask.active mask 8 i then do
          let b ← Mem_read (addr i) 1 acc
          pure (Fill.put i b a)
        else pure (Fill.put i 0#8 a)) init) s = .ok result u ∧
      (Write.writeZ zt result).run u = .ok () t ∧
      ∃ upper : Bool, t.regs = SimdReg.updateZ zt
      (SimdReg.updatedZValue u.regs._Z[zt] result vl upper) u.regs := by
  induction lanes generalizing start s data init with
  | zero =>
    rw [walk] at h
    exact ⟨s,init,.nil _,writeZ_events zt init s t h,rfl,h,exact_write zt init s t h⟩
  | succ n ih =>
    rw [walk, loadStep] at h
    rw [List.range',List.filter_cons,List.foldlM_cons]
    cases act : Mask.active mask 8 start
    · simp only [act,Bool.false_eq_true,ite_false] at h ⊢
      exact ih _ _ _ _ h
    · simp only [act,ite_true,Prog.run_call,Call.run,Mem.Call.run] at h ⊢
      cases hm : Mem_read (addr start) 1 acc s with
      | error => rw [hm] at h; cases h
      | ok v u =>
        rw [hm] at h
        obtain ⟨m,b,ok,ev,fold,last⟩ := ih v (Fill.put start v init) u (start + 1) h
        refine ⟨m,b,.cons hm ok,ev,?_,last⟩
        simp only [bind,EStateM.bind,hm,pure,EStateM.pure]
        exact fold

/-- One successful load yields the ordered active read calls and the exact
vector assembled from their returned bytes, with zeroes in inactive lanes. -/
public theorem ld1b_load_reads {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (init : BitVec vl)
    (s t : State) (h : (load mask zt lanes addr acc data init).run s = .ok () t) :
    ∃ (u : State) (result : BitVec vl), Completed (fun i => Mem_read (addr i) 1 acc)
      ((List.range' 0 lanes).filter fun i => Mask.active mask 8 i) s u ∧ t.events = u.events ∧
      ((List.range' 0 lanes).foldlM (m := SailM) (fun a (i : Nat) =>
        if Mask.active mask 8 i then do
          let b ← Mem_read (addr i) 1 acc
          pure (Fill.put i b a)
        else pure (Fill.put i 0#8 a)) init) s = .ok result u ∧
      (Write.writeZ zt result).run u = .ok () t ∧
      ∃ upper : Bool, t.regs = SimdReg.updateZ zt
      (SimdReg.updatedZValue u.regs._Z[zt] result vl upper) u.regs :=
  walk_reads mask zt lanes addr acc data init s t 0 h

end IsaWitness.Chip.GB10
