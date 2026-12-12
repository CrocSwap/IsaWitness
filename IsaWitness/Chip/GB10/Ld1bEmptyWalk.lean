/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCntdOutcome
public import IsaWitness.Chip.GB10.Ld1bRegistryGate
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.Base.Draw
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Bytes
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength

private theorem idle_walk {p vl : Nat} (dst : Fin 32) (n k : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (b : BitVec 8 × BitVec vl)
    (mask : BitVec p) (off : ∀ i : Nat, Mask.active mask 8 i = false) :
    ∃ v : BitVec vl, walk (loadStep mask addr acc) (fun r => Write.writeZ dst r.2) n k b =
      Write.writeZ dst v := by
  induction n generalizing k b with
  | zero => exact ⟨b.2,rfl⟩
  | succ n ih =>
    rw [walk,loadStep,ite_eq_right (by rw [off k]; decide)]
    exact ih (k+1) _

public theorem empty_phase_vl {p vl : Nat} (s : State) (phase : CycleExecReady s) (dst : Fin 32)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (init : BitVec vl)
    (mask : BitVec p) (off : ∀ i : Nat, Mask.active mask 8 i = false) :
    ∃ t, (load mask dst p addr acc data init).run s = .ok () t ∧
      t.mem = s.mem ∧ t.events = s.events ∧ CycleExecReady t := by
  obtain ⟨v,hv⟩ := idle_walk dst p 0 addr acc (data,init) mask off
  rw [load,hv]
  have store (ks : List Nat) :
      ∃ t, (SimdReg.store dst (fun _ => v) vl).run (BtiStep.bumpsState ks s) = .ok () t ∧
        t.mem = s.mem ∧ t.events = s.events ∧ CycleExecReady t := by
    let q := BtiStep.bumpsState ks s
    have ph : CycleExecReady q := Decode.cycleExecReady_sameRegs (BtiStep.bumpsState_regs ks s) phase
    have h := bumps_mem ks s
    have ret : ∃ t u, (SimdReg.store dst (fun _ => v) vl).run q = .ok () t ∧
        t.mem = q.mem ∧ t.events = q.events ∧ t.regs = SimdReg.updateZ dst u q.regs := by
      obtain ⟨z, took⟩ := undef_pure .bool trivial (nextLabel 514 q) (bumpState 514 q)
      simp only [SimdReg.store, SimdReg.storeWith, Prog.run_choose, took]
      exact ⟨_,_,rfl,rfl,rfl,rfl⟩
    obtain ⟨t,u,ok,hm,he,hr⟩ := ret
    exact ⟨t,ok,hm.trans h.1,he.trans h.2,Decode.cycleExecReady_sameRegs hr (cycleExecReady_updateZ q ph dst u)⟩
  simp only [Write.writeZ, testRegs, Prog.run_test]
  split <;> rw [lengthSetup_run] <;> exact store _

end IsaWitness.Chip.GB10.Ld1bRegistry
