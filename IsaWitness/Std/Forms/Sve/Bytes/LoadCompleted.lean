/- SPDX-License-Identifier: Apache-2.0 -/
module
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
namespace IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
private theorem bumpsState_events (sites : List Nat) (s : State) :
    (BtiStep.bumpsState sites s).events = s.events := by
  induction sites generalizing s with
  | nil => rfl
  | cons a l ih => exact ih (bumpState a s)


private theorem writeZ_events {vl : Nat} (zt : Fin 32) (v : BitVec vl) (s t : State)
    (h : (Write.writeZ zt v).run s = .ok () t) : t.events = s.events := by
  cases hs : SimdAccess.streaming s.regs <;>
    simp [Write.writeZ, SimdAccess.testRegs, hs, SimdLength.lengthSetup_run, SimdReg.store,
      SimdReg.storeWith, Prog.run_choose, Prog.run_setRegs, Undef.run, undefined_bool_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      bind, EStateM.bind, pure, EStateM.pure] at h <;> subst t <;> exact bumpsState_events _ s

/-- The destination update follows all active reads and contributes no events. -/
public theorem load_completed {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl)
    (s t : State) (h : (load mask zt lanes addr acc data result).run s = .ok () t) :
    ∃ u, Completed (fun i => Mem_read (addr i) 1 acc)
      ((List.range' 0 lanes).filter fun i => Mask.active mask 8 i) s u ∧ t.events = u.events := by
  unfold load at h
  generalize (0 : Nat) = start at h ⊢
  generalize (data, result) = b at h
  induction lanes generalizing start b s with
  | zero => exact ⟨s, .nil _, writeZ_events zt b.2 s t h⟩
  | succ n ih =>
    rw [walk, loadStep] at h
    rw [List.range', List.filter_cons]
    cases act : Mask.active mask 8 start
    · simp only [act, Bool.false_eq_true, ite_false] at h ⊢
      exact ih _ _ _ h
    · simp only [act, ite_true, Prog.run_call, Call.run, Mem.Call.run] at h ⊢
      cases hm : Mem_read (addr start) 1 acc s with
      | error => rw [hm] at h; cases h
      | ok v u =>
        rw [hm] at h
        obtain ⟨m, ok, ev⟩ := ih u (start + 1) (v, Fill.put start v b.2) h
        exact ⟨m, .cons hm ok, ev⟩

end IsaWitness.Std.Forms.Sve.Bytes
