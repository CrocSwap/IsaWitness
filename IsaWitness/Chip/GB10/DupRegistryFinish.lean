/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.DupRegistryGate
import all IsaWitness.Chip.GB10.DupRegistryGate
import all IsaWitness.Chip.GB10.DupRegistryReady
import all IsaWitness.Std.Forms.Sve.Dup.Body
import all IsaWitness.Std.Forms.Sve.Fill.Defs
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import IsaWitness.Std.Base.Draw

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Dup IsaWitness.Std.SimdLength
namespace IsaWitness.Chip.GB10.DupRegistry
set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

@[expose] public def expected : BitVec 128 := input +++ input

/-- Both 64-bit lanes are overwritten, independently of the initial draw. -/
public theorem fill_eq (init : BitVec 128) :
    Fill.fill 2 (fun _ => element 64 input) init = expected := by
  change (0xffffffffffffffff#128 &&&
    ((0xffffffffffffffff0000000000000000#128 &&& init) ||| 0x0123456789abcdef#128)) |||
      0x0123456789abcdef0000000000000000#128 = expected
  rw [BitVec.and_or_distrib_left, ← BitVec.and_assoc]
  change ((0#128 &&& init) ||| 0x0123456789abcdef#128) ||| _ = expected
  rw [BitVec.zero_and]
  rfl

private theorem write_ok (s : State) (hz : s.regs._Z[0] = 0#2048) :
    ∃ t, (Write.writeZ 0 expected).run s = .ok () t ∧
      t.regs = SimdReg.updateZ 0 (expected.zeroExtend 2048) s.regs ∧ t.mem = s.mem ∧ t.events = s.events := by
  have z (b : Bool) : SimdReg.updatedZValue 0 expected 128 b = expected.zeroExtend 2048 := by
    cases b <;> rfl
  have br (k : Nat) (u : State) : (bumpState k u).regs = u.regs := rfl
  cases hs : SimdAccess.streaming s.regs <;>
    simp [Write.writeZ, SimdAccess.testRegs, hs, lengthSetup_run, SimdReg.store,
      SimdReg.storeWith, Prog.run_choose, Prog.run_setRegs, Undef.run, undefined_bool_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      bind, EStateM.bind, pure, EStateM.pure, br, BtiStep.bumpsState_regs, hz]
  all_goals refine ⟨congrArg (fun val => SimdReg.updateZ 0 val s.regs) (z _), ?_⟩
  · exact bumps_mem (lengthSites false s.regs) s
  · exact bumps_mem (lengthSites true s.regs) s

public theorem decoded :
    ∃ t, t.regs = SimdReg.updateZ 0 (expected.zeroExtend 2048) dispatched.regs ∧
      t.mem = start.mem ∧ t.events = start.events ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) start = .ok () t := by
  obtain ⟨u, hu, hm, he, hd⟩ := to_finish
  let s := bumpState 5406 u
  let a := bumpState 5407 s
  have r : a.regs = dispatched.regs := hu
  have g : operand 0 s.regs = input := by change operand 0 u.regs = input; rw [hu]; rfl
  obtain ⟨init, hi⟩ := undef_pure (.bits 128) trivial (nextLabel 5407 s) a
  obtain ⟨t, ht, hr, hmem, hev⟩ := write_ok a (by rw [r]; rfl)
  refine ⟨t,hr.trans (congrArg (SimdReg.updateZ 0 (expected.zeroExtend 2048)) r),
    hmem.trans hm, hev.trans he, ?_⟩
  intro real _ pc
  rw [hd real pc]
  simp only [finish,Prog.run_bump,Prog.run_peek,Prog.run_choose,EStateM.bind]
  rw [hi]
  change (Write.writeZ 0 (Fill.fill 2 (fun _ => element 64 (operand 0 s.regs)) init)).run a = _
  rw [g,fill_eq]
  exact ht

end IsaWitness.Chip.GB10.DupRegistry
