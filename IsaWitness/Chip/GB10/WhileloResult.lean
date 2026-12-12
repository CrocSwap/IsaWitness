/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.WhileloPredicate
public import IsaWitness.Chip.GB10.WhileloRegistryGate
import all IsaWitness.Chip.GB10.WhileloRegistryGate
public import IsaWitness.Std.Forms.Sve.Whilelo.Body
public import IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Forms.Sve.Whilelo.Decode
import all IsaWitness.Std.Forms.Sve.Whilelo.Binding
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Chip.GB10.CntbRegistryReady
public import IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Std.Forms.Sve.Whilelo.Fields
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Forms.Sve.Write.Store
import all IsaWitness.Std.Forms.Sve.Whilelo.Loop
import all IsaWitness.Std.Forms.Sve.Fill.Defs
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.WhileloProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Kit.AddSubImm.Core.Defs
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Whilelo IsaWitness.Std.SimdLength
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
namespace IsaWitness.Chip.GB10.WhileloRegistry
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

private theorem commit_ok (s : State) :
    ∃ t : State, (commit 0 64 1#16).run s = .ok () t ∧ t.regs._P[0].setWidth 16 = 1#16 ∧
      t.regs.PSTATE = (Forms.AddSubImm.setNZCV 10#4 s.regs).PSTATE := by
  have f : flags (Sail.BitVec.castWidth (Ones (n := 16))) 1#16 ((64 : Nat) : Int) = 10#4 := by decide +kernel
  rw [commit,Prog.run_setRegs,f]
  exact write_result _

public theorem decoded :
    ∃ t : State, t.regs._P[0].setWidth 16 = 1#16 ∧
      t.regs.PSTATE = (Forms.AddSubImm.setNZCV 10#4 start.regs).PSTATE ∧
      ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc 0x25e01fe0#32 : SailM Unit) start = .ok () t := by
  obtain ⟨u,ur,go⟩ := to_finish
  let v := bumpState 5232 u
  let j := skipState [5233,5233] v
  obtain ⟨init,hi⟩ := undef_pure (.bits 16) trivial (nextLabel 5232 u) v
  obtain ⟨t,ok,bits,ps⟩ := commit_ok j
  have jr : j.regs = Register.SEE.set 1256 start.regs := ur
  refine ⟨t,bits,by rw [ps,jr]; rfl,?_⟩
  intro real _ pc
  rw [go real pc]
  change (finish 0 128 64 64 31 0).run u = _
  have rhs : operand 64 0 u.regs = 1#64 := by
    rw [ur]
    decide +kernel
  rw [finish,Prog.run_peek,Prog.run_peek,rhs,Prog.run_choose]
  change (match (Undef.bits 16).run (nextLabel 5232 u) v with
    | .ok z w => (Prog.skip (fun _ => [5233,5233]) (commit 0 64 (generate 2 8 0#64 1#64 z))).run w
    | .error e w => .error e w) = _
  rw [hi]
  change (Prog.skip (fun _ => [5233,5233]) (commit 0 64 (generate 2 8 0#64 1#64 init))).run v = _
  rw [Prog.run_skip,generated]
  exact ok

end IsaWitness.Chip.GB10.WhileloRegistry
