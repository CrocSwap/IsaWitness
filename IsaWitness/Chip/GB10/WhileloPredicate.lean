/- SPDX-License-Identifier: Apache-2.0 -/
module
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
set_option maxHeartbeats 2200000


public theorem generated (init : BitVec 16) : generate 2 8 0#64 1#64 init = 1#16 := by
  change (0xff#16 &&& ((0xff00#16 &&& init) ||| 1#16)) ||| 0#16 = 1#16
  rw [BitVec.or_zero,BitVec.and_or_distrib_left,← BitVec.and_assoc]
  change (0#16 &&& init) ||| 1#16 = 1#16
  rw [BitVec.zero_and,BitVec.zero_or]

public theorem write_result (u : State) :
    ∃ t : State, (Write.writeP 0 1#16).run u = .ok () t ∧
      t.regs._P[0].setWidth 16 = 1#16 ∧ t.regs.PSTATE = u.regs.PSTATE := by
  have store (s : State) : ∃ t : State, (Write.storeP 0 1#16).run s = .ok () t ∧
      t.regs._P[0].setWidth 16 = 1#16 ∧ t.regs.PSTATE = s.regs.PSTATE := by
    obtain ⟨b,hb⟩ := undef_pure .bool trivial (nextLabel 514 s) (bumpState 514 s)
    rw [Write.storeP,Prog.run_choose,hb]
    let val := Write.predicateValue s.regs._P[0] 1#16 b
    refine ⟨{bumpState 514 s with regs := Write.updateP 0 val s.regs},rfl,?_,rfl⟩
    change (s.regs._P.set (0 : Fin 16) val)[0].setWidth 16 = _
    have get : (s.regs._P.set (0 : Fin 16) val)[0] = val := by simp
    rw [get]
    cases b
    · change ((0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000#256 &&&
        s.regs._P[0]) ||| 1#256).setWidth 16 = _
      rw [BitVec.setWidth_or,BitVec.setWidth_and]
      change (0#16 &&& _) ||| 1#16 = _
      rw [BitVec.zero_and,BitVec.zero_or]
    · rfl
  rw [Write.writeP,testRegs,Prog.run_test]
  split
  · rw [lengthSetup_run]
    obtain ⟨t,h,mask,ps⟩ := store (BtiStep.bumpsState (lengthSites true u.regs) u)
    exact ⟨t,h,mask,by rw [ps,BtiStep.bumpsState_regs]⟩
  · rw [lengthSetup_run]
    obtain ⟨t,h,mask,ps⟩ := store (BtiStep.bumpsState (lengthSites false u.regs) u)
    exact ⟨t,h,mask,by rw [ps,BtiStep.bumpsState_regs]⟩
end IsaWitness.Chip.GB10.WhileloRegistry
