/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.VheWitness
public import IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Base.Run.Defs
public import IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Std.Forms.Sve.Whilelo.Fields
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Forms.Sve.Write.Store
import all IsaWitness.Std.Forms.Sve.Whilelo.Loop
import all IsaWitness.Std.Forms.Sve.Fill.Defs
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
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

private theorem inputs : let r := Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs; operand 64 2 r = 0#64 ∧ operand 64 6 r = 0#64 := by decide +kernel

public theorem byte_mask (init : BitVec 16) : generate 16 1 0#64 0#64 init = 0#16 := by
  change ((32767#16 &&& ((49151#16 &&& ((57343#16 &&& ((61439#16 &&& ((63487#16 &&& ((64511#16 &&& ((65023#16 &&& ((65279#16 &&& ((65407#16 &&& ((65471#16 &&& ((65503#16 &&& ((65519#16 &&& ((65527#16 &&& ((65531#16 &&& ((65533#16 &&& ((65534#16 &&& init) ||| 0#16)) ||| 0#16)) ||| 0#16)) ||| 0#16)) ||| 0#16)) ||| 0#16)) ||| 0#16)) ||| 0#16)) ||| 0#16)) ||| 0#16)) ||| 0#16)) ||| 0#16)) ||| 0#16)) ||| 0#16)) ||| 0#16)) ||| 0#16) = 0#16
  simp only [BitVec.or_zero,← BitVec.and_assoc]
  exact BitVec.zero_and
public theorem write_zero (i : Fin 16) (u : State) :
    ∃ t : State, (Write.writeP i 0#16).run u = .ok () t ∧
      t.regs._P[i].setWidth 16 = 0#16 ∧ t.regs.PSTATE = u.regs.PSTATE := by
  have store (s : State) : ∃ t : State, (Write.storeP i 0#16).run s = .ok () t ∧
      t.regs._P[i].setWidth 16 = 0#16 ∧ t.regs.PSTATE = s.regs.PSTATE := by
    obtain ⟨b,hb⟩ := undef_pure .bool trivial (nextLabel 514 s) (bumpState 514 s)
    rw [Write.storeP,Prog.run_choose,hb]
    let val := Write.predicateValue s.regs._P[i] 0#16 b
    refine ⟨{bumpState 514 s with regs := Write.updateP i val s.regs},rfl,?_,rfl⟩
    change (s.regs._P.set i val)[i].setWidth 16 = _
    have get : (s.regs._P.set i val)[i] = val := by simp
    rw [get]
    cases b
    · change ((0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000#256 &&&
        s.regs._P[i]) ||| 0#256).setWidth 16 = _
      rw [BitVec.setWidth_or,BitVec.setWidth_and]
      change (0#16 &&& _) ||| 0#16 = _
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
