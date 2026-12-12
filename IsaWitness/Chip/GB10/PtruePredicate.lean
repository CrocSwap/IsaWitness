/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ptrue.FinishDefs
import all IsaWitness.Std.Forms.Sve.Ptrue.FinishDefs
import all IsaWitness.Std.Forms.Sve.Write.Store
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Forms.Sve.Fill.Defs
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Model.BtiStep
import IsaWitness.Std.Base.Draw
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
namespace IsaWitness.Chip.GB10.PtrueRegistry
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 350000

public theorem filled (init : BitVec 16) :
    Fill.fill 2 (Ptrue.pbit 8 2) init = 0x101#16 := by
  change (255#16 &&& ((65280#16 &&& init) ||| 1#16)) ||| 256#16 = 257#16
  rw [BitVec.and_or_distrib_left,← BitVec.and_assoc,show 255#16 &&& 65280#16 = 0#16 by decide]
  rw [BitVec.zero_and]
  rfl

public theorem write_ok (s : State) :
    ∃ (t : State) (z : Bool), (Write.writeP 0 0x101#16).run s = .ok () t ∧
      t.regs = Write.updateP 0 (Write.predicateValue s.regs._P[0] 0x101#16 z) s.regs := by
  have pick (b : Bool) : Write.updateP 0 (Write.predicateValue s.regs._P[0] 0x101#16 b) s.regs =
      Write.updateP 0 (Write.predicateValue s.regs._P[0] 0x101#16 false) s.regs ∨
      Write.updateP 0 (Write.predicateValue s.regs._P[0] 0x101#16 b) s.regs =
      Write.updateP 0 (Write.predicateValue s.regs._P[0] 0x101#16 true) s.regs := by cases b <;> simp
  have br (k : Nat) (u : State) : (bumpState k u).regs = u.regs := rfl
  cases hs : streaming s.regs <;>
    simp [Write.writeP, testRegs, hs, lengthSetup_run, Write.storeP,
      Prog.run_choose, Prog.run_setRegs, Undef.run, undefined_bool_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      bind, EStateM.bind, pure, EStateM.pure, br, BtiStep.bumpsState_regs] <;>
    exact pick _

end IsaWitness.Chip.GB10.PtrueRegistry
