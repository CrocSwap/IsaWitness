/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.Cycle.Interface.SeeReset

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Std.Cycle
open Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView (userPrefix userFetchAddr userMid)
open IsaWitness.Std (State)

def eretWord : BitVec 32 := 0xd69f03e0#32

/-- `ExecuteA64` catches `ExceptionTaken` in its halted branch; there the inner decoder must also
succeed before the catch. -/
def EretDecoded (real : Type) [SailReal real] (m x : State) : Prop :=
  (__DecodeExecute (real := real) .__A64 eretWord : SailM Unit) m = .ok () x ∧
    ∀ h, Halted () m = .ok true h →
      ∃ cond q r, __DefaultCond .__A64 h = .ok cond q ∧
        __SetThisInstrDetails .__A64 eretWord cond q = .ok () r ∧
        (__DecodeA64 (real := real) r.regs._PC.toNat eretWord : SailM Unit) r = .ok () x

/-- The whole top-level Sail operation, before choosing the initial state. -/
abbrev machineTop (real : Type) [SailReal real] : SailM Unit :=
  __TopLevel (real := real) ()

/-- Successful A64 ERET fetch and decode. -/
def eretPrefix (real : Type) [SailReal real] (u : State) : Prop :=
  ∃ drawn v pc q f m x, userPrefix u = .ok drawn v ∧ userFetchAddr v = .ok pc q ∧
    __FetchInstr pc q = .ok (.__A64, eretWord) f ∧
    userMid .__A64 eretWord f = .ok () m ∧ EretDecoded real m x

/-- Exact success of the instruction executor. -/
def executesInstruction (real : Type) [SailReal real] (u t : State) : Prop :=
  (__InstructionExecute (real := real) () : SailM Unit) u = .ok () t

end IsaWitness.Std.Cycle
end
