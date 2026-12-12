/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.LaneSplitEntrySimd
public import IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Model.BtiStep.Defs
import all IsaWitness.Std.Base.EndOfDecode.Defs
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.Model.Run
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.SimdAccess
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
variable {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}

open BtiStep

theorem laneSplitPrefix (H : S3Hyp inv s c acc) (hr : ReachExec s sF sX drawn w)
    (hb : s.regs.PSTATE.BTYPE = 0#2) (see : Int) (sites : List Nat) :
    btiFault (bumpsState sites {sX with regs := Register.SEE.set see sX.regs}) = false := by
  have hz : (bumpsState sites {sX with regs := Register.SEE.set see sX.regs}).regs.PSTATE.BTYPE = 0#2 := by
    rw [bumpsState_regs]
    change sX.regs.PSTATE.BTYPE = 0#2
    rw [pstate_reachExec H hr, hb]
  unfold btiFault
  rw [hz]
  simp only [bne_self_eq_false, Bool.and_false, Bool.false_and]

theorem laneSplitCaseOn (H : S3Hyp inv s c acc) (hr : ReachExec s sF sX drawn w)
    (hb : s.regs.PSTATE.BTYPE = 0#2) {F : Type} (E : ExecSpec F) (see : Int) (sites : List Nat)
    (real : Type) [SailReal real] (fields : F) :
    ((caseOn E see sites).prog real fields).run sX =
      (E.prog fields).run (bumpsState sites {sX with regs := Register.SEE.set see sX.regs}) := by
  simp only [caseOn, decodePrefix, Prog.run_setRegs, run_bumps, Prog.run_test,
    laneSplitPrefix H hr hb, Bool.false_eq_true, ite_false]

theorem laneSplitPrefixRegs (x : State) (see : Int) (sites : List Nat) :
    projRegs (bumpsState sites {x with regs := Register.SEE.set see x.regs}) = projRegs x := by
  unfold projRegs
  rw [bumpsState_regs]
  rfl

end
end IsaWitness.Std.Cycle.Proof
