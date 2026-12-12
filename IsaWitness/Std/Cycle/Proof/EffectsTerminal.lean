/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.FpStopPrefix
public import IsaWitness.Std.Cycle.Proof.ReturnsOfNil
public import IsaWitness.Std.Forms.ScalarFP.Execution.Defs
public import IsaWitness.Std.Forms.ScalarFP.ConvertValue.Defs
public import IsaWitness.Std.Forms.ScalarFP.ToIntValue.Defs
public import IsaWitness.Std.Forms.ScalarFP.CompareValue
public import IsaWitness.Std.Forms.ScalarFP.JavaScriptToIntValue
import all IsaWitness.Std.Cycle.Proof.ErrorQuiet
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Model.Run
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdVectorStore.Defs
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Forms.Conditional.Common
open Sail ArmFull ArmFull.Functions IsaWitness.Std.Forms.ScalarFP
open IsaWitness.Std IsaWitness.Std.SimdControlFacts
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem FpStop.of_returns {p : Prog} (h : p.Returns) : FpStop p := by
  intro x s _ e t he
  obtain ⟨u,ok⟩ := h s
  rw [ok] at he
  cases he

private theorem closed : ControlClosed Prog.Returns where
  test := by
    intro c y n hy hn s
    rw [Prog.run_test]
    split
    · exact hy s
    · exact hn s
  bump := by
    intro site p hp s
    rw [Prog.run_bump]
    exact hp _

private theorem store {n : Nat} (i : Fin 32) (v : State → BitVec n) (l : Regs → Int) :
    (SimdReg.storeWith i v l).Returns :=
  Prog.returns_of_nil (.choose fun _ => .setRegs .done) (.choose fun _ => .setRegs .done)
    ⟨trivial, fun _ => trivial⟩

theorem writeV_returns {n : Nat} (i : Fin 32) (value : Regs → BitVec n) :
    (SimdReg.writeV i value).Returns :=
  closed.test (lengthSetup closed true (askEnabled closed fun _ => store _ _ _))
    (lengthSetup closed false (askEnabled closed fun _ => store _ _ _))

theorem FpStop.writeV {n : Nat} (i : Fin 32) (value : Regs → BitVec n) :
    FpStop (SimdReg.writeV i value) := FpStop.of_returns (writeV_returns i value)

theorem FpStop.finish (fmt : Format) (dst : Fin 32) (seed : BitVec 128) (v : BitVec fmt.bits) :
    FpStop (Forms.ScalarFP.finish fmt dst seed v) := FpStop.writeV _ _

theorem FpStop.convert (fmt : Format) (d : Fin 32) (merge : Bool) (seed : BitVec 128)
    (v : BitVec fmt.bits) : FpStop (Convert.writeback fmt d merge seed v) := by
  unfold Convert.writeback
  split
  · exact FpStop.finish fmt d seed v
  · exact FpStop.writeV d _

theorem FpStop.gpr (sites : List Nat) (d : BitVec 5) (v : Regs → BitVec 64) :
    FpStop (GprResult.prog sites d v) :=
  FpStop.of_returns fun s => ⟨_, GprResult.run sites d v s⟩

theorem FpStop.toInt (sz : Convert.IntSize) (d : BitVec 5) (v : BitVec sz.bits) :
    FpStop (Forms.ScalarFP.ToInt.writeback sz d v) := FpStop.gpr _ _ _

theorem FpStop.javascript (dst : BitVec 5) (result : JavaScriptToInt.Result) :
    FpStop (JavaScriptToInt.finish dst result) := by
  apply FpStop.of_returns
  intro s
  rw [JavaScriptToInt.finish, Prog.run_setRegs]
  exact ⟨_, GprResult.run _ _ _ _⟩

theorem FpStop.compare (sample : Option Bool) (flags : BitVec 4) :
    FpStop (Compare.finish sample flags) := by
  apply FpStop.of_returns
  intro s
  rw [Compare.finish, Prog.run_setRegs]
  cases sample with
  | none => exact ⟨_,rfl⟩
  | some b =>
    change ∃ t, (Forms.Conditional.sampleProg b).run _ = .ok () t
    rw [Forms.Conditional.sampleProg, Prog.run_test]
    split <;> exact ⟨_,rfl⟩

end
end IsaWitness.Std.Cycle.Proof
