module
public import IsaWitness.Forms.Kit.Raises.Data

@[expose] public section

/-! SIMD control wrapper facts that no form's data reaches, so they are not in the Forms Data tree.
Port of v10 `Kit.SimdControlFacts` {checkCptr, checkFpen, streamingTrap, checkStreaming}, verbatim
proofs. -/
open IsaWitness.ModelIface
open IsaWitness.Std IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdAccess
    IsaWitness.Forms.Impl.SimdControlFacts
set_option autoImplicit false

namespace IsaWitness.Forms.Kit.Raises.Facts

variable {P : Prog → Prop}

theorem checkCptr (closed : ControlClosed P) {p : Prog} (h : P p) (trap : ∀ el, P (fpTrap el))
    (undefined : P (.raise (fun _ => .Error_Undefined ()))) : P (SimdAccess.checkCptr p) := by
  have el3 := SimdControlFacts.checkEL3 closed h trap undefined
  unfold SimdAccess.checkCptr
  apply SimdControlFacts.askEL2 closed
  intro enabled
  cases enabled
  · exact el3
  · exact closed.test (closed.bump (closed.test (trap Model.EL2) el3)) (closed.test
      (trap Model.EL2) el3)

theorem checkFpen (closed : ControlClosed P) {p : Prog} (h : P p) (trap : ∀ el, P (fpTrap el))
    (undefined : P (.raise (fun _ => .Error_Undefined ()))) : P (SimdAccess.checkFpen p) := by
  have cptr := checkCptr closed h trap undefined
  unfold SimdAccess.checkFpen
  apply SimdControlFacts.askHost closed
  intro host
  cases host
  · exact closed.bump (closed.test (trap Model.EL1) cptr)
  · exact cptr

theorem streamingTrap (closed : ControlClosed P) (trap : ∀ el, P (enterStreamingTrap el)) :
    P SimdAccess.streamingTrap := by
  unfold SimdAccess.streamingTrap
  apply SimdControlFacts.askEL2 closed
  intro enabled
  cases enabled
  · exact trap Model.EL1
  · exact closed.test (trap Model.EL2) (trap Model.EL1)

theorem checkStreaming (closed : ControlClosed P) {p : Prog} (h : P p)
    (trap : P SimdAccess.streamingTrap) : P (SimdAccess.checkStreaming p) := by
  unfold SimdAccess.checkStreaming testRegs
  refine closed.test (SimdControlFacts.askFullA64 closed fun enabled => ?_) h
  cases enabled
  · exact trap
  · exact h

end IsaWitness.Forms.Kit.Raises.Facts
end
