module
public import IsaWitness.Forms.Kit.CallArgs.Rules

/-!
# Call-argument rules for the kit program heads
(`SimdReg`, `VectorResult`, `GprResult`, `BtiStep`)
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms

namespace IsaWitness.Forms.Kit.CallArgs.Heads
public section
open IsaWitness.Forms.Kit.CallArgs.Rules

theorem storeWith (i : Fin 32) {n : Nat} (value : State → BitVec n) (vlen : Model.Regs → Int) :
    CA0 (Impl.SimdReg.storeWith i value vlen) :=
  choose fun _ => setRegs done

theorem testRegs {c : Model.Regs → Bool} {yes no : Prog} (hy : CA0 yes) (hn : CA0 no) :
    CA0 (Impl.SimdAccess.testRegs c yes no) :=
  test hy hn

theorem writeV {n : Nat} (i : Fin 32) (value : Model.Regs → BitVec n) :
    CA0 (Impl.SimdReg.writeV i value) := by
  unfold Impl.SimdReg.writeV
  exact testRegs (lengthSetup _ (askEnabled fun _ => storeWith _ _ _))
    (lengthSetup _ (askEnabled fun _ => storeWith _ _ _))

theorem vectorResultProg {n : Nat} (sites : List Nat) (dst : Fin 32)
    (value : Model.Regs → BitVec n) : CA0 (Impl.VectorResult.prog sites dst value) :=
  checkAdvSimd (bumps sites (writeV dst value))

theorem gprResultProg (draws : List Nat) (dst : BitVec 5) (value : Model.Regs → BitVec 64) :
    CA0 (Impl.GprResult.prog draws dst value) :=
  bumps draws (setRegs done)

theorem featureWrap {F : Type} (f : Model.Feature) {spec : Impl.BtiStep.ExecSpec F}
    (h : ∀ x, CA0 (spec.prog x)) (x : F) : CA0 ((Impl.FeatureProgram.wrap f spec).prog x) :=
  test (h x) undef

theorem featureWrap_guard {G : Model.Regs → Prop} {F : Type} (f : Model.Feature)
    {spec : Impl.BtiStep.ExecSpec F}
    (h : ∀ x, CA (fun r => G r ∧ featureAt r f = true) (spec.prog x)) (x : F) :
    CA G ((Impl.FeatureProgram.wrap f spec).prog x) :=
  ca_test_regs (h x) ca_raise

theorem decodePrefix (see : Int) (ks : List Nat) {p : Prog} (h : CA0 p) :
    CA0 (Impl.BtiStep.decodePrefix see ks p) :=
  setRegs (bumps ks h)

end
end IsaWitness.Forms.Kit.CallArgs.Heads
