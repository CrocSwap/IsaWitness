module
public import IsaWitness.Forms.Kit.Draws.Rules

/-!
# Draw-safety lemmas for the most used kit programs and case wrappers

The `Prog.DrawsSafe` counterparts of `IsaWitness.Forms.Kit.Raises.Heads`.
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Draws.Heads
public section
open IsaWitness.Forms.Kit.Draws.Rules

variable {F : Type}

theorem storeWith (i : Fin 32) {n : Nat} (value : State → BitVec n) (vlen : Model.Regs → Int) :
    (SimdReg.storeWith i value vlen).DrawsSafe :=
  choose trivial fun _ => setRegs done

theorem testRegs {c : Model.Regs → Bool} {yes no : Prog} (hy : yes.DrawsSafe)
    (hn : no.DrawsSafe) : (SimdAccess.testRegs c yes no).DrawsSafe :=
  test hy hn

theorem writeV {n : Nat} (i : Fin 32) (value : Model.Regs → BitVec n) :
    (SimdReg.writeV i value).DrawsSafe := by
  unfold SimdReg.writeV
  exact testRegs (lengthSetup _ (askEnabled fun _ => storeWith _ _ _))
    (lengthSetup _ (askEnabled fun _ => storeWith _ _ _))

theorem vectorResultProg {n : Nat} (sites : List Nat) (dst : Fin 32)
    (value : Model.Regs → BitVec n) : (VectorResult.prog sites dst value).DrawsSafe :=
  checkAdvSimd (bumps sites (writeV dst value))

theorem gprResultProg (draws : List Nat) (dst : BitVec 5) (value : Model.Regs → BitVec 64) :
    (GprResult.prog draws dst value).DrawsSafe :=
  bumps draws (setRegs done)

theorem featureWrap (f : Model.Feature) {spec : BtiStep.ExecSpec F}
    (h : ∀ x, (spec.prog x).DrawsSafe) (x : F) :
    ((FeatureProgram.wrap f spec).prog x).DrawsSafe :=
  test (h x) undef

theorem decodePrefix (see : Int) (ks : List Nat) {p : Prog} (h : p.DrawsSafe) :
    (BtiStep.decodePrefix see ks p).DrawsSafe :=
  setRegs (bumps ks h)

end
end IsaWitness.Forms.Kit.Draws.Heads
