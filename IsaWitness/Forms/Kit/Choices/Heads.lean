module
public import IsaWitness.Forms.Kit.Choices.Rules

/-!
# Choice-site rules for the kit program heads (`SimdReg`, `VectorResult`, `GprResult`, `BtiStep`)
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Choices.Heads
public section
open IsaWitness.Forms.Kit.Choices.Rules

theorem storeWith {cs : List Nat} (i : Fin 32) {n : Nat} (value : State → BitVec n)
    (vlen : Model.Regs → Int) (h514 : 514 ∈ cs) :
    (SimdReg.storeWith i value vlen).ChoiceSites cs :=
  choose h514 fun _ => setRegs done

theorem testRegs {cs : List Nat} {c : Model.Regs → Bool} {yes no : Prog}
    (hy : yes.ChoiceSites cs) (hn : no.ChoiceSites cs) :
    (SimdAccess.testRegs c yes no).ChoiceSites cs :=
  test hy hn

theorem writeV {cs : List Nat} {n : Nat} (i : Fin 32) (value : Model.Regs → BitVec n)
    (h514 : 514 ∈ cs) : (SimdReg.writeV i value).ChoiceSites cs := by
  unfold SimdReg.writeV
  exact testRegs (lengthSetup _ (askEnabled fun _ => storeWith _ _ _ h514))
    (lengthSetup _ (askEnabled fun _ => storeWith _ _ _ h514))

theorem vectorResultProg {cs : List Nat} {n : Nat} (sites : List Nat) (dst : Fin 32)
    (value : Model.Regs → BitVec n)
    (h514 : 514 ∈ cs) (h721 : 721 ∈ cs) (h137 : 137 ∈ cs) (h6 : 6 ∈ cs) :
    (VectorResult.prog sites dst value).ChoiceSites cs :=
  checkAdvSimd (bumps sites (writeV dst value h514)) h721 h137 h6

theorem gprResultProg {cs : List Nat} (draws : List Nat) (dst : BitVec 5)
    (value : Model.Regs → BitVec 64) : (GprResult.prog draws dst value).ChoiceSites cs :=
  bumps draws (setRegs done)

theorem featureWrap {cs : List Nat} {F : Type} (f : Model.Feature)
    {spec : BtiStep.ExecSpec F} (h : ∀ x, (spec.prog x).ChoiceSites cs) (x : F) :
    ((FeatureProgram.wrap f spec).prog x).ChoiceSites cs :=
  test (h x) undef

theorem decodePrefix {cs : List Nat} (see : Int) (ks : List Nat) {p : Prog}
    (h : p.ChoiceSites cs) : (BtiStep.decodePrefix see ks p).ChoiceSites cs :=
  setRegs (bumps ks h)

end
end IsaWitness.Forms.Kit.Choices.Heads
