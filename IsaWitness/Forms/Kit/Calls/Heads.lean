module
public import IsaWitness.Forms.Kit.Calls.Rules

/-!
# Call-kind rules for the kit program heads (`SimdReg`, `VectorResult`, `GprResult`, `BtiStep`)
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Calls.Heads
public section
open IsaWitness.Forms.Kit.Calls.Rules

theorem storeWith {cs : List CallKind} (i : Fin 32) {n : Nat} (value : State → BitVec n)
    (vlen : Model.Regs → Int) : (SimdReg.storeWith i value vlen).Calls cs :=
  choose fun _ => setRegs done

theorem testRegs {cs : List CallKind} {c : Model.Regs → Bool} {yes no : Prog} (hy : yes.Calls cs)
    (hn : no.Calls cs) : (SimdAccess.testRegs c yes no).Calls cs :=
  test hy hn

theorem writeV {cs : List CallKind} {n : Nat} (i : Fin 32) (value : Model.Regs → BitVec n) :
    (SimdReg.writeV i value).Calls cs := by
  unfold SimdReg.writeV
  exact testRegs (lengthSetup _ (askEnabled fun _ => storeWith _ _ _))
    (lengthSetup _ (askEnabled fun _ => storeWith _ _ _))

theorem vectorResultProg {cs : List CallKind} {n : Nat} (sites : List Nat) (dst : Fin 32)
    (value : Model.Regs → BitVec n) (hf : CallKind.fpAccessTrap ∈ cs)
    (ht : CallKind.takeException ∈ cs) : (VectorResult.prog sites dst value).Calls cs :=
  checkAdvSimd (bumps sites (writeV dst value)) hf ht

theorem gprResultProg {cs : List CallKind} (draws : List Nat) (dst : BitVec 5)
    (value : Model.Regs → BitVec 64) : (GprResult.prog draws dst value).Calls cs :=
  bumps draws (setRegs done)

theorem featureWrap {cs : List CallKind} {F : Type} (f : Model.Feature)
    {spec : BtiStep.ExecSpec F} (h : ∀ x, (spec.prog x).Calls cs) (x : F) :
    ((FeatureProgram.wrap f spec).prog x).Calls cs :=
  test (h x) undef

theorem decodePrefix {cs : List CallKind} (see : Int) (ks : List Nat) {p : Prog}
    (h : p.Calls cs) : (BtiStep.decodePrefix see ks p).Calls cs :=
  setRegs (bumps ks h)

end
end IsaWitness.Forms.Kit.Calls.Heads
