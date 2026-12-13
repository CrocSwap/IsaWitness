module
public import IsaWitness.Forms.Kit.ViewQuiet.Rules

/-!
# View-quiet rules for the kit program heads
(`SimdReg`, `VectorResult`, `GprResult`, `BtiStep`)
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms

namespace IsaWitness.Forms.Kit.ViewQuiet.Heads
public section
open IsaWitness.Forms.Kit.ViewQuiet.Rules

theorem storeWith (i : Fin 32) {n : Nat} (value : State → BitVec n) (vlen : Model.Regs → Int) :
    VQ (Impl.SimdReg.storeWith i value vlen) :=
  choose fun _ => setRegs_late late_done

theorem testRegs {c : Model.Regs → Bool} {yes no : Prog} (hy : VQ yes) (hn : VQ no) :
    VQ (Impl.SimdAccess.testRegs c yes no) :=
  test hy hn

theorem writeV {n : Nat} (i : Fin 32) (value : Model.Regs → BitVec n) :
    VQ (Impl.SimdReg.writeV i value) := by
  unfold Impl.SimdReg.writeV
  exact testRegs (lengthSetup _ (askEnabled fun _ => storeWith _ _ _))
    (lengthSetup _ (askEnabled fun _ => storeWith _ _ _))

theorem vectorResultProg {n : Nat} (sites : List Nat) (dst : Fin 32)
    (value : Model.Regs → BitVec n) : VQ (Impl.VectorResult.prog sites dst value) :=
  checkAdvSimd (bumps sites (writeV dst value))

theorem gprResultProg (draws : List Nat) (dst : BitVec 5) (value : Model.Regs → BitVec 64) :
    VQ (Impl.GprResult.prog draws dst value) :=
  bumps draws (setRegs_late late_done)

theorem featureWrap {F : Type} (f : Model.Feature) {spec : Impl.BtiStep.ExecSpec F}
    (h : ∀ x, VQ (spec.prog x)) (x : F) : VQ ((Impl.FeatureProgram.wrap f spec).prog x) :=
  test (h x) undef

theorem decodePrefix (see : Int) (ks : List Nat) {p : Prog} (h : VQ p) :
    VQ (Impl.BtiStep.decodePrefix see ks p) :=
  setRegs_disj disj_see (bumps ks h)

end
end IsaWitness.Forms.Kit.ViewQuiet.Heads
