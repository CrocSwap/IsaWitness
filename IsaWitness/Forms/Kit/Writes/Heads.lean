module
public import IsaWitness.Forms.Kit.Writes.Rules

/-!
# Write-footprint rules for the kit program heads (`SimdReg`, `VectorResult`, `GprResult`,
`BtiStep`)
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Writes.Heads
public section
open IsaWitness.Forms.Kit.Writes.Rules

theorem storeWith {ws : List Loc} (i : Fin 32) {n : Nat} (value : State → BitVec n)
    (vlen : Model.Regs → Int) (hz : Loc.z i ∈ ws) :
    (SimdReg.storeWith i value vlen).Writes ws :=
  choose fun _ => setRegs (sub_cons hz sub_nil) done

theorem testRegs {ws : List Loc} {c : Model.Regs → Bool} {yes no : Prog} (hy : yes.Writes ws)
    (hn : no.Writes ws) : (SimdAccess.testRegs c yes no).Writes ws :=
  test hy hn

theorem writeV {ws : List Loc} {n : Nat} (i : Fin 32) (value : Model.Regs → BitVec n)
    (hz : Loc.z i ∈ ws) : (SimdReg.writeV i value).Writes ws := by
  unfold SimdReg.writeV
  exact testRegs (lengthSetup _ (askEnabled fun _ => storeWith _ _ _ hz))
    (lengthSetup _ (askEnabled fun _ => storeWith _ _ _ hz))

theorem vectorResultProg {ws : List Loc} {n : Nat} (sites : List Nat) (dst : Fin 32)
    (value : Model.Regs → BitVec n) (hz : Loc.z dst ∈ ws) :
    (VectorResult.prog sites dst value).Writes ws :=
  checkAdvSimd (bumps sites (writeV dst value hz))

theorem gprResultProg {ws : List Loc} (draws : List Nat) (dst : BitVec 5)
    (value : Model.Regs → BitVec 64) (hg : ∀ l ∈ LdstKit.xFp dst, l ∈ ws) :
    (GprResult.prog draws dst value).Writes ws :=
  bumps draws (setRegs hg done)

theorem featureWrap {ws : List Loc} {F : Type} (f : Model.Feature)
    {spec : BtiStep.ExecSpec F} (h : ∀ x, (spec.prog x).Writes ws) (x : F) :
    ((FeatureProgram.wrap f spec).prog x).Writes ws :=
  test (h x) undef

theorem decodePrefix {ws : List Loc} (see : Int) (ks : List Nat) {p : Prog} (h : p.Writes ws)
    (hs : Loc.bInt Model.Bank_Int.SEE ∈ ws) : (BtiStep.decodePrefix see ks p).Writes ws :=
  setRegs (see_sub hs) (bumps ks h)

end
end IsaWitness.Forms.Kit.Writes.Heads
