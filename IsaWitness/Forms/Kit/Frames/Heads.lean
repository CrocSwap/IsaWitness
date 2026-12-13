module
public import IsaWitness.Forms.Kit.Frames.Rules

/-!
# Frame-preservation rules for the kit program heads
(`SimdReg`, `VectorResult`, `GprResult`, `BtiStep`)
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Frames.Heads
public section
open IsaWitness.Forms.Kit.Frames.Rules

theorem storeWith (i : Fin 32) {n : Nat} (value : State → BitVec n) (vlen : Model.Regs → Int) :
    (SimdReg.storeWith i value vlen).FramesOK :=
  choose fun _ => setRegs (fun s r => SimdReg.updateZ_frames i _ r) done

theorem testRegs {c : Model.Regs → Bool} {yes no : Prog} (hy : yes.FramesOK)
    (hn : no.FramesOK) : (SimdAccess.testRegs c yes no).FramesOK :=
  test hy hn

theorem writeV {n : Nat} (i : Fin 32) (value : Model.Regs → BitVec n) :
    (SimdReg.writeV i value).FramesOK := by
  unfold SimdReg.writeV
  exact testRegs (lengthSetup _ (askEnabled fun _ => storeWith _ _ _))
    (lengthSetup _ (askEnabled fun _ => storeWith _ _ _))

theorem vectorResultProg {n : Nat} (sites : List Nat) (dst : Fin 32)
    (value : Model.Regs → BitVec n) : (VectorResult.prog sites dst value).FramesOK :=
  checkAdvSimd (bumps sites (writeV dst value))

theorem gprResultProg (draws : List Nat) (dst : BitVec 5) (value : Model.Regs → BitVec 64) :
    (GprResult.prog draws dst value).FramesOK :=
  bumps draws (setRegs (fun _ => GprResult.frames dst value) done)

theorem featureWrap {F : Type} (f : Model.Feature) {spec : BtiStep.ExecSpec F}
    (h : ∀ x, (spec.prog x).FramesOK) (x : F) :
    ((FeatureProgram.wrap f spec).prog x).FramesOK :=
  test (h x) undef

theorem decodePrefix (see : Int) (ks : List Nat) {p : Prog} (h : p.FramesOK) :
    (BtiStep.decodePrefix see ks p).FramesOK :=
  setRegs (fun _ => BtiStep.see_frames see) (bumps ks h)

end
end IsaWitness.Forms.Kit.Frames.Heads
