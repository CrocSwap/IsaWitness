module
public import IsaWitness.Forms.Kit.Raises.Rules
public import IsaWitness.Forms.Kit.Raises.Data

/-!
# Raise-kind family lemmas for the most used kit programs and case wrappers (D685/D686)

`AllProgs`-shaped lemmas for the case wrappers (`BtiStep.cases`, `EodCases.cases`), and closed
lemmas for the kit programs that make a form's body (`SimdReg.writeV`, `VectorResult.prog`,
`GprResult.prog`, `FeatureProgram.wrap`). A form's `raiseKinds_ok` is then one case-wrapper
lemma applied to its body's lemma.
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Raises.Heads
public section
open IsaWitness.Forms.Kit.Raises.Rules

variable {rs : List RaiseKind} {F : Type}

theorem storeWith (i : Fin 32) {n : Nat} (value : State → BitVec n) (vlen : Model.Regs → Int) :
    (SimdReg.storeWith i value vlen).Raises rs :=
  .choose fun _ => .setRegs .done

theorem testRegs {c : Model.Regs → Bool} {yes no : Prog} (hy : yes.Raises rs) (hn : no.Raises rs) :
    (SimdAccess.testRegs c yes no).Raises rs :=
  .test hy hn

theorem writeV {n : Nat} (i : Fin 32) (value : Model.Regs → BitVec n) :
    (SimdReg.writeV i value).Raises rs := by
  unfold SimdReg.writeV
  exact testRegs (lengthSetup _ (askEnabled fun _ => storeWith _ _ _))
    (lengthSetup _ (askEnabled fun _ => storeWith _ _ _))

theorem vectorResultProg (hU : UndefOK rs) {n : Nat} (sites : List Nat) (dst : Fin 32)
    (value : Model.Regs → BitVec n) : (VectorResult.prog sites dst value).Raises rs :=
  checkAdvSimd hU (bumps sites (writeV dst value))

theorem gprResultProg (draws : List Nat) (dst : BitVec 5) (value : Model.Regs → BitVec 64) :
    (GprResult.prog draws dst value).Raises rs :=
  bumps draws (.setRegs .done)

theorem featureWrap (hU : UndefOK rs) (f : Model.Feature) {spec : BtiStep.ExecSpec F}
    (h : ∀ x, (spec.prog x).Raises rs) (x : F) : ((FeatureProgram.wrap f spec).prog x).Raises rs :=
  .test (h x) (undef hU)

theorem decodePrefix (see : Int) (ks : List Nat) {p : Prog} (h : p.Raises rs) :
    (BtiStep.decodePrefix see ks p).Raises rs :=
  .setRegs (bumps ks h)

/-- `BtiStep.cases`: every case program raises within `rs` when the execute does. -/
theorem btiCases {E : BtiStep.ExecSpec F} {see : Int} {ks : List Nat}
    (h : ∀ x, (E.prog x).Raises rs) :
    ∀ c ∈ BtiStep.cases E see ks, ∀ (real : Type) [Model.SailReal real] (x : F),
      (c.prog real x).Raises rs := by
  intro c hc real _ x
  simp only [BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decodePrefix _ _ (h x)
  · exact decodePrefix _ _ (.test (.call fun _ => h x) (h x))

/-- `EodCases.cases`: the same for end-of-decode forms. -/
theorem eodCases {D : Bool → F → Prog} {see : Int} {ks : List Nat}
    (h : ∀ b x, (D b x).Raises rs) :
    ∀ c ∈ EodCases.cases D see ks, ∀ (real : Type) [Model.SailReal real] (x : F),
      (c.prog real x).Raises rs := by
  intro c hc real _ x
  simp only [EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact decodePrefix _ _ (h _ x)

/-- `FieldReadyBtiStep.cases`: choice sites that depend on the fields. -/
theorem fieldReadyCases {E : BtiStep.ExecSpec F} {see : Int} {sites : F → List Nat}
    (h : ∀ x, (E.prog x).Raises rs) :
    ∀ c ∈ FieldReadyBtiStep.cases E see sites, ∀ (real : Type) [Model.SailReal real] (x : F),
      (c.prog real x).Raises rs := by
  intro c hc real _ x
  simp only [FieldReadyBtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decodePrefix _ _ (h x)
  · exact decodePrefix _ _ (.test (.call fun _ => h x) (h x))

end
end IsaWitness.Forms.Kit.Raises.Heads
