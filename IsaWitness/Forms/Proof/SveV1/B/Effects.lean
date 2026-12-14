module
public import IsaWitness.Forms.Proof.SveV1.B.Gate

public section
namespace IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.Std ByteAccessData
set_option autoImplicit false
set_option maxRecDepth 12000

namespace St1bBi
open IsaWitness.Std.SveV1.St1bBi
private theorem validFinish (x : Fields) (vl : Nat) : Effects false choices (finish x vl) := by
  unfold finish
  refine Effects.choose (by decide) trivial fun b => Effects.sized fun mask =>
    Effects.choose (by decide) trivial fun init => ?_
  unfold access
  apply Effects.descriptor _ _ (by decide)
  intro d
  have ok (ptr : BitVec 64) (src : BitVec vl) : Effects false choices (transfer x mask d ptr src) :=
    Effects.store_ok _ _ _ _ _ _
  exact Effects.base _ _ (by decide) (ok b init)
    (Effects.peek fun ptr => Effects.sized (ok ptr))

theorem allEffects : program.Every (Effects false choices) := by
  intro c hc real inst x
  have both (b : Bool) : Effects false choices (BtiStep.decodePrefix 2148 [] (body b x)) := by
    unfold body
    apply Effects.decoded
    intro vl
    apply Effects.guarded
    exact Effects.access (by decide) (by decide) (by decide) (validFinish x vl)
  rcases List.mem_cons.mp hc with rfl | h
  · exact both false
  · rw [List.mem_singleton.mp h]
    exact both true
end St1bBi

namespace St1bBr
open IsaWitness.Std.SveV1.St1bBr
private theorem validFinish (x : Fields) (vl : Nat) : Effects false choices (finish x vl) := by
  unfold finish
  refine Effects.choose (by decide) trivial fun b => Effects.sized fun mask =>
    Effects.choose (by decide) trivial fun off => Effects.choose (by decide) trivial fun init => ?_
  unfold access
  apply Effects.descriptor _ _ (by decide)
  intro d
  have ok (ptr : BitVec 64 × BitVec 64) (src : BitVec vl) : Effects false choices
      (transfer x mask d ptr src) :=
    Effects.store_ok _ _ _ _ _ _
  exact Effects.base _ _ (by decide) (ok (b,off) init) (Effects.peek fun ptr =>
    Effects.peek fun v => Effects.sized (ok (ptr,v)))

theorem allEffects : program.Every (Effects false choices) := by
  intro c hc real inst x
  have both (b : Bool) : Effects false choices (BtiStep.decodePrefix 2095 [] (body b x)) := by
    unfold body
    apply Effects.decoded
    intro vl
    apply Effects.guarded
    split
    · exact Effects.undef
    exact Effects.access (by decide) (by decide) (by decide) (validFinish x vl)
  rcases List.mem_cons.mp hc with rfl | h
  · exact both false
  · rw [List.mem_singleton.mp h]
    exact both true
end St1bBr

namespace Ld1bBi
open IsaWitness.Std.SveV1.Ld1bBi
private theorem validFinish (x : Fields) (vl : Nat) : Effects true choices (finish x vl) := by
  unfold finish
  refine Effects.choose (by decide) trivial fun b => Effects.sized fun mask =>
    Effects.choose (by decide) trivial fun init => Effects.choose (by decide) trivial fun data => ?_
  unfold access
  apply Effects.descriptor _ _ (by decide)
  intro d
  have ok (ptr : BitVec 64) : Effects true choices (transfer x mask init data d ptr) :=
    Effects.load_ok _ _ _ _ _ _ _ (by decide)
  exact Effects.base _ _ (by decide) (ok b) (Effects.peek ok)

theorem allEffects : program.Every (Effects true choices) := by
  intro c hc real inst x
  have both (b : Bool) : Effects true choices (BtiStep.decodePrefix 1960 [] (body b x)) := by
    unfold body
    apply Effects.decoded
    intro vl
    apply Effects.guarded
    exact Effects.access (by decide) (by decide) (by decide) (validFinish x vl)
  rcases List.mem_cons.mp hc with rfl | h
  · exact both false
  · rw [List.mem_singleton.mp h]
    exact both true
end Ld1bBi

namespace Ld1bBr
open IsaWitness.Std.SveV1.Ld1bBr
private theorem validFinish (x : Fields) (vl : Nat) : Effects true choices (finish x vl) := by
  unfold finish
  refine Effects.choose (by decide) trivial fun b => Effects.sized fun mask =>
    Effects.choose (by decide) trivial fun init => Effects.choose (by decide) trivial fun data =>
      Effects.choose (by decide) trivial fun off => ?_
  unfold access
  apply Effects.descriptor _ _ (by decide)
  intro d
  have ok (ptr : BitVec 64 × BitVec 64) : Effects true choices (transfer x mask init data d ptr) :=
    Effects.load_ok _ _ _ _ _ _ _ (by decide)
  exact Effects.base _ _ (by decide) (ok (b,off)) (Effects.peek fun ptr =>
    Effects.peek fun v => ok (ptr,v))

theorem allEffects : program.Every (Effects true choices) := by
  intro c hc real inst x
  have both (b : Bool) : Effects true choices (BtiStep.decodePrefix 1899 [] (body b x)) := by
    unfold body
    apply Effects.decoded
    intro vl
    apply Effects.guarded
    split
    · exact Effects.undef
    exact Effects.access (by decide) (by decide) (by decide) (validFinish x vl)
  rcases List.mem_cons.mp hc with rfl | h
  · exact both false
  · rw [List.mem_singleton.mp h]
    exact both true
end Ld1bBr
end IsaWitness.Forms.Impl.Forms.Sve
