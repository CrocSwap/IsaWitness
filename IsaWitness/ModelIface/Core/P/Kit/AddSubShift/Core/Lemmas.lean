/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.AddSubShift.Core.Defs
import IsaWitness.ModelIface.Core.P.Kit.AddSubShift.Core.Defs

public noncomputable section

/-! ADD/SUB (shifted register) lemmas used by the Kit step kits (`GprResult`, `LoadStore.Single`),
moved down from
`Forms.AddSubShift.Core` (port layering fix; names unchanged). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
set_option autoImplicit false

namespace IsaWitness.Std.Forms.AddSubShift

theorem setIf_get (v : Vector (BitVec 64) 31) (i : Nat) (x : BitVec 64) (h : i < 31) :
    (v.setIfInBounds i x)[i] = x := by
  simp [Vector.setIfInBounds, Vector.getElem_set]

theorem set_back (v : Vector (BitVec 64) 31) (i : Nat) (a : BitVec 64) (h : i < 31) :
    (v.setIfInBounds i a).set i v[i] h = v := by
  ext j hj
  by_cases hij : i = j
  · subst hij; simp [Vector.getElem_set]
  · simp [Vector.getElem_set, Vector.getElem_setIfInBounds, hij]

theorem set_after (v : Vector (BitVec 64) 31) (i : Nat) (a : BitVec 64) (h : i < 31) :
    (v.setIfInBounds i a).set i a h = v.setIfInBounds i a := by
  ext j hj
  by_cases hij : i = j
  · subst hij; simp [Vector.getElem_set, Vector.getElem_setIfInBounds]
  · simp [Vector.getElem_set, Vector.getElem_setIfInBounds, hij]

theorem readsList_bti : ∀ l ∈ BtiStep.btiReads, l ∈ readsList := fun _ hl =>
    List.mem_append_right _ hl

theorem mem_gpr (i : Fin 31) : Loc.gpr i ∈ readsList :=
  List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩)

theorem gpr_agree {r r' : Regs} (h : Agree readsList r r') (n : Nat) : r.gpr[n]? = r'.gpr[n]? := by
  by_cases hn : n < 31
  · simp only [Vector.getElem?_eq_getElem hn]
    exact congrArg some (agree_gpr h ⟨n, hn⟩ (mem_gpr _))
  · simp [hn]

theorem rd64_agree (n : BitVec 5) {r r' : Regs} (h : Agree readsList r r') : rd64 n r = rd64 n r' :=
    by
  simp only [rd64, gpr_agree h]

theorem rd32_agree (n : BitVec 5) {r r' : Regs} (h : Agree readsList r r') : rd32 n r = rd32 n r' :=
    by
  simp only [rd32, gpr_agree h]

end IsaWitness.Std.Forms.AddSubShift
