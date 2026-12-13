module
/-
Copyright (c) 2023 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author(s): Shilpi Goel, Siddharth Bhat, Arthur Adjedj
-/
-- perf postpass L3: the match_bv/bvpat syntax (meta, needs Lean) is removed; the model
-- never uses it.
@[expose] public section
open BitVec

abbrev dite_gather {α : Sort u} {old : Prop} (c : Prop) [h : Decidable c]
        (t : old ∧ c → α) (e : old ∧ ¬ c → α) (ho : old) : α :=
  if hc : c then
    t (And.intro ho hc)
  else
    e (And.intro ho hc)

end
