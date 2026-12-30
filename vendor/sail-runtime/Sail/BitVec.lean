module
/-
Copyright (c) 2023 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author(s): Shilpi Goel, Siddharth Bhat, Arthur Adjedj
-/
-- From rems-project/sail 446fb477, src/sail_lean_backend/Sail/BitVec.lean. Changed by Crocodile Labs Inc.:
-- only `dite_gather` is kept. The match_bv/bvpat syntax is removed, because the model never uses it.
@[expose] public section
open BitVec

abbrev dite_gather {α : Sort u} {old : Prop} (c : Prop) [h : Decidable c]
        (t : old ∧ c → α) (e : old ∧ ¬ c → α) (ho : old) : α :=
  if hc : c then
    t (And.intro ho hc)
  else
    e (And.intro ho hc)

end
