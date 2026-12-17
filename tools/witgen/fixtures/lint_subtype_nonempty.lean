/- Negative fixture (reviewer-2 C1): `bad_F` moves its precondition into a subtype binder and
states no `bad_F_nonempty`; `good_F` does. `lint` must FAIL exactly once (exit 1). -/
theorem good_F (p : {q : Nat // q < 8}) : p.1 < 8 := p.2

theorem good_F_nonempty : Nonempty {q : Nat // q < 8} := ⟨⟨0, by decide⟩⟩

theorem bad_F (p : {q : Nat // q < 0}) : False := absurd p.2 (Nat.not_lt_zero _)
