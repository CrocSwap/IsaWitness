/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Outcome

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.Release
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem bind_ok_e {α β : Type} {x : SailM α} {k : α → SailM β} {s t : State} {b : β}
    (h : (x >>= k) s = .ok b t) : ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind x k s = .ok b t at h
  unfold EStateM.bind at h
  cases hx : x s with
  | error e u => rw [hx] at h; cases h
  | ok a u => rw [hx] at h; exact ⟨a, u, rfl, h⟩

private theorem constant_result {α : Type} {a b : α} {s t : State}
    (h : (pure a : SailM α) s = .ok b t) : b = a := by
  change EStateM.Result.ok a s =
    (EStateM.Result.ok b t : EStateM.Result (Sail.Error exception) State α) at h
  cases h
  rfl

theorem non_svc_ec {e : ArmFull.Exception} {el : BitVec 2} {s t : State}
    {ec : Int} {il : BitVec 1} (ne : e ≠ .Exception_SupervisorCall)
    (ni : e ≠ .Exception_IRQ) (nf : e ≠ .Exception_FIQ)
    (h : AArch64_ExceptionClass e el s = .ok (ec, il) t) :
    0 ≤ ec ∧ ec < 64 ∧ ec ≠ 21 := by
  unfold AArch64_ExceptionClass at h
  obtain ⟨mode, _, _, h⟩ := bind_ok_e h
  obtain ⟨_, _, _, h⟩ := bind_ok_e h
  obtain ⟨⟨n, v⟩, _, init, h⟩ := bind_ok_e h
  have bound : 0 ≤ n ∧ n ≤ 58 ∧ n ≠ 17 ∧ n ≠ 21 := by
    clear h
    cases e <;>
      first | exact absurd rfl ne | exact absurd rfl ni | exact absurd rfl nf | skip
    all_goals
      try obtain ⟨_, _, _, init'⟩ := bind_ok_e init
      first | have eq := constant_result init' | have eq := constant_result init
      cases eq
      decide
  obtain ⟨inc, _, hi, h⟩ := bind_ok_e h
  have incOk : inc = true → 32 ≤ n := by
    intro i
    split at hi
    · rename_i test
      simp only [Bool.or_eq_true, beq_iff_eq, BitVec.toNat_ofNat] at test
      omega
    · have he := constant_result hi
      cases i.symm.trans he
  obtain ⟨_, _, _, h⟩ := bind_ok_e h
  obtain ⟨_, _, _, h⟩ := bind_ok_e h
  obtain ⟨_, _, _, h⟩ := bind_ok_e h
  have out := congrArg Prod.fst (constant_result h)
  dsimp only at out
  have ok : 0 ≤ (if inc then n + 1 else n) ∧ (if inc then n + 1 else n) ≤ 59 ∧
      (if inc then n + 1 else n) ≠ 17 ∧ (if inc then n + 1 else n) ≠ 21 := by
    split
    · next hi' => have := incOk hi'; omega
    · omega
  generalize (if inc then n + 1 else n) = k at ok out
  split at out <;> omega

end IsaWitness.Std.Release
