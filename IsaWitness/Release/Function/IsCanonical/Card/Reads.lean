/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Card.St
public import IsaWitness.Release.Function.IsCanonical.Card.Calls
public import IsaWitness.Release.Export.LineCert.LoopRun

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Call IsaWitness.Std.UserView.Abi
open IsaWitness.Release.Export IsaWitness.Release.Export.LineCert
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.Export.UserCallView (userCallView)
namespace IsaWitness.Release.Function.IsCanonical.Card
set_option autoImplicit false


private theorem byteOfRead (v : View) (p : VA) (n x : Nat)
    (hr : readLE v p n = some x) (i : Nat) (hi : i < n) :
    v.mem (addr p i) = some (BitVec.ofNat 8 (x / 2 ^ (8 * i))) := by
  induction n generalizing p x i with
  | zero => omega
  | succ n ih =>
    simp only [readLE, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at hr
    obtain ⟨b, hb, y, hy, eq⟩ := hr
    have hx := Option.some.inj eq
    subst x
    have bound := b.isLt
    cases i with
    | zero =>
      rw [show addr p 0 = p from BitVec.add_zero _, hb]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      omega
    | succ i =>
      rw [show addr p (i + 1) = addr (addr p 1) i by
        unfold addr
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1]]
      rw [ih _ _ hy i (by omega), Nat.mul_succ, Nat.add_comm (8 * i), Nat.pow_add,
        ← Nat.div_div_eq_div_mul, show (b.toNat + 256 * y) / 2 ^ 8 = y by omega]

theorem bytesOfRead {N : Nat} (v : View) (p : VA) (n : Nat) (w : BitVec N)
    (hr : readLE v p n = some w.toNat) (i : Nat) (hi : i < n) :
    v.mem (addr p i) = some (Push.Ent.le w i) := by
  rw [byteOfRead v p n _ hr i hi]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [Push.Ent.le, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

open IsaWitness.Std.Translate

theorem readableOfByte {s : State} {x : VA} (h : (el0ReadByte? s x).isSome = true) :
    (el0ReadPA? s x).isSome = true := by
  cases hc : cfgAt s x with
  | none => simp [el0ReadByte?, hc] at h
  | some c =>
    cases ho : okResult (translate c (memOf s) ⟨false, true, false, true⟩ x) with
    | none => simp [el0ReadByte?, hc, ho] at h
    | some p => simp [el0ReadPA?, hc, ho]

end IsaWitness.Release.Function.IsCanonical.Card
