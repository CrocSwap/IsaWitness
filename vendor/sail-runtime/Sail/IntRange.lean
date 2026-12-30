/-
Sail and the Sail architecture models here, comprising all files and
directories except the ASL-derived Sail code in the aarch64 directory,
the logo in the etc/logo/ directory (by Jean Pichon, under CC0), and
various exceptions detailed in THIRD_PARTY_FILES.md are subject to the
BSD two-clause licence below.

The ASL derived parts of the ARMv8.3 specification in
aarch64/no_vector and aarch64/full are copyright ARM Ltd.

This work was partially supported by EPSRC grant EP/K008528/1
REMS: Rigorous Engineering for Mainstream Systems, an ARM iCASE award,
EPSRC IAA KTF funding, and donations from Arm. This project has
received funding from the European Research Council (ERC) under the
European Union’s Horizon 2020 research and innovation programme (grant
agreement No 789108, ELVER).

This software was developed by SRI International and the University of
Cambridge Computer Laboratory (Department of Computer Science and
Technology) under DARPA/AFRL contracts FA8650-18-C-7809 ("CIFV")
and FA8750-10-C-0237 ("CTSRD").

-----

Sail

Copyright (c) 2013-2025
  Kathyrn Gray
  Shaked Flur
  Stephen Kell
  Gabriel Kerneis
  Robert Norton-Wright
  Christopher Pulte
  Peter Sewell
  Alasdair Armstrong
  Brian Campbell
  Thomas Bauereiss
  Anthony Fox
  Jon French
  Dominic Mulligan
  Stephen Kell
  Mark Wassell
  Alastair Reid (Arm Ltd)

All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions
are met:
1. Redistributions of source code must retain the above copyright
   notice, this list of conditions and the following disclaimer.
2. Redistributions in binary form must reproduce the above copyright
   notice, this list of conditions and the following disclaimer in
   the documentation and/or other materials provided with the
   distribution.

THIS SOFTWARE IS PROVIDED BY THE AUTHOR AND CONTRIBUTORS ``AS IS''
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED
TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A
PARTICULAR PURPOSE ARE DISCLAIMED.  IN NO EVENT SHALL THE AUTHOR OR
CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF
USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND
ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT
OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF
SUCH DAMAGE.
-/

module

public import Init

@[expose] public section

-- Inclusive ranges

structure IntRange where
  start : Int := 0
  stop  : Int
  step  : Int := 1
  step_pos : step ≠ 0 := by omega

namespace IntRange

instance instMemIntRange : Membership Int IntRange where
  mem r i := (if r.step > 0 then r.start ≤ i ∧ i ≤ r.stop else r.stop ≤ i ∧ i ≤ r.start ) ∧ (i - r.start) % r.step = 0

instance : DecidableRel (fun (i : Int) (r : IntRange) => i ∈ r) := fun i r => by
  change Decidable ((if r.step > 0 then r.start ≤ i ∧ i ≤ r.stop
                     else r.stop ≤ i ∧ i ≤ r.start) ∧ (i - r.start) % r.step = 0)
  split <;> infer_instance

theorem toNat_le {n : Nat} : Int.toNat m ≤ n ↔ m ≤ n := by
  rw [Int.ofNat_le.symm, Int.toNat_eq_max, Int.max_le]; exact and_iff_left (Int.natCast_nonneg _)

theorem lt_toNat {m : Nat} : m < Int.toNat n ↔ (m : Int) < n := by rw [← Int.not_le, ← Nat.not_le, toNat_le]

-- Copied from Mathlib
theorem toNat_lt_toNat {a b : Int} (hb : 0 < b) : Int.toNat a < Int.toNat b ↔ a < b where
  mp h := by cases a; exact lt_toNat.1 h; exact Int.lt_trans (Int.neg_of_sign_eq_neg_one rfl) hb
  mpr h := by rw [lt_toNat]; cases a; exact h; exact hb

@[inline] protected def forIn' [Monad m] (range : IntRange) (init : β)
    (f : (i : Int) → i ∈ range → β → m (ForInStep β)) : m β :=
  let rec @[specialize] loop (b : β) (i : Int)
      (hs : (i - range.start) % range.step = 0) : m β := do
    if h : i ∈ range then
      match (← f i h b) with
      | .done b  => pure b
      | .yield b =>
        have := range.step_pos
        loop b (i + range.step) (by rw [Int.add_comm, Int.add_sub_assoc]; simp_all)
    else
      pure b
  termination_by if range.step > 0 then (range.stop - i + 1).toNat else (i - range.stop + 1).toNat
  decreasing_by
    have hne := range.step_pos
    have hm : i ∈ range := by assumption
    change (if range.step > 0 then range.start ≤ i ∧ i ≤ range.stop
            else range.stop ≤ i ∧ i ≤ range.start) ∧ _ at hm
    by_cases hp : range.step > 0
    · simp only [if_pos hp] at hm ⊢
      omega
    · simp only [if_neg hp] at hm ⊢
      omega

  have := range.step_pos
  loop init range.start (by simp)

instance [Monad m] : ForIn' m IntRange Int inferInstance where
  forIn' := IntRange.forIn'

-- No separate `ForIn` instance is required because it can be derived from `ForIn'`.

@[inline] protected def forM [Monad m] (range : IntRange) (f : Int → m PUnit) : m PUnit :=
  let rec @[specialize] loop (i : Int): m PUnit := do
    if i ∈ range then
      f i
      have := range.step_pos
      loop (i + range.step)
    else
      pure ⟨⟩
  termination_by if range.step > 0 then (range.stop - i + 1).toNat else (i - range.stop + 1).toNat
  decreasing_by
    have hne := range.step_pos
    have hm : i ∈ range := by assumption
    change (if range.step > 0 then range.start ≤ i ∧ i ≤ range.stop
            else range.stop ≤ i ∧ i ≤ range.start) ∧ _ at hm
    by_cases hp : range.step > 0
    · simp only [if_pos hp] at hm ⊢
      omega
    · simp only [if_neg hp] at hm ⊢
      omega
  have := range.step_pos
  loop range.start

instance [Monad m] : ForM m IntRange Int where
  forM := IntRange.forM

syntax:max "[" withoutPosition(":" term) "]i" : term
syntax:max "[" withoutPosition(term ":" term) "]i" : term
syntax:max "[" withoutPosition(":" term ":" term) "]i" : term
syntax:max "[" withoutPosition(term ":" term ":" term) "]i" : term

macro_rules
  | `([ : $stop]i) => `({ stop := $stop, step_pos := by decide : IntRange })
  | `([ $start : $stop ]i) => `({ start := $start, stop := $stop, step_pos := by decide : IntRange })
  | `([ $start : $stop : $step ]i) => `({ start := $start, stop := $stop, step := $step : IntRange })
  | `([ : $stop : $step ]i) => `({ stop := $stop, step := $step : IntRange })

end IntRange
