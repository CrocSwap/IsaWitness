/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveChainPendingBound
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
private theorem weighted_subset (f : Nat → Nat) (xs ys : List Nat)
    (nd : xs.Nodup) (sub : xs ⊆ ys) : (xs.map f).sum ≤ (ys.map f).sum := by
  have perm {lhs bs : List Nat} (p : lhs.Perm bs) : lhs.sum = bs.sum := by
    induction p with
    | nil => rfl
    | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
    | swap => simp only [List.sum_cons]; omega
    | trans _ _ a b => exact a.trans b
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    have eq := perm ((List.perm_cons_erase (sub (List.mem_cons_self ..))).map f)
    rw [eq,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    apply Nat.add_le_add_left
    apply ih _ tail
    intro y h
    have diff : y ≠ x := fun e => absent (e ▸ h)
    exact (List.mem_erase_of_ne diff).mpr (sub (List.mem_cons_of_mem _ h))

theorem gb10_sve_pending_dense {real : Type} [SailReal real]
    (attempts : List (State × State))
    (selected : ∀ pair ∈ attempts,
      let s := pair.1
      let final := pair.2
      ∃ (w : BitVec 32) (c : Translate.Cfg) (acc : AccessDescriptor) (p : Pattern model),
        SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
        Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧ WBMap s ∧
        s.regs._PC.toNat % 4 = 0 ∧ fetchWord? s s.regs._PC = some w ∧ p ∈ patterns ∧
        w &&& p.descriptor.mask = p.descriptor.value ∧
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
        final.regs.PSTATE.EL ≠ EL0) :
    let rows := fun pair : State × State => dataVATraceV3 (eventDelta pair.1 pair.2)
    let counts := attempts.map fun pair => (rows pair).length
    (∀ n ∈ counts, 0 < n) → counts.Pairwise (· < ·) →
    ∀ project : Option Nat → BitVec 64,
    let pending := attempts.map fun pair =>
      let xs := (rows pair).map fun r => (r.2.2,project r.1,r.2.1)
      (List.range' 1 ((rows pair).length - 1)).map fun k => xs.take k
    pending.flatten.length = 105 → ∀ k : Nat, 2 ≤ k → k ≤ 15 → k ∈ counts := by
  intro rows counts positive increasing project pending total k lo hi
  have sizes : pending.map List.length = counts.map (· - 1) :=
    (gb10_sve_chain_pending_bound attempts selected positive increasing project).2.2.1
  rw [List.length_flatten,sizes] at total
  apply Classical.byContradiction
  intro missing
  have upper : ∀ n ∈ counts, n < 16 := by
    intro n mem
    obtain ⟨pair,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨w,c,acc,p,H,matched,host,wb,aligned,view,hp,hit,ok,above⟩ := selected pair h
    exact (gb10_sve_full_trace_retires H matched host wb aligned view p hp hit ok).1 above
  have sub : k :: counts ⊆ List.range' 1 15 := by
    intro i h
    rw [List.mem_range'_1]
    rcases List.mem_cons.mp h with rfl | mem
    · constructor <;> omega
    · exact ⟨positive i mem,upper i mem⟩
  have nd : (k :: counts).Nodup :=
    List.nodup_cons.mpr ⟨missing,increasing.imp fun h => Nat.ne_of_lt h⟩
  have bound := weighted_subset (· - 1) _ _ nd sub
  rw [List.map_cons,List.sum_cons,total,
    show ((List.range' 1 15).map (· - 1)).sum = 105 by decide] at bound
  omega

end IsaWitness.Chip.GB10
end
