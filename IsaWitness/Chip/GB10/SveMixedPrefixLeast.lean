/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedSummaryFinite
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
private theorem first_change {β : Sort 1} (f : Nat → β) (b : β) (n : Nat)
    (zero : f 0 = b) (diff : f n ≠ b) :
    ∃ i < n, f (i+1) ≠ b ∧ ∀ j ≤ i, f j = b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact False.elim (diff zero)
    | succ n =>
      by_cases h : ∀ j ≤ n, f j = b
      · exact ⟨n,Nat.lt_succ_self _,diff,h⟩
      · obtain ⟨j,bad⟩ := Classical.not_forall.mp h
        have le : j ≤ n := Classical.byContradiction (fun hn => bad (fun l => False.elim (hn l)))
        obtain ⟨i,lt,hit,early⟩ := ih j (Nat.lt_succ_of_le le) (fun eq => bad (fun _ => eq))
        exact ⟨i,by omega,hit,early⟩

theorem gb10_sve_mixed_prefix_least {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {w₂ : BitVec 32} {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some w₂)
    (p₂ : Pattern model) (hp₂ : p₂ ∈ patterns)
    (hit₂ : w₂ &&& p₂.descriptor.mask = p₂.descriptor.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂) :
    final.regs.PSTATE.EL ≠ EL0 → final₂.regs.PSTATE.EL ≠ EL0 →
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    (p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) →
    let xs := dataVATraceV3 (eventDelta s final)
    let ys := dataVATraceV3 (eventDelta s₂ final₂)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    0 < xs.length → 0 < ys.length →
    ∃ (va vb : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (byte : BitVec 8),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set vb 1 e byte v = .error (.User (.Error_ExceptionTaken ())) t ∧
      (
        ∀ (steps other : List (Nat × (BitVec 64 → BitVec 8))),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → BitVec 8) (op : Nat × (BitVec 64 → BitVec 8)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let test := fun (n : Nat) (b : BitVec 8) => ys.map fun row =>
            ((steps.take n).foldl copy (fun _ => b) (addr row),
             (other.take n).foldl copy (fun _ => b) (addr row))
          let passes := fun n => ((test n 0#8 ++ test n 1#8).all fun pair => pair.1 == pair.2) = true
          ∀ n, ¬ passes n → ∃ i < n, (¬ passes (i+1)) ∧
            (∃ old, (steps.take (i+1)).foldl copy old ≠ (other.take (i+1)).foldl copy old) ∧
            ∀ j ≤ i, ∀ old, (steps.take j).foldl copy old = (other.take j).foldl copy old) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_summary_finite H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro steps other accesses bytes copy test passes n fail
  have zero : passes 0 := (law (steps.take 0) (other.take 0)).mp (by simp)
  obtain ⟨i,lt,bad,early⟩ := first_change passes True n (eq_true zero) (fun h => fail (of_eq_true h))
  have miss : ¬ passes (i+1) := fun ok => bad (eq_true ok)
  refine ⟨i,lt,miss,?_,fun j le => (law (steps.take j) (other.take j)).mpr (of_eq_true (early j le))⟩
  apply Classical.byContradiction
  intro no
  apply miss
  apply (law (steps.take (i+1)) (other.take (i+1))).mp
  exact fun old => Classical.byContradiction (fun neq => no ⟨old,neq⟩)

end IsaWitness.Chip.GB10
end
