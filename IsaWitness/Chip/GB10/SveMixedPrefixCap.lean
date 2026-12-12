/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedSummaryFinite
public import IsaWitness.Chip.GB10.SveFullTraceRetires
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
theorem gb10_sve_mixed_prefix_cap {real : Type} [SailReal real]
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
          let cuts := List.range (max steps.length other.length + 1)
          let probe := fun (ops : List (Nat × (BitVec 64 → BitVec 8))) (n : Nat) (b : BitVec 8) =>
            (ops.take n).foldl copy (fun _ => b)
          let history := fun ops => cuts.map fun n => (probe ops n 0#8,probe ops n 1#8)
          let check := fun (a b : (BitVec 64 → BitVec 8) × (BitVec 64 → BitVec 8)) =>
            ((ys.map fun r => (a.1 (addr r),b.1 (addr r))) ++
              (ys.map fun r => (a.2 (addr r),b.2 (addr r)))).all fun p => p.1 == p.2
          ((∀ n old, (steps.take n).foldl copy old = (other.take n).foldl copy old) ↔
            (((history steps).zip (history other)).all fun p => check p.1 p.2) = true)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_summary_finite H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro steps other accesses bytes copy cuts probe history check
  let l := fun n => (probe steps n 0#8,probe steps n 1#8)
  let r := fun n => (probe other n 0#8,probe other n 1#8)
  have zipped (ns : List Nat) :
      (((ns.map l).zip (ns.map r)).all fun p => check p.1 p.2) = true ↔
      ∀ n ∈ ns, check (l n) (r n) = true := by
    induction ns with
    | nil => simp
    | cons n ns ih =>
      rw [List.map_cons,List.map_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true,ih]
      exact ⟨fun h k hk => by
        rcases List.mem_cons.mp hk with eq | mem
        · subst k; exact h.1
        · exact h.2 k mem,
        fun h => ⟨h n List.mem_cons_self,fun k hk => h k (List.mem_cons_of_mem _ hk)⟩⟩
  have spec (n : Nat) : (∀ old, (steps.take n).foldl copy old = (other.take n).foldl copy old) ↔
      check (l n) (r n) = true := law (steps.take n) (other.take n)
  constructor
  · exact fun all => (zipped cuts).mpr (fun n _ => (spec n).mp (all n))
  intro pass n old
  let k := max steps.length other.length
  have eq (j : Nat) (le : j ≤ k) := (spec j).mpr ((zipped cuts).mp pass j (List.mem_range.mpr (Nat.lt_succ_of_le le))) old
  by_cases small : n ≤ k
  · exact eq n small
  have last := eq k (Nat.le_refl _)
  unfold k at small last
  rw [List.take_of_length_le (by omega : steps.length ≤ n),
    List.take_of_length_le (by omega : other.length ≤ n)]
  rwa [List.take_of_length_le (Nat.le_max_left _ _),List.take_of_length_le (Nat.le_max_right _ _)] at last
end IsaWitness.Chip.GB10
end
