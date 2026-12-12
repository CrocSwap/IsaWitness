/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedPrefixCheck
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
theorem gb10_sve_mixed_prefix_idle {real : Type} [SailReal real]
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
        ∀ (l r : List (Nat × (BitVec 64 → BitVec 8))),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → BitVec 8) (op : Nat × (BitVec 64 → BitVec 8)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let check := fun steps other : List (Nat × (BitVec 64 → BitVec 8)) =>
            let test := fun b : BitVec 8 => ys.map fun row =>
              (steps.foldl copy (fun _ => b) (addr row),other.foldl copy (fun _ => b) (addr row))
            ((test 0#8 ++ test 1#8).all fun pair => pair.1 == pair.2)
          let passes := fun a b : List (Nat × (BitVec 64 → BitVec 8)) =>
            (List.range (max a.length b.length)).all fun i => check (a.take (i+1)) (b.take (i+1))
          l.length = r.length →
          ∀ (a b idle : List (Nat × (BitVec 64 → BitVec 8))),
            (∀ op ∈ idle, op.1 = 0) →
            passes (l ++ a) (r ++ b) = true →
            passes (l ++ idle ++ a) (r ++ idle ++ b) = true) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_prefix_check H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro l r accesses bytes copy check passes len a b idle zero good
  have skip (ops : List (Nat × (BitVec 64 → BitVec 8))) (z : ∀ op ∈ ops, op.1 = 0)
      (base : BitVec 64 → BitVec 8) : ops.foldl copy base = base := by
    induction ops with
    | nil => rfl
    | cons op ops ih =>
      have idAt : copy base op = base := by
        funext x
        simp [copy,z op List.mem_cons_self]
      rw [List.foldl_cons,idAt]
      exact ih (fun q hq => z q (List.mem_cons_of_mem _ hq))
  have same (k old) : ((l ++ a).take k).foldl copy old = ((r ++ b).take k).foldl copy old :=
    (law (l ++ a) (r ++ b)).mp good k old
  apply (law _ _).mpr
  intro n old
  let k := min n l.length + (n - (l.length + idle.length))
  have dropIdle (pre post : List (Nat × (BitVec 64 → BitVec 8))) (h : pre.length = l.length) :
      ((pre ++ idle ++ post).take n).foldl copy old = ((pre ++ post).take k).foldl copy old := by
    have eq : pre.take k = pre.take n := by
      have size : min k pre.length = min n pre.length := by unfold k; omega
      exact List.take_eq_take_min.trans ((congrArg (fun i => pre.take i) size).trans List.take_eq_take_min.symm)
    have rest : k - pre.length = n - (pre.length + idle.length) := by unfold k; omega
    simp only [List.take_append,List.length_append,List.foldl_append,eq,rest]
    rw [skip (idle.take (n-pre.length)) (fun op ho => zero op (List.mem_of_mem_take ho))]
  exact (dropIdle l a rfl).trans ((same k old).trans (dropIdle r b len.symm).symm)

end IsaWitness.Chip.GB10
end
