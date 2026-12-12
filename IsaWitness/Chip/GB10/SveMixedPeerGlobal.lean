/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedPrefixReadCheck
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
theorem gb10_sve_mixed_peer_global {real : Type} [SailReal real]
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
          let obs := fun mem : BitVec 64 → BitVec 8 => (xs.map addr ++ [va]).map fun x => (x,mem x)
          let limit := max l.length r.length
          let replay := fun (ops : List (Nat × (BitVec 64 → BitVec 8)))
              (peer : Nat → (BitVec 64 → BitVec 8) → (BitVec 64 → BitVec 8)) (old : BitVec 64 → BitVec 8) (n : Nat) =>
            (List.range n).foldl (fun (mem : BitVec 64 → BitVec 8) i =>
              ((ops.drop i).take 1).foldl copy (peer i mem)) old
          let step := fun (ops : List (Nat × (BitVec 64 → BitVec 8))) i mem =>
            ((ops.drop i).take 1).foldl copy mem
          ((∀ (peer : Nat → (BitVec 64 → BitVec 8) → (BitVec 64 → BitVec 8)) old,
            (∀ n, n ≤ limit → obs (replay l peer old n) = obs (replay r peer old n)) ∧
            (∀ n, n < limit → obs (peer n (replay l peer old n)) = obs (peer n (replay r peer old n)))) ↔
           (∀ i, i+1 < limit → ∀ mem, step l i mem = step r i mem) ∧
           (∀ i, i+1 = limit → ∀ mem, obs (step l i mem) = obs (step r i mem)))) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,_⟩ :=
    gb10_sve_mixed_prefix_read_check H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro l r accesses bytes copy obs limit replay step
  have nextEq (ops peer old i) :
      replay ops peer old (i+1) = step ops i (peer i (replay ops peer old i)) := by
    simp only [replay,step,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
  constructor
  · intro robust
    constructor
    · intro i earlier mem
      funext x
      let peer : Nat → (BitVec 64 → BitVec 8) → (BitVec 64 → BitVec 8) :=
        fun j a => if j = i+1 then fun _ => a x else mem
      have eq := (robust peer mem).2 (i+1) earlier
      rw [nextEq,nextEq] at eq
      have constant (a) : peer i a = mem := by simp [peer]
      rw [constant,constant] at eq
      have atVA := List.map_inj_left.mp eq va (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
      simpa only [peer,ite_true] using congrArg Prod.snd atVA
    · intro i last mem
      have eq := (robust (fun _ _ => mem) mem).1 (i+1) (Nat.le_of_eq last)
      rw [nextEq,nextEq] at eq
      exact eq
  · rintro ⟨before,last⟩ peer old
    have same (n : Nat) (early : n < limit) : replay l peer old n = replay r peer old n := by
      induction n with
      | zero => rfl
      | succ i ih =>
        rw [nextEq,nextEq,ih (by omega)]
        exact before i early _
    constructor
    · intro n le
      cases n with
      | zero => rfl
      | succ i =>
        by_cases earlier : i+1 < limit
        · exact congrArg obs (same _ earlier)
        rw [nextEq,nextEq,same i (by omega)]
        exact last i (by omega) _
    · intro n early
      rw [same n early]

end IsaWitness.Chip.GB10
end
