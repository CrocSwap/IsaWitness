/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedSequenceSummary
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
theorem gb10_sve_mixed_summary_sym_diff {real : Type} [SailReal real]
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
        ∀ (α : Type) (z o : BitVec 64 → α) (left right : List (Nat × (BitVec 64 → α))),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let m := (left.map Prod.fst).foldr max 0
          let n := (right.map Prod.fst).foldr max 0
          let l := (ys.take m).map addr
          let r := (ys.take n).map addr
          let equal := fun old => left.foldl copy old = right.foldl copy old
          (∀ x, (x ∈ l ∧ x ∉ r) ∨ (x ∈ r ∧ x ∉ l) → z x ≠ o x) →
          ((∀ old, equal old) ↔ equal z ∧ equal o)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_sequence_summary H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro α z o left right accesses bytes copy m n l r equal distinct
  constructor
  · exact fun all => ⟨all _,all _⟩
  rintro ⟨zero,one⟩ old
  obtain ⟨a,sa⟩ := law α z left
  obtain ⟨b,sb⟩ := law α z right
  unfold equal
  funext x
  have point (base) (h : equal base) :
      copy base (m,a) x = copy base (n,b) x :=
    (congrFun (sa base) x).symm.trans ((congrFun h x).trans (congrFun (sb base) x))
  have rule (base p : BitVec 64 → α) (k : Nat) :
      (x ∈ (ys.take k).map addr → copy base (k,p) x = p x) ∧
      (x ∉ (ys.take k).map addr → copy base (k,p) x = base x) :=
    (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun y => BitVec.ofNat 64 (y.getD 0)) base p k x).2
  refine (congrFun (sa old) x).trans (Eq.trans ?_ (congrFun (sb old) x).symm)
  change copy old (m,a) x = copy old (n,b) x
  have h0 := point z zero
  have h1 := point o one
  by_cases hl : x ∈ l
  · by_cases hr : x ∈ r
    · rw [(rule old a m).1 hl,(rule old b n).1 hr]
      rwa [(rule z a m).1 hl,(rule z b n).1 hr] at h0
    rw [(rule z a m).1 hl,(rule z b n).2 hr] at h0
    rw [(rule o a m).1 hl,(rule o b n).2 hr] at h1
    exact False.elim (distinct x (Or.inl ⟨hl,hr⟩) (h0.symm.trans h1))
  by_cases hr : x ∈ r
  · rw [(rule z a m).2 hl,(rule z b n).1 hr] at h0
    rw [(rule o a m).2 hl,(rule o b n).1 hr] at h1
    exact False.elim (distinct x (Or.inr ⟨hr,hl⟩) (h0.trans h1.symm))
  rw [(rule old a m).2 hl,(rule old b n).2 hr]
end IsaWitness.Chip.GB10
end
