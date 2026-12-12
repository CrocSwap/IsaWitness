/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedPrefixReadCheck
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.SveMixedSequenceSource
public import IsaWitness.Chip.GB10.SveTraceDistance
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_mixed_read_support {real : Type} [SailReal real]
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
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → BitVec 8) (op : Nat × (BitVec 64 → BitVec 8)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let obs := fun mem : BitVec 64 → BitVec 8 => (xs.map addr ++ [va]).map fun x => (x,mem x)
          let check := fun steps other : List (Nat × (BitVec 64 → BitVec 8)) =>
            let test := fun b : BitVec 8 => decide (obs (steps.foldl copy (fun _ => b)) = obs (other.foldl copy (fun _ => b)))
            test 0#8 && test 1#8
          let passes := fun a b : List (Nat × (BitVec 64 → BitVec 8)) =>
            (List.range (max a.length b.length)).all (fun i => check (a.take (i+1)) (b.take (i+1)))
          ∃ support : List (BitVec 64), support.Nodup ∧
            support.length ≤ xs.length + 1 ∧ support.length ≤ ys.length ∧
            (∀ x, x ∈ support ↔ x ∈ xs.map addr ++ [va] ∧ x ∈ ys.map addr) ∧
            ∀ l r, passes l r = true ↔ ∀ n old, ∀ x ∈ support,
              (l.take n).foldl copy old x = (r.take n).foldl copy old x) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_prefix_read_check H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,source⟩ :=
    gb10_sve_mixed_sequence_source H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  intro accesses bytes copy obs check passes
  let seen := xs.map addr ++ [va]
  let support := (ys.map addr).filter fun x => decide (x ∈ seen)
  have mem (x) : x ∈ support ↔ x ∈ seen ∧ x ∈ ys.map addr := by
    simp only [support,List.mem_filter,decide_eq_true_eq,and_comm]
  have order : ys.Pairwise (fun x y =>
      0 < (addr y - addr x).toNat ∧ (addr y - addr x).toNat ≤ 15) :=
    gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
  have unique : (ys.map addr).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    refine order.imp ?_
    intro u v h eq
    have pos := h.1
    rw [eq,BitVec.sub_self] at pos
    contradiction
  have nd : support.Nodup := unique.filter _
  have left : support ⊆ seen := fun x hx => ((mem x).mp hx).1
  have right : support ⊆ ys.map addr := fun x hx => ((mem x).mp hx).2
  refine ⟨support,nd,?_,?_,mem,?_⟩
  · simpa [seen] using nd.length_le_of_subset left
  · simpa using nd.length_le_of_subset right
  intro l r
  constructor
  · intro pass n old x hx
    exact congrArg Prod.snd (List.map_inj_left.mp ((law l r).mp pass n old) x (left hx))
  · intro agree
    apply (law l r).mpr
    intro n old
    apply List.map_congr_left
    intro x hx
    apply congrArg (Prod.mk x)
    by_cases written : x ∈ ys.map addr
    · exact agree n old x ((mem x).mpr ⟨hx,written⟩)
    have idle (ops) : List.foldl copy old ops x = old x := by
      apply Classical.byContradiction
      intro diff
      obtain ⟨op,_,covered,_⟩ := source (BitVec 8) old x ops diff
      obtain ⟨row,hrow,eq⟩ := List.mem_map.mp covered
      exact written (List.mem_map.mpr ⟨row,List.mem_of_mem_take hrow,eq⟩)
    exact (idle _).trans (idle _).symm

end IsaWitness.Chip.GB10
end
