/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedSequenceSummary
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.SveTraceDistance
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_mixed_summary_family {real : Type} [SailReal real]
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
        ∀ (bases : List (BitVec 64 → BitVec 8)),
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → BitVec 8) (op : Nat × (BitVec 64 → BitVec 8)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let complete := ∀ l r : List (Nat × (BitVec 64 → BitVec 8)),
            (∀ base ∈ bases, l.foldl copy base = r.foldl copy base) →
            ∀ old, l.foldl copy old = r.foldl copy old
          (complete ↔ ∀ x ∈ ys.map addr, ∃ b ∈ bases, ∃ c ∈ bases, b x ≠ c x)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_sequence_summary H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro bases accesses bytes copy complete
  have mem (x) (k) : (true,x) ∈ bytes.take k ↔ x ∈ (ys.take k).map addr :=
    (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun key => BitVec.ofNat 64 (key.getD 0)) (fun _ => 0#8) (fun _ => 1#8) k x).1
  constructor
  · intro test x hx
    apply Classical.byContradiction
    intro no
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hx
    rw [List.getElem_map] at eq
    rw [List.length_map] at hi
    subst x
    obtain ⟨v,constant⟩ : ∃ v : BitVec 8, ∀ b ∈ bases, b (addr ys[i]) = v := by
      by_cases ex : ∃ b, b ∈ bases
      · obtain ⟨b,hb⟩ := ex
        exact ⟨b (addr ys[i]),fun c hc => Classical.byContradiction fun ne =>
          no ⟨c,hc,b,hb,ne⟩⟩
      · exact ⟨0#8,fun b hb => (ex ⟨b,hb⟩).elim⟩
    have order : ys.Pairwise (fun x y =>
        0 < (addr y - addr x).toNat ∧ (addr y - addr x).toNat ≤ 15) :=
      gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
    have part := order.sublist (List.take_sublist (i+1) ys)
    have next := List.take_succ_eq_append_getElem hi
    rw [next] at part
    have fresh : addr ys[i] ∉ (ys.take i).map addr := by
      intro h
      obtain ⟨r,hr,same⟩ := List.mem_map.mp h
      have pos := ((List.pairwise_append.mp part).2.2 r hr ys[i] List.mem_cons_self).1
      rw [same,BitVec.sub_self] at pos
      contradiction
    let op := fun k : Nat => (k,fun _ : BitVec 64 => v)
    have change (b : BitVec 64 → BitVec 8) (y : BitVec 64) :
        copy b (op i) y = copy b (op (i+1)) y ↔
        (y = addr ys[i] → b y = v) := by
      simp only [copy,op,mem,next,List.map_append,List.mem_append]
      by_cases h : y = addr ys[i]
      · subst y
        rw [ite_eq_right fresh]
        simp
      · simp [h]
    have valid (b) (hb : b ∈ bases) : [op i].foldl copy b = [op (i+1)].foldl copy b := by
      funext y
      exact (change b y).mpr fun e => e.symm ▸ constant b hb
    have every (u : BitVec 8) : u = v :=
      (change (fun _ => u) _).mp (congrFun (test _ _ valid (fun _ => u)) (addr ys[i])) rfl
    exact (show 0#8 ≠ 1#8 by decide) ((every 0#8).trans (every 1#8).symm)
  · intro diverse l r agree old
    obtain ⟨p,hp'⟩ := law (BitVec 8) old l
    obtain ⟨q,hq'⟩ := law (BitVec 8) old r
    let m := (l.map Prod.fst).foldr max 0
    let n := (r.map Prod.fst).foldr max 0
    have first (b) : l.foldl copy b = copy b (m,p) := hp' b
    have second (b) : r.foldl copy b = copy b (n,q) := hq' b
    rw [first,second]
    funext x
    by_cases seen : x ∈ ys.map addr
    · obtain ⟨b,hb,c,hc,ne⟩ := diverse x seen
      have left := congrFun (agree b hb) x
      have right := congrFun (agree c hc) x
      rw [first,second] at left right
      by_cases a : (true,x) ∈ bytes.take m <;> by_cases d : (true,x) ∈ bytes.take n <;>
        simp only [copy,a,d,ite_true,ite_false] at left right ⊢
      · exact left
      · exact (ne (left.symm.trans right)).elim
      · exact (ne (left.trans right.symm)).elim
    · have miss (k) : (true,x) ∉ bytes.take k := by
        intro h
        obtain ⟨row,hr,e⟩ := List.mem_map.mp ((mem x k).mp h)
        exact seen (List.mem_map.mpr ⟨row,List.mem_of_mem_take hr,e⟩)
      simp only [copy,ite_eq_right (miss m),ite_eq_right (miss n)]

end IsaWitness.Chip.GB10
end
