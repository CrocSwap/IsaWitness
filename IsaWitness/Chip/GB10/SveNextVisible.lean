/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFlatUnique
public import IsaWitness.Chip.GB10.SveByteCut
public import IsaWitness.Chip.GB10.SvePeerStrictLast
public import IsaWitness.Chip.GB10.SveStrictPeerLoss
public import IsaWitness.Chip.GB10.SveFifteenMissing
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
theorem gb10_sve_next_visible {real : Type} [SailReal real]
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
    ∀ project : Option Nat → BitVec 64,
    let project₂ := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let accesses₂ := (dataVATraceV3 (eventDelta s₂ final₂)).map fun row =>
      (row.2.2,project₂ row.1,row.2.1)
    let flat := fun xs : List (Bool × BitVec 64 × Nat) => xs.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let bytes := flat accesses
    let bytes₂ := flat accesses₂
    let commit := fun (xs : List (Bool × BitVec 64)) (before newMem : BitVec 64 → BitVec 8)
        (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ xs.take n then newMem va else before va
    ∀ (m n : Nat) (before peer low high : BitVec 64 → BitVec 8),
      (∀ va, low va ≠ high va) →
      let prior := fun payload => commit bytes before payload m
      let after := fun payload => commit bytes₂ (prior payload) peer n
      ∀ lost : List (BitVec 64), lost.Nodup →
      (∀ va ∈ lost, prior low va ≠ prior high va ∧ after low va = after high va) →
      final₂.regs.PSTATE.EL ≠ EL0 → n < (dataVATraceV3 (eventDelta s₂ final₂)).length →
      lost.length = 14 →
      ∃ (start : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
        (dataVATraceV3 (eventDelta s₂ final₂)).head? = some (some start.toNat,1,true) ∧
        Mem_set (start + 15#64) 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
        bytes₂.drop n = [(true,start + 14#64)] ∧
        (∀ payload, after payload (start + 14#64) = prior payload (start + 14#64)) ∧
        ((true,start + 14#64) ∈ bytes.take m →
          after low (start + 14#64) ≠ after high (start + 14#64)) := by
  intro project project₂ accesses accesses₂ flat bytes bytes₂ commit m n before peer low high sep
    prior after lost unique hidden above strict size
  obtain ⟨start,_,_,_,z,u,d,byte,headVA,_,_,call⟩ := gb10_sve_peer_strict_last
    H matched host wb aligned view p hp hit ok H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
    project project₂ m n before peer low high sep lost unique hidden above strict size
  obtain ⟨cut,count⟩ := ((gb10_sve_strict_peer_loss H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project₂ m n before peer low high
    sep lost unique hidden above strict).2 size)
  obtain ⟨a,wr,first,tr,miss⟩ := gb10_sve_fifteen_missing H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above count
  have eq : a = start := BitVec.eq_of_toNat_eq
    (Option.some.inj (Prod.mk.inj (Option.some.inj (first.symm.trans headVA))).1)
  subst a
  have dir : wr = true := (Prod.mk.inj (Prod.mk.inj (Option.some.inj (first.symm.trans headVA))).2).2
  subst wr
  have repr : bytes₂ = (dataVATraceV3 (eventDelta s₂ final₂)).map (fun r => (r.2.2,project₂ r.1)) :=
    (gb10_sve_byte_cut H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project₂
      (fun xs j => xs.take j) (fun j => by simp) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) n).2.1
  have shape : bytes₂ = (List.range' 0 15).map (fun i : Nat => (true,start + BitVec.ofInt 64 i)) := by
    rw [repr,tr,List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply,project₂,Option.getD,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have tailEq : bytes₂.drop n = [(true,start + 14#64)] := by rw [shape,cut]; rfl
  have nodup : (bytes₂.map Prod.snd).Nodup :=
    (gb10_sve_flat_unique H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂).1
  rw [← List.take_append_drop n bytes₂,List.map_append,tailEq] at nodup
  have absent : (true,start + 14#64) ∉ bytes₂.take n := by
    intro mem
    exact (List.pairwise_append.mp nodup).2.2 _ (List.mem_map.mpr ⟨_,mem,rfl⟩)
      _ (List.mem_cons_self ..) rfl
  refine ⟨start,u,z,d,byte,headVA,call,tailEq,fun payload => ite_eq_right absent,?_⟩
  intro seen
  simp only [after,prior,commit,ite_eq_right absent,ite_eq_left seen]
  exact sep _

end IsaWitness.Chip.GB10
end
