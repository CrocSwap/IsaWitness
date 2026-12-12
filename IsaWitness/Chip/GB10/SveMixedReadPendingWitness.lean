/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMixedPrefixReadCheck
public import IsaWitness.Chip.GB10.SveStorePrefixMem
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
theorem gb10_sve_mixed_read_pending_witness {real : Type} [SailReal real]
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
        ∀ n, va ∈ (ys.take n).map addr →
          (∀ x ∈ xs.map addr, x ∉ ys.map addr) →
          let accesses := ys.map fun q => (q.2.2,addr q,q.2.1)
          let bytes := accesses.flatMap fun a =>
            (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
          let copy := fun (mem : BitVec 64 → BitVec 8) (op : Nat × (BitVec 64 → BitVec 8)) (x : BitVec 64) =>
            if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
          let obs := fun mem : BitVec 64 → BitVec 8 => (xs.map addr ++ [va]).map fun x => (x,mem x)
          let left := [(n,fun _ : BitVec 64 => 0#8)]
          let right := [(n,fun _ : BitVec 64 => 1#8)]
          (¬ ∀ i old, obs ((left.take i).foldl copy old) = obs ((right.take i).foldl copy old)) ∧
          ∀ (observed : List (BitVec 64)), (∀ x ∈ observed, x ∈ xs.map addr ++ [va]) →
            ∀ old, (observed.map (left.foldl copy old) = observed.map (right.foldl copy old) ↔
              va ∉ observed)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,_⟩ :=
    gb10_sve_mixed_prefix_read_check H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro n reached disjoint accesses bytes copy obs left right
  have diff (old : BitVec 64 → BitVec 8) : left.foldl copy old va ≠ right.foldl copy old va := by
    have a := (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun k => BitVec.ofNat 64 (k.getD 0)) old (fun _ => 0#8) n va).2.1 reached
    have b := (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun k => BitVec.ofNat 64 (k.getD 0)) old (fun _ => 1#8) n va).2.1 reached
    intro eq
    exact (by decide : 0#8 ≠ 1#8) (a.symm.trans (eq.trans b))
  constructor
  · intro agree
    have eq := agree 1 (fun _ => 0#8)
    unfold obs at eq
    have atVA := List.map_inj_left.mp eq va (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
    apply diff (fun _ => 0#8)
    exact congrArg Prod.snd atVA
  intro observed sub old
  rw [List.map_inj_left]
  constructor
  · exact fun eq h => diff old (eq va h)
  intro absent x hx
  have mem : x ∈ xs.map addr := (List.mem_append.mp (sub x hx)).resolve_right (by
    intro last
    exact absent ((List.mem_singleton.mp last) ▸ hx))
  have miss : x ∉ (ys.take n).map addr :=
    fun h => disjoint x mem (((List.take_sublist n ys).map addr).subset h)
  have keepOld (b : BitVec 8) : copy old (n,fun _ => b) x = old x :=
    (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
      isStore (fun k => BitVec.ofNat 64 (k.getD 0)) old (fun _ => b) n x).2.2 miss
  exact (keepOld 0#8).trans (keepOld 1#8).symm

end IsaWitness.Chip.GB10
end
