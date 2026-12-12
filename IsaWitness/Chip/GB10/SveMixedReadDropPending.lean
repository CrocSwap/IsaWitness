/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadNextVA
public import IsaWitness.Chip.GB10.SveStoreNextVA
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
theorem gb10_sve_mixed_read_drop_pending {real : Type} [SailReal real]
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
          let obs := fun (seen : List (BitVec 64)) (mem : BitVec 64 → BitVec 8) =>
            seen.map fun x => (x,mem x)
          let test := fun (seen : List (BitVec 64)) (l r : List (Nat × (BitVec 64 → BitVec 8)))
              (i : Nat) (b : BitVec 8) =>
            decide (obs seen ((l.take (i+1)).foldl copy (fun _ => b)) =
              obs seen ((r.take (i+1)).foldl copy (fun _ => b)))
          let passes := fun (seen : List (BitVec 64)) (l r : List (Nat × (BitVec 64 → BitVec 8))) =>
            (List.range (max l.length r.length)).all (fun i => test seen l r i 0#8 && test seen l r i 1#8)
          (∀ l r, passes (xs.map addr) l r = passes (xs.map addr ++ [va]) l r) ↔
            va ∉ ys.map addr) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,u,z,d,ld,_,near⟩ := gb10_sve_load_next_va H matched host wb aligned view p hp hit ok above px isLoad
  obtain ⟨vb,v,t,e,byte,st,_,_⟩ :=
    gb10_sve_store_next_va H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above₂ py isStore
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro accesses bytes copy obs test passes
  constructor
  · intro same covered
    let zero := fun _ : BitVec 64 => 0#8
    let edit := fun y : BitVec 64 => if y = va then 1#8 else 0#8
    let l := [(ys.length,zero)]
    let r := [(ys.length,edit)]
    have pass : passes (xs.map addr) l r = true := by
      have good (i : Nat) (b : BitVec 8) : test (xs.map addr) l r i b = true := by
        unfold test
        rw [decide_eq_true_eq]
        simp only [l,r,List.take_succ_cons,List.take_nil,List.foldl_nil,List.foldl_cons]
        apply List.map_congr_left
        intro x hx
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
        have ne : addr q ≠ va := by
          intro eq
          have h : 0 < (va - addr q).toNat := (near q hq).1
          rw [eq,BitVec.sub_self] at h
          contradiction
        simp only [copy,edit,zero,ite_eq_right ne]
      exact List.all_eq_true.mpr (fun i _ => by rw [Bool.and_eq_true]; exact ⟨good i _,good i _⟩)
    rw [same l r] at pass
    have both := List.all_eq_true.mp pass 0 (by simp [l,r])
    rw [Bool.and_eq_true] at both
    have eq := of_decide_eq_true both.1
    have point : copy zero (ys.length,zero) va = copy zero (ys.length,edit) va :=
      congrArg Prod.snd (List.map_inj_left.mp eq va (by simp))
    have touch : (true,va) ∈ bytes.take ys.length :=
      (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
        isStore (fun t => BitVec.ofNat 64 (t.getD 0)) zero edit ys.length va).1.mpr
          (by change va ∈ (ys.take ys.length).map addr; rw [List.take_length]; exact covered)
    simp [copy,touch,zero,edit] at point
  · intro miss l r
    have stable (ops : List (Nat × (BitVec 64 → BitVec 8))) (base : BitVec 64 → BitVec 8) :
        ops.foldl copy base va = base va := by
      induction ops generalizing base with
      | nil => rfl
      | cons op tail ih =>
        rw [List.foldl_cons,ih]
        apply (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
          isStore (fun y => BitVec.ofNat 64 (y.getD 0)) base op.2 op.1 va).2.2
        intro mem
        exact miss (((List.take_sublist op.1 ys).map addr).subset mem)
    have reduce : test (xs.map addr ++ [va]) l r = test (xs.map addr) l r := by
      funext i b
      simp only [test,obs,List.map_append,List.map_cons,List.map_nil,stable,List.append_cancel_right_eq]
    unfold passes
    rw [reduce]
end IsaWitness.Chip.GB10
end
