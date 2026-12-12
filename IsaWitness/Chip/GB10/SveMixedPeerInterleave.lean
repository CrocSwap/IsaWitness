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
theorem gb10_sve_mixed_peer_interleave {real : Type} [SailReal real]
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
            (List.range (max a.length b.length)).all fun i => check (a.take (i+1)) (b.take (i+1))
          let peer := fun (mem : BitVec 64 → BitVec 8)
              (q : (BitVec 64 → Bool) × (BitVec 64 → BitVec 8)) (x : BitVec 64) =>
            if q.1 x then q.2 x else mem x
          let update := Nat × (BitVec 64 → BitVec 8)
          let block := List update × List update × ((BitVec 64 → Bool) × (BitVec 64 → BitVec 8))
          (∀ a b, passes a b = true → ∀ i old q,
            obs (peer ((a.take i).foldl copy old) q) = obs (peer ((b.take i).foldl copy old) q)) ∧
          ∀ (blocks : List block), (∀ q ∈ blocks, passes q.1 q.2.1 = true) →
            ∀ n old,
              obs ((blocks.take n).foldl (fun mem q => peer (q.1.foldl copy mem) q.2.2) old) =
              obs ((blocks.take n).foldl (fun mem q => peer (q.2.1.foldl copy mem) q.2.2) old)) := by
  intro above above₂ isLoad isStore xs ys addr px py
  obtain ⟨va,vb,u,z,v,t,d,e,byte,ld,st,law⟩ :=
    gb10_sve_mixed_prefix_read_check H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above above₂ isLoad isStore px py
  refine ⟨va,vb,u,z,v,t,d,e,byte,ld,st,?_⟩
  intro accesses bytes copy obs check passes peer update block
  have peerEq {a b} (eq : obs a = obs b) (q) : obs (peer a q) = obs (peer b q) := by
    unfold obs at eq ⊢
    apply List.map_congr_left
    intro x hx
    have atX : a x = b x := congrArg Prod.snd (List.map_inj_left.mp eq x hx)
    simp only [peer,atX]
  have copies (ops : List update) (a b) (eq : obs a = obs b) :
      obs (ops.foldl copy a) = obs (ops.foldl copy b) := by
    induction ops generalizing a b with
    | nil => exact eq
    | cons op ops ih =>
      rw [List.foldl_cons,List.foldl_cons]
      apply ih
      unfold obs at eq ⊢
      apply List.map_congr_left
      intro x hx
      have atX : a x = b x := congrArg Prod.snd (List.map_inj_left.mp eq x hx)
      simp only [copy,atX]
  constructor
  · intro a b pass i old q
    exact peerEq ((law a b).mp pass i old) q
  intro blocks good n old
  have go (bs : List block) (okBs : ∀ q ∈ bs, passes q.1 q.2.1 = true)
      (a b) (eq : obs a = obs b) :
      obs (bs.foldl (fun mem q => peer (q.1.foldl copy mem) q.2.2) a) =
      obs (bs.foldl (fun mem q => peer (q.2.1.foldl copy mem) q.2.2) b) := by
    induction bs generalizing a b with
    | nil => exact eq
    | cons q bs ih =>
      rw [List.foldl_cons,List.foldl_cons]
      apply ih (fun x h => okBs x (List.mem_cons_of_mem _ h))
      apply peerEq
      have step := (law q.1 q.2.1).mp (okBs q List.mem_cons_self)
        (max q.1.length q.2.1.length) a
      rw [List.take_of_length_le (Nat.le_max_left _ _),List.take_of_length_le (Nat.le_max_right _ _)] at step
      exact step.trans (copies q.2.1 a b eq)
  exact go _ (fun q h => good q ((List.take_sublist n blocks).subset h)) old old rfl

end IsaWitness.Chip.GB10
end
