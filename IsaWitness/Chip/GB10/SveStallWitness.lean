/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePrefixFold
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
theorem gb10_sve_stall_witness {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (failed : final.regs.PSTATE.EL ≠ EL0) :
    ∀ project : Option Nat → BitVec 64,
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let commit := fun (before newMem : BitVec 64 → BitVec 8) (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ bytes.take n then newMem va else before va
    ∀ before newMem (k n : Nat),
      ∃ attempts : List (State × State),
        attempts.length = n ∧
        (∀ pair ∈ attempts,
          (__TopLevel (real := real) () : SailM Unit) pair.1 = .ok () pair.2 ∧
          pair.2.regs.PSTATE.EL ≠ EL0 ∧
          dataVATraceV3 (eventDelta pair.1 pair.2) = dataVATraceV3 (eventDelta s final)) ∧
        let cuts := attempts.map fun _ => k
        cuts.map (fun m => bytes.take m) = List.replicate n (bytes.take k) ∧
        cuts.foldl (fun mem m => commit mem newMem m) before =
          (if n = 0 then before else commit before newMem k) := by
  intro project accesses bytes commit before newMem k n
  refine ⟨List.replicate n (s,final),List.length_replicate,?_,?_⟩
  · intro pair h
    have eq : pair = (s,final) := (List.mem_replicate.mp h).2
    subst pair
    exact ⟨ok,failed,rfl⟩
  · intro cuts
    have rep : cuts = List.replicate n k := by simp [cuts]
    refine ⟨by rw [rep,List.map_replicate],?_⟩
    refine (gb10_sve_prefix_fold H matched host wb aligned view p hp hit ok
      project before newMem cuts).1.trans ?_
    rw [rep]
    have fixed (m : Nat) : (List.replicate m k).foldl max k = k := by
      induction m with
      | zero => rfl
      | succ m ih => rw [List.replicate_succ,List.foldl_cons,show max k k = k by omega,ih]
    cases n with
    | zero =>
      funext va
      change commit before newMem 0 va = before va
      simp [commit]
    | succ n =>
      rw [List.replicate_succ,List.foldl_cons,Nat.zero_max,fixed]
      rfl

end IsaWitness.Chip.GB10
end
