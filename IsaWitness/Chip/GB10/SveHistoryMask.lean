/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveProbeVisible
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
theorem gb10_sve_history_mask {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    ∀ project : Option Nat → BitVec 64,
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let commit := fun (xs : List (Bool × BitVec 64)) (before newMem : BitVec 64 → BitVec 8)
        (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ xs.take n then newMem va else before va
    ∀ (m : Nat) (before low high : BitVec 64 → BitVec 8),
      (∀ va, low va ≠ high va) →
      ∀ history : List (List (Bool × BitVec 64) × Nat × (BitVec 64 → BitVec 8)),
      let step := fun mem (peer : List (Bool × BitVec 64) × Nat × (BitVec 64 → BitVec 8)) => commit peer.1 mem peer.2.2 peer.2.1
      let after := fun payload => history.foldl step (commit bytes before payload m)
      (∀ va, after low va ≠ after high va ↔ (true,va) ∈ bytes.take m ∧
        ∀ peer ∈ history, (true,va) ∉ peer.1.take peer.2.1) ∧
      (∀ va, (true,va) ∈ bytes.take m → (after low va = after high va ↔
        ∃ peer ∈ history, (true,va) ∈ peer.1.take peer.2.1)) := by
  intro project accesses bytes commit m before low high sep history step after
  have initial (va) : commit bytes before low m va ≠ commit bytes before high m va ↔
      (true,va) ∈ bytes.take m := by
    have base := (gb10_sve_probe_visible H matched host wb aligned view p hp hit ok
      H matched host wb aligned view p hp hit ok project project m 0 before before low high sep).1 va
    simpa [commit,bytes,accesses] using base
  have fold (va) (ps : List (List (Bool × BitVec 64) × Nat × (BitVec 64 → BitVec 8)))
      (a b : BitVec 64 → BitVec 8) :
      ps.foldl step a va ≠ ps.foldl step b va ↔
      a va ≠ b va ∧ ∀ peer ∈ ps, (true,va) ∉ peer.1.take peer.2.1 := by
    induction ps generalizing a b with
    | nil => simp
    | cons peer ps ih =>
      rw [List.foldl_cons,List.foldl_cons,ih]
      by_cases h : (true,va) ∈ peer.1.take peer.2.1
      · simp [step,commit,h]
      · simp [step,commit,h]
  have visible (va) : after low va ≠ after high va ↔ (true,va) ∈ bytes.take m ∧
      ∀ peer ∈ history, (true,va) ∉ peer.1.take peer.2.1 := by
    unfold after
    rw [fold,initial]
  refine ⟨visible,?_⟩
  intro va mem
  constructor
  · intro eq
    apply Classical.byContradiction
    intro none
    exact (visible va).mpr ⟨mem,fun peer h hit => none ⟨peer,h,hit⟩⟩ eq
  · rintro ⟨peer,h,hit⟩
    apply Classical.byContradiction
    intro ne
    exact ((visible va).mp ne).2 peer h hit

end IsaWitness.Chip.GB10
end
