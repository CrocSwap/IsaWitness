/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveReplayPeerIff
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
theorem gb10_sve_replay_lost {real : Type} [SailReal real]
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
    let commit := fun (before newMem : BitVec 64 → BitVec 8) (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ bytes.take n then newMem va else before va
    ∀ peer newMem m n, m ≤ n →
      let more := (bytes.take n).drop m
      let replay := fun va => if (true,va) ∈ more then newMem va else peer va
      ∀ va, (true,va) ∈ bytes.take m → (true,va) ∉ more → peer va ≠ newMem va →
        replay va = peer va ∧ commit peer newMem n va = newMem va ∧
        replay va ≠ commit peer newMem n va ∧ replay ≠ commit peer newMem n := by
  intro project accesses bytes commit peer newMem m n le more replay va prior missed lost
  have kept : replay va = peer va := ite_eq_right missed
  have written : (true,va) ∈ bytes.take n :=
    by
      have nested : (true,va) ∈ (bytes.take n).take m := by
        rw [List.take_take,Nat.min_eq_left le]
        exact prior
      exact List.take_subset m (bytes.take n) nested
  have copied : commit peer newMem n va = newMem va := ite_eq_left written
  have spec := gb10_sve_replay_peer_iff H matched host wb aligned view p hp hit ok project peer newMem m n le
  exact ⟨kept,copied,by rw [kept,copied]; exact lost,fun eq => lost (spec.mp eq va prior missed)⟩

end IsaWitness.Chip.GB10
end
