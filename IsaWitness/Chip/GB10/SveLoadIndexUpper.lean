/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadDistOrder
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

private theorem preceding {α : Type} (dist : α → Nat) (xs : List α)
    (ord : xs.Pairwise (fun a b => dist b < dist a)) (cap : Nat)
    (hi : ∀ x ∈ xs, dist x ≤ cap) :
    ∀ i (h : i < xs.length), dist xs[i] + i ≤ cap := by
  induction xs generalizing cap with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp ord
    have top := hi x List.mem_cons_self
    intro i h
    cases i with
    | zero => simpa using top
    | succ n =>
      have hn : n < xs.length := by simpa using h
      have lt0 := lt xs[n] (List.getElem_mem hn)
      have step := ih tail (dist x - 1)
        (fun y hy => Nat.le_sub_one_of_lt (lt y hy)) n (by simpa using h)
      rw [List.getElem_cons_succ]
      omega

theorem gb10_sve_load_index_upper {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      ∀ i (h : i < rows.length), (va - addr rows[i]).toNat + i ≤ 15 := by
  intro above pos isLoad rows addr
  obtain ⟨va,u,z,d,call,near,order⟩ :=
    gb10_sve_load_dist_order H matched host wb aligned view p hp hit ok above pos isLoad
  exact ⟨va,u,z,d,call,preceding (fun r => (va - addr r).toNat) rows order 15
    (fun r hr => (near r hr).2)⟩

end IsaWitness.Chip.GB10
end
