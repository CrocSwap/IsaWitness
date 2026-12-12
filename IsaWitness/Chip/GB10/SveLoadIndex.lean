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

private theorem remaining {α : Type} (dist : α → Nat) (xs : List α)
    (pos : ∀ x ∈ xs, 0 < dist x)
    (ord : xs.Pairwise (fun a b => dist b < dist a)) :
    ∀ i (h : i < xs.length), xs.length - i ≤ dist xs[i] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp ord
    have bound := ih (fun y hy => pos y (List.mem_cons_of_mem _ hy)) tail
    intro i h
    cases i with
    | zero =>
      simp only [List.length_cons,Nat.sub_zero,List.getElem_cons_zero]
      by_cases e : 0 < xs.length
      · have less := lt xs[0] (List.getElem_mem e)
        have low := bound 0 e
        omega
      · have p := pos x List.mem_cons_self
        omega
    | succ n =>
      simpa only [List.length_cons,Nat.succ_sub_succ_eq_sub,List.getElem_cons_succ] using
        bound n (by simpa using h)

theorem gb10_sve_load_index {real : Type} [SailReal real]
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
      ∀ i (h : i < rows.length), rows.length - i ≤ (va - addr rows[i]).toNat := by
  intro above pos isLoad rows addr
  obtain ⟨va,u,z,d,call,near,order⟩ :=
    gb10_sve_load_dist_order H matched host wb aligned view p hp hit ok above pos isLoad
  exact ⟨va,u,z,d,call,remaining (fun r => (va - addr r).toNat) rows
    (fun r hr => (near r hr).1) order⟩

end IsaWitness.Chip.GB10
end
