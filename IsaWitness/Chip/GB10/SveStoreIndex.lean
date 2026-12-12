/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreNextVA
public import IsaWitness.Chip.GB10.SveTraceDistance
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

theorem sve_distance_index {α : Type} (dist : α → Nat) (xs : List α)
    (range : ∀ x ∈ xs, 0 < dist x ∧ dist x ≤ 15)
    (ord : xs.Pairwise (fun a b => dist b < dist a)) :
    ∀ i (h : i < xs.length), xs.length - i ≤ dist xs[i] ∧ dist xs[i] + i ≤ 15 := by
  intro i h
  exact ⟨remaining dist xs (fun x hx => (range x hx).1) ord i h,
    preceding dist xs ord 15 (fun x hx => (range x hx).2) i h⟩

theorem gb10_sve_store_index {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      ∀ i (h : i < rows.length),
        rows.length - i ≤ (va - addr rows[i]).toNat ∧ (va - addr rows[i]).toNat + i ≤ 15 := by
  intro above pos isStore rows addr
  obtain ⟨va,u,z,d,byte,call,_,near⟩ :=
    gb10_sve_store_next_va H matched host wb aligned view p hp hit ok above pos isStore
  refine ⟨va,u,z,d,byte,call,sve_distance_index (fun r => (va - addr r).toNat) rows near ?_⟩
  have order : rows.Pairwise (fun a b =>
      0 < (addr b - addr a).toNat ∧ (addr b - addr a).toNat ≤ 15) :=
    gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  refine order.imp_of_mem ?_
  intro r last hr hl cross
  have earlier : (va - addr r).toNat ≤ 15 := (near r hr).2
  have later : (va - addr last).toNat ≤ 15 := (near last hl).2
  have a := (addr r).isLt
  have b := (addr last).isLt
  have c := va.isLt
  simp only [BitVec.toNat_sub] at earlier later cross ⊢
  omega

end IsaWitness.Chip.GB10
end
