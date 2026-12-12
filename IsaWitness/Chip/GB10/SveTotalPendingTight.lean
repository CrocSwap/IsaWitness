/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTotalPending
public import IsaWitness.Chip.GB10.SveFullTraceRetires
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Leak
set_option maxHeartbeats 1000000
theorem gb10_sve_total_pending_tight {real : Type} [SailReal real]
    (attempts : List (State × State))
    (selected : ∀ pair ∈ attempts,
      let s := pair.1
      let final := pair.2
      ∃ (w : BitVec 32) (c : Translate.Cfg) (acc : AccessDescriptor) (p : Pattern model),
        SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
        Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧ WBMap s ∧
        s.regs._PC.toNat % 4 = 0 ∧ fetchWord? s s.regs._PC = some w ∧ p ∈ patterns ∧
        w &&& p.descriptor.mask = p.descriptor.value ∧
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
        final.regs.PSTATE.EL ≠ EL0)
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let rows := fun pair : State × State => dataVATraceV3 (eventDelta pair.1 pair.2)
    let counts := attempts.map fun pair => (rows pair).length
    (∀ n ∈ counts, 0 < n) → counts.Pairwise (· < ·) →
    ∀ project : Option Nat → BitVec 64,
    let cuts := fun pair : State × State =>
      let xs := (rows pair).map fun r => (r.2.2,project r.1,r.2.1)
      (List.range' 1 ((rows pair).length - 1)).map fun k => xs.take k
    let allObs := (attempts.map cuts).flatten ++ cuts (s,final)
    allObs.length = 120 → 14 ≤ attempts.length ∧ attempts.length ≤ 15 ∧
      (dataVATraceV3 (eventDelta s final)).length = 16 ∧
      final.regs.PSTATE.EL = EL0 ∧ final.regs._PC = s.regs._PC + 4#64 := by
  intro rows counts positive increasing project cuts allObs total
  obtain ⟨size,last,user,pc⟩ := (gb10_sve_total_pending attempts selected H matched host wb aligned view
    p hp hit ok positive increasing project).2 total
  obtain ⟨lim,_,eq,_⟩ := gb10_sve_chain_pending_bound (real := real) attempts selected positive increasing project
  rw [List.length_flatten,eq] at size
  have sum : (counts.map (· - 1)).sum = 105 := size
  have finalCount : (dataVATraceV3 (eventDelta s final)).length - 1 = 15 := by
    change (cuts (s,final)).length = 15 at last
    unfold cuts at last
    rw [List.length_map,List.length_range'] at last
    exact last
  refine ⟨?_,lim,by omega,user,pc⟩
  have bound (ns : List Nat) (lo : Nat) (small : lo ≤ 15)
      (lower : ∀ n ∈ ns, lo ≤ n) (high : ∀ n ∈ ns, n < 15)
      (inc : ns.Pairwise (· < ·)) :
      2 * ns.sum + (lo - 1) * (lo - 2) ≤ 182 + 2 * ns.length := by
    induction ns generalizing lo with
    | nil =>
      have h := Nat.mul_le_mul (show lo - 1 ≤ 14 by omega) (show lo - 2 ≤ 13 by omega)
      simp only [List.sum_nil,List.length_nil]
      omega
    | cons n ns ih =>
      obtain ⟨larger,tail⟩ := List.pairwise_cons.mp inc
      have l := lower n (by simp)
      have u := high n (by simp)
      have b := ih (n+1) u larger (fun m h => high m (List.mem_cons_of_mem _ h)) tail
      have mono := Nat.mul_le_mul (Nat.sub_le_sub_right l 1) (Nat.sub_le_sub_right l 2)
      have gap : (n-1)*(n-2) + 2*n ≤ (n+1-1)*(n+1-2) + 2 := by
        cases n with
        | zero => decide
        | succ k =>
          cases k with
          | zero => decide
          | succ j => simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.succ_mul,Nat.mul_succ]; omega
      rw [List.sum_cons,List.length_cons]
      omega
  have upper : ∀ n ∈ counts, n < 16 := by
    intro n mem
    obtain ⟨pair,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨w',c',acc',p',A,B,C,D,E,F,G,I,J,K⟩ := selected pair h
    exact (gb10_sve_full_trace_retires A B C D E F p' G I J).1 K
  have up : ∀ n ∈ counts.map (· - 1), n < 15 := by
    intro n h
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
    have := upper m hm
    omega
  have inc : (counts.map (· - 1)).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    apply increasing.imp_of_mem
    intro a b ha hb lt
    have := positive a ha
    omega
  have low := bound _ 0 (by decide) (fun _ _ => Nat.zero_le _) up inc
  rw [sum,List.length_map,show counts.length = attempts.length by simp [counts]] at low
  omega

end IsaWitness.Chip.GB10
end
