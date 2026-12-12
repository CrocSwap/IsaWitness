/- SPDX-License-Identifier: Apache-2.0 -/
module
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
theorem gb10_sve_page_distance {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {va : Nat} {dir : Bool}
    (head : (dataVATraceV3 (eventDelta s final)).head? = some (some va,1,dir))
    {next : Nat}
    (seen : some next ∈ (dataVATraceV3 (eventDelta s final)).map Prod.fst)
    (cross : next / 4096 ≠ va / 4096) :
    let d := (BitVec.ofNat 64 next - BitVec.ofNat 64 va).toNat
    4096 - va % 4096 ≤ d ∧ d ≤ 15 ∧
      d = 4096 - va % 4096 + next % 4096 ∧
      next / 4096 = (va / 4096 + 1) % (2^52) := by
  obtain ⟨start,wr,sub⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  have order := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  obtain ⟨row,mem,eq⟩ := List.mem_map.mp seen
  cases e : dataVATraceV3 (eventDelta s final) with
  | nil => simp [e] at head
  | cons a rest =>
    rw [e,List.head?_cons] at head
    cases Option.some.inj head
    rw [e] at order sub mem
    obtain ⟨i,_,first⟩ := List.mem_map.mp (sub.subset (List.mem_cons_self ..))
    cases first
    rcases List.mem_cons.mp mem with rfl | later
    · cases Option.some.inj eq
      exact (cross rfl).elim
    have step := ((List.pairwise_cons.mp order).1 row later).2
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (sub.subset (List.mem_cons_of_mem _ later))
    cases Option.some.inj eq
    dsimp only [Option.getD] at step
    dsimp only
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.toNat_sub] at step ⊢
    have lo := (start + BitVec.ofInt 64 i).isLt
    have hi := (start + BitVec.ofInt 64 j).isLt
    omega

end IsaWitness.Chip.GB10
end
