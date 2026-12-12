/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceDistance
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
open Forms.Sve
open scoped List
theorem gb10_sve_line_necessary {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {va : Nat} {wr : Bool} {tail : List (Option Nat × Nat × Bool)}
    (first : dataVATraceV3 (eventDelta s final) = (some va,1,wr) :: tail)
    {other : Nat} {size : Nat} {dir : Bool}
    (seen : (some other,size,dir) ∈ dataVATraceV3 (eventDelta s final))
    (cross : other / 64 ≠ va / 64) : 48 < va % 64 := by
  obtain ⟨start,write,sub⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  have pairs := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  rw [first] at sub pairs seen
  have inRange (a n : Nat) (b : Bool) (h : (some a,n,b) ∈ (some va,1,wr) :: tail) :
      a < 2 ^ 64 := by
    obtain ⟨i,_,eq⟩ := List.mem_map.mp (sub.subset h)
    cases eq
    exact BitVec.isLt _
  have ha := inRange va 1 wr List.mem_cons_self
  have hb := inRange other size dir seen
  rcases List.mem_cons.mp seen with eq | ht
  · cases eq; exact False.elim (cross rfl)
  have d := ((List.pairwise_cons.mp pairs).1 _ ht).2
  change (BitVec.ofNat 64 other - BitVec.ofNat 64 va).toNat ≤ 15 at d
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at d
  omega

end IsaWitness.Chip.GB10
end
