/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveSpanRetires
public import IsaWitness.Chip.GB10.SveFirstSpan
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
theorem gb10_sve_span_lines {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    ∀ first rest, dataVATraceV3 (eventDelta s final) = first :: rest →
      ∀ row ∈ first :: rest,
      (BitVec.ofNat 64 (row.1.getD 0) - BitVec.ofNat 64 (first.1.getD 0)).toNat = 15 →
      final.regs.PSTATE.EL = EL0 ∧
      ((∃ r ∈ first :: rest, r.1.getD 0 / 64 ≠ first.1.getD 0 / 64) ↔ 48 < first.1.getD 0 % 64) := by
  intro first rest eq row mem gap
  have user := (gb10_sve_span_retires H matched host wb aligned view p hp hit ok first rest eq row mem gap).1
  obtain ⟨b,wr,rfl,span⟩ := gb10_sve_first_span H matched host wb aligned view p hp hit ok eq
  rw [eq] at span
  have bound := b.isLt
  refine ⟨user,?_⟩
  constructor
  · rintro ⟨r,seen,cross⟩
    obtain ⟨i,hi,rfl⟩ := span r seen
    change (b + BitVec.ofNat 64 i).toNat / 64 ≠ b.toNat / 64 at cross
    change 48 < b.toNat % 64
    rw [BitVec.toNat_add,BitVec.toNat_ofNat] at cross
    omega
  · intro late
    refine ⟨row,mem,?_⟩
    obtain ⟨i,hi,rfl⟩ := span row mem
    change 48 < b.toNat % 64 at late
    change (b + BitVec.ofNat 64 i).toNat / 64 ≠ b.toNat / 64
    simp only [Option.getD,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm b,
      BitVec.add_sub_cancel,BitVec.toNat_ofNat] at gap
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

end IsaWitness.Chip.GB10
end
