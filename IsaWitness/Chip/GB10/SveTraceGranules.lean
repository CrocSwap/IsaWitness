/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceSpan
public import IsaWitness.Chip.GB10.SveSpanBlocks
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
theorem gb10_sve_trace_granules {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    ∃ (block : Nat) (wr : Bool), block < 2 ^ 60 ∧
      ∀ row ∈ dataVATraceV3 (eventDelta s final), ∃ va : Nat,
        row = (some va,1,wr) ∧
          (va / 16 = block ∨ va / 16 = (block + 1) % 2 ^ 60) := by
  obtain ⟨start,wr,span⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  refine ⟨start.toNat / 16,wr,?_,?_⟩
  · have h := start.isLt
    omega
  intro row mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (span.subset mem)
  exact ⟨_,rfl,sve_span_blocks start (i := i) (by simpa using hi) 16 (2 ^ 60) (by decide) rfl⟩

end IsaWitness.Chip.GB10
end
