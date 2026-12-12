/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiEvents
public import IsaWitness.Chip.GB10.SveGb10Length
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false


open SimdLength
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

open IsaWitness.Std.Leak
theorem gb10_ld1bBi_event_bound {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    (dataVATraceV3 (eventDelta s final)).length ≤ 16 := by
  obtain ⟨_,_,x,_,_,_,trace⟩ :=
    gb10_ld1bBi_events H matched aligned view host wb hit ok user
  rw [trace,List.length_map]
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [List.length_range',gb10_sve_length matched]
  exact Nat.le_refl _
end IsaWitness.Chip.GB10
end
