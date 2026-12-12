/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePrefixOrder
public import IsaWitness.Chip.GB10.St1bBiEqualFault
public import IsaWitness.Chip.GB10.Ld1bBrEqualFault
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000
open Leak
section
open Forms.Sve.St1bBi Forms.Sve Forms.Sve.Bytes SimdLength
theorem gb10_st1bBi_prefix_order {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode x))
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (mask : pValue (pg x) 16 s.regs = pValue (pg x) 16 s₂.regs)
    (baseEq : Bytes.base x.rn s.regs = Bytes.base x.rn s₂.regs)
    (count : (dataVATraceV3 (eventDelta s final)).length ≤
      (dataVATraceV3 (eventDelta s₂ final₂)).length) :
    dataVATraceV3 (eventDelta s final) <+: dataVATraceV3 (eventDelta s₂ final₂) := by
  obtain ⟨left,hl,tr⟩ := gb10_st1bBi_completed_prefix H matched host wb aligned view hit ok
  obtain ⟨right,hr,tr₂⟩ := gb10_st1bBi_completed_prefix H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit ok₂
  rw [← mask] at hr
  rw [← baseEq] at tr₂
  exact sve_prefix_order hl hr tr tr₂ count
end
section
open Forms.Sve.Ld1bBr Forms.Sve Forms.Sve.Bytes SimdLength
theorem gb10_ld1bBr_prefix_order {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& ld1bBr.mask = ld1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode x))
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (mask : pValue (pg x) 16 s.regs = pValue (pg x) 16 s₂.regs)
    (baseEq : Bytes.base x.rn s.regs = Bytes.base x.rn s₂.regs)
    (offsetEq : offset x.rm s.regs = offset x.rm s₂.regs)
    (count : (dataVATraceV3 (eventDelta s final)).length ≤
      (dataVATraceV3 (eventDelta s₂ final₂)).length) :
    dataVATraceV3 (eventDelta s final) <+: dataVATraceV3 (eventDelta s₂ final₂) := by
  obtain ⟨left,hl,tr⟩ := gb10_ld1bBr_completed_prefix H matched host wb aligned view hit ok
  obtain ⟨right,hr,tr₂⟩ := gb10_ld1bBr_completed_prefix H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit ok₂
  rw [← mask] at hr
  rw [← baseEq,← offsetEq] at tr₂
  exact sve_prefix_order hl hr tr tr₂ count
end
end IsaWitness.Chip.GB10
end
