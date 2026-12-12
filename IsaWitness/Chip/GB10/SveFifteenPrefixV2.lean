/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLastDifference
public import IsaWitness.Chip.GB10.SveFifteenMissing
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
theorem gb10_sve_fifteen_prefix_v2 {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {w₂ : BitVec 32} {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some w₂)
    (p₂ : Pattern model) (hp₂ : p₂ ∈ patterns)
    (hit₂ : w₂ &&& p₂.descriptor.mask = p₂.descriptor.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂) :
    final.regs.PSTATE.EL ≠ EL0 →
    (dataVATraceV3 (eventDelta s final)).length = 15 →
    (dataVATraceV3 (eventDelta s₂ final₂)).length = 16 →
    (dataVATraceV3 (eventDelta s final)).head? = (dataVATraceV3 (eventDelta s₂ final₂)).head? →
    let short := dataVATraceV3 (eventDelta s final)
    let full := dataVATraceV3 (eventDelta s₂ final₂)
    short <+: full ∧ short.length < full.length ∧
      ∃ (a : BitVec 64) (wr : Bool), short.head? = some (some a.toNat,1,wr) ∧
        full = short ++ [(some (a + 15#64).toNat,1,wr)] ∧
        some (a + 15#64).toNat ∉ short.map Prod.fst := by
  intro above left right eq short full
  obtain ⟨a,wr,first,append⟩ :=
    gb10_sve_last_difference H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ above left right eq
  obtain ⟨b,dir,head,_,absent⟩ :=
    gb10_sve_fifteen_missing H matched host wb aligned view p hp hit ok above left
  have same := (Prod.mk.inj (Option.some.inj (first.symm.trans head))).1
  have addr := BitVec.eq_of_toNat_eq (Option.some.inj same)
  subst b
  exact ⟨⟨_,append.symm⟩,by unfold short full; omega,a,wr,first,append,absent⟩

end IsaWitness.Chip.GB10
end
