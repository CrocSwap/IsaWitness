/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiMaskIff
public import IsaWitness.Chip.GB10.Ld1bBrMaskIff
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

open Forms.Sve Forms.Sve.Ld1bBr SimdLength Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

open IsaWitness.Std.Leak
theorem gb10_sve_load_replay {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0)
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some w)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (user₂ : final₂.regs.PSTATE.EL = EL0)
    (operands :
      (∃ x : Ld1bBi.Fields, Ld1bBi.encode x = w ∧ w &&& ld1bBi.mask = ld1bBi.value ∧
        Bytes.base x.rn s.regs = Bytes.base x.rn s₂.regs ∧
        pValue (Ld1bBi.pg x) 16 s.regs = pValue (Ld1bBi.pg x) 16 s₂.regs) ∨
      (∃ x : Ld1bBr.Fields, Ld1bBr.encode x = w ∧ w &&& ld1bBr.mask = ld1bBr.value ∧
        Bytes.base x.rn s.regs = Bytes.base x.rn s₂.regs ∧
        offset x.rm s.regs = offset x.rm s₂.regs ∧
        pValue (pg x) 16 s.regs = pValue (pg x) 16 s₂.regs)) :
    dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta s₂ final₂) := by
  rcases operands with ⟨x,word,hit,b,m⟩ | ⟨x,word,hit,b,o,m⟩
  · apply (gb10_ld1bBi_mask_iff H matched aligned view host wb hit ok user x word
      H₂ matched₂ aligned₂ view₂ host₂ wb₂ hit ok₂ user₂ x word (by rw [b])).mpr
    intro i _
    rw [m]
  · apply (gb10_ld1bBr_mask_iff H matched aligned view host wb hit ok user x word
      H₂ matched₂ aligned₂ view₂ host₂ wb₂ hit ok₂ user₂ x word (by rw [b,o])).mpr
    intro i _
    rw [m]

end IsaWitness.Chip.GB10
end
