/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadReplay
public import IsaWitness.Chip.GB10.SveTraceDistance
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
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
theorem gb10_sve_load_replay_count {real : Type} [SailReal real]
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
    let left := dataVATraceV3 (eventDelta s final)
    let right := dataVATraceV3 (eventDelta s₂ final₂)
    (∀ va : Nat, ((left ++ right).map Prod.fst).count (some va) =
      if some va ∈ left.map Prod.fst then 2 else 0) ∧
    ∀ row, (left ++ right).count row = if row ∈ left then 2 else 0 := by
  have same := gb10_sve_load_replay H matched aligned view host wb ok user
    H₂ matched₂ aligned₂ view₂ host₂ wb₂ ok₂ user₂ operands
  obtain ⟨p,hp,hit⟩ : ∃ p : Pattern model, p ∈ patterns ∧ w &&& p.descriptor.mask = p.descriptor.value := by
    rcases operands with ⟨_,_,hit,_⟩ | ⟨_,_,hit,_⟩
    · exact ⟨⟨ld1bBiKey,ld1bBi⟩,by simp [patterns],hit⟩
    · exact ⟨⟨ld1bBrKey,ld1bBr⟩,by simp [patterns],hit⟩
  dsimp only
  rw [← same,List.map_append]
  have order := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  have unique : ((dataVATraceV3 (eventDelta s final)).map Prod.fst).Nodup := by
    apply List.pairwise_map.mpr
    refine order.imp ?_
    intro x y lt eq
    have pos := lt.1
    change x.1 = y.1 at eq
    rw [eq,BitVec.sub_self] at pos
    exact Nat.lt_irrefl 0 pos
  have rows : (dataVATraceV3 (eventDelta s final)).Nodup :=
    (List.pairwise_map.mp unique).imp (fun ne e => ne (congrArg Prod.fst e))
  constructor
  · intro va
    rw [List.count_append,unique.count]
    split <;> rfl
  · intro row
    rw [List.count_append,rows.count]
    split <;> rfl

end IsaWitness.Chip.GB10
end
