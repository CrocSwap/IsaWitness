/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiNextFault
import all IsaWitness.Std.Forms.Sve.Bytes.Store
import IsaWitness.Std.Forms.Sve.St1bBi.Access
public import IsaWitness.Chip.GB10.St1bBiSpEvents
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.St1bBiEqualFault
public import IsaWitness.Chip.GB10.St1bBiShortMask
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public import IsaWitness.Chip.GB10.St1bBiRetryPrefix
public import IsaWitness.Chip.GB10.St1bBrRetryPrefix
public import IsaWitness.Chip.GB10.SveStoreNoRead
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
public import IsaWitness.Chip.GB10.SveRetryPending
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open Forms.Sve Forms.Sve.Bytes SimdLength Leak
open scoped List
set_option autoImplicit false


theorem sve_occurrence_suffix {α : Type} (P : α → Prop) (xs : List α)
    (mono : xs.Pairwise fun a b => P a → P b) :
    ∃ before after, xs = before ++ after ∧ (∀ x ∈ before, ¬ P x) ∧ (∀ x ∈ after, P x) := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨step,tail⟩ := List.pairwise_cons.mp mono
    by_cases h : P x
    · refine ⟨[],x :: xs,rfl,by simp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · exact h
      · exact step _ mem h
    · obtain ⟨before,after,eq,miss,hit⟩ := ih tail
      refine ⟨x :: before,after,by rw [eq,List.cons_append],?_,hit⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · exact h
      · exact miss _ mem


section
open Forms.Sve.St1bBi
theorem gb10_st1bBi_retry_persistence {real : Type} [SailReal real]
    (attempts : List (State × State)) (va : BitVec 64)
    (matchesAll : attempts.Pairwise fun a b =>
      let (s,final) := a
      let (s₂,final₂) := b
          ∃ (x y : Fields) (c c₂ : Translate.Cfg) (acc acc₂ : AccessDescriptor),
        SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
        Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧ WBMap s ∧
        s.regs._PC.toNat % 4 = 0 ∧ fetchWord? s s.regs._PC = some (encode x) ∧
        (encode x) &&& st1bBi.mask = st1bBi.value ∧
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
        SveFetchHyp s₂ c₂ acc₂ ∧ MatchesChipFull gb10 s₂.regs ∧
        Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20 ∧ WBMap s₂ ∧
        s₂.regs._PC.toNat % 4 = 0 ∧ fetchWord? s₂ s₂.regs._PC = some (encode y) ∧
        (encode y) &&& st1bBi.mask = st1bBi.value ∧
        (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂ ∧
        final.regs.PSTATE.EL ≠ EL0 ∧
        lanes x 128 = lanes y 128 ∧
        Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * lanes x 128) =
          Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (y.imm4.toInt * lanes y 128) ∧
        (∀ i : Nat, i < lanes x 128 →
            Mask.active (pValue (pg x) 16 s.regs) (width x) i =
            Mask.active (pValue (pg y) 16 s₂.regs) (width y) i) ∧
        0 < (dataVATraceV3 (eventDelta s final)).length ∧
        (dataVATraceV3 (eventDelta s final)).length <
          (dataVATraceV3 (eventDelta s₂ final₂)).length) :
    let writtenBytes := fun a : State × State =>
      ((dataVATraceV3 (eventDelta a.1 a.2)).map fun row =>
        (row.2.2,BitVec.ofNat 64 (row.1.getD 0),row.2.1)).flatMap fun v =>
          (List.range v.2.2).map fun i => (v.1,v.2.1 + BitVec.ofNat 64 i)
    ∃ before after, attempts = before ++ after ∧
      (∀ a ∈ before, (true,va) ∉ writtenBytes a) ∧ (∀ a ∈ after, (true,va) ∈ writtenBytes a) := by
  intro writtenBytes
  apply sve_occurrence_suffix (fun a => (true,va) ∈ writtenBytes a)
  apply List.Pairwise.imp _ matchesAll
  intro a b h
  obtain ⟨x,y,c,c₂,acc,acc₂,H,matched,host,wb,aligned,view,hit,ok,H₂,matched₂,host₂,wb₂,aligned₂,view₂,hit₂,ok₂,user,size,start,mask,pos,later⟩ := h
  have pre : writtenBytes a <+: writtenBytes b :=
    (gb10_st1bBi_retry_pending H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂ user size start mask pos later
      (fun v => BitVec.ofNat 64 (v.getD 0))).1
  exact fun h => pre.subset h
end

section
open Forms.Sve.St1bBr
theorem gb10_st1bBr_retry_persistence {real : Type} [SailReal real]
    (attempts : List (State × State)) (va : BitVec 64)
    (matchesAll : attempts.Pairwise fun a b =>
      let (s,final) := b
      let (s₂,final₂) := a
          ∃ (x y : Fields) (c c₂ : Translate.Cfg) (acc acc₂ : AccessDescriptor),
        SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
        Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧ WBMap s ∧
        s.regs._PC.toNat % 4 = 0 ∧ fetchWord? s s.regs._PC = some (encode x) ∧
        (encode x) &&& st1bBr.mask = st1bBr.value ∧
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
        SveFetchHyp s₂ c₂ acc₂ ∧ MatchesChipFull gb10 s₂.regs ∧
        Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20 ∧ WBMap s₂ ∧
        s₂.regs._PC.toNat % 4 = 0 ∧ fetchWord? s₂ s₂.regs._PC = some (encode y) ∧
        (encode y) &&& st1bBr.mask = st1bBr.value ∧
        width x = width y ∧
        (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂ ∧
        final₂.regs.PSTATE.EL ≠ EL0 ∧
        Sail.BitVec.addInt (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat =
          Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (offset y.rm s₂.regs).toNat ∧
        (∀ i : Nat, i < lanes x 128 →
          Mask.active (pValue (pg x) 16 s.regs) (width x) i =
          Mask.active (pValue (pg y) 16 s₂.regs) (width y) i) ∧
        0 < (dataVATraceV3 (eventDelta s₂ final₂)).length ∧
        (dataVATraceV3 (eventDelta s₂ final₂)).length <
          (dataVATraceV3 (eventDelta s final)).length) :
    let writtenBytes := fun a : State × State =>
      ((dataVATraceV3 (eventDelta a.1 a.2)).map fun row =>
        (row.2.2,BitVec.ofNat 64 (row.1.getD 0),row.2.1)).flatMap fun v =>
          (List.range v.2.2).map fun i => (v.1,v.2.1 + BitVec.ofNat 64 i)
    ∃ before after, attempts = before ++ after ∧
      (∀ a ∈ before, (true,va) ∉ writtenBytes a) ∧ (∀ a ∈ after, (true,va) ∈ writtenBytes a) := by
  intro writtenBytes
  apply sve_occurrence_suffix (fun a => (true,va) ∈ writtenBytes a)
  apply List.Pairwise.imp _ matchesAll
  intro a b h
  obtain ⟨x,y,c,c₂,acc,acc₂,H,matched,host,wb,aligned,view,hit,ok,H₂,matched₂,host₂,wb₂,aligned₂,view₂,hit₂,widthEq,ok₂,above,start,masks,positive,later⟩ := h
  have pre : writtenBytes a <+: writtenBytes b :=
    (gb10_st1bBr_retry_pending H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ widthEq ok₂ above start masks positive later
      (fun v => BitVec.ofNat 64 (v.getD 0))).1
  exact fun h => pre.subset h
end

end IsaWitness.Chip.GB10
end
