/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiNextFault
import all IsaWitness.Chip.GB10.Ld1bBiStrictPrefix
public import IsaWitness.Chip.GB10.Ld1bBiPrefixOrder
public import IsaWitness.Chip.GB10.Ld1bBiShortMask
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Forms.Sve.Ld1bBi Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000
theorem gb10_ld1bBi_first_extra {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {y : Fields}
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode y))
    (hit₂ : (encode y) &&& ld1bBi.mask = ld1bBi.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (user : final.regs.PSTATE.EL ≠ EL0) (user₂ : final₂.regs.PSTATE.EL = EL0)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * 16) =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (y.imm4.toInt * 16))
    (mask : ∀ i : Nat, i < 16 →
        Mask.active (pValue (pg x) 16 s.regs) 8 i =
        Mask.active (pValue (pg y) 16 s₂.regs) 8 i)
    (pos : 0 < (dataVATraceV3 (eventDelta s final)).length) :
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := address x.imm4.toInt 16 (Bytes.base x.rn s.regs)
    ∃ (i : Nat) (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (d : AccessDescriptor)
        (tail : List (Option Nat × Nat × Bool)),
      ReachExec s sF sX drawn (encode x) ∧
      (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      some (addr i).toNat ∉ rows.map Prod.fst ∧
      Mem_read (addr i) 1 d u =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      dataVATraceV3 (eventDelta s₂ final₂) = rows ++ (some (addr i).toNat,1,false) :: tail := by
  intro rows addr
  obtain ⟨j,drawn,sF,sX,z,u,d,next,missing,reach,dec,call⟩ :=
    gb10_ld1bBi_next_fault H matched host wb aligned view hit ok user pos
  have same : ((List.range' 0 16).filter fun i : Nat => Mask.active (pValue (pg x) 16 s.regs) 8 i) =
      ((List.range' 0 16).filter fun i : Nat => Mask.active (pValue (pg y) 16 s₂.regs) 8 i) :=
    List.filter_congr fun i hi => mask i (by simpa using hi)
  obtain ⟨done,⟨tail,cut⟩,tr⟩ := gb10_ld1bBi_completed_prefix H matched host wb aligned view hit ok
  rw [← cut,tr,List.length_map,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at next
  cases tail with
  | nil => contradiction
  | cons k rest =>
    have eq : k = j := Option.some.inj next
    subst k
    let f := fun i : Nat => (some (addr i).toNat,1,false)
    refine ⟨j,drawn,sF,sX,z,u,d,rest.map f,reach,dec,missing,call,?_⟩
    have full := retired_rows H₂ matched₂ aligned₂ view₂ host₂ wb₂ hit₂ ok₂ user₂ y rfl
    have shift (i : Nat) : addr i =
        Sail.BitVec.addInt (Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * 16)) i := by
      change Sail.BitVec.addInt (Bytes.base x.rn s.regs) ((x.imm4.toInt * 16 + i) * 1) = _
      simp only [Int.mul_one,Sail.BitVec.addInt,BitVec.ofInt_add,BitVec.add_assoc]
    rw [← start,← same,← cut] at full
    have mapped : dataVATraceV3 (eventDelta s₂ final₂) = (done ++ j :: rest).map f := by
      rw [full]
      apply List.map_congr_left
      intro i _
      unfold f
      rw [shift]
    unfold rows
    rw [mapped,List.map_append,List.map_cons,tr]
    rfl

end IsaWitness.Chip.GB10
end
