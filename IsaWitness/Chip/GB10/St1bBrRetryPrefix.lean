/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.St1bBrNextFault
public import IsaWitness.Chip.GB10.St1bBrMaskBound
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Forms.Sve.St1bBr Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

theorem gb10_st1bBr_retry_prefix {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {y : Fields}
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode y))
    (hit₂ : (encode y) &&& st1bBr.mask = st1bBr.value)
    (widthEq : width x = width y)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (above : final₂.regs.PSTATE.EL ≠ EL0)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (offset y.rm s₂.regs).toNat)
    (masks : ∀ i : Nat, i < lanes x 128 →
      Mask.active (pValue (pg x) 16 s.regs) (width x) i =
      Mask.active (pValue (pg y) 16 s₂.regs) (width y) i)
    (positive : 0 < (dataVATraceV3 (eventDelta s₂ final₂)).length) :
    let retry := dataVATraceV3 (eventDelta s final)
    let bad := dataVATraceV3 (eventDelta s₂ final₂)
    ∃ drawn sF sX z u tail, ∃ (va : BitVec 64) (d : AccessDescriptor) (byte : BitVec 8),
      retry = (bad ++ (some va.toNat,1,true) :: tail).take retry.length ∧
      (bad.length ≤ retry.length → retry.take bad.length = bad) ∧
      (bad.length < retry.length → retry[bad.length]? = some (some va.toNat,1,true)) ∧
      some va.toNat ∉ bad.map Prod.fst ∧
      ReachExec s₂ sF sX drawn (encode y) ∧
      (__DecodeExecute (real := real) .__A64 (encode y) : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z := by
  obtain ⟨i,done,rest,drawn,sF,sX,z,u,d,byte,cut,_,_,_,trace,unseen,reach,dec,_,call⟩ :=
    gb10_st1bBr_next_fault H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂ above positive y rfl
  let enabled := (List.range' 0 (lanes x 128)).filter fun i : Nat =>
    Mask.active (pValue (pg x) 16 s.regs) (width x) i
  have same : enabled = ((List.range' 0 (lanes y 128)).filter fun i : Nat =>
      Mask.active (pValue (pg y) 16 s₂.regs) (width y) i) := by
    have lanesEq : lanes x 128 = lanes y 128 := by unfold lanes; rw [widthEq]
    rw [← lanesEq]
    exact List.filter_congr fun i hi => masks i (by simpa using hi)
  have l := (gb10_st1bBr_mask_bound H matched host wb aligned view hit ok x rfl).2
  have addr (i : Nat) : address (Bytes.base x.rn s.regs,offset x.rm s.regs) (Int.ofNat i) =
      address (Bytes.base y.rn s₂.regs,offset y.rm s₂.regs) (Int.ofNat i) := by
    change Sail.BitVec.addInt (Bytes.base x.rn s.regs) (((offset x.rm s.regs).toNat + (i : Int)) * 1) =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (((offset y.rm s₂.regs).toNat + (i : Int)) * 1)
    simp only [Int.mul_one,Sail.BitVec.addInt,BitVec.ofInt_add,← BitVec.add_assoc] at start ⊢
    rw [start]
  simp only [addr] at l
  unfold enabled at same
  rw [same,cut,List.map_take,List.map_append,List.map_cons,← trace] at l
  refine ⟨drawn,sF,sX,z,u,_,_,d,byte,l,?_,?_,unseen,reach,dec,call⟩
  · intro le
    rw [l,List.take_take,Nat.min_eq_left le,List.take_left]
  · intro lt
    rw [l,List.getElem?_take,ite_eq_left lt,List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self,List.getElem?_cons_zero]

end IsaWitness.Chip.GB10
end
