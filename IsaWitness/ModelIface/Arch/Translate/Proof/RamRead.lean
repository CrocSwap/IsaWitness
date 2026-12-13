/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Bytes


public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.UserOnly

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

/-- The actual ordinary physical read is normal when the release memory
contains every byte of its request. It returns Fault_None, so the caller's
external-abort branch is unreachable on this read. -/
theorem physMemReadBacked (size : Nat) (desc : AddressDescriptor)
    (acc : AccessDescriptor) (ti : Option TranslationInfo) (s : State)
    (hG : desc.paddress.address.toNat >>> 16 ≠ GIC_BASE.toNat)
    (hU : desc.paddress.address.toNat >>> 16 ≠ UART_BASE.toNat)
    (backed : ReadBacked size desc.paddress.address.toNat s) :
    ∃ value, PhysMemRead desc size acc ti s =
      .ok (CreatePhysMemRetStatus Fault.Fault_None, value)
        { s with events := s.events.push (.memRead desc.paddress.address.toNat size
            ((some desc.vaddress).map (·.toNat)) (AccessDescriptor_to_Access_kind acc) false) } :=
                by
  unfold PhysMemRead
  split
  · rename_i hc
    exfalso
    apply hG
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have h := congrArg BitVec.toNat hc.2
    simp [Sail.BitVec.extractLsb, ZeroExtend1, Sail.BitVec.castWidth, Sail.Int.toNatChecked,
      Sail.BitVec.zeroExtend, BitVec.extractLsb_toNat] at h
    have hp := desc.paddress.address.isLt
    have hg := GIC_BASE.isLt
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow]; omega), Nat.mod_eq_of_lt (by omega)]
        at h
    exact h
  split
  · rename_i hc
    exfalso
    apply hU
    simp only [beq_iff_eq] at hc
    have h := congrArg BitVec.toNat hc
    simp [Sail.BitVec.extractLsb, ZeroExtend1, Sail.BitVec.castWidth, Sail.Int.toNatChecked,
      Sail.BitVec.zeroExtend, BitVec.extractLsb_toNat] at h
    have hp := desc.paddress.address.isLt
    have hu := UART_BASE.isLt
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow]; omega), Nat.mod_eq_of_lt (by omega)]
        at h
    exact h
  · let after : State := {s with events := s.events.push (.memRead desc.paddress.address.toNat size
      ((some desc.vaddress).map (·.toNat)) (AccessDescriptor_to_Access_kind acc) false)}
    have afterBacked : ReadBacked size desc.paddress.address.toNat after := backed
    obtain ⟨⟨value, tag⟩, read⟩ := readBytesBacked size desc.paddress.address.toNat after
        afterBacked
    refine ⟨value, ?_⟩
    simp only [ConcurrencyInterfaceV1.sail_mem_read, PreSail.sail_mem_read, PreSail.logEvent,
        read_request,
      bind, EStateM.bind, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure,
          EStateM.pure]
    have direct : (PreSail.readBytes size desc.paddress.address.toNat : SailM _) after =
      EStateM.Result.ok (value, tag) after := read
    rw [direct]

end IsaWitness.Std.Translate.Proof
end
