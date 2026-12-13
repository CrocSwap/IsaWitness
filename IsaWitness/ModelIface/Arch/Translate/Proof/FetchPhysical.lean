/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Bytes

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

-- CORE: connect the model's four-byte physical read and event to the assembled fetch word.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof

private theorem readBytes4_ok {s : State} {pa : Nat} {b0 b1 b2 b3 : BitVec 8}
    (h0 : s.mem.get? pa = some b0) (h1 : s.mem.get? (pa + 1) = some b1)
    (h2 : s.mem.get? (pa + 2) = some b2) (h3 : s.mem.get? (pa + 3) = some b3) :
    (PreSail.readBytes 4 pa : SailM (BitVec 32 × Option Bool)) s =
      .ok (BitVec.append (BitVec.append (BitVec.append b3 b2) b1) b0, none) s := by
  simp only [PreSail.readBytes, bind, EStateM.bind, pure, EStateM.pure, Nat.add_assoc,
      Nat.reduceAdd]
  simp only [readByte_ok h0, readByte_ok h1, readByte_ok h2, readByte_ok h3]

/-- Four present bytes on a regular memory page return little-endian data and one model read event.
  -/
theorem physMemRead4_ok {s : State} (desc : AddressDescriptor) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) {b0 b1 b2 b3 : BitVec 8}
    (hG : desc.paddress.address.toNat >>> 16 ≠ GIC_BASE.toNat)
    (hU : desc.paddress.address.toNat >>> 16 ≠ UART_BASE.toNat)
    (h0 : s.mem.get? desc.paddress.address.toNat = some b0)
    (h1 : s.mem.get? (desc.paddress.address.toNat + 1) = some b1)
    (h2 : s.mem.get? (desc.paddress.address.toNat + 2) = some b2)
    (h3 : s.mem.get? (desc.paddress.address.toNat + 3) = some b3) :
    PhysMemRead desc 4 acc ti s = .ok (CreatePhysMemRetStatus Fault.Fault_None,
        BitVec.append (BitVec.append (BitVec.append b3 b2) b1) b0)
      { s with events := s.events.push (.memRead desc.paddress.address.toNat 4
          ((some desc.vaddress).map (·.toNat)) (AccessDescriptor_to_Access_kind acc) false) } := by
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
  · have read := readBytes4_ok
      (s := { s with events := s.events.push (.memRead desc.paddress.address.toNat 4
          ((some desc.vaddress).map (·.toNat)) (AccessDescriptor_to_Access_kind acc) false) }) h0 h1
              h2 h3
    simp only [ConcurrencyInterfaceV1.sail_mem_read, PreSail.sail_mem_read, PreSail.logEvent,
        read_request,
      bind, EStateM.bind, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure,
          EStateM.pure]
    rw [read]

end IsaWitness.Std.Translate.Proof
