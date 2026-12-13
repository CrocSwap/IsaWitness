/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Arch.TlbiDecode
public import IsaWitness.ModelIface.Arch.Kit.UserView

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Shadow equivalences: TLBI decode (VA operand)

`Tlb.decodeTlbi` restates the A64 TLBI operand decoding. This module links its VA-operand fields to
the TLBI event
the model's `AArch64_TLBI_VA` pushes. Two caveats: the equivalence holds on VA[55:0] only (the model
zero-extends
bits 63:56, `tlbiVA` sign-extends from bit 55, a convention), and the pushed record also carries
three oracle-drawn
fields (`ipaspace`, `end_address_name`, `tg`) that no decoder view can match.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Shadow
set_option autoImplicit false

set_option pilot.evalCompositionalNative false in
set_option maxHeartbeats 200000 in
drive_interface tlbiVa_native, tlbiVa_eq, tlbiVa_spec :
  fun (s : State) (sec : SecurityState) (reg : Regime) (vmid : BitVec 16) (sh : Shareability) (lv :
      TLBILevel)
      (attr : TLBIMemAttr) (xt : BitVec 64) =>
    AArch64_TLBI_VA sec reg vmid sh lv attr xt s

open IsaWitness.Std.Tlb in
/-- The ASID field `AArch64_TLBI_VA` (and VAA/ASID) reports is the decoder's ASID. -/
theorem tlbi_asid_decode (xt : BitVec 64) :
    Sail.BitVec.extractLsb xt 63 48 = BitVec.ofNat 16 (bitsOf xt 48 16) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.extractLsb, bitsOf, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat]

open IsaWitness.Std.Tlb in
/-- The reported VA agrees with the decoder's `tlbiVA` on bits 55:0 (the architecturally significant
bits); the
model zero-extends bits 63:56 where `tlbiVA` sign-extends from bit 55. -/
theorem tlbi_va_decode (xt : BitVec 64) :
    (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb xt 43 0 +++ (Zeros (n := 12))) 64).toNat % 2 ^
        56 =
      (tlbiVA xt).toNat % 2 ^ 56 := by
  have hl : (Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb xt 43 0 +++ (Zeros (n := 12))) 64).toNat
      =
      xt.toNat % 2 ^ 44 * 4096 := by
    simp only [Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb, Zeros, BitVec.extractLsb,
        BitVec.extractLsb']
    simp only [BitVec.toNat_setWidth]
    rw [BitVec.toNat_append]
    simp [BitVec.castWidth, BitVec.zero, Nat.shiftLeft_eq]
    omega
  rw [hl]
  unfold tlbiVA bitsOf
  simp only [Nat.shiftRight_zero]
  have ha : xt.toNat % 2 ^ 44 * 4096 < 2 ^ 56 := by omega
  split
  · simp only [BitVec.toNat_ofNat]; omega
  · simp only [BitVec.toNat_ofNat]; omega

open IsaWitness.Std.Tlb in
/-- At EL1-3, `AArch64_TLBI_VA` succeeds and pushes exactly one TLBI event whose ASID, VA (bits
55:0), TTL field and
level agree with the decoder's view of `Xt`. The event's `ipaspace`, `end_address_name` and `tg` are
oracle draws
and are deliberately not part of this view. -/
theorem tlbiVa_event_decode (s : State) (sec : SecurityState) (reg : Regime) (vmid : BitVec 16)
    (sh : Shareability) (lv : TLBILevel) (attr : TLBIMemAttr) (xt : BitVec 64)
    (hEL : s.regs.PSTATE.EL = 3#2 ∨ s.regs.PSTATE.EL = 2#2 ∨ s.regs.PSTATE.EL = 1#2) :
    ∃ u rec, AArch64_TLBI_VA sec reg vmid sh lv attr xt s = .ok () u ∧
      u.events = s.events.push (Event.tlbi { rec' := rec, shareability := sh }) ∧ u.regs = s.regs ∧
      rec.op = .TLBIOp_VA ∧ rec.vmid = vmid ∧ rec.level = lv ∧
      rec.asid = BitVec.ofNat 16 (bitsOf xt 48 16) ∧
      rec.address.toNat % 2 ^ 56 = (tlbiVA xt).toNat % 2 ^ 56 ∧
      rec.ttl = Sail.BitVec.extractLsb xt 47 44 := by
  rw [tlbiVa_spec]
  split
  · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, tlbi_asid_decode xt, tlbi_va_decode xt, rfl⟩
  · contradiction

end IsaWitness.Std.Shadow
