/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Tools.ReadKind
import IsaWitness.ModelIface.Arch.Translate.Internal.Bytes
public import IsaWitness.ModelIface.Arch.Interface.CT.Physical
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Translate.Proof.FetchPhysical

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate
namespace IsaWitness.Std.CT
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch] {s : State} {ad : AddressDescriptor}

theorem physicalEight (acc : AccessDescriptor)
    (off : isMMIO ad.paddress.address.toNat = false)
    (bytes : ∀ j : Fin 8, (s.mem.get? (ad.paddress.address.toNat + j.val)).isSome = true) :
    Physical s ad 8 acc (readDesc (memOf s) false ad.paddress.address.toNat) := by
  simp only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at off
  obtain ⟨_, b0⟩ := Option.isSome_iff_exists.mp (bytes 0)
  obtain ⟨_, b1⟩ := Option.isSome_iff_exists.mp (bytes 1)
  obtain ⟨_, b2⟩ := Option.isSome_iff_exists.mp (bytes 2)
  obtain ⟨_, b3⟩ := Option.isSome_iff_exists.mp (bytes 3)
  obtain ⟨_, b4⟩ := Option.isSome_iff_exists.mp (bytes 4)
  obtain ⟨_, b5⟩ := Option.isSome_iff_exists.mp (bytes 5)
  obtain ⟨_, b6⟩ := Option.isSome_iff_exists.mp (bytes 6)
  obtain ⟨_, b7⟩ := Option.isSome_iff_exists.mp (bytes 7)
  exact fun ti => IsaWitness.Std.Translate.Proof.physMemRead8_ok ad acc ti off.1 off.2
    b0 b1 b2 b3 b4 b5 b6 b7

theorem physicalFour (acc : AccessDescriptor)
    (off : isMMIO ad.paddress.address.toNat = false)
    (bytes : ∀ j : Fin 4, (s.mem.get? (ad.paddress.address.toNat + j.val)).isSome = true) :
    ∃ v, Physical s ad 4 acc v := by
  simp only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at off
  obtain ⟨x0, b0⟩ := Option.isSome_iff_exists.mp (bytes 0)
  obtain ⟨x1, b1⟩ := Option.isSome_iff_exists.mp (bytes 1)
  obtain ⟨x2, b2⟩ := Option.isSome_iff_exists.mp (bytes 2)
  obtain ⟨x3, b3⟩ := Option.isSome_iff_exists.mp (bytes 3)
  let word := BitVec.append (BitVec.append (BitVec.append x3 x2) x1) x0
  exact ⟨word, fun ti =>
    IsaWitness.Std.Translate.Proof.physMemRead4_ok ad acc ti off.1 off.2 b0 b1 b2 b3⟩

omit [IsaWitness.ModelIface.ModelFacts.ForArch] in
theorem event_load {acc : AccessDescriptor} (kind : acc.acctype = .AccessType_GPR)
    (ad : AddressDescriptor) :
    physicalEvent ad 8 acc =
      .memRead ad.paddress.address.toNat 8 (some ad.vaddress.toNat)
        (if IsaWitness.ReadKind.nt acc then .AK_arch (.SAcc_NT_GPR ())
         else .AK_explicit (IsaWitness.ReadKind.scalar acc)) false :=
  congrArg (fun k => Event.memRead ad.paddress.address.toNat 8 (some ad.vaddress.toNat) k false)
    (IsaWitness.ReadKind.scalarKind acc kind)

omit [IsaWitness.ModelIface.ModelFacts.ForArch] in
theorem event_fetch {acc : AccessDescriptor} (kind : acc.acctype = .AccessType_IFETCH)
    (ad : AddressDescriptor) :
    physicalEvent ad 4 acc =
      .memRead ad.paddress.address.toNat 4 (some ad.vaddress.toNat) (.AK_ifetch ()) false := by
  unfold physicalEvent AccessDescriptor_to_Access_kind
  rw [kind]

end IsaWitness.Std.CT
