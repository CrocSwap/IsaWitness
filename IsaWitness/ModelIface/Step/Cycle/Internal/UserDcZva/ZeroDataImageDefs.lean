/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroPhysicalImageDefs
public import IsaWitness.ModelIface.Step.Interface.S3Zva

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
open IsaWitness.ModelIface.Step.S3Zva
namespace IsaWitness.Std.Leak
set_option autoImplicit false

/-- The real descriptor update and the zero block are distinct memory effects. -/
def ZeroBlockImage (s t : State) (x : BitVec 64) (acc : AccessDescriptor) : Prop :=
  let n := zvaSizeS s.regs
  let va := Align_bits x n
  ∃ c ad u up, DcScope s va acc c ∧
    AArch64_TranslateAddress va acc true n (bumpState 1677 s) = .ok ad u ∧
    IsFault ad = false ∧
    u.regs = s.regs ∧ u.mem = applyUpdate c.ee s.mem up ∧ u.tags = s.tags ∧
    ZeroImage ad.paddress.address n u t

end IsaWitness.Std.Leak
