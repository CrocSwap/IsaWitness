/-
SPDX-FileCopyrightText: 2026 Crocodile Labs Inc.
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.FieldRun

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.Std.Census
set_option autoImplicit false

theorem allInAlignedQuantity_run (address : BitVec 64) (size alignment : Int) (s : State)
    (fits : size ≤ alignment) :
    AllInAlignedQuantity address size alignment s =
      .ok (Align_bits (BitVec.subInt (BitVec.addInt address size) 1) alignment == Align_bits address
          alignment) s := by
  unfold AllInAlignedQuantity
  simp [ArmFull.assert, PreSail.assert, fits, pure, EStateM.pure, bind, EStateM.bind]

theorem unalignedAccessFaults_ls64 (acc : AccessDescriptor) (addr : BitVec 64) (n : Int)
    (isLs64 : acc.ls64 = true) :
    AArch64_UnalignedAccessFaults acc addr n = (AlignmentEnforced () >>= fun _ => pure true) := by
  unfold AArch64_UnalignedAccessFaults
  simp [isLs64]

theorem ls64Descriptor_flag (op : MemOp) (tag : Bool) (s t : State) (desc : AccessDescriptor)
    (run : CreateAccDescLS64 op tag s = .ok desc t) : desc.ls64 = true := by
  unfold CreateAccDescLS64 at run
  obtain ⟨_, _, _, h⟩ := Exception.bind_ok run
  obtain ⟨_, _, _, h⟩ := Exception.bind_ok h
  simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at h
  rw [← h.1]



end IsaWitness.Std.Census
end
