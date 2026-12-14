module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcScope
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Perms
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.Perms
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
set_option linter.unusedSectionVars false
noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
set_option autoImplicit false

-- CORE: DCZero tests Device independently of the requested alignment.
public theorem dc_alignment_ok : StDcAlignment := by
  intro s s0 va c w acc scope d m attrs t _
  have dev := maRel_device attrs
  obtain ⟨_, _, _, _, noTag, noLdSm⟩ := scope.plain
  have fetch : (acc.acctype == AccessType.AccessType_IFETCH) = false := by
    rcases scope.kind.2 with ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ <;> rw [k] <;> rfl
  cases z : (acc.acctype == AccessType.AccessType_DCZero) <;>
    simp [AArch64_S1HasAlignmentFault, fetch, z, noTag, noLdSm, dcAlignFault,
      HaveMTEExt, bind, EStateM.bind, pure, EStateM.pure, dev, Attrs.device]

end IsaWitness.Std.Translate.Proof

