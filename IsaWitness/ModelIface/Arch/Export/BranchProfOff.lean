/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.BranchProfOff
import IsaWitness.ModelIface.Arch.Debug.Internal.Off.BranchProfOff

public section
/-! [X] (lane M3): exports `ModelIface.Arch.BranchProfOff.Facts`, a proved instance (not a model
assumption). -/
set_option autoImplicit false

namespace IsaWitness.Export.BranchProfOff

instance facts [IsaWitness.ModelIface.ModelFacts.ForArch] :
    IsaWitness.ModelIface.Arch.BranchProfOff.Facts where
  speBranch_quiet := IsaWitness.Std.Debug.Off.BranchProfOff.speBranch_quietA
  speBranch_occ := IsaWitness.Std.Debug.Off.BranchProfOff.speBranch_occA
  brbeBranch_run := IsaWitness.Std.Debug.Off.BranchProfOff.brbeBranch_runA
  brbeBranch_quiet := IsaWitness.Std.Debug.Off.BranchProfOff.brbeBranch_quietA

end IsaWitness.Export.BranchProfOff
