/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.Ready.Defs
public import IsaWitness.Forms.TwoRun.SysNs.Defs
public import IsaWitness.Arch.Interface.Facts

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- One concrete public register set for the C6 cycle and the load/ALU rules. -/
@[expose] noncomputable def cyclePub : List Loc :=
  (List.finRange 31).map Loc.gpr ++ [.field ._PC, .bBitVec_64 .MDSCR_EL1] ++
    Forms.TwoRun.readyLocs ++ Forms.TwoRun.sysReadsNs ++ ArchFacts.translationControlLocs

end IsaWitness.Release.TwoRun
