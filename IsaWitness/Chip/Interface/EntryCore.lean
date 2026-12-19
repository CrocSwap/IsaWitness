/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Cycle.Interface.CycleStmt

@[expose] public section
namespace IsaWitness.Chip.GB10
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- Entry conditions determined by a matching core. The interrupt configuration
includes the AArch64, implementation parameter and RME conditions. -/
structure EntryCore (s : State) : Prop where
  intCfg : CycleInterruptEntryConfig s.regs
  securityEncoding : SecurityEncodingValid s.regs
  el3 : haveEL s.regs EL3 = true
  ls64Dep : CycleData.ls64Dep s
  noMteStoreOnly : CycleData.noMteStoreOnly s
  mte4PAuth2 : CycleData.mte4PAuth2 s

end IsaWitness.Chip.GB10
