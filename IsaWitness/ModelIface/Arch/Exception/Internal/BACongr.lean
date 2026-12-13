module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Exception.Internal.RdFrames
public import IsaWitness.ModelIface.Core.Tools.ReadCongr
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option maxRecDepth 100000

omit hMF in
/-- The union of the read sets on `AArch64_BranchAddr`'s path. -/
def baR (s : State) :=
  (s.regs.PSTATE.EL, s.regs.PSTATE.nRW, s.regs.FeatureImpl, s.regs.bank_BitVec_64 .SCR_EL3,
      s.regs.bank_BitVec_32 .SCR,
   s.regs.bank_BitVec_64 .HCR_EL2, s.regs.bank_BitVec_64 .TCR_EL1, s.regs.bank_BitVec_64 .TCR_EL2,
   s.regs.bank_BitVec_64 .TCR_EL3)

set_option maxHeartbeats 4000000 in
set_option pilot.evalCompositionalNative false in
set_option pilot.emitSplitMax 0 in
drive_interface tbiB_native, tbiB_eq, tbiB_spec : fun (s : Drive.State) (va : BitVec 64) (el :
    BitVec 2)
    (hel : el ≠ 0#2) => EffectiveTBI va true el s
set_option maxHeartbeats 4000000 in
read_congr tbiB_congr : tbiB_spec dropping choice
drive_interface uaB_native, uaB_eq, uaB_spec : fun (s : State) => UsingAArch32 () s
read_congr uaB_congr : uaB_spec dropping choice
drive_interface hvB_native, hvB_eq, hvB_spec : fun (s : State) (el : BitVec 2) => HaveEL el s
read_congr hvB_congr : hvB_spec dropping choice
read_congr euB_congr : Drive.eluse32_spec dropping choice
read_congr ihB_congr : Drive.isinhost_spec dropping choice

source_projection_frame tbiB_rmte : fun (va : BitVec 64) (el : BitVec 2) =>
    EffectiveTBI va true el using rmte
source_projection_frame uaB_rmte : UsingAArch32 () using rmte
source_projection_frame hvB_rmte : fun (el : BitVec 2) => HaveEL el using rmte
source_projection_frame euB_rmte : fun (el : BitVec 2) => ELUsingAArch32 el using rmte
source_projection_frame ihB_rmte : IsInHost () using rmte
end IsaWitness.Std.Exception
