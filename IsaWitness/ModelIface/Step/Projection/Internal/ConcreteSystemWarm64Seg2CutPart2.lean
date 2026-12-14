/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L2Shard00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L2Shard01
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.UserView.ConcreteSystemAgreement
    IsaWitness.Std.Kit.Closure
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Register ArmFull.Functions
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
namespace IsaWitness.Std.UserView.ConcreteSystemWrite.Seg2Parts
public section

@[expose] def seg2_p2 (cold : Bool) (k : SailM Bool) : SailM Bool := do
  let w__949 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__949 34 34 0#1)
  if (cold : Bool)
  then
    (do
      let w__950 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
      writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__950 31 30 0b00#2))
  else (pure (()))
  let w__951 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (BitVec.update w__951 29 (Bit 0#1))
  if (cold : Bool)
  then
    (do
      let w__952 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
      writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__952 28 28 1#1))
  else (pure (()))
  let w__953 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__953 26 24 0b000#3)
  let w__954 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__954 23 23 0#1)
  let w__955 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (BitVec.update w__955 22 (Bit 0#1))
  let w__956 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__956 21 21 0#1)
  let w__957 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__957 20 20 0#1)
  let w__958 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__958 18 18 0#1)
  let w__959 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__959 17 17 0#1)
  let w__960 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (BitVec.update w__960 8 (Bit 0#1))
  let w__961 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (BitVec.update w__961 5 (Bit 0#1))
  let w__962 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__962 4 4 0#1)
  let w__963 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (BitVec.update w__963 3 (Bit 0#1))
  let w__964 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__964 2 2 0#1)
  let w__965 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (BitVec.update w__965 1 (Bit 0#1))
  let w__966 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__966 0 0 0#1)
  let w__967 ← (( do readReg SCTLR2_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR2_EL3 (Sail.BitVec.updateSubrange w__967 63 5
    0b00000000000000000000000000000000000000000000000000000000000#59)
  let w__968 ← (( do readReg SCTLR2_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR2_EL3 (Sail.BitVec.updateSubrange w__968 4 4 0#1)
  let w__969 ← (( do readReg SCTLR2_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR2_EL3 (Sail.BitVec.updateSubrange w__969 3 3 0#1)
  let w__970 ← (( do readReg SCTLR2_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR2_EL3 (BitVec.update w__970 2 (Bit 0#1))
  let w__971 ← (( do readReg SCTLR2_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR2_EL3 (Sail.BitVec.updateSubrange w__971 1 1 0#1)
  let w__972 ← (( do readReg SCTLR2_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR2_EL3 (BitVec.update w__972 0 (Bit 0#1))
  let w__973 ← (( do readReg PMCNTENSET_EL0 ) : SailM (BitVec 64) )
  writeReg PMCNTENSET_EL0 (Sail.BitVec.updateSubrange w__973 63 33
    0b0000000000000000000000000000000#31)
  let w__974 ← (( do readReg PMCNTENSET_EL0 ) : SailM (BitVec 64) )
  writeReg PMCNTENSET_EL0 (BitVec.update w__974 32 (Bit 0#1))
  let w__975 ← (( do readReg ICC_SRE_EL2 ) : SailM (BitVec 64) )
  writeReg ICC_SRE_EL2 (Sail.BitVec.updateSubrange w__975 63 4
    0b000000000000000000000000000000000000000000000000000000000000#60)
  let w__976 ← (( do readReg ICC_SRE_EL2 ) : SailM (BitVec 64) )
  writeReg ICC_SRE_EL2 (Sail.BitVec.updateSubrange w__976 2 2 0#1)
  let w__977 ← (( do readReg ICC_SRE_EL2 ) : SailM (BitVec 64) )
  writeReg ICC_SRE_EL2 (Sail.BitVec.updateSubrange w__977 1 1 0#1)
  let w__978 ← (( do readReg ICC_SRE_EL2 ) : SailM (BitVec 64) )
  writeReg ICC_SRE_EL2 (Sail.BitVec.updateSubrange w__978 0 0 0#1)
  let w__979 ← (( do readReg CNTPS_CTL_EL1 ) : SailM (BitVec 64) )
  writeReg CNTPS_CTL_EL1 (Sail.BitVec.updateSubrange w__979 63 3
    0b0000000000000000000000000000000000000000000000000000000000000#61)
  let w__980 ← (( do readReg DACR32_EL2 ) : SailM (BitVec 64) )
  writeReg DACR32_EL2 (Sail.BitVec.updateSubrange w__980 63 32
    0b00000000000000000000000000000000#32)
  let w__981 ← (( do readReg LORC_EL1 ) : SailM (BitVec 64) )
  writeReg LORC_EL1 (Sail.BitVec.updateSubrange w__981 63 10
    0b000000000000000000000000000000000000000000000000000000#54)
  let w__982 ← (( do readReg LORC_EL1 ) : SailM (BitVec 64) )
  writeReg LORC_EL1 (BitVec.update w__982 1 (Bit 0#1))
  let w__983 ← (( do readReg LORC_EL1 ) : SailM (BitVec 64) )
  writeReg LORC_EL1 (Sail.BitVec.updateSubrange w__983 0 0 0#1)
  let w__984 ← (( do readReg ID_AA64PFR2_EL1 ) : SailM (BitVec 64) )
  writeReg ID_AA64PFR2_EL1 (Sail.BitVec.updateSubrange w__984 63 12
    0b0000000000000000000000000000000000000000000000000000#52)
  let w__985 ← (( do readReg TCR_EL2 ) : SailM (BitVec 64) )
  writeReg TCR_EL2 (Sail.BitVec.updateSubrange w__985 63 34 0b000000000000000000000000000000#30)
  let w__986 ← (( do readReg TCR_EL2 ) : SailM (BitVec 64) )
  writeReg TCR_EL2 (BitVec.update w__986 31 (Bit 1#1))
  let w__987 ← (( do readReg TCR_EL2 ) : SailM (BitVec 64) )
  writeReg TCR_EL2 (BitVec.update w__987 23 (Bit 1#1))
  let w__988 ← (( do readReg TCR_EL2 ) : SailM (BitVec 64) )
  writeReg TCR_EL2 (BitVec.update w__988 19 (Bit 0#1))
  let w__989 ← (( do readReg TCR_EL2 ) : SailM (BitVec 64) )
  writeReg TCR_EL2 (Sail.BitVec.updateSubrange w__989 7 6 0b00#2)
  let w__990 ← (( do readReg TCR_EL2 ) : SailM (BitVec 64) )
  writeReg TCR_EL2 (Sail.BitVec.updateSubrange w__990 63 62 0b00#2)
  let w__991 ← (( do readReg TCR_EL2 ) : SailM (BitVec 64) )
  writeReg TCR_EL2 (BitVec.update w__991 35 (Bit 0#1))
  let w__992 ← (( do readReg TCR_EL2 ) : SailM (BitVec 64) )
  writeReg TCR_EL2 (BitVec.update w__992 6 (Bit 0#1))
  let w__993 ← (( do readReg CCSIDR2_EL1 ) : SailM (BitVec 64) )
  writeReg CCSIDR2_EL1 (Sail.BitVec.updateSubrange w__993 63 24
    0b0000000000000000000000000000000000000000#40)
  let w__994 ← (( do readReg ICC_ASGI1R_EL1 ) : SailM (BitVec 64) )
  writeReg ICC_ASGI1R_EL1 (Sail.BitVec.updateSubrange w__994 63 56 0b00000000#8)
  let w__995 ← (( do readReg ICC_ASGI1R_EL1 ) : SailM (BitVec 64) )
  writeReg ICC_ASGI1R_EL1 (Sail.BitVec.updateSubrange w__995 43 41 0b000#3)
  let w__996 ← (( do readReg ICC_ASGI1R_EL1 ) : SailM (BitVec 64) )
  writeReg ICC_ASGI1R_EL1 (Sail.BitVec.updateSubrange w__996 31 28 0b0000#4)
  let w__997 ← (( do readReg CTR_EL0 ) : SailM (BitVec 64) )
  writeReg CTR_EL0 (Sail.BitVec.updateSubrange w__997 63 38 0b00000000000000000000000000#26)
  let w__998 ← (( do readReg CTR_EL0 ) : SailM (BitVec 64) )
  writeReg CTR_EL0 (BitVec.update w__998 31 (Bit 1#1))
  let w__999 ← (( do readReg CTR_EL0 ) : SailM (BitVec 64) )
  writeReg CTR_EL0 (BitVec.update w__999 30 (Bit 0#1))
  let w__1000 ← (( do readReg CTR_EL0 ) : SailM (BitVec 64) )
  writeReg CTR_EL0 (Sail.BitVec.updateSubrange w__1000 13 4 0b0000000000#10)
  let w__1001 ← (( do readReg SPSR_und ) : SailM (BitVec 64) )
  writeReg SPSR_und (Sail.BitVec.updateSubrange w__1001 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__1002 ← (( do readReg SPSR_und ) : SailM (BitVec 64) )
  writeReg SPSR_und (Sail.BitVec.updateSubrange w__1002 63 32 0b00000000000000000000000000000000#32)
  let w__1003 ← (( do readReg ID_AA64ISAR2_EL1 ) : SailM (BitVec 64) )
  writeReg ID_AA64ISAR2_EL1 (Sail.BitVec.updateSubrange w__1003 63 56 0b00000000#8)
  k

theorem seg2_part2 (cold : Bool) (k : SailM Bool) (hk : InScope k) :
    InScope (seg2_p2 cold k) := by
  unfold seg2_p2
  systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite.Seg2Parts
