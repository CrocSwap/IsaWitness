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

@[expose] def seg2_p1 (cold : Bool) (k : SailM Bool) : SailM Bool := do
  let w__894 ← (( do readReg CNTHCTL_EL2 ) : SailM (BitVec 64) )
  writeReg CNTHCTL_EL2 (Sail.BitVec.updateSubrange w__894 11 8 0b0000#4)
  let w__895 ← (( do readReg MDRAR_EL1 ) : SailM (BitVec 64) )
  writeReg MDRAR_EL1 (Sail.BitVec.updateSubrange w__895 63 56 0b00000000#8)
  let w__896 ← (( do readReg MDRAR_EL1 ) : SailM (BitVec 64) )
  writeReg MDRAR_EL1 (Sail.BitVec.updateSubrange w__896 11 2 0b0000000000#10)
  let w__897 ← (( do readReg OSDTRRX_EL1 ) : SailM (BitVec 64) )
  writeReg OSDTRRX_EL1 (Sail.BitVec.updateSubrange w__897 63 32
    0b00000000000000000000000000000000#32)
  let w__898 ← (( do readReg PFAR_EL1 ) : SailM (BitVec 64) )
  writeReg PFAR_EL1 (Sail.BitVec.updateSubrange w__898 61 56 0b000000#6)
  let w__899 ← (( do readReg IFSR32_EL2 ) : SailM (BitVec 64) )
  writeReg IFSR32_EL2 (Sail.BitVec.updateSubrange w__899 63 17
    0b00000000000000000000000000000000000000000000000#47)
  let w__900 ← (( do readReg IFSR32_EL2 ) : SailM (BitVec 64) )
  writeReg IFSR32_EL2 (Sail.BitVec.updateSubrange w__900 15 13 0b000#3)
  let w__901 ← (( do readReg IFSR32_EL2 ) : SailM (BitVec 64) )
  writeReg IFSR32_EL2 (BitVec.update w__901 11 (Bit 0#1))
  let w__902 ← (( do readReg IFSR32_EL2 ) : SailM (BitVec 64) )
  writeReg IFSR32_EL2 (Sail.BitVec.updateSubrange w__902 8 4 0b00000#5)
  let w__903 ← (( do readReg IFSR32_EL2 ) : SailM (BitVec 64) )
  writeReg IFSR32_EL2 (Sail.BitVec.updateSubrange w__903 63 17
    0b00000000000000000000000000000000000000000000000#47)
  let w__904 ← (( do readReg IFSR32_EL2 ) : SailM (BitVec 64) )
  writeReg IFSR32_EL2 (Sail.BitVec.updateSubrange w__904 15 13 0b000#3)
  let w__905 ← (( do readReg IFSR32_EL2 ) : SailM (BitVec 64) )
  writeReg IFSR32_EL2 (Sail.BitVec.updateSubrange w__905 11 10 0b00#2)
  let w__906 ← (( do readReg IFSR32_EL2 ) : SailM (BitVec 64) )
  writeReg IFSR32_EL2 (Sail.BitVec.updateSubrange w__906 8 6 0b000#3)
  let w__907 ← (( do readReg ICC_IGRPEN1_EL3 ) : SailM (BitVec 64) )
  writeReg ICC_IGRPEN1_EL3 (Sail.BitVec.updateSubrange w__907 63 2
    0b00000000000000000000000000000000000000000000000000000000000000#62)
  let w__908 ← (( do readReg ICC_IGRPEN1_EL3 ) : SailM (BitVec 64) )
  writeReg ICC_IGRPEN1_EL3 (Sail.BitVec.updateSubrange w__908 1 1 0#1)
  let w__909 ← (( do readReg ICC_IGRPEN1_EL3 ) : SailM (BitVec 64) )
  writeReg ICC_IGRPEN1_EL3 (Sail.BitVec.updateSubrange w__909 0 0 0#1)
  let w__910 ← (( do readReg ID_MMFR1_EL1 ) : SailM (BitVec 64) )
  writeReg ID_MMFR1_EL1 (Sail.BitVec.updateSubrange w__910 63 32
    0b00000000000000000000000000000000#32)
  let w__911 ← (( do readReg ID_MMFR1_EL1 ) : SailM (BitVec 64) )
  writeReg ID_MMFR1_EL1 (Sail.BitVec.updateSubrange w__911 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__912 ← (( do readReg LORSA_EL1 ) : SailM (BitVec 64) )
  writeReg LORSA_EL1 (Sail.BitVec.updateSubrange w__912 63 56 0b00000000#8)
  let w__913 ← (( do readReg LORSA_EL1 ) : SailM (BitVec 64) )
  writeReg LORSA_EL1 (Sail.BitVec.updateSubrange w__913 15 1 0b000000000000000#15)
  let w__914 ← (( do readReg LORSA_EL1 ) : SailM (BitVec 64) )
  writeReg LORSA_EL1 (Sail.BitVec.updateSubrange w__914 0 0 0#1)
  let w__915 ← (( do readReg PMSWINC_EL0 ) : SailM (BitVec 64) )
  writeReg PMSWINC_EL0 (Sail.BitVec.updateSubrange w__915 63 31
    0b000000000000000000000000000000000#33)
  let w__916 ← (( do readReg ESR_EL3 ) : SailM (BitVec 64) )
  writeReg ESR_EL3 (Sail.BitVec.updateSubrange w__916 63 56 0b00000000#8)
  let w__917 ← (( do readReg CNTV_CTL_EL0 ) : SailM (BitVec 64) )
  writeReg CNTV_CTL_EL0 (Sail.BitVec.updateSubrange w__917 63 3
    0b0000000000000000000000000000000000000000000000000000000000000#61)
  let w__918 ← (( do readReg TRFCR_EL1 ) : SailM (BitVec 64) )
  writeReg TRFCR_EL1 (Sail.BitVec.updateSubrange w__918 63 7
    0b000000000000000000000000000000000000000000000000000000000#57)
  let w__919 ← (( do readReg TRFCR_EL1 ) : SailM (BitVec 64) )
  writeReg TRFCR_EL1 (Sail.BitVec.updateSubrange w__919 4 2 0b000#3)
  let w__920 ← (( do readReg TRFCR_EL1 ) : SailM (BitVec 64) )
  writeReg TRFCR_EL1 (Sail.BitVec.updateSubrange w__920 1 1 0#1)
  let w__921 ← (( do readReg TRFCR_EL1 ) : SailM (BitVec 64) )
  writeReg TRFCR_EL1 (Sail.BitVec.updateSubrange w__921 0 0 0#1)
  let w__922 ← (( do readReg ID_MMFR0_EL1 ) : SailM (BitVec 64) )
  writeReg ID_MMFR0_EL1 (Sail.BitVec.updateSubrange w__922 63 32
    0b00000000000000000000000000000000#32)
  let w__923 ← (( do readReg ID_MMFR0_EL1 ) : SailM (BitVec 64) )
  writeReg ID_MMFR0_EL1 (Sail.BitVec.updateSubrange w__923 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__924 ← (( do readReg OSDTRTX_EL1 ) : SailM (BitVec 64) )
  writeReg OSDTRTX_EL1 (Sail.BitVec.updateSubrange w__924 63 32
    0b00000000000000000000000000000000#32)
  let w__925 ← (( do readReg ICH_VMCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_VMCR_EL2 (Sail.BitVec.updateSubrange w__925 63 32
    0b00000000000000000000000000000000#32)
  let w__926 ← (( do readReg ICH_VMCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_VMCR_EL2 (Sail.BitVec.updateSubrange w__926 17 10 0b00000000#8)
  let w__927 ← (( do readReg ICH_VMCR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_VMCR_EL2 (Sail.BitVec.updateSubrange w__927 8 5 0b0000#4)
  let w__928 ← (( do readReg VPIDR_EL2 ) : SailM (BitVec 64) )
  writeReg VPIDR_EL2 (Sail.BitVec.updateSubrange w__928 63 32 0b00000000000000000000000000000000#32)
  let w__929 ← (( do readReg ICC_CTLR_EL3 ) : SailM (BitVec 64) )
  writeReg ICC_CTLR_EL3 (Sail.BitVec.updateSubrange w__929 63 20
    0b00000000000000000000000000000000000000000000#44)
  let w__930 ← (( do readReg ICC_CTLR_EL3 ) : SailM (BitVec 64) )
  writeReg ICC_CTLR_EL3 (BitVec.update w__930 16 (Bit 0#1))
  let w__931 ← (( do readReg ICC_CTLR_EL3 ) : SailM (BitVec 64) )
  writeReg ICC_CTLR_EL3 (BitVec.update w__931 7 (Bit 0#1))
  let w__932 ← (( do readReg ICC_CTLR_EL3 ) : SailM (BitVec 64) )
  writeReg ICC_CTLR_EL3 (Sail.BitVec.updateSubrange w__932 6 6 0#1)
  let w__933 ← (( do readReg SCTLR_EL2 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL2 (Sail.BitVec.updateSubrange w__933 61 61 0#1)
  let w__934 ← (( do readReg SCTLR_EL2 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL2 (BitVec.update w__934 34 (Bit 0#1))
  let w__935 ← (( do readReg SCTLR_EL2 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL2 (BitVec.update w__935 17 (Bit 0#1))
  let w__936 ← (( do readReg SCTLR_EL2 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL2 (Sail.BitVec.updateSubrange w__936 12 12 0#1)
  let w__937 ← (( do readReg SCTLR_EL2 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL2 (BitVec.update w__937 9 (Bit 0#1))
  let w__938 ← (( do readReg SCTLR_EL2 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL2 (Sail.BitVec.updateSubrange w__938 2 2 0#1)
  let w__939 ← (( do readReg SCTLR_EL2 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL2 (Sail.BitVec.updateSubrange w__939 0 0 0#1)
  let w__940 ← (( do readReg OSLSR_EL1 ) : SailM (BitVec 64) )
  writeReg OSLSR_EL1 (Sail.BitVec.updateSubrange w__940 63 4
    0b000000000000000000000000000000000000000000000000000000000000#60)
  if (cold : Bool)
  then
    (do
      let w__941 ← (( do readReg OSLSR_EL1 ) : SailM (BitVec 64) )
      writeReg OSLSR_EL1 (Sail.BitVec.updateSubrange w__941 1 1 1#1))
  else (pure (()))
  let w__942 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__942 63 47 0b00000000000000000#17)
  let w__943 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__943 46 45 0b00#2)
  let w__944 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__944 43 43 0#1)
  let w__945 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (BitVec.update w__945 39 (Bit 0#1))
  if (cold : Bool)
  then
    (do
      let w__946 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
      writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__946 38 38 0#1))
  else (pure (()))
  let w__947 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__947 37 37 0#1)
  let w__948 ← (( do readReg MDCR_EL3 ) : SailM (BitVec 64) )
  writeReg MDCR_EL3 (Sail.BitVec.updateSubrange w__948 35 35 0#1)
  k

theorem seg2_part1 (cold : Bool) (k : SailM Bool) (hk : InScope k) :
    InScope (seg2_p1 cold k) := by
  unfold seg2_p1
  systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite.Seg2Parts
