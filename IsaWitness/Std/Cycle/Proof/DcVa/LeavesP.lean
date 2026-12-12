/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.KitStepsP
public import IsaWitness.Std.Cycle.Proof.DcVa.ZvaP
public import IsaWitness.Std.Cycle.Proof.DcVa.DcZvaFrame
public import IsaWitness.Std.Cycle.Proof.DcVa.DcZeroScope
public import IsaWitness.Std.Cycle.Proof.S3SysCalls
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.Arch.Translate.Internal.L2.DcS1Closed
public import IsaWitness.Std.Cycle.Proof.DcVa.LeafP.DC_CVACP
public import IsaWitness.Std.Cycle.Proof.DcVa.LeafP.DC_CVADPP
public import IsaWitness.Std.Cycle.Proof.DcVa.LeafP.DC_CIVACP
public import IsaWitness.Std.Cycle.Proof.DcVa.LeafP.DC_CVAPP
public import IsaWitness.Std.Cycle.Proof.DcVa.LeafP.IC_IVAUP
public import IsaWitness.Std.Cycle.Proof.DcVa.LeafP.DC_CVAUP
public import IsaWitness.Std.Cycle.Proof.DcVa.LeafP.DC_CGVACP
public import IsaWitness.Std.Cycle.Proof.DcVa.LeafP.DC_CIGDVACP
public import IsaWitness.Std.Cycle.Proof.DcVa.LeafP.DC_CGDVADPP
public import IsaWitness.Std.Cycle.Proof.DcVa.LeafP.DC_CGDVACP
public import IsaWitness.Std.Cycle.Proof.DcVa.LeafP.DC_CGDVAPP
public import IsaWitness.Std.Cycle.Proof.DcVa.LeafP.DC_CIGVACP
public import IsaWitness.Std.Cycle.Proof.DcVa.LeafP.DC_CGVADPP
public import IsaWitness.Std.Cycle.Proof.DcVa.LeafP.DC_CGVAPP
public import IsaWitness.Std.Cycle.Proof.DcVa.ZvaLeafP
import all IsaWitness.Std.Cycle.Proof.S3SysCalls
import IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import IsaWitness.Std.Cycle.Proof.S3PacKeyed
import IsaWitness.Std.Cycle.Proof.S3ReadyExec

/-! # The 15 EL0 DC / IC / ZVA leaves in the census shape (SysInstrErrors item 6)

`SysLeafGP W sX leaf`: every call of the leaf (with `0 ≤ t ≤ 31`) is `GP W sX`, that is from `ExecInvP W sX`
normal results keep `ExecInvP`, untaken errors keep the start projection and taken ones give `TakenRegs sX`.
`dcByVa_sysLeafGP` (the 14 by-VA leaves) and `zva_sysLeafGP` (DC ZVA) hold from the gap context alone: the
translation contracts (`dcTranslate_contractP`, `dcZeroTranslate_contractP`) and the ZVA store frame
(`zvaStoreFrame_of_scope`) are closed from `GapCtx` with `s1translate_cache`. -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- A system-instruction leaf in the census shape, at every call with `0 ≤ t ≤ 31`. -/
@[expose] def SysLeafGP (W : Footprint) (sX : State) (lf : SysLeaf) : Prop :=
  ∀ el op0 op1 crn op2 crm (t : Int), (0 ≤ t ∧ t ≤ 31) → SysGen.GP W sX (lf el op0 op1 crn op2 crm t)

end

namespace DcVa

public section

variable {W : Footprint} {sX : State}

/-- The DC ZVA store frame, closed from the gap context. -/
theorem zvaStoreFrame_of_gapCtx (hC : GapCtx W sX) : ZvaStoreFrame W sX :=
  zvaStoreFrame_of_scope Translate.Proof.s1translate_cache hC (fun hu va acc hd => dcZero_scope hC hu va acc hd)

/-- **The 14 EL0 by-VA DC / IC leaves in the census shape**, from the gap context. -/
theorem dcByVa_sysLeafGP (hC : GapCtx W sX) : ∀ lf ∈ dcByVaLeaves, SysLeafGP W sX lf := by
  have hDc := dcTranslate_contractP Translate.Proof.s1translate_cache hC
  intro lf hl
  simp only [dcByVaLeaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SysGen.DcVa.leaf_DC_CVACP hDc
  · exact SysGen.DcVa.leaf_DC_CVADPP hDc
  · exact SysGen.DcVa.leaf_DC_CIVACP hDc
  · exact SysGen.DcVa.leaf_DC_CVAPP hDc
  · exact SysGen.DcVa.leaf_IC_IVAUP hDc
  · exact SysGen.DcVa.leaf_DC_CVAUP hDc
  · exact SysGen.DcVa.leaf_DC_CGVACP hDc
  · exact SysGen.DcVa.leaf_DC_CIGDVACP hDc
  · exact SysGen.DcVa.leaf_DC_CGDVADPP hDc
  · exact SysGen.DcVa.leaf_DC_CGDVACP hDc
  · exact SysGen.DcVa.leaf_DC_CGDVAPP hDc
  · exact SysGen.DcVa.leaf_DC_CIGVACP hDc
  · exact SysGen.DcVa.leaf_DC_CGVADPP hDc
  · exact SysGen.DcVa.leaf_DC_CGVAPP hDc

/-- **The EL0 DC ZVA leaf in the census shape**, from the gap context. -/
theorem zva_sysLeafGP (hC : GapCtx W sX) : SysLeafGP W sX DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc := by
  have hB := dataMemoryBacked_of_gapCtx hC
  obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
  have hM := memPremises_reachExec H hReach H.memCfg
  intro el op0 op1 crn op2 crm t ht
  exact SysGen.DcVa.leaf_DC_ZVAP hB hM (fun _ hu => zeroBlock_of_gapCtx hC hu)
    (dcZeroTranslate_contractP Translate.Proof.s1translate_cache hC) (zvaStoreFrame_of_gapCtx hC)
    el op0 op1 crn op2 crm t ht

end

end DcVa

end IsaWitness.Std.Cycle.Proof
