module
public import IsaWitness.Std.Cycle.Proof.S3SysCalls
import all IsaWitness.Std.Cycle.Proof.S3SysCalls
public import IsaWitness.Std.Cycle.Proof.DcVa.Defs
import IsaWitness.Std.Cycle.Proof.DcVa.Leaf.DC_CVAC
import IsaWitness.Std.Cycle.Proof.DcVa.Leaf.DC_CVADP
import IsaWitness.Std.Cycle.Proof.DcVa.Leaf.DC_CIVAC
import IsaWitness.Std.Cycle.Proof.DcVa.Leaf.DC_CVAP
import IsaWitness.Std.Cycle.Proof.DcVa.Leaf.IC_IVAU
import IsaWitness.Std.Cycle.Proof.DcVa.Leaf.DC_CVAU
import IsaWitness.Std.Cycle.Proof.DcVa.Leaf.DC_CGVAC
import IsaWitness.Std.Cycle.Proof.DcVa.Leaf.DC_CIGDVAC
import IsaWitness.Std.Cycle.Proof.DcVa.Leaf.DC_CGDVADP
import IsaWitness.Std.Cycle.Proof.DcVa.Leaf.DC_CGDVAC
import IsaWitness.Std.Cycle.Proof.DcVa.Leaf.DC_CGDVAP
import IsaWitness.Std.Cycle.Proof.DcVa.Leaf.DC_CIGVAC
import IsaWitness.Std.Cycle.Proof.DcVa.Leaf.DC_CGVADP
import IsaWitness.Std.Cycle.Proof.DcVa.Leaf.DC_CGVAP
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe

/-! # The 14 EL0 by-VA DC/IC leaves as `SysLeafOK` (decisions 123, 170, 194) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

/-- **The 14 EL0 by-VA DC/IC leaves under the translation contract (decisions 170, 194).** Each leaf reads `X[t]`
and runs `AArch64_DC` (every by-VA scope; set/way, PoE and PoPA branches are unreachable from these leaves'
reachable DC calls at EL0) or `AArch64_IC__1 _ PoU`; a translation fault becomes the data abort. -/
theorem dcByVa_sysLeafOK (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hDc : DcTranslateContract W sX) : ∀ leaf ∈ dcByVaLeaves, SysLeafOK W sX leaf := by
  intro leaf hl
  simp only [dcByVaLeaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  have K : ∀ {leaf : SysLeaf}, (∀ el op0 op1 crn op2 crm t, (0 ≤ t ∧ t ≤ 31) →
      SysGen.G (ExecInvW W sX) (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (leaf el op0 op1 crn op2 crm t)) →
      SysLeafOK W sX leaf :=
    fun h el op0 op1 crn op2 crm t ht s hs =>
      runOK2_weaken_taken (fun _ => callTaken_of_done) (h el op0 op1 crn op2 crm t ht s hs)
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact K (SysGen.DcVa.leaf_DC_CVAC hFp ha64 hDc)
  · exact K (SysGen.DcVa.leaf_DC_CVADP hFp ha64 hDc)
  · exact K (SysGen.DcVa.leaf_DC_CIVAC hFp ha64 hDc)
  · exact K (SysGen.DcVa.leaf_DC_CVAP hFp ha64 hDc)
  · exact K (SysGen.DcVa.leaf_IC_IVAU hFp ha64 hDc)
  · exact K (SysGen.DcVa.leaf_DC_CVAU hFp ha64 hDc)
  · exact K (SysGen.DcVa.leaf_DC_CGVAC hFp ha64 hDc)
  · exact K (SysGen.DcVa.leaf_DC_CIGDVAC hFp ha64 hDc)
  · exact K (SysGen.DcVa.leaf_DC_CGDVADP hFp ha64 hDc)
  · exact K (SysGen.DcVa.leaf_DC_CGDVAC hFp ha64 hDc)
  · exact K (SysGen.DcVa.leaf_DC_CGDVAP hFp ha64 hDc)
  · exact K (SysGen.DcVa.leaf_DC_CIGVAC hFp ha64 hDc)
  · exact K (SysGen.DcVa.leaf_DC_CGVADP hFp ha64 hDc)
  · exact K (SysGen.DcVa.leaf_DC_CGVAP hFp ha64 hDc)

end

end IsaWitness.Std.Cycle.Proof.DcVa
