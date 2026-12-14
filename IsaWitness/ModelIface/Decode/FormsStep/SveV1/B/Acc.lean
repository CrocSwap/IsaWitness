/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Read
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescASIMD

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.Bytes
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable [hZ : IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts]
variable [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
variable [hRun : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
variable [hSimd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hBti : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hTrap : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts]
variable [hLen : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
variable [hGprRes : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hProg : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

variable [hAS : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]
variable [hModel : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Add1.Facts]
open Mem MemStep
theorem genMPAMatEL_sve_eq_asimd (el : BitVec 2) :
    GenMPAMatEL .AccessType_SVE el = GenMPAMatEL .AccessType_ASIMD el := by
  unfold GenMPAMatEL
  rfl

theorem genMPAMcurEL_sve_eq_asimd : GenMPAMcurEL .AccessType_SVE = GenMPAMcurEL
    .AccessType_ASIMD := by
  unfold GenMPAMcurEL
  simp only [genMPAMatEL_sve_eq_asimd]


private theorem tagPolicy :
    __IMPDEF_boolean "No tag checking of SIMD&FP loads and stores in Streaming SVE mode" =
      (pure false : SailM Bool) := rfl

theorem createSVE (op : MemOp) (tag : Bool) (s : State) (h : MemReady s) :
    CreateAccDescSVE op false true tag s =
      .ok (accSVEV2 op false true tag (adDraw s) s.regs)
        (skipState (accVectorSites s.regs) (bumpState 769 s)) := by
  have eq : CreateAccDescSVE op false true tag =
      (CreateAccDescASIMD op false tag >>= fun d =>
        pure { d with acctype := .AccessType_SVE, contiguous := true }) := by
    simp only [CreateAccDescSVE, CreateAccDescASIMD, NewAccDesc, bind_assoc, pure_bind,
        tagPolicy, ite_self,
      genMPAMcurEL_sve_eq_asimd]
    rfl
  rw [eq]
  simp only [bind, EStateM.bind, hModel.createAccDescASIMD_run op false tag s h]
  rfl

theorem accRun (op : MemOp) (tag : Bool) (k : AccessDescriptor → Prog) (s : State) :
    (accSVEProgV2 op false true tag k).run s =
      (k (accSVEV2 op false true tag (adDraw s) s.regs)).run
        (skipState (accVectorSites s.regs) (bumpState 769 s)) := by
  exact hAS.accASIMDProg_run op false tag
    (fun d => k { d with acctype := .AccessType_SVE, contiguous := true }) s

end IsaWitness.Std.SveV1.Bytes
