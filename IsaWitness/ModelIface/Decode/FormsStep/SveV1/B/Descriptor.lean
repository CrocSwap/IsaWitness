/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Acc
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Scan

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

open MemStep ReadyBtiStep

theorem config {s : State} (h : MemReady s) : ExecutionConfig s.regs :=
  ⟨h.el0, h.nRW, h.aa64el0, h.noAArch32Above, h.implementationParameters⟩

theorem ready {s t : State} (h : MemReady s) (eq : t.regs = s.regs) : MemReady t := by
  constructor <;> rw [eq]
  · exact h.el0
  · exact h.nRW
  · exact h.noAArch32Above
  · exact h.aa64el0
  · exact h.securityEncoding
  · exact h.implementationParameters

theorem descriptor_run {p : Nat} (mask : BitVec p) (w : Nat) (op : MemOp) (tag : Bool)
    (m : AccessDescriptor → Bool → SailM Unit) (k : AccessDescriptor → Bool → Prog)
    (s : State) (h : MemReady s) (valid : w ∈ [8,16,32,64])
    (tail : ∀ d active (t : State), t.regs = s.regs → m d active t = (k d active).run t) :
    (CreateAccDescSVE op false true tag >>= fun d => AnyActiveElement mask w >>= m d) s =
      (accSVEProgV2 op false true tag fun d => k d (Mask.anyActive mask w)).run s := by
  have hw : (w : Int) ∈ [8,16,32,64] := by simp at valid ⊢; omega
  simp only [accRun, bind, EStateM.bind, createSVE op tag s h,
    Mask.anyActive_run mask w _ hw]
  apply tail
  rw [hRun.skipState_regs]
  rfl

end IsaWitness.Std.SveV1.Bytes
