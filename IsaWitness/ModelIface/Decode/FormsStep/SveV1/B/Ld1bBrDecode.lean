/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Ld1bBrFinish
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Access

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.Ld1bBr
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
variable [hSp : IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
variable [hAlign : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hRange : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hPair : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
variable [hOk : IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1]

open Bytes SimdAccess SimdLength MemStep
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck

def decodeBody (x : Fields) : SailM Unit :=
  decode_LD1B_Z_P_BR_U8 0#4 x.rm x.pg x.rn x.zt

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti
    (if x.rm == 31#5 then undefinedBody else checkSVE (finish x vl)))

private theorem splitBind {α β : Type} (c : Prop) [Decidable c] (x y : SailM α) (k : α → SailM β) :
    ((if c then x else y) >>= k) = if c then x >>= k else y >>= k := by split <;> rfl

private theorem compare_model (x : Fields) (vl : Nat) :
    execute_LD1B_Z_P_BR_U8 vl 8 (pg x).val x.rm.toNat 8 x.rn.toNat (zt x).val true =
      (CheckSVEEnabled () >>= fun _ => modelFinish x vl) := by
  unfold execute_LD1B_Z_P_BR_U8 modelFinish modelAfter modelAccess modelBase
      modelReadBase modelLoadPair modelLoadStep address
  simp only [bind_assoc, pure_bind, splitBind]
  rfl

theorem execute_run (x : Fields) (vl : Nat) (s : State) (h : MemReady s)
    (len : lengthAt s.regs = vl)
    (on : (featureAt s.regs .FEAT_SVE || featureAt s.regs .FEAT_SME) = true) :
    execute_LD1B_Z_P_BR_U8 vl 8 (pg x).val x.rm.toNat 8 x.rn.toNat (zt x).val true s =
      (checkSVE (finish x vl)).run s := by
  rw [compare_model]
  exact afterAccess s (config h) on (modelFinish x vl) (finish x vl)
    (fun t ht => finish_run x vl t (ready h ht) (by rw [ht, len]))

theorem decode_eq (x : Fields) (s : State) (bti : Bool)
    (h : MemReady s) (hb : featureAt s.regs .FEAT_BTI = bti) :
    decodeBody x s = (body bti x).run s := by
  unfold decodeBody decode_LD1B_Z_P_BR_U8 body
  apply withVL_run s (config h)
  intro vl t valid len same
  have ht : ReadyBtiStep.ExecutionConfig t.regs := config (ready h same)
  have bt : featureAt t.regs .FEAT_BTI = bti := by rw [same, hb]
  have step (on : enabled t.regs = true) :=
    hEod.eod_bind bti (execute_LD1B_Z_P_BR_U8 vl 8 (pg x).val x.rm.toNat 8 x.rn.toNat
        (zt x).val true)
      (checkSVE (finish x vl))
      t bt ht.aarch64 ht.aa64el0 (execute_run x vl t (ready h same) (by rw [same, len]) on)
  cases x.rm == 31#5 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at valid
    rcases valid with rfl | rfl | rfl | rfl | rfl <;>
      apply gate_run bti t ht bt <;> exact step
  · apply gate_run bti t ht bt
    intro _
    exact hEod.eod_bind bti (sailThrow (.Error_Undefined ())) undefinedBody t bt
        ht.aarch64 ht.aa64el0 rfl

end IsaWitness.Std.SveV1.Ld1bBr
