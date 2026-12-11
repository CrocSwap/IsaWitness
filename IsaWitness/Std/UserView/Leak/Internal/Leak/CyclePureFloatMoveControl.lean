/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureVectorControl
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureSpecialControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
import all IsaWitness.Std.UserView.Leak.Internal.Leak
public import IsaWitness.Std.Forms.ScalarFP.MoveForms

public section
namespace IsaWitness.Std.Leak
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Forms.ScalarFP IsaWitness.Std.SimdAccess
set_option autoImplicit false

private theorem feature_eq_of_public (feature : Feature) {r1 r2 : Regs}
    (h : UserContentRegsEq r1 r2) : featureAt r1 feature = featureAt r2 feature := by
  have observed := congrArg Regs.FeatureImpl (show r2 = userContentOf r1 r2 from h)
  have same : r2.FeatureImpl = r1.FeatureImpl := by
    exact observed.trans (by unfold userContentOf; rfl)
  unfold featureAt
  rw [same]

theorem scalarMove_publicControlProg (fmt : Format) (d : Fin 32) (source : Move.Source) :
    PublicControlProg (Move.program fmt d source) := by
  unfold Move.program
  exact checkFpen_public (bumps_publicControlProg _ _ (writeVector_public _ _))

private theorem scalarMove_decode_public (bti : Bool) (ftype : BitVec 2)
    (valid : Format → Prog) (hvalid : ∀ fmt, PublicControlProg (valid fmt)) :
    PublicControlProg (match Format.select ftype with
      | none => EodCases.eodW bti (.raise (fun _ => .Error_Undefined ()))
      | some .half => testRegs (fun r => featureAt r .FEAT_FP16) (valid .half)
          (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ())))
      | some .single => valid .single
      | some .double => valid .double) := by
  split
  · exact eodW_publicControlProg bti _ PublicControlProg.raise
  · exact PublicControlProg.test (fun _ _ h => feature_eq_of_public .FEAT_FP16 h)
      (hvalid .half) (eodW_publicControlProg bti _ PublicControlProg.raise)
  · exact hvalid .single
  · exact hvalid .double

theorem fcsel_publicControlProg (bti : Bool) (x : Fcsel.Fields) :
    PublicControlProg (Fcsel.body bti x) :=
  scalarMove_decode_public bti x.ftype (fun fmt => Fcsel.valid bti fmt x) fun _ =>
    eodW_publicControlProg bti _ (scalarMove_publicControlProg _ _ _)

theorem fmovImm_publicControlProg (bti : Bool) (x : FmovImm.Fields) :
    PublicControlProg (FmovImm.body bti x) :=
  scalarMove_decode_public bti x.ftype (fun fmt => FmovImm.valid bti fmt x) fun _ =>
    eodW_publicControlProg bti _ (scalarMove_publicControlProg _ _ _)

end IsaWitness.Std.Leak
end
