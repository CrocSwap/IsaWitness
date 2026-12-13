module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Frames
import IsaWitness.ModelIface.Core.P.Kit.GprResult
import IsaWitness.ModelIface.Core.P.Kit.SimdReg
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Single
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFP
import IsaWitness.ModelIface.Core.P.Model.BtiStep
import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public section
/-! Core.P (D656): proofs of `ModelFacts.Frames.Facts`. Each `FramesOK` field is the v10 frame lemma
that
the program carried before D623(e), placed by the `Prog.FramesOK` constructors. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std
set_option autoImplicit false

namespace IsaWitness.ModelIface.Core.P.Frames

theorem bumps_framesOK (ks : List Nat) {p : Prog} (hp : p.FramesOK) :
    (BtiStep.bumps ks p).FramesOK := by
  induction ks with
  | nil => exact hp
  | cons k ks ih => exact .bump ih

theorem prog_framesOK (draws : List Nat) (dst : BitVec 5) (value : Regs → BitVec 64) :
    (GprResult.prog draws dst value).FramesOK :=
  bumps_framesOK draws (.setRegs (fun _ => GprResult.frames dst value) .done)

theorem storeWith_framesOK (i : Fin 32) {n : Nat} (value : State → BitVec n) (vlen : Regs → Int) :
    (SimdReg.storeWith i value vlen).FramesOK :=
  .choose fun z => .setRegs
    (fun s r => SimdReg.updateZ_frames i (SimdReg.updatedZValue r._Z[i] (value s) (vlen r) z) r)
                  .done

theorem setX_framesOK (d : BitVec 5) (v : BitVec 64) (k : Prog) (hk : k.FramesOK) :
    (LdstKit.setX d v k).FramesOK :=
  .setRegs (fun _ => LdstKit.x_frames d v) hk

theorem setSP_framesOK (v : BitVec 64) (k : Prog) (hk : k.FramesOK) :
    (LdstKit.setSP v k).FramesOK :=
  .setRegs (fun _ => LdstKit.sp_frames v) hk

theorem speTail_framesOK : LdstKit.speTail.FramesOK :=
  .test (.setRegs (fun _ => LdstKit.spe_frames) .done) .done

theorem speSIMDFPTail_framesOK : LdstKit.speSIMDFPTail.FramesOK :=
  .test (.setRegs (fun _ => LdstKit.speSIMDFP_frames) .done) .done

theorem decodePrefix_framesOK (see : Int) (ks : List Nat) (p : Prog) (hp : p.FramesOK) :
    (BtiStep.decodePrefix see ks p).FramesOK :=
  .setRegs (fun _ => BtiStep.see_frames see) (bumps_framesOK ks hp)

open IsaWitness.Std.Forms.Conditional ArmFull.Functions in
/-- v10 `IsaWitness.Std.Forms.Conditional.sample_frames`, proof verbatim. -/
theorem sample_frames (taken : Bool) : sampleFootprint.Frames (recordSample taken) := by
  intro r
  simp [sampleFootprint, Footprint.restore, Loc.copy, recordSample, Register.SPESampleOpType_set,
    Register.SPESampleEvents, Register.SPESampleClass, Register.SPESampleSubclass,
        Regs.ref_BitVec_64,
    Regs.ref_BitVec_2, Regs.ref_BitVec_8, UserView.LocAlg.regmap_set_self]

end IsaWitness.ModelIface.Core.P.Frames
