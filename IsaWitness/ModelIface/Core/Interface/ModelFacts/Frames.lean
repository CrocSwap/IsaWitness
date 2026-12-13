module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Forms.Conditional.Common.Defs
@[expose] public section
/-!
# IsaWitness.ModelIface.Core.Interface.ModelFacts.Frames ([F], D623e/D656)

After D623(e) `Prog.setRegs` is data-only; each Core definition that builds a `setRegs` node states
`Prog.FramesOK` for its program here, and the v10 frame lemmas behind them are fields under their
v10
names (Forms cites them, C9). Proved in `Core.P.Frames.*`; the instance is in `Core.Export.Frames`.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std
set_option autoImplicit false

/-- `Prog.FramesOK` of the Core programs that build `setRegs` nodes, and their frame lemmas. -/
class IsaWitness.ModelIface.ModelFacts.Frames.Facts : Prop where
  /-- v10 `IsaWitness.Std.GprResult.frames`. -/
  gprResult_frames : ∀ (dst : BitVec 5) (value : Regs → BitVec 64),
    (GprResult.footprint dst).Frames (fun r => Forms.AddSubShift.writeX64 dst (value r) r)
  /-- v10 `IsaWitness.Std.LdstKit.x_frames`. -/
  x_frames : ∀ (d : BitVec 5) (v : BitVec 64), (LdstKit.xFp d).Frames
      (Forms.AddSubShift.writeX64 d v)
  /-- v10 `IsaWitness.Std.LdstKit.sp_frames`. -/
  sp_frames : ∀ v : BitVec 64, LdstKit.spFp.Frames (fun r => { r with SP_EL0 := v })
  /-- v10 `IsaWitness.Std.LdstKit.spe_frames`. -/
  spe_frames : LdstKit.speFp.Frames LdstKit.speGPR
  /-- v10 `IsaWitness.Std.LdstKit.speSIMDFP_frames`. -/
  speSIMDFP_frames : LdstKit.speFp.Frames LdstKit.speSIMDFP
  /-- v10 `IsaWitness.Std.BtiStep.see_frames`. -/
  see_frames : ∀ see : Int, BtiStep.seeFootprint.Frames (Register.SEE.set see)
  /-- v10 `IsaWitness.Std.SimdReg.updateZ_frames`. -/
  updateZ_frames : ∀ (i : Fin 32) (value : BitVec 2048),
    Footprint.Frames [(.z i : Loc)] (SimdReg.updateZ i value)
  /-- v10 `IsaWitness.Std.Forms.Conditional.sample_frames` (ct-1, C9). -/
  sample_frames : ∀ taken : Bool,
    Forms.Conditional.sampleFootprint.Frames (Forms.Conditional.recordSample taken)
  prog_framesOK : ∀ (draws : List Nat) (dst : BitVec 5) (value : Regs → BitVec 64),
    (GprResult.prog draws dst value).FramesOK
  storeWith_framesOK : ∀ (i : Fin 32) {n : Nat} (value : State → BitVec n) (vlen : Regs → Int),
    (SimdReg.storeWith i value vlen).FramesOK
  setX_framesOK : ∀ (d : BitVec 5) (v : BitVec 64) (k : Prog), k.FramesOK →
      (LdstKit.setX d v k).FramesOK
  setSP_framesOK : ∀ (v : BitVec 64) (k : Prog), k.FramesOK → (LdstKit.setSP v k).FramesOK
  speTail_framesOK : LdstKit.speTail.FramesOK
  speSIMDFPTail_framesOK : LdstKit.speSIMDFPTail.FramesOK
  decodePrefix_framesOK : ∀ (see : Int) (ks : List Nat) (p : Prog), p.FramesOK →
    (BtiStep.decodePrefix see ks p).FramesOK
