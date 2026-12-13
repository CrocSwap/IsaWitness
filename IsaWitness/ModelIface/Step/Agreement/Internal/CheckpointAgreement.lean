/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.VectorLengthAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.VectorEnableAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Copy
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Shared
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.SysTableRows
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.LoadStore.Pair
public import IsaWitness.ModelIface.Arch.Interface.Defs.LoadStore.Pair.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Debug.Defs.SysTablePmu
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Debug.Internal.SysTablePmu
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Effects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.PairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Reads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Reads.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.WbDecode.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Writeback.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTable
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTableCore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore.Restoring
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTableCore.Restoring
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableWrappers
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Step.Shims

/-! Agreement for the transactional checkpoint restore and the transaction-failure control flow. -/


variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL

namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem agree_copy_whole {V : List Loc} {dst : Loc} {a b : Regs}
    (seed : Regs) (unique : ∀ l, overlap dst l = true → l = dst)
    (h : Agree V a b) : Agree V (dst.copy seed a) (dst.copy seed b) := by
  intro l hl
  cases he : overlap dst l with
  | true =>
    obtain rfl := unique l he
    rw [copy_src, copy_dst]
  | false =>
    have ha := Loc.copy_frame dst l he seed a l (by simp)
    have hb := Loc.copy_frame dst l he seed b l (by simp)
    exact agreeAt_trans (agreeAt_trans (agreeAt_symm ha) (h l hl)) hb

private theorem checkpoint_agreement {V : List Loc} (read : Loc.field .TSTATE ∈ V) :
    ActionAgreement V SameNonRegs (readReg Register.TSTATE : SailM TMState) := by
  intro s t ha hm
  have hh := ha (.field .TSTATE) read
  exact ⟨@congrArg Regs TMState ((Loc.field .TSTATE).copy s.regs t.regs) t.regs Regs.TSTATE hh,
         ha, hm⟩

private theorem drawZeroUpper_agreement {V : List Loc} :
    ActionAgreement V SameNonRegs (ConstrainUnpredictableBool .Unpredictable_SVEZEROUPPER) := by
  intro s t ha hm
  have bump := sameNonRegs_bump 514 s t hm
  have oracle : s.choiceState = t.choiceState :=
    @congrArg State _ { s with regs := t.regs } t (fun u => u.choiceState) hm
  change ResRel V SameNonRegs
    (.ok (oracleChoiceSource.chooseAt .bool (nextLabel 514 s) s.choiceState) (bumpState 514 s))
    (.ok (oracleChoiceSource.chooseAt .bool (nextLabel 514 t) t.choiceState) (bumpState 514 t))
  rw [bump.2, oracle]
  exact ⟨rfl, ha, bump.1⟩

private theorem assert_agreement {V : List Loc} (p : Bool) (msg : String) :
    ActionAgreement V SameNonRegs (ArmFull.assert p msg) := by
  cases p
  · exact ActionAgreement.throw (.Assertion msg)
  · exact ActionAgreement.pure ()

private def zTransform (i : Fin 32) (f : BitVec 2048 → BitVec 2048) : SailM Unit := do
  let z ← readReg Register._Z
  writeReg Register._Z (z.set i (f z[i]))

private theorem zTransform_run (i : Fin 32) (f : BitVec 2048 → BitVec 2048) (s : State) :
    zTransform i f s =
      .ok () { s with regs := SimdReg.updateZ i (f s.regs._Z[i]) s.regs } := rfl

private theorem zTransform_agreement {V : List Loc} (i : Fin 32) (read : Loc.z i ∈ V)
    (f : BitVec 2048 → BitVec 2048) : ActionAgreement V SameNonRegs (zTransform i f) := by
  intro s t ha hm
  have same := SimdReg.agree_Z ha i read
  rw [zTransform_run, zTransform_run, same]
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  have ov : OverlapOK V [.z i] := by
    intro l _ w hw hov
    rw [List.mem_singleton] at hw
    subst w
    cases l <;> simp_all [overlap, beq_iff_eq]
  let new := f t.regs._Z[i]
  apply agree_frame (fun _ h => h) ov (SimdReg.updateZ_frames i new) (SimdReg.updateZ_frames i new)
      ha
  intro l hl
  rw [List.mem_singleton] at hl
  subst l
  simp [Loc.copy, SimdReg.updateZ]

private def zRestore (i : Fin 32) (width : Nat) (data : BitVec width) : SailM Unit := do
  let vl ← CurrentVL_read ()
  ArmFull.assert (width == vl) "sail-inputs/03-v8_base.sail:7456.22-7456.23"
  let zeroUpper ← ConstrainUnpredictableBool .Unpredictable_SVEZEROUPPER
  if zeroUpper then zTransform i (fun _ => data.zeroExtend 2048)
  else zTransform i (fun old => Sail.BitVec.castWidth (m := 2048)
    (Sail.BitVec.updateSubrange old (Sail.Int.toNatChecked ((width : Int) - 1)) 0
      (Sail.BitVec.castWidth data)))

private theorem readReg_twice {α β : Type} (r : RegisterRef Regs α) (f : α → α → SailM β) :
    (do let a ← readReg r; let b ← readReg r; f a b) = (do let a ← readReg r; f a a) := rfl

private theorem zRestore_exact (i : Fin 32) (width : Nat) (data : BitVec width) :
    Z_set i.val width data = zRestore i width data := by
  have hi : (i.val : Int) ≤ 31 := by omega
  unfold Z_set zRestore zTransform
  have hn : ((i.val : Int) ≤b 31) = true := by simpa using hi
  simp only [hn, ArmFull.assert, PreSail.assert, Bool.and_true, decide_true, ↓reduceIte,
    pure_bind, Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg,
    Int.toNat_natCast, SimdReg.vectorUpdate_eq, i.isLt, getElem!_pos, Functions.MAX_VL,
    Sail.BitVec.castWidth_eq, Sail.BitVec.zeroExtend, readReg_twice]
  rfl

private theorem restoreZSetter_agreement {V : List Loc} (i : Fin 32) (read : Loc.z i ∈ V)
    (width : Nat) (data : BitVec width)
    (vl : ActionAgreement V SameNonRegs (CurrentVL_read ())) :
    ActionAgreement V SameNonRegs (Z_set i.val width data) := by
  rw [zRestore_exact]
  unfold zRestore
  refine ActionAgreement.bind vl (fun len => ?_)
  refine ActionAgreement.bind (assert_agreement _ _) (fun _ => ?_)
  refine ActionAgreement.bind drawZeroUpper_agreement (fun zero => ?_)
  cases zero <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact zTransform_agreement i read _

private theorem vectorUpdate_at {α : Type} {n : Nat} (xs : Vector α n) (i : Fin n) (v : α) :
    vectorUpdate xs i.val v = xs.set i v := by
  simp [vectorUpdate, Vector.set!, Array.setIfInBounds, Array.set]

private def pUpdate (i : Fin 16) (f : BitVec 256 → BitVec 256) (r : Regs) : Regs :=
  { r with _P := r._P.set i (f r._P[i]) }

private def pTransform (i : Fin 16) (f : BitVec 256 → BitVec 256) : SailM Unit := do
  let p ← readReg Register._P
  writeReg Register._P (p.set i (f p[i]))

private theorem pTransform_run (i : Fin 16) (f : BitVec 256 → BitVec 256) (s : State) :
    pTransform i f s = .ok () { s with regs := pUpdate i f s.regs } := rfl

private theorem pTransform_agreement {V : List Loc} (i : Fin 16) (read : Loc.p i ∈ V)
    (f : BitVec 256 → BitVec 256) : ActionAgreement V SameNonRegs (pTransform i f) := by
  intro s t ha hm
  rw [pTransform_run, pTransform_run]
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  have raw := congrArg (fun x : Regs => x._P[i]) (ha (.p i) read)
  have same : s.regs._P[i] = t.regs._P[i] := by simpa [Loc.copy] using raw
  let w := pUpdate i f s.regs
  have lhs : (Loc.p i).copy w s.regs = pUpdate i f s.regs := by simp [w, pUpdate, Loc.copy]
  have rhs : (Loc.p i).copy w t.regs = pUpdate i f t.regs := by simp [w, pUpdate, Loc.copy, same]
  simpa only [lhs, rhs] using agree_copy_whole (dst := .p i) w (fun l h => by
    cases l <;> simp_all [overlap, beq_iff_eq]) ha

private def ffrUpdate (f : BitVec 256 → BitVec 256) (r : Regs) : Regs :=
  Register._FFR.set (f r._FFR) r

private def ffrTransform (f : BitVec 256 → BitVec 256) : SailM Unit := do
  let p ← readReg Register._FFR
  writeReg Register._FFR (f p)

private theorem ffrTransform_run (f : BitVec 256 → BitVec 256) (s : State) :
    ffrTransform f s = .ok () { s with regs := ffrUpdate f s.regs } := rfl

private theorem ffrTransform_agreement {V : List Loc} (read : Loc.field .«_FFR» ∈ V)
    (f : BitVec 256 → BitVec 256) : ActionAgreement V SameNonRegs (ffrTransform f) := by
  intro s t ha hm
  rw [ffrTransform_run, ffrTransform_run]
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  let l : Loc := .field .«_FFR»
  have same : s.regs._FFR = t.regs._FFR :=
    @congrArg Regs _ (l.copy s.regs t.regs) t.regs Regs._FFR (ha l read)
  let w := ffrUpdate f s.regs
  have lhs : l.copy w s.regs = ffrUpdate f s.regs := rfl
  have rhs : l.copy w t.regs = ffrUpdate f t.regs := by
    change Register._FFR.set (f s.regs._FFR) t.regs = _
    rw [same]
    rfl
  simpa only [lhs, rhs] using agree_copy_whole (dst := l) w (fun k h => by
    cases k <;> simp_all [l, overlap, beq_iff_eq]) ha

private def predicateBits {width : Nat} (data : BitVec width) (zeroUpper : Bool)
    (old : BitVec 256) : BitVec 256 :=
  if zeroUpper then data.zeroExtend 256
  else Sail.BitVec.castWidth (m := 256)
    (Sail.BitVec.updateSubrange old (Sail.Int.toNatChecked ((width : Int) - 1)) 0
      (Sail.BitVec.castWidth data))

private def pRestore (i : Fin 16) (width : Nat) (data : BitVec width) : SailM Unit := do
  let vl ← CurrentVL_read ()
  ArmFull.assert (width == (Int.ediv (Sail.Int.toNatChecked vl) 8))
    "sail-inputs/03-v8_base.sail:7370.30-7370.31"
  let zeroUpper ← ConstrainUnpredictableBool .Unpredictable_SVEZEROUPPER
  if zeroUpper then pTransform i (fun _ => data.zeroExtend 256)
  else pTransform i (predicateBits data false)

private def ffrRestore (width : Nat) (data : BitVec width) : SailM Unit := do
  let vl ← CurrentVL_read ()
  ArmFull.assert (width == (Int.ediv (Sail.Int.toNatChecked vl) 8))
    "sail-inputs/03-v8_base.sail:7013.30-7013.31"
  let zeroUpper ← ConstrainUnpredictableBool .Unpredictable_SVEZEROUPPER
  if zeroUpper then writeReg Register._FFR (data.zeroExtend 256)
  else ffrTransform (predicateBits data false)

private theorem pRestore_exact (i : Fin 16) (width : Nat) (data : BitVec width) :
    P_set i.val width data = pRestore i width data := by
  have hi : (i.val : Int) ≤ 31 := by omega
  have hn : ((i.val : Int) ≤b 31) = true := by simpa using hi
  have h16 : ((i.val : Int) <b 16) = true := by
    have : (i.val : Int) < 16 := by omega
    simpa using this
  unfold P_set pRestore pTransform predicateBits
  simp only [hn, h16, ArmFull.assert, PreSail.assert, Bool.and_true, Bool.false_eq_true,
             decide_true, ↓reduceIte,
    pure_bind, Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast,
    vectorUpdate_at, i.isLt, getElem!_pos, Functions.MAX_PL, Sail.BitVec.castWidth_eq,
    Sail.BitVec.zeroExtend, readReg_twice]
  rfl

private theorem ffrRestore_exact (width : Nat) (data : BitVec width) :
    FFR_set width data = ffrRestore width data := by
  unfold FFR_set ffrRestore ffrTransform predicateBits
  simp only [Functions.MAX_PL, Sail.BitVec.castWidth_eq, Sail.BitVec.zeroExtend,
    Bool.false_eq_true, ↓reduceIte]

private theorem restorePSetter_agreement {V : List Loc} (i : Fin 16) (read : Loc.p i ∈ V)
    (width : Nat) (data : BitVec width)
    (vl : ActionAgreement V SameNonRegs (CurrentVL_read ())) :
    ActionAgreement V SameNonRegs (P_set i.val width data) := by
  rw [pRestore_exact]
  unfold pRestore
  exact ActionAgreement.bind vl (fun _ =>
    ActionAgreement.bind (assert_agreement _ _) (fun _ =>
      ActionAgreement.bind drawZeroUpper_agreement (fun zero => by
        cases zero <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact pTransform_agreement i read _)))

private theorem restoreFfrSetter_agreement {V : List Loc} (read : Loc.field .«_FFR» ∈ V)
    (width : Nat) (data : BitVec width)
    (vl : ActionAgreement V SameNonRegs (CurrentVL_read ())) :
    ActionAgreement V SameNonRegs (FFR_set width data) := by
  rw [ffrRestore_exact]
  unfold ffrRestore
  exact ActionAgreement.bind vl (fun _ =>
    ActionAgreement.bind (assert_agreement _ _) (fun _ =>
      ActionAgreement.bind drawZeroUpper_agreement (fun zero => by
        cases zero
        · exact ffrTransform_agreement read (predicateBits data false)
        · exact ffrTransform_agreement read (fun _ => data.zeroExtend 256))))

private theorem ActionAgreement.intLoop {β : Type} {V : List Loc}
    (r : IntRange) (body : (i : Int) → i ∈ r → β → SailM (ForInStep β))
    (step : ∀ i h b, ActionAgreement V SameNonRegs (body i h b))
    (init : β) (i : Int) (valid : (i - r.start) % r.step = 0) :
    ActionAgreement V SameNonRegs (IntRange.forIn'.loop r body init i valid) := by
  induction init, i, valid using IntRange.forIn'.loop.induct r with
  | case1 b i hi hm ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left hm]
    refine ActionAgreement.bind (step _ _ _) (fun out => ?_)
    cases out with
    | done b => exact ActionAgreement.pure b
    | yield b => exact ih b
  | case2 b i hi hm =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right hm]
    exact ActionAgreement.pure b

private def vectorEnabled : SailM Bool := do
  let p ← readReg Register.PSTATE
  IsSVEEnabled p.EL

private def v128Restore (i : Fin 32) (data : BitVec 128) : SailM Unit := do
  let vl ← CurrentVL_read ()
  let enabled ← vectorEnabled
  let zeroUpper ← ConstrainUnpredictableBool .Unpredictable_SVEZEROUPPER
  if zeroUpper then zTransform i (fun _ => data.zeroExtend 2048)
  else zTransform i (fun old => SimdReg.updatedZValue old data (if enabled then vl else 128) false)

private theorem v128Restore_exact (i : Fin 32) (data : BitVec 128) :
    V_set i.val 128 data = v128Restore i data := by
  have hi : (i.val : Int) ≤ 31 := by omega
  have hn : ((i.val : Int) ≤b 31) = true := by simpa using hi
  unfold V_set v128Restore vectorEnabled zTransform SimdReg.updatedZValue
  simp only [hn, ArmFull.assert, PreSail.assert, Bool.and_true, decide_true,
    Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.or_true,
    pure_bind, bind_assoc, Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg,
    Int.toNat_natCast, SimdReg.vectorUpdate_eq, i.isLt, getElem!_pos, Functions.MAX_VL,
    Sail.BitVec.castWidth_eq, Sail.BitVec.zeroExtend, readReg_twice]
  rfl

private theorem restoreVSetter_agreement {V : List Loc} (i : Fin 32) (read : Loc.z i ∈ V)
    (data : BitVec 128)
    (vl : ActionAgreement V SameNonRegs (CurrentVL_read ()))
    (sve : ActionAgreement V SameNonRegs vectorEnabled) :
    ActionAgreement V SameNonRegs (V_set i.val 128 data) := by
  rw [v128Restore_exact]
  unfold v128Restore
  exact ActionAgreement.bind vl (fun _ =>
    ActionAgreement.bind sve (fun _ =>
      ActionAgreement.bind drawZeroUpper_agreement (fun zero => by
        cases zero <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact zTransform_agreement i read _)))

private def restoreZs (width : Nat) : SailM Unit := do
  let mut u := ()
  for n in [0:31:1]i do
    let () := u
    u ← do
      let tx ← readReg Register.TSTATE
      Z_set n width (Sail.BitVec.castWidth (Sail.BitVec.extractLsb
        (GetElem?.getElem! tx.Z (Sail.Int.toNatChecked n))
            (Sail.Int.toNatChecked ((width : Int) - 1)) 0))
  pure u

private def restoreVs : SailM Unit := do
  let mut u := ()
  for n in [0:31:1]i do
    let () := u
    u ← do
      let tx ← readReg Register.TSTATE
      V_set n 128 (Sail.BitVec.extractLsb (GetElem?.getElem! tx.Z (Sail.Int.toNatChecked n)) 127 0)
  pure u

private def restorePs (width : Nat) : SailM Unit := do
  let mut u := ()
  for n in [0:15:1]i do
    let () := u
    u ← do
      let tx ← readReg Register.TSTATE
      P_set n width (Sail.BitVec.castWidth (Sail.BitVec.extractLsb
        (GetElem?.getElem! tx.P (Sail.Int.toNatChecked n))
            (Sail.Int.toNatChecked ((width : Int) - 1)) 0))
  pure u

private theorem indexOfRange {stop : Int} {n : Int} (hn : n ∈ [0:stop:1]i) :
    0 ≤ n ∧ n ≤ stop := by
  change (if (1 : Int) > 0 then 0 ≤ n ∧ n ≤ stop else stop ≤ n ∧ n ≤ 0) ∧ (n - 0) % 1 = 0 at hn
  simpa using hn

private theorem restoreZs_agreement {V : List Loc} (tx : Loc.field .TSTATE ∈ V)
    (reads : ∀ i, Loc.z i ∈ V) (width : Nat)
    (vl : ActionAgreement V SameNonRegs (CurrentVL_read ())) :
    ActionAgreement V SameNonRegs (restoreZs width) := by
  unfold restoreZs
  simp only [bind_pure]
  apply ActionAgreement.intLoop
  intro n hn u
  obtain ⟨hn0, hn31⟩ := indexOfRange hn
  let i : Fin 32 := ⟨n.toNat, by omega⟩
  have hi : (i.val : Int) = n := Int.toNat_of_nonneg hn0
  cases u
  refine ActionAgreement.bind (checkpoint_agreement tx) (fun _ => ?_)
  rw [← hi]
  exact ActionAgreement.bind (restoreZSetter_agreement i (reads i) width _ vl)
      (fun _ => ActionAgreement.pure _)

private theorem restoreVs_agreement {V : List Loc} (tx : Loc.field .TSTATE ∈ V)
    (reads : ∀ i, Loc.z i ∈ V)
    (vl : ActionAgreement V SameNonRegs (CurrentVL_read ()))
    (sve : ActionAgreement V SameNonRegs vectorEnabled) :
    ActionAgreement V SameNonRegs restoreVs := by
  unfold restoreVs
  simp only [bind_pure]
  apply ActionAgreement.intLoop
  intro n hn u
  obtain ⟨hn0, hn31⟩ := indexOfRange hn
  let i : Fin 32 := ⟨n.toNat, by omega⟩
  have hi : (i.val : Int) = n := Int.toNat_of_nonneg hn0
  cases u
  refine ActionAgreement.bind (checkpoint_agreement tx) (fun _ => ?_)
  rw [← hi]
  exact ActionAgreement.bind (restoreVSetter_agreement i (reads i) _ vl sve)
      (fun _ => ActionAgreement.pure _)

private theorem restorePs_agreement {V : List Loc} (tx : Loc.field .TSTATE ∈ V)
    (reads : ∀ i, Loc.p i ∈ V) (width : Nat)
    (vl : ActionAgreement V SameNonRegs (CurrentVL_read ())) :
    ActionAgreement V SameNonRegs (restorePs width) := by
  unfold restorePs
  simp only [bind_pure]
  apply ActionAgreement.intLoop
  intro n hn u
  obtain ⟨hn0, hn15⟩ := indexOfRange hn
  let i : Fin 16 := ⟨n.toNat, by omega⟩
  have hi : (i.val : Int) = n := Int.toNat_of_nonneg hn0
  cases u
  refine ActionAgreement.bind (checkpoint_agreement tx) (fun _ => ?_)
  rw [← hi]
  exact ActionAgreement.bind (restorePSetter_agreement i (reads i) width _ vl)
      (fun _ => ActionAgreement.pure _)

private theorem writeGpr_agreement {V : List Loc} (index : BitVec 5) (value : BitVec 64) :
    ActionAgreement V SameNonRegs (X_set (index.toNat : Int) 64 value) := by
  intro s t ha hm
  rw [SysTable.xSetSpec, SysTable.xSetSpec]
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  have overlaps : OverlapOK V (GprResult.footprint index) := by
    intro l _ w hw h
    unfold GprResult.footprint at hw
    split at hw
    · simp only [List.mem_singleton] at hw
      subst w
      left
      cases l <;> simp_all [overlap, beq_iff_eq]
    · cases hw
  exact agree_frame (fun _ h => h) overlaps (GprResult.frames index (fun _ => value))
    (GprResult.frames index (fun _ => value)) ha
    (GprResult.write_agree index (fun _ => value) rfl)

private def restoreGprs : SailM Unit := do
  let mut u := ()
  for n in [0:30:1]i do
    let () := u
    u ← do
      let tx ← readReg Register.TSTATE
      X_set n 64 (GetElem?.getElem! tx.X (Sail.Int.toNatChecked n))
  pure u

private theorem restoreGprs_agreement {V : List Loc} (read : Loc.field .TSTATE ∈ V) :
    ActionAgreement V SameNonRegs restoreGprs := by
  unfold restoreGprs
  simp only [bind_pure]
  apply ActionAgreement.intLoop
  intro n hn u
  have bounds : 0 ≤ n ∧ n ≤ 30 := by
    change (if (1 : Int) > 0 then 0 ≤ n ∧ n ≤ 30 else 30 ≤ n ∧ n ≤ 0) ∧
      (n - 0) % 1 = 0 at hn
    simpa using hn
  have h32 : n.toNat < 32 := by omega
  let idx := BitVec.ofNat 5 n.toNat
  have hi : (idx.toNat : Int) = n := by
    change ((n.toNat % 32 : Nat) : Int) = n
    rw [Nat.mod_eq_of_lt h32, Int.toNat_of_nonneg bounds.1]
  cases u
  refine ActionAgreement.bind (checkpoint_agreement read) (fun tx => ?_)
  rw [← hi]
  exact ActionAgreement.bind (writeGpr_agreement idx _) (fun _ => ActionAgreement.pure _)

private theorem fieldWhole (f : RField) (l : Loc) (h : overlap (.field f) l = true) :
    l = .field f := by
  cases l <;> simp_all [overlap, beq_iff_eq]

private theorem writeSingle {α : Type} {V : List Loc} (dst : Loc) (r : RegisterRef Regs α)
    (value : α) (unique : ∀ l, overlap dst l = true → l = dst)
    (copy : ∀ a b, dst.copy (r.set value a) b = r.set value b) :
    ActionAgreement V SameNonRegs (writeReg r value : SailM PUnit) := by
  intro s t ha hm
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  have agree := agree_copy_whole (r.set value s.regs) unique ha
  simpa only [copy] using agree

private def spWrite (sp : BitVec 1) (el : BitVec 2) (value : BitVec 64) : SailM Unit :=
  if sp == 0#1 then writeReg Register.SP_EL0 value
  else if el == EL0 then writeReg Register.SP_EL0 value
  else if el == EL1 then writeReg Register.SP_EL1 value
  else if el == EL2 then writeReg Register.SP_EL2 value
  else if el == EL3 then writeReg Register.SP_EL3 value else pure ()

private theorem spWrite_agreement {V : List Loc} (sp : BitVec 1) (el : BitVec 2)
    (value : BitVec 64) :
    ActionAgreement V SameNonRegs (spWrite sp el value) := by
  have h0 : ActionAgreement V SameNonRegs (writeReg Register.SP_EL0 value) :=
    writeSingle (.field .SP_EL0) _ _ (fieldWhole .SP_EL0) (fun _ _ => rfl)
  have h1 : ActionAgreement V SameNonRegs (writeReg Register.SP_EL1 value) :=
    writeSingle (.field .SP_EL1) _ _ (fieldWhole .SP_EL1) (fun _ _ => rfl)
  have h2 : ActionAgreement V SameNonRegs (writeReg Register.SP_EL2 value) :=
    writeSingle (.field .SP_EL2) _ _ (fieldWhole .SP_EL2) (fun _ _ => rfl)
  have h3 : ActionAgreement V SameNonRegs (writeReg Register.SP_EL3 value) :=
    writeSingle (.field .SP_EL3) _ _ (fieldWhole .SP_EL3) (fun _ _ => rfl)
  unfold spWrite
  split
  · exact h0
  · split
    · exact h0
    · split
      · exact h1
      · split
        · exact h2
        · split
          · exact h3
          · exact ActionAgreement.pure ()

private theorem spSet_run (value : BitVec 64) (s : State) :
    SP_set value s = spWrite s.regs.PSTATE.SP s.regs.PSTATE.EL value s := by
  unfold SP_set spWrite
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE_get]
  by_cases h : (s.regs.PSTATE.SP == 0#1) = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, EStateM.bind, PreSail.readReg_apply]
    rfl

private theorem spSet_agreement {V : List Loc} (sp : Loc.pstate .SP ∈ V)
    (el : Loc.pstate .EL ∈ V) (value : BitVec 64) :
    ActionAgreement V SameNonRegs (SP_set value) := by
  intro s t ha hm
  have hSP : s.regs.PSTATE.SP = t.regs.PSTATE.SP := SimdAccess.agree_pstateField ha .SP sp
  have hEL : s.regs.PSTATE.EL = t.regs.PSTATE.EL := SimdAccess.agree_pstateField ha .EL el
  rw [spSet_run, spSet_run, hSP, hEL]
  exact spWrite_agreement _ _ _ s t ha hm

private theorem bank64_agreement {V : List Loc} (ref : Bank_BitVec_64) (v : BitVec 64) :
    ActionAgreement V SameNonRegs (writeReg (Regs.ref_BitVec_64 ref) v : SailM Unit) := by
  apply writeSingle (.bBitVec_64 ref) (Regs.ref_BitVec_64 ref) v
  · intro l h
    cases l <;> simp_all [overlap, beq_iff_eq]
  · intro a b
    simp [Loc.copy, Regs.ref_BitVec_64]

private theorem writePstate_agreement {V : List Loc} (p : ProcState) :
    ActionAgreement V SameNonRegs (writeReg Register.PSTATE p : SailM Unit) := by
  intro s t ha hm
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  intro l hl
  have c := congrArg (fun r : Regs => { r with PSTATE := p }) (ha l hl)
  cases l <;> try (first | exact c | rfl)
  case pstate f => cases f <;> rfl
  case field f => cases f <;> exact c

private theorem checkpointRead_agree {V : List Loc} (tx : Loc.field .TSTATE ∈ V)
    {a b : Regs} (ha : Agree V a b) : Register.TSTATE.get a = Register.TSTATE.get b :=
  @congrArg Regs TMState ((Loc.field .TSTATE).copy a b) b Regs.TSTATE (ha (.field .TSTATE) tx)

private theorem staticFpcrRestore {V : List Loc} (v : BitVec 64) :
    ActionAgreement V SameNonRegs (writeReg Register.FPCR v : SailM Unit) :=
  writeSingle (.field .FPCR) Register.FPCR v (fieldWhole .FPCR) (fun _ _ => rfl)

private theorem staticFpsrRestore {V : List Loc} (v : BitVec 64) :
    ActionAgreement V SameNonRegs (writeReg Register.FPSR v : SailM Unit) :=
  writeSingle (.field .FPSR) Register.FPSR v (fieldWhole .FPSR) (fun _ _ => rfl)

attribute [local irreducible] ActionAgreement

set_option maxHeartbeats 280000 in
private theorem restoreParams_agreement {V : List Loc}
    (tx : Loc.field .TSTATE ∈ V) (pstate : ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ V)
    (feat : Loc.field .FeatureImpl ∈ V) (zs : ∀ i, Loc.z i ∈ V) (ps : ∀ i, Loc.p i ∈ V)
    (ffr : Loc.field .«_FFR» ∈ V)
    (length : ActionAgreement V SameNonRegs (CurrentVL_read ()))
    (fp : ∀ el, ActionAgreement V SameNonRegs (IsFPEnabled el))
    (sve : ∀ el, ActionAgreement V SameNonRegs (IsSVEEnabled el))
    (vl pl : Nat) : ActionAgreement V SameNonRegs (RestoreTransactionCheckpointParameterised vl pl)
        :=
      by
  have c := agreeClosed V
  have hSVE : ActionAgreement V SameNonRegs vectorEnabled := readEl_agreement
    (pstate _ (by decide)) _ sve
  have hSP (v : BitVec 64) := spSet_agreement (pstate _ (by decide)) (pstate _ (by decide)) v
  have hGCS : ActionAgreement V SameNonRegs (HaveGCS ()) := feature_agreement feat .FEAT_GCS
  have hGpr := restoreGprs_agreement tx
  have hZ := restoreZs_agreement tx zs vl length
  have hV := restoreVs_agreement tx zs length hSVE
  have hP := restorePs_agreement tx ps pl length
  simp only [restoreGprs, restoreZs, restoreVs, restorePs, bind_pure] at hGpr hZ hV hP
  unfold RestoreTransactionCheckpointParameterised
  refine ActionAgreement.bind (assert_agreement _ _) (fun _ => ?_)
  repeat'
    first
    | (ev_head ForIn.forIn; first | exact hGpr | exact hZ | exact hV | exact hP)
    | rl_heads c resolving (intro a b ha; first
        | exact checkpointRead_agree tx ha
        | exact allPstate_agree ha pstate)
    | (ev_head ArmFull.writeReg; first
        | exact writePstate_agreement _
        | exact bank64_agreement _ _
        | exact staticFpcrRestore _
        | exact staticFpsrRestore _)
    | (ev_head SP_set; exact hSP _)
    | (ev_head IsFPEnabled; exact fp _)
    | (ev_head IsSVEEnabled; exact sve _)
    | (ev_head HaveGCS; exact hGCS)
    | (ev_head FFR_set; exact restoreFfrSetter_agreement ffr _ _ length)
    | (ev_head ArmFull.readReg; apply c.readReg; intro a b ha; first
        | exact checkpointRead_agree tx ha
        | exact allPstate_agree ha pstate)
    | (ev_head ArmFull.assert; exact assert_agreement _ _)
    | (ev_head PreSail.writeReg; first
        | exact writePstate_agreement _
        | exact bank64_agreement _ _
        | exact staticFpcrRestore _
        | exact staticFpsrRestore _)

private theorem restoreBadWidth {V : List Loc} :
    ActionAgreement V SameNonRegs
      (do ArmFull.assert false "sail-inputs/03-v8_base.sail:7568.22-7568.23"
          throw Error.Exit : SailM Unit) :=
  ActionAgreement.bind (assert_agreement _ _) (fun _ => ActionAgreement.throw _)

set_option maxHeartbeats 280000 in
private theorem restoreCheckpointWidth_agreement {V : List Loc}
    (length : ActionAgreement V SameNonRegs (CurrentVL_read ()))
    (body : ∀ vl pl, ActionAgreement V SameNonRegs
      (RestoreTransactionCheckpointParameterised vl pl)) :
    ActionAgreement V SameNonRegs (RestoreTransactionCheckpoint ()) := by
  unfold RestoreTransactionCheckpoint
  refine ActionAgreement.bind length (fun vl => ?_)
  dsimp only
  split <;> first | exact body _ _ | exact restoreBadWidth

private theorem writeXAny_agreement {V : List Loc} (n : Int) (v : BitVec 64) :
    ActionAgreement V SameNonRegs (X_set n 64 v) := by
  by_cases bounds : 0 ≤ n ∧ n ≤ 31
  · let ix : BitVec 5 := BitVec.ofNat 5 n.toNat
    have hNat : ix.toNat = n.toNat := by
      have hLt : n.toNat < 32 := by omega
      simp only [ix, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
    have hCast : (ix.toNat : Int) = n := by omega
    rw [← hCast]
    exact writeGpr_agreement ix v
  · unfold X_set
    have stop : ((n ≥b 0) && (n ≤b 31)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [stop]
    rw [show (do
      ArmFull.assert false "sail-inputs/03-v8_base.sail:7442.27-7442.28"
      ArmFull.assert (64 == 32 || 64 == 64) "sail-inputs/03-v8_base.sail:7443.36-7443.37"
      if n != 31 then set_R (Sail.Int.toNatChecked n) (Sail.BitVec.zeroExtend v 64)
      else pure () : SailM Unit) =
      throw (.Assertion "sail-inputs/03-v8_base.sail:7442.27-7442.28") by rfl]
    exact ActionAgreement.throw _

private theorem staticTxnRestore {V : List Loc} (v : TMState) :
    ActionAgreement V SameNonRegs (writeReg Register.TSTATE v : SailM Unit) :=
  writeSingle (.field .TSTATE) Register.TSTATE v (fieldWhole .TSTATE) (fun _ _ => rfl)

private theorem finishInstruction_agreement {V : List Loc} :
    ActionAgreement V SameNonRegs (EndOfInstruction ()) :=
  ActionAgreement.throw _

set_option maxHeartbeats 360000 in
public theorem failTransactionBody_agreement {V : List Loc}
    (tx : Loc.field .TSTATE ∈ V)
    (pst : ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ V)
    (feat : Loc.field .FeatureImpl ∈ V) (brb : Loc.bBitVec_64 .BRBFCR_EL1 ∈ V)
    (brbAllowed : ∀ el, ActionAgreement V SameNonRegs (BranchRecordAllowed el))
    (restore : ActionAgreement V SameNonRegs (RestoreTransactionCheckpoint ()))
    (branch : ∀ npc : BitVec 64, ActionAgreement V SameNonRegs
      (BranchTo npc .BranchType_TMFAIL false))
    (cause : TMFailure) (retry interrupt : Bool) (reason : BitVec 15) :
    ActionAgreement V SameNonRegs (FailTransaction__1 cause retry interrupt reason) := by
  have c := agreeClosed V
  have hBRBE : ActionAgreement V SameNonRegs (HaveBRBExt ()) :=
    feature_agreement feat .FEAT_BRBE
  have hBrbRead : ActionAgreement V SameNonRegs (readReg Register.BRBFCR_EL1) := by
    unfold ActionAgreement
    intro s t ha hm
    exact ⟨agree_b64 ha .BRBFCR_EL1 brb, ha, hm⟩
  unfold FailTransaction__1
  refine ActionAgreement.bind (assert_agreement _ _) (fun _ => ?_)
  repeat'
    first
    | rl_heads c resolving (intro a b ha; first
        | exact checkpointRead_agree tx ha
        | exact allPstate_agree ha pst
        | exact agree_b64 ha .BRBFCR_EL1 brb)
    | (ev_head ArmFull.readReg; apply c.readReg; intro a b ha; first
        | exact checkpointRead_agree tx ha
        | exact allPstate_agree ha pst
        | exact agree_b64 ha .BRBFCR_EL1 brb)
    | (ev_head ArmFull.writeReg; first | exact staticTxnRestore _ | exact bank64_agreement _ _)
    | exact hBrbRead
    | (ev_head HaveBRBExt; exact hBRBE)
    | (ev_head BranchRecordAllowed; exact brbAllowed _)
    | (ev_head RestoreTransactionCheckpoint; exact restore)
    | (ev_head X_set; exact writeXAny_agreement _ _)
    | (ev_head BranchTo; exact branch _)
    | (ev_head EndOfInstruction; exact finishInstruction_agreement)
    | (ev_head PreSail.writeReg; first | exact staticTxnRestore _ | exact bank64_agreement _ _)

/-- Raw PSTATE reads in the restore are covered by both query sets. -/
@[expose] public def checkpointReads : List Loc :=
  (lengthReads ++ enableReads) ++
    (([.field .TSTATE, .field .«_FFR»] ++ List.ofFn (n := 32) Loc.z) ++ List.ofFn (n := 16) Loc.p)

/-- The actual restore, including the width assertion and its error result. -/
public theorem restoreCheckpoint_agreement {V : List Loc} (mem : ∀ l ∈ checkpointReads, l ∈ V) :
    ActionAgreement V SameNonRegs (RestoreTransactionCheckpoint ()) := by
  have lengthMem : ∀ l ∈ lengthReads, l ∈ V :=
    fun l m => mem l (List.mem_append_left _ (List.mem_append_left _ m))
  have enableMem : ∀ l ∈ enableReads, l ∈ V :=
    fun l m => mem l (List.mem_append_left _ (List.mem_append_right _ m))
  have pstate : ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ V :=
    fun l m => enableMem l (List.mem_append_left _ (List.mem_append_right _ m))
  have zs (i : Fin 32) : Loc.z i ∈ V := by
    apply mem
    exact List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  have ps (i : Fin 16) : Loc.p i ∈ V := by
    apply mem
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have tx : Loc.field .TSTATE ∈ V :=
    mem _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (by decide))))
  have ffr : Loc.field .«_FFR» ∈ V :=
    mem _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (by decide))))
  have feat : Loc.field .FeatureImpl ∈ V :=
    enableMem _ (List.mem_append_left _ (List.mem_append_left _ (by decide)))
  have length := currentVl_agreement lengthMem
  exact restoreCheckpointWidth_agreement length
    (restoreParams_agreement tx pstate feat zs ps ffr length
      (fpEnabled_agreement enableMem) (sveEnabled_agreement enableMem))

end IsaWitness.Std.UserView
