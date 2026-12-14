/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit IsaWitness.Std.EodCases
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExclusiveKit

variable
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Exclusive.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]

open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.WbDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Exclusive.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts

inductive PairAction where
  | transfer (unknown : Bool)
  | undefined
  | stop

def pairAction (rank : Int) : PairAction :=
  if Sail.Int.toNatChecked rank == 0 then .stop
  else if Sail.Int.toNatChecked rank == 1 then .undefined
  else .transfer true

def cuStep (site : Nat) (overlap : Bool) (bti : Bool) (k : Bool → Prog) : Prog :=
  if overlap then
    .choose site (.range 0 2) fun rank =>
      match pairAction rank with
      | .stop => eodW bti (.raise fun _ => .Error_ExceptionTaken ())
      | .undefined => eodW bti (.raise fun _ => .Error_Undefined ())
      | .transfer unk => k unk
  else k false

def exclStoreCUProg (bti : Bool) (acqrel : Bool) (dsz : Nat) (Rn Rs Rt : BitVec 5) : Prog :=
  cuStep 1193 (Rs.toNat == Rt.toNat) bti fun rt_unk =>
  cuStep 1190 ((Rs.toNat == Rn.toNat) && (Rn.toNat != 31)) bti fun rn_unk =>
    eodW bti (exclStoreSingleProg acqrel dsz rn_unk rt_unk Rn Rs Rt)

theorem cu_overlap_run (u : Unpredictable) (site : Nat) (overlap : Bool) (bti : Bool)
    (msg : String) (m : Bool → SailM Unit) (k : Bool → Prog) (s : State)
    (hpick : ConstrainUnpredictable u =
      (do
        let rank ← (fun n => Sail.Int.toNatChecked n) <$> undefined_range_at (← occLabel site) 0 2
        pure (if (rank == 0 : Bool) then .Constraint_NOP
              else if (rank == 1 : Bool) then .Constraint_UNDEF
              else .Constraint_UNKNOWN)))
    (hb : featureAt s.regs .FEAT_BTI = bti) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hk : ∀ unk t, t.regs = s.regs → m unk t = (k unk).run t) :
    (((if overlap then do
        let c ← ConstrainUnpredictable u
        ArmFull.assert ((c == .Constraint_UNKNOWN) ||
          ((c == .Constraint_UNDEF) || (c == .Constraint_NOP))) msg
        match c with
        | .Constraint_UNKNOWN => pure true
        | .Constraint_UNDEF => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
        | .Constraint_NOP => do __ArmCertEndOfDecode (); EndOfInstruction (); pure false
        | _ => pure false
      else pure false) >>= m) : SailM Unit) s = (cuStep site overlap bti k).run s := by
  cases overlap
  · simp only [cuStep, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact hk false s rfl
  · have hrange : ∃ rank : Int,
        undefined_range_at (nextLabel site s) 0 2 (bumpState site s) =
          .ok rank (bumpState site s) :=
      ⟨_, by simp [undefined_range_at, PreSail.undefined_range_at, PreSail.chooseAt, get, getThe,
        MonadStateOf.get, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]; rfl⟩
    obtain ⟨rank, hrank⟩ := hrange
    simp only [cuStep, ↓reduceIte, hpick, map_eq_pure_bind, bind_assoc, pure_bind, run_choose,
      occLabel_run, Undef.run, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, hrank]
    have hregs : (bumpState site s).regs = s.regs := rfl
    by_cases r0 : (Sail.Int.toNatChecked rank == 0) = true
    · simp (config := {decide := true}) only [r0, pairAction, ↓reduceIte, ArmFull.assert,
        PreSail.assert, Bool.or_true, pure_bind, bind_assoc, pure, EStateM.pure]
      have h1 : EStateM.bind (__ArmCertEndOfDecode ())
          (fun _ => EStateM.bind (EndOfInstruction ()) (fun _ => m false)) (bumpState site s) =
          (eodW bti (.raise fun _ => .Error_ExceptionTaken ())).run (bumpState site s) :=
        eod_bind bti _ _ (bumpState site s) hb nrw aa64 (by
          simp only [EndOfInstruction, sailThrow, PreSail.sailThrow, throw,
            MonadExceptOf.throw, EStateM.throw, EStateM.bind, run_raise])
      rw [← h1]; simp only [EStateM.bind]
      cases __ArmCertEndOfDecode () (bumpState site s) <;>
        simp [EndOfInstruction, sailThrow, PreSail.sailThrow, throw,
          MonadExceptOf.throw, EStateM.throw]
    · by_cases r1 : (Sail.Int.toNatChecked rank == 1) = true
      · simp (config := {decide := true}) only [r0, r1, pairAction, Bool.false_eq_true, ↓reduceIte,
          ArmFull.assert, PreSail.assert, Bool.or_true, pure_bind, bind_assoc, pure, EStateM.pure]
        have h1 : EStateM.bind (__ArmCertEndOfDecode ())
            (fun _ => EStateM.bind (sailThrow (.Error_Undefined ())) m) (bumpState site s) =
            (eodW bti (.raise fun _ => .Error_Undefined ())).run (bumpState site s) :=
          eod_bind bti _ _ (bumpState site s) hb nrw aa64 (by
            simp only [sailThrow, PreSail.sailThrow, throw, MonadExceptOf.throw,
              EStateM.throw, EStateM.bind, run_raise])
        rw [← h1]; simp only [EStateM.bind]
        cases __ArmCertEndOfDecode () (bumpState site s) <;>
          simp [sailThrow, PreSail.sailThrow, throw, MonadExceptOf.throw, EStateM.throw]
      · simp (config := {decide := true}) only [r0, r1, pairAction, Bool.false_eq_true, ↓reduceIte,
          ArmFull.assert, PreSail.assert, Bool.true_or, pure_bind, bind_assoc, pure, EStateM.pure]
        exact hk true (bumpState site s) hregs

theorem exclStoreCU_run (bti : Bool) (acqrel : Bool) (dsz elsize regsize : Nat)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (Rn Rs Rt Rt2 : BitVec 5) (msg1 msg2 : String) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (hm : MemReady s) :
    (((if (Rs.toNat == Rt.toNat : Bool) then do
          let c ← ConstrainUnpredictable .Unpredictable_DATAOVERLAP
          ArmFull.assert ((c == .Constraint_UNKNOWN) ||
            ((c == .Constraint_UNDEF) || (c == .Constraint_NOP))) msg1
          match c with
          | .Constraint_UNKNOWN => pure true
          | .Constraint_UNDEF => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
          | .Constraint_NOP => do __ArmCertEndOfDecode (); EndOfInstruction (); pure false
          | _ => pure false
        else pure false) >>= fun rt_unknown =>
      (if ((Rs.toNat == Rn.toNat) && (Rn.toNat != 31) : Bool) then do
          let c ← ConstrainUnpredictable .Unpredictable_BASEOVERLAP
          ArmFull.assert ((c == .Constraint_UNKNOWN) ||
            ((c == .Constraint_UNDEF) || (c == .Constraint_NOP))) msg2
          match c with
          | .Constraint_UNKNOWN => pure true
          | .Constraint_UNDEF => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
          | .Constraint_NOP => do __ArmCertEndOfDecode (); EndOfInstruction (); pure false
          | _ => pure false
        else pure false) >>= fun rn_unknown => do
      __ArmCertEndOfDecode ()
      execute_aarch64_instrs_memory_exclusive_single acqrel dsz elsize .MemOp_STORE Rn.toNat
        false regsize rn_unknown rt_unknown Rs.toNat Rt.toNat Rt2.toNat (Rn.toNat != 31)) :
      SailM Unit) s =
      (exclStoreCUProg bti acqrel dsz Rn Rs Rt).run s := by
  unfold exclStoreCUProg
  refine cu_overlap_run .Unpredictable_DATAOVERLAP 1193 (Rs.toNat == Rt.toNat) bti msg1 _ _ s
    (by simp [ConstrainUnpredictable, C47PickDATAOVERLAP]) hb hm.nRW hm.aa64el0
    fun rt_unk t1 ht1 => ?_
  have hb1 : featureAt t1.regs .FEAT_BTI = bti := by rw [ht1]; exact hb
  have hm1 : MemReady t1 := memReady_regs ht1 hm
  refine cu_overlap_run .Unpredictable_BASEOVERLAP 1190 ((Rs.toNat == Rn.toNat) && (Rn.toNat != 31))
    bti msg2 _ _ t1 (by simp [ConstrainUnpredictable, C47PickBASEOVERLAP]) hb1 hm1.nRW hm1.aa64el0
    fun rn_unk t2 ht2 => ?_
  have hb2 : featureAt t2.regs .FEAT_BTI = bti := by rw [ht2]; exact hb1
  have hm2 : MemReady t2 := memReady_regs ht2 hm1
  exact eod_bind bti _ _ t2 hb2 hm2.nRW hm2.aa64el0
    (exclStoreSingle_run acqrel dsz elsize regsize hd rn_unk rt_unk Rn Rs Rt Rt2 t2 hm2)

end IsaWitness.ModelIface.Decode.FormsStep.LoadStoreExclusiveKit
