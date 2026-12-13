/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.Memory.Defs.ExclStoreCU
import IsaWitness.ModelIface.Step.Kit.Memory.Defs.ExclStoreCU
public import IsaWitness.ModelIface.Step.Kit.LoadStore.PairOverlap
public import IsaWitness.ModelIface.Step.Kit.Memory.Internal.MemFeatureGate
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-!
# LOAD/STORE kit: Exclusive Store CONSTRAINED UNPREDICTABLE overlap (`STXR*`, `STLXR*`)

Models `Unpredictable_DATAOVERLAP` (`Rs = Rt`, site `1193`) followed by `Unpredictable_BASEOVERLAP`
(`Rs = Rn ∧ Rn ≠ 31`, site `1190`) before `__ArmCertEndOfDecode ()`, producing an `EodCases`-ready
program and exact run theorem for all 6 single-register exclusive stores.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.MemStep IsaWitness.Std.EodCases
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.ExclStoreCU

theorem cuStep_reads (site : Nat) (overlap : Bool) (bti : Bool) {k : Bool → Prog}
    (hk : ∀ unk, (k unk).Reads ldstReads) :
    (cuStep site overlap bti k).Reads ldstReads := by
  unfold cuStep
  split
  · refine .choose fun rank => ?_
    cases pairAction rank
    · exact hk _
    · exact eodW_reads btiReads_sub_ldstReads bti (.raise fun _ _ _ => rfl)
    · exact eodW_reads btiReads_sub_ldstReads bti (.raise fun _ _ _ => rfl)
  · exact hk false

theorem exclStoreCUProg_reads (bti : Bool) (acqrel : Bool) (dsz : Nat) (Rn Rs Rt : BitVec 5) :
    (exclStoreCUProg bti acqrel dsz Rn Rs Rt).Reads ldstReads :=
  cuStep_reads _ _ _ fun _ =>
  cuStep_reads _ _ _ fun _ =>
    eodW_reads btiReads_sub_ldstReads bti (exclStoreSingleProg_reads acqrel dsz _ _ Rn Rs Rt)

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
        ArmFull.assert
            ((c == .Constraint_UNKNOWN) || ((c == .Constraint_UNDEF) || (c == .Constraint_NOP))) msg
        match c with
        | .Constraint_UNKNOWN => pure true
        | .Constraint_UNDEF => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
        | .Constraint_NOP => do __ArmCertEndOfDecode (); EndOfInstruction (); pure false
        | _ => pure false
      else pure false) >>= m) : SailM Unit) s = (cuStep site overlap bti k).run s := by
  cases overlap
  · simp only [cuStep, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact hk false s rfl
  · have hrange : ∃ rank : Int, undefined_range_at (nextLabel site s) 0 2 (bumpState site s) = .ok
      rank (bumpState site s) :=
      ⟨_, by simp [undefined_range_at, PreSail.undefined_range_at, PreSail.chooseAt, get, getThe,
        MonadStateOf.get, EStateM.get, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure]; rfl⟩
    obtain ⟨rank, hrank⟩ := hrange
    simp only [cuStep, ↓reduceIte, hpick, map_eq_pure_bind, bind_assoc, pure_bind, Prog.run_choose,
      occLabel_run, Undef.run, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, hrank]
    have hregs : (bumpState site s).regs = s.regs := rfl
    by_cases r0 : (Sail.Int.toNatChecked rank == 0) = true
    · simp (config := {decide := true}) only [r0, pairAction, ↓reduceIte, ArmFull.assert,
                                              PreSail.assert, Bool.or_true, pure_bind, bind_assoc,
                                                  pure, EStateM.pure]
      have h1 : EStateM.bind (__ArmCertEndOfDecode ())
          (fun _ => EStateM.bind (EndOfInstruction ()) (fun _ => m false)) (bumpState site s) =
          (eodW bti (.raise fun _ => .Error_ExceptionTaken ())).run (bumpState site s) :=
        eod_bind bti _ _ (bumpState site s) hb nrw aa64 (by
          simp only [EndOfInstruction, sailThrow, PreSail.sailThrow, throw, MonadExceptOf.throw,
                     EStateM.throw, EStateM.bind, Prog.run_raise])
      rw [← h1]; simp only [EStateM.bind]; cases __ArmCertEndOfDecode () (bumpState site s) <;> simp
          [EndOfInstruction, sailThrow, PreSail.sailThrow, throw, MonadExceptOf.throw, EStateM.throw]
    · by_cases r1 : (Sail.Int.toNatChecked rank == 1) = true
      · simp (config := {decide := true}) only [r0, r1, pairAction, Bool.false_eq_true,
                                                ↓reduceIte, ArmFull.assert, PreSail.assert,
          Bool.or_true, pure_bind, bind_assoc, pure, EStateM.pure]
        have h1 : EStateM.bind (__ArmCertEndOfDecode ())
            (fun _ => EStateM.bind (sailThrow (.Error_Undefined ())) m) (bumpState site s) =
            (eodW bti (.raise fun _ => .Error_Undefined ())).run (bumpState site s) :=
          eod_bind bti _ _ (bumpState site s) hb nrw aa64 (by
            simp only [sailThrow, PreSail.sailThrow, throw, MonadExceptOf.throw, EStateM.throw,
                       EStateM.bind, Prog.run_raise])
        rw [← h1]; simp only [EStateM.bind]; cases __ArmCertEndOfDecode () (bumpState site s) <;>
            simp [sailThrow, PreSail.sailThrow, throw, MonadExceptOf.throw, EStateM.throw]
      · simp (config := {decide := true}) only [r0, r1, pairAction, Bool.false_eq_true,
                                                ↓reduceIte, ArmFull.assert, PreSail.assert,
          Bool.true_or, pure_bind, bind_assoc, pure, EStateM.pure]
        exact hk true (bumpState site s) hregs

theorem exclStoreCU_run (bti : Bool) (acqrel : Bool) (dsz elsize regsize : Nat)
    (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
    (Rn Rs Rt Rt2 : BitVec 5) (msg1 msg2 : String) (s : State)
    (hb : featureAt s.regs .FEAT_BTI = bti) (hm : MemReady s) :
    (((if (Rs.toNat == Rt.toNat : Bool) then do
          let c ← ConstrainUnpredictable .Unpredictable_DATAOVERLAP
          ArmFull.assert
              ((c == .Constraint_UNKNOWN) || ((c == .Constraint_UNDEF) || (c == .Constraint_NOP)))
                  msg1
          match c with
          | .Constraint_UNKNOWN => pure true
          | .Constraint_UNDEF => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
          | .Constraint_NOP => do __ArmCertEndOfDecode (); EndOfInstruction (); pure false
          | _ => pure false
        else pure false) >>= fun rt_unknown =>
      (if ((Rs.toNat == Rn.toNat) && (Rn.toNat != 31) : Bool) then do
          let c ← ConstrainUnpredictable .Unpredictable_BASEOVERLAP
          ArmFull.assert
              ((c == .Constraint_UNKNOWN) || ((c == .Constraint_UNDEF) || (c == .Constraint_NOP)))
                  msg2
          match c with
          | .Constraint_UNKNOWN => pure true
          | .Constraint_UNDEF => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
          | .Constraint_NOP => do __ArmCertEndOfDecode (); EndOfInstruction (); pure false
          | _ => pure false
        else pure false) >>= fun rn_unknown => do
      __ArmCertEndOfDecode ()
      execute_aarch64_instrs_memory_exclusive_single acqrel dsz elsize .MemOp_STORE Rn.toNat false
          regsize
        rn_unknown rt_unknown Rs.toNat Rt.toNat Rt2.toNat (Rn.toNat != 31)) : SailM Unit) s =
      (exclStoreCUProg bti acqrel dsz Rn Rs Rt).run s := by
  unfold exclStoreCUProg
  refine cu_overlap_run .Unpredictable_DATAOVERLAP 1193 (Rs.toNat == Rt.toNat) bti msg1 _ _ s
    (by simp [ConstrainUnpredictable,
              C47PickDATAOVERLAP]) hb hm.nRW hm.aa64el0 fun rt_unk t1 ht1 => ?_
  have hb1 : featureAt t1.regs .FEAT_BTI = bti := by rw [ht1]; exact hb
  have hm1 : MemReady t1 := memReady_of_regs_eq ht1 hm
  refine cu_overlap_run .Unpredictable_BASEOVERLAP 1190 ((Rs.toNat == Rn.toNat) && (Rn.toNat != 31))
      bti msg2 _ _ t1
    (by simp [ConstrainUnpredictable,
              C47PickBASEOVERLAP]) hb1 hm1.nRW hm1.aa64el0 fun rn_unk t2 ht2 => ?_
  have hb2 : featureAt t2.regs .FEAT_BTI = bti := by rw [ht2]; exact hb1
  have hm2 : MemReady t2 := memReady_of_regs_eq ht2 hm1
  exact eod_bind bti _ _ t2 hb2 hm2.nRW hm2.aa64el0
    (exclStoreSingle_run acqrel dsz elsize regsize hd rn_unk rt_unk Rn Rs Rt Rt2 t2 hm2)


end IsaWitness.Std.LdstKit.ExclStoreCU
