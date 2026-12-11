/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Memory.Defs.ExclPair
import all IsaWitness.Std.Kit.Memory.Defs.ExclPair
public import IsaWitness.Std.Kit.LoadStore.BigEndian
public import IsaWitness.Std.Kit.Memory.Internal.ExclStoreCU

@[expose] public section

/-!
# LOAD/STORE kit: Exclusive Pair Stores (`STXP`, `STLXP`)

Provides:
* `exclStorePairProg` / `exclStorePairProg_reads` / `exclStorePair_run`: exact execution of
  `execute_aarch64_instrs_memory_exclusive_pair` for `pair = true`, `MemOp_STORE`, `elsize ∈ {32, 64}`.
* `exclStorePairCUProg` / `exclStorePairCUProg_reads` / `exclStorePairCU_run`: `DATAOVERLAP`
  (`Rs = Rt ∨ Rs = Rt2`, site `1193`) + `BASEOVERLAP` (`Rs = Rn ∧ Rn ≠ 31`, site `1190`) + EOD.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.EodCases IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads IsaWitness.Std.LdstKit.ExclStoreCU IsaWitness.Std.LdstKit.BigEnd
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.ExclPair
noncomputable section

private theorem exclStorePairTail_reads (acqrel : Bool) (dsz : Nat) (Rs : BitVec 5)
    (acc : AccessDescriptor) (addr : BitVec 64) (d : BitVec dsz) :
    (exclStorePairTail acqrel dsz Rs acc addr d).Reads ldstReads :=
  .call (fun _ _ _ => rfl) fun pass => by
    cases pass
    · exact speSetDataVATail_reads addr (setX_reads Rs _ (speExtendedTail_reads _ _ _ _))
    · exact .call (fun _ _ _ => rfl) fun _ =>
        .choose fun _ => setX_reads Rs _ (speExtendedTail_reads _ _ _ _)

theorem exclStorePairProg_reads (acqrel : Bool) (elsz dsz : Nat) (rn_unknown rt_unknown : Bool)
    (Rn Rs Rt Rt2 : BitVec 5) :
    (exclStorePairProg acqrel elsz dsz rn_unknown rt_unknown Rn Rs Rt Rt2).Reads ldstReads :=
  .bump <| .bump <|
  accExLDSTProg_reads .MemOp_STORE acqrel (Rn.toNat != 31) fun acc =>
  exclBaseProg_reads Rn rn_unknown fun addr => by
    cases rt_unknown
    · exact .peek (fun _ _ h => storeData_agree elsz Rt h) fun _ =>
        .peek (fun _ _ h => storeData_agree elsz Rt2 h) fun _ =>
        bigEndProg_reads fun _ => exclStorePairTail_reads acqrel dsz Rs acc addr _
    · exact .choose fun d => exclStorePairTail_reads acqrel dsz Rs acc addr d

private theorem exclBaseProg_run_mr (Rn : BitVec 5) (rn_unknown : Bool)
    (m : BitVec 64 → SailM Unit) (k : BitVec 64 → Prog) (s : State) (hm : MemReady s)
    (htail : ∀ (addr : BitVec 64) (t : State), MemReady t → m addr t = (k addr).run t) :
    (((if (Rn.toNat == 31 : Bool) then do CheckSPAlignment (); SP_read ()
       else if (rn_unknown : Bool) then __UNKNOWN_bits 64
       else X_read Rn.toNat 64) >>= m) : SailM Unit) s = (exclBaseProg Rn rn_unknown k).run s := by
  unfold exclBaseProg
  by_cases hn : Rn.toNat = 31
  · simp only [hn, beq_self_eq_true, ↓reduceIte]
    have hbase := baseProg_run Rn m k s hm (fun addr t hr => htail addr t (memReady_of_regs_eq hr hm))
    simpa only [hn, beq_self_eq_true, ↓reduceIte] using hbase
  · have hnb : (Rn.toNat == 31) = false := beq_false_of_ne hn
    simp only [hn, hnb, Bool.false_eq_true, ↓reduceIte]
    cases rn_unknown
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hbase := baseProg_run Rn m k s hm (fun addr t hr => htail addr t (memReady_of_regs_eq hr hm))
      simpa only [hnb, Bool.false_eq_true, ↓reduceIte] using hbase
    · simp only [↓reduceIte, __UNKNOWN_bits, bind_assoc, Prog.run_choose, Undef.run]
      rw [bind_okS (occLabel_run 6 s)]
      show EStateM.bind _ _ _ = _
      have hnat : Sail.Int.toNatChecked ((64 : Nat) : Int) = 64 := rfl
      simp only [EStateM.bind, Functor.map, EStateM.map]
      revert hnat; generalize Sail.Int.toNatChecked ((64 : Nat) : Int) = n; intro hnat; subst hnat
      cases h : undefined_bitvector_at (nextLabel 6 s) 64 (bumpState 6 s) with
      | ok v s' =>
        simp only [Sail.BitVec.castWidth_eq]
        have hreg : s'.regs = s.regs := by
          unfold undefined_bitvector_at PreSail.undefined_bitvector_at PreSail.chooseAt at h
          simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
          rw [← h.2]; rfl
        exact htail v s' (memReady_of_regs_eq hreg hm)
      | error e s' => simp only [h]

theorem exclStorePair_run (acqrel : Bool) (elsz : Nat) (he : elsz = 32 ∨ elsz = 64)
    (rn_unknown rt_unknown : Bool) (Rn Rs Rt Rt2 : BitVec 5) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_exclusive_pair acqrel (elsz * 2) elsz .MemOp_STORE
      Rn.toNat true elsz rn_unknown rt_unknown Rs.toNat Rt.toNat Rt2.toNat (Rn.toNat != 31) s =
      (exclStorePairProg acqrel elsz (elsz * 2) rn_unknown rt_unknown Rn Rs Rt Rt2).run s := by
  unfold execute_aarch64_instrs_memory_exclusive_pair exclStorePairProg
  simp only [Prog.run_bump, accExLDSTProg, accDescProg_run]
  refine (bind_dead _ _ s (bumpState 4433 s) default ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  refine (bind_dead _ _ (bumpState 4433 s) (bumpState 4434 (bumpState 4433 s)) default
    ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  simp only [bind_assoc]
  have hm1 : MemReady (bumpState 4434 (bumpState 4433 s)) :=
    memReady_of_regs_eq (by simp [bump_regs]) hm
  refine (bind_okS (createAccDescExLDST_run .MemOp_STORE acqrel (Rn.toNat != 31) _
    hm1.el0 hm1.noAArch32Above hm1.aa64el0 hm1.securityEncoding hm1.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState 4434 (bumpState 4433 s)).regs)
      (bumpState 769 (bumpState 4434 (bumpState 4433 s)))) :=
    memReady_of_regs_eq (by simp [skipState_regs, bump_regs]) hm
  have hst_op : (MemOp.MemOp_STORE == MemOp.MemOp_LOAD) = false := by decide
  simp only [hst_op, Bool.false_eq_true, ↓reduceIte]
  refine exclBaseProg_run_mr Rn rn_unknown _ _ _ hmt fun addr t' hm' => ?_
  let acc := accExLDST0 .MemOp_STORE acqrel (Rn.toNat != 31)
    (adDraw (bumpState 4434 (bumpState 4433 s))) (bumpState 4434 (bumpState 4433 s)).regs
  have htail : ∀ (d : BitVec (elsz * 2)) (t'' : State),
      ((AArch64_ExclusiveMonitorsPass addr (ExclPair.dbytes (elsz * 2)) >>= fun w__7 =>
        (if w__7 then do
            Mem_set addr (ExclPair.dbytes (elsz * 2)) acc (Sail.BitVec.castWidth d)
            ExclusiveMonitorsStatus ()
          else do
            let w__9 ← readReg Register.SPESampleInFlight
            if w__9 then do SPESetDataVirtualAddress addr; pure 1#1 else pure 1#1) >>= fun status => do
        X_set Rs.toNat 32 (Sail.BitVec.zeroExtend status 32)
        let w__15 ← readReg Register.SPESampleInFlight
        if w__15 then SPESampleExtendedLoadStore (ExclPair.exclArBit acqrel) 1#1 0#1 false else pure ()) : SailM Unit) t'' =
      (exclStorePairTail acqrel (elsz * 2) Rs acc addr d).run t'' := by
    intro d t''
    have hRs := Rs.isLt
    unfold exclStorePairTail
    simp only [bind_assoc, Prog.run_call, Call.run, Mem.Call.run]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind]
    split
    · rename_i pass s1 hpass
      simp only [hpass]
      cases pass
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
        refine (bind_okS (x := readReg Register.SPESampleInFlight)
          (a := Register.SPESampleInFlight.get s1.regs) (s' := s1) rfl).trans ?_
        simp only [speSetDataVATail, Prog.run_test]
        cases h9 : Register.SPESampleInFlight.get s1.regs
        · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, setX, Prog.run_setRegs]
          show EStateM.bind _ _ _ = _
          simp only [EStateM.bind]
          rw [IsaWitness.Std.Regs.x_write32_total_spec _ _ _ hRs]
          simp only []
          rw [speExtendedTail_run]
          congr 1
          split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte] <;> rfl
        · simp only [↓reduceIte, bind_assoc, pure_bind, Prog.run_call, Call.run, ProfOp.run]
          show EStateM.bind _ _ _ = _
          simp only [EStateM.bind]
          cases SPESetDataVirtualAddress addr s1 with
          | ok _ s2 =>
            simp only [setX, Prog.run_setRegs]
            show EStateM.bind _ _ _ = _
            simp only [EStateM.bind]
            rw [IsaWitness.Std.Regs.x_write32_total_spec _ _ _ hRs]
            simp only []
            rw [speExtendedTail_run]
            congr 1
            split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte] <;> rfl
          | error e s2 => rfl
      · simp only [↓reduceIte, bind_assoc, Prog.run_call, Call.run, Mem.Call.run]
        show EStateM.bind _ _ _ = _
        simp only [EStateM.bind]
        split
        · rename_i _ s2 hwr
          simp only [hwr, ExclusiveMonitorsStatus, bind_assoc, Prog.run_choose, Undef.run]
          rw [bind_okS (occLabel_run 2887 s2)]
          show EStateM.bind _ _ _ = _
          simp only [EStateM.bind]
          cases hst : undefined_bitvector_at (nextLabel 2887 s2) 1 (bumpState 2887 s2) with
          | ok st s3 =>
            simp only [setX, Prog.run_setRegs]
            show EStateM.bind _ _ _ = _
            simp only [EStateM.bind]
            rw [IsaWitness.Std.Regs.x_write32_total_spec _ _ _ hRs]
            simp only []
            rw [speExtendedTail_run]
            congr 1
            split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte] <;> rfl
          | error e s3 => rfl
        · rename_i e s2 hwr
          simp only [hwr]
    · rename_i e s1 hpass
      simp only [hpass]
  cases rt_unknown
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
    rcases he with rfl | rfl <;> (
      refine xReadBits_run _ (by decide) Rt _ _ t' ?_
      refine xReadBits_run _ (by decide) Rt2 _ _ t' ?_
      have hnotnv2 : (acc.acctype == AccessType.AccessType_NV2) = false := by
        simp [acc, accExLDST0, newAccDescGPR0]; decide
      refine bigEndProg_run acc.acctype hnotnv2 _ _ t' hm' ?_
      simp only [pure_bind]
      simpa only [bind_assoc, ExclPair.dbytes, ExclPair.exclArBit, acc] using htail _ (bigEndState t'))
  · simp only [↓reduceIte, bind_assoc]
    refine unknownBits_run (elsz * 2) _ _ t' fun d t'' => ?_
    simpa only [bind_assoc, ExclPair.dbytes, ExclPair.exclArBit, acc] using htail d t''

theorem exclStorePairCUProg_reads (bti : Bool) (acqrel : Bool) (elsz : Nat) (Rn Rs Rt Rt2 : BitVec 5) :
    (exclStorePairCUProg bti acqrel elsz Rn Rs Rt Rt2).Reads ldstReads :=
  cuStep_reads _ _ _ fun _ =>
  cuStep_reads _ _ _ fun _ =>
    eodW_reads btiReads_sub_ldstReads bti (exclStorePairProg_reads acqrel elsz (elsz * 2) _ _ Rn Rs Rt Rt2)

theorem exclStorePairCU_run (bti : Bool) (acqrel : Bool) (elsz : Nat) (he : elsz = 32 ∨ elsz = 64)
    (Rn Rs Rt Rt2 : BitVec 5) (msg1 msg2 : String) (s : State) (hm : MemReady s)
    (hb : featureAt s.regs .FEAT_BTI = bti) :
    (((if ((Rs.toNat == Rt.toNat) || (Rs.toNat == Rt2.toNat) : Bool) then do
          let c ← ConstrainUnpredictable .Unpredictable_DATAOVERLAP
          ArmFull.assert ((c == Constraint.Constraint_UNKNOWN) || ((c == Constraint.Constraint_UNDEF) || (c == Constraint.Constraint_NOP))) msg1
          match c with
          | .Constraint_UNKNOWN => pure true
          | .Constraint_UNDEF => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
          | .Constraint_NOP => do __ArmCertEndOfDecode (); EndOfInstruction (); pure false
          | _ => pure false
        else pure false) >>= fun rt_unknown =>
      (if ((Rs.toNat == Rn.toNat) && (Rn.toNat != 31) : Bool) then do
          let c ← ConstrainUnpredictable .Unpredictable_BASEOVERLAP
          ArmFull.assert ((c == Constraint.Constraint_UNKNOWN) || ((c == Constraint.Constraint_UNDEF) || (c == Constraint.Constraint_NOP))) msg2
          match c with
          | .Constraint_UNKNOWN => pure true
          | .Constraint_UNDEF => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
          | .Constraint_NOP => do __ArmCertEndOfDecode (); EndOfInstruction (); pure false
          | _ => pure false
        else pure false) >>= fun rn_unknown => do
      __ArmCertEndOfDecode ()
      execute_aarch64_instrs_memory_exclusive_pair acqrel (elsz * 2) elsz .MemOp_STORE
        Rn.toNat true elsz rn_unknown rt_unknown Rs.toNat Rt.toNat Rt2.toNat (Rn.toNat != 31)) : SailM Unit) s =
      (exclStorePairCUProg bti acqrel elsz Rn Rs Rt Rt2).run s := by
  unfold exclStorePairCUProg
  refine cu_overlap_run .Unpredictable_DATAOVERLAP 1193 ((Rs.toNat == Rt.toNat) || (Rs.toNat == Rt2.toNat)) bti msg1 _ _ s
    (by simp [ConstrainUnpredictable, C47PickDATAOVERLAP]) hb hm.nRW hm.aa64el0 fun rt_unk t1 ht1 => ?_
  have hb1 : featureAt t1.regs .FEAT_BTI = bti := by rw [ht1]; exact hb
  have hm1 : MemReady t1 := memReady_of_regs_eq ht1 hm
  refine cu_overlap_run .Unpredictable_BASEOVERLAP 1190 ((Rs.toNat == Rn.toNat) && (Rn.toNat != 31)) bti msg2 _ _ t1
    (by simp [ConstrainUnpredictable, C47PickBASEOVERLAP]) hb1 hm1.nRW hm1.aa64el0 fun rn_unk t2 ht2 => ?_
  have hb2 : featureAt t2.regs .FEAT_BTI = bti := by rw [ht2]; exact hb1
  have hm2 : MemReady t2 := memReady_of_regs_eq ht2 hm1
  exact eod_bind bti _ _ t2 hb2 hm2.nRW hm2.aa64el0
    (exclStorePair_run acqrel elsz he rn_unk rt_unk Rn Rs Rt Rt2 t2 hm2)


end
end IsaWitness.Std.LdstKit.ExclPair
