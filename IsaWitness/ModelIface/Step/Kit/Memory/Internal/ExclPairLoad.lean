/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.Memory.Defs.ExclPairLoad
import IsaWitness.ModelIface.Step.Kit.Memory.Defs.ExclPairLoad
public import IsaWitness.ModelIface.Step.Kit.Memory.Internal.Atomic128
public import IsaWitness.ModelIface.Step.Kit.Memory.Internal.ExclStoreCU
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# LOAD/STORE kit: Exclusive Pair Loads (`LDXP`, `LDAXP`)

Models `execute_aarch64_instrs_memory_exclusive_pair` for `pair = true`, `MemOp_LOAD`, `elsize ∈
    {32, 64}`:
* `Unpredictable_LDPOVERLAP` (`Rt = Rt2`, site `1197`) before `__ArmCertEndOfDecode ()`.
* `sz = 1` (`datasize = 128`) with `rt_unknown = true`: `.call (fun _ => .defect .ldxpOverlap128)`
    (`ModelDefect`).
* `sz = 0` (`elsize = 32`) with `rt_unknown = false`: `Mem_read addr 8 acc` + `BigEndian`
    (`bigEndProg`, using
  `setExcl_bigEndCfg` + `UserView.memRead_readCfg`).
* `sz = 1` (`elsize = 64`) with `rt_unknown = false`: alignment check via `.exc
    (.alignmentAbort addr acc)` when
  `!IsAligned__1 addr 16`, then two 8-byte `Mem_read`s.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.Mem IsaWitness.Std.EodCases
    IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads IsaWitness.Std.LdstKit.BigEnd
open IsaWitness.Std.LdstKit.Atomic128 IsaWitness.Std.LdstKit.ExclStoreCU
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.ExclPairLoad
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.LdstKit.Atomic128.bigEndCfg_occ"
    in
source_success_projection_frame setExcl_bigEndCfg :
  (fun (va : BitVec 64) (size : Int) => AArch64_SetExclusiveMonitors va size) using bigEndCfg

private theorem bigEndPre_of_cfg {s t : State} (h : bigEndCfg t = bigEndCfg s)
    (hp : bigEndPre s.regs) :
    bigEndPre t.regs := by
  simp only [bigEndCfg, Prod.mk.injEq] at h
  rcases h with ⟨he, hn, hf⟩
  rcases hp with ⟨h0, h1, h32, h64⟩
  refine ⟨he ▸ h0, hn ▸ h1, ?_, ?_⟩
  · unfold noAArch32Above at h32 ⊢; simp only [featureAt, hf] at h32 ⊢; exact h32
  · simp only [featureAt, hf] at h64 ⊢; exact h64

private theorem bigEndPre_of_readCfg {s t : State} (h : UserView.readCfg t = UserView.readCfg s)
    (hp : bigEndPre s.regs) : bigEndPre t.regs := by
  simp only [UserView.readCfg, Prod.mk.injEq] at h
  rcases h with ⟨he, hn, -, hf, -⟩
  rcases hp with ⟨h0, h1, h32, h64⟩
  refine ⟨he ▸ h0, hn ▸ h1, ?_, ?_⟩
  · unfold noAArch32Above at h32 ⊢; simp only [featureAt, hf] at h32 ⊢; exact h32
  · simp only [featureAt, hf] at h64 ⊢; exact h64

theorem exclLoadPairProg_reads (acqrel : Bool) (elsz : Nat) (rt_unknown : Bool)
    (Rn Rt Rt2 : BitVec 5) :
    (exclLoadPairProg acqrel elsz rt_unknown Rn Rt Rt2).Reads ldstReads := by
  unfold exclLoadPairProg
  refine .bump <| .bump <|
    accExLDSTProg_reads .MemOp_LOAD acqrel (Rn.toNat != 31) fun acc =>
    baseProg_reads Rn fun addr =>
    .call (fun _ _ _ => rfl) fun _ => ?_
  cases rt_unknown
  · by_cases h32 : elsz = 32
    · simp only [h32, ↓reduceIte]
      exact .call (fun _ _ _ => rfl) fun _ => bigEndProg_reads fun be => by
        cases be
        · exact setX_reads Rt _ (setX_reads Rt2 _ (speExtendedTail_reads _ _ _ _))
        · exact setX_reads Rt _ (setX_reads Rt2 _ (speExtendedTail_reads _ _ _ _))
    · simp only [h32, ↓reduceIte]
      have hreads : (Prog.call (fun _ => .mem (.read (BitVec.addInt addr 0) 8 acc)) fun w13 =>
          setX Rt w13 (.call (fun _ => .mem (.read (BitVec.addInt addr 8) 8 acc)) fun w14 =>
            setX Rt2 w14
                (speExtendedTail (ExclPairLoad.exclArBit acqrel) 1#1 0#1 true))).Reads ldstReads :=
        .call (fun _ _ _ => rfl) fun _ => setX_reads Rt _ <|
          .call (fun _ _ _ => rfl) fun _ => setX_reads Rt2 _ (speExtendedTail_reads _ _ _ _)
      by_cases hal : (!IsAligned__1 addr 16) = true
      · simp only [hal, ↓reduceIte]; exact .call (fun _ _ _ => rfl) fun _ => hreads
      · simp only [hal, Bool.false_eq_true, ↓reduceIte]; exact hreads
  · by_cases h32 : elsz = 32
    · simp only [h32, ↓reduceIte]
      exact .choose fun _ => setX_reads Rt _ (speExtendedTail_reads _ _ _ _)
    · simp only [h32, ↓reduceIte]
      exact .call (fun _ _ _ => rfl) fun _ => .done

private theorem setX32_pair_spe_run (acqrel : Bool) (Rt Rt2 : BitVec 5) (v1 v2 : BitVec 32)
    (s : State) :
    (X_set Rt.toNat 32 v1 >>= fun _ => X_set Rt2.toNat 32 v2 >>= fun _ =>
      readReg Register.SPESampleInFlight >>= fun w__15 =>
        if w__15 = true then SPESampleExtendedLoadStore (ExclPairLoad.exclArBit acqrel) 1#1 0#1 true
            else pure ()) s =
      (setX Rt (Sail.BitVec.zeroExtend v1 64)
        (setX Rt2 (Sail.BitVec.zeroExtend v2 64)
          (speExtendedTail (ExclPairLoad.exclArBit acqrel) 1#1 0#1 true))).run s := by
  simp only [setX, Prog.run_setRegs]
  refine (bind_okS (IsaWitness.Std.Regs.x_write32_total_spec Rt.toNat v1 s Rt.isLt)).trans ?_
  have h1 : (if Rt.toNat = 31 then s else
      { s with regs :=
        { s.regs with gpr := s.regs.gpr.setIfInBounds Rt.toNat (Sail.BitVec.zeroExtend v1 64) } }) =
      { s with regs := writeX64 Rt (Sail.BitVec.zeroExtend v1 64) s.regs } := by
    by_cases hz : Rt.toNat = 31 <;> simp [writeX64, hz]
  rw [h1]
  refine (bind_okS (IsaWitness.Std.Regs.x_write32_total_spec Rt2.toNat v2 _ Rt2.isLt)).trans ?_
  have h2 :
      (if Rt2.toNat = 31 then { s with regs := writeX64 Rt (Sail.BitVec.zeroExtend v1 64) s.regs } else
      { s with regs := { (writeX64 Rt (Sail.BitVec.zeroExtend v1 64) s.regs) with
          gpr := (writeX64 Rt (Sail.BitVec.zeroExtend v1 64) s.regs).gpr.setIfInBounds Rt2.toNat
              (Sail.BitVec.zeroExtend v2 64) } }) =
      { s with regs := writeX64 Rt2 (Sail.BitVec.zeroExtend v2 64) (writeX64 Rt (Sail.BitVec.zeroExtend v1 64) s.regs) } := by
    by_cases hz2 : Rt2.toNat = 31 <;> simp [writeX64, hz2]
  rw [h2]
  exact speExtendedTail_run (ExclPairLoad.exclArBit acqrel) 1#1 0#1 true _

theorem exclLoadPair_run (acqrel : Bool) (elsz : Nat) (he : elsz = 32 ∨ elsz = 64)
    (rt_unknown : Bool) (Rn Rs Rt Rt2 : BitVec 5) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_exclusive_pair acqrel (elsz * 2) elsz .MemOp_LOAD
      Rn.toNat true elsz false rt_unknown Rs.toNat Rt.toNat Rt2.toNat (Rn.toNat != 31) s =
      (exclLoadPairProg acqrel elsz rt_unknown Rn Rt Rt2).run s := by
  unfold execute_aarch64_instrs_memory_exclusive_pair exclLoadPairProg
  simp only [Prog.run_bump, accExLDSTProg, accDescProg_run]
  refine (bind_dead _ _ s (bumpState 4433 s) default ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  refine (bind_dead _ _ (bumpState 4433 s) (bumpState 4434 (bumpState 4433 s)) default
    ⟨_, rfl⟩ (fun _ _ => rfl)).trans ?_
  have hm1 : MemReady (bumpState 4434 (bumpState 4433 s)) :=
    memReady_of_regs_eq (by simp [bump_regs]) hm
  refine (bind_okS (createAccDescExLDST_run .MemOp_LOAD acqrel (Rn.toNat != 31) _
    hm1.el0 hm1.noAArch32Above hm1.aa64el0 hm1.securityEncoding hm1.nRW)).trans ?_
  have hmt : MemReady (skipState (accSites (bumpState 4434 (bumpState 4433 s)).regs)
      (bumpState 769 (bumpState 4434 (bumpState 4433 s)))) :=
    memReady_of_regs_eq (by simp [skipState_regs, bump_regs]) hm
  have hld_op : (MemOp.MemOp_LOAD == MemOp.MemOp_LOAD) = true := by decide
  simp only [Bool.false_eq_true, ↓reduceIte, hld_op]
  refine baseProg_run Rn _ _ _ hmt fun addr t' hreg => ?_
  have hpre' : bigEndPre t'.regs := by
    rw [hreg]; exact ⟨hmt.el0, hmt.nRW, hmt.noAArch32Above, hmt.aa64el0⟩
  simp only [bind_assoc, Prog.run_call, Call.run, Mem.Call.run]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind, ExclPairLoad.dbytes]
  split
  · rename_i _ s1 hse
    have hpre1 : bigEndPre s1.regs := bigEndPre_of_cfg (setExcl_bigEndCfg addr _ t' () s1 hse) hpre'
    simp only [hse]
    rcases he with rfl | rfl
    · -- elsz = 32, datasize = 64
      cases rt_unknown
      · -- rt_unknown = false
        simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, bind_map_left, Prog.run_call,
                   Call.run, Mem.Call.run]
        have h32eq : ((32 : Nat) == 32) = true := rfl
        have hdb8 : Sail.Int.toNatChecked (((32 * 2 : Nat) : Int).ediv 8) = 8 := rfl
        simp only [h32eq, ↓reduceIte, bind_assoc, bind_map_left]
        show EStateM.bind _ _ _ = _
        simp only [EStateM.bind]
        revert hdb8; generalize Sail.Int.toNatChecked (((32 * 2 : Nat) : Int).ediv 8) = d8; intro
            hdb8; subst hdb8
        split
        · rename_i data s2 hmr2
          have hpre2 : bigEndPre s2.regs :=
            bigEndPre_of_readCfg (UserView.memRead_readCfg _ _ _ s1 data s2 hmr2) hpre1
          have hacc_t : (accExLDST0 .MemOp_LOAD acqrel (Rn.toNat != 31)
              (adDraw (bumpState 4434 (bumpState 4433 s)))
                  (bumpState 4434 (bumpState 4433 s)).regs).acctype =
              .AccessType_GPR := by simp [accExLDST0, newAccDescGPR0]
          have hst2 : skipState (regime0Sites (bumpState 739 s2).regs ++ [667]) (bumpState 739 s2) =
              bigEndState s2 :=
            by
            rw [skipState_append]; rfl
          simp only [hmr2, hacc_t, bigEndProg, Prog.run_bump, Prog.run_skip, hst2, Prog.run_peek,
                     bigEndState_regs]
          refine (bind_okS (bigEndian_run' .AccessType_GPR (by decide) s2 hpre2)).trans ?_
          have hcast1 :
              (Sail.BitVec.castWidth
               (Sail.BitVec.extractLsb data (Sail.Int.toNatChecked (((32 : Nat) : Int) - 1)) 0) :
                   BitVec 32) =
              Sail.BitVec.extractLsb data 31 0 := rfl
          have hxs : ∀ (r : Int), X_set r
              (Sail.Int.toNatChecked (((32 * 2 : Nat) : Int) - ((32 : Nat) : Int)))
              (Sail.BitVec.castWidth
               (Sail.BitVec.extractLsb data (Sail.Int.toNatChecked (((32 * 2 : Nat) : Int) - 1))
                32)) =
              X_set r 32 (Sail.BitVec.extractLsb data 63 32) := fun _ => rfl
          cases bigEnd0 s2.regs
          · simp (config := { decide := true }) only [Bool.false_eq_true, ↓reduceIte,
                                                      ArmFull.assert, PreSail.assert,
              pure_bind, bind_assoc, Sail.BitVec.castWidth_eq, hcast1, hxs]
            simpa only [ExclPairLoad.exclArBit]
                using setX32_pair_spe_run acqrel Rt Rt2 _ _ (bigEndState s2)
          · simp (config := { decide := true }) only [↓reduceIte, ArmFull.assert, PreSail.assert,
              pure_bind, bind_assoc, Sail.BitVec.castWidth_eq, hcast1, hxs]
            simpa only [ExclPairLoad.exclArBit]
                using setX32_pair_spe_run acqrel Rt Rt2 _ _ (bigEndState s2)
        · rename_i e s2 hmr2
          simp only [hmr2]
      · -- rt_unknown = true, elsz = 32 (datasize = 64): valid
        simp (config := { decide := true }) only [↓reduceIte, ArmFull.assert, PreSail.assert,
                                                  pure_bind, bind_assoc]
        refine unknownBits_run 64 _ _ s1 fun v s2 => ?_
        simp only [setX, Prog.run_setRegs]
        refine (bind_okS (IsaWitness.Std.Regs.x_write64_total_spec Rt.toNat _ s2 Rt.isLt)).trans ?_
        have h1 : (if Rt.toNat = 31 then s2 else
            { s2 with regs := { s2.regs with gpr := s2.regs.gpr.setIfInBounds Rt.toNat (Sail.BitVec.castWidth v) } }) =
            { s2 with regs := writeX64 Rt v s2.regs } := by
          by_cases hz : Rt.toNat = 31 <;> simp [writeX64, hz, Sail.BitVec.castWidth_eq]
        rw [h1]
        simpa only [ExclPairLoad.exclArBit]
            using speExtendedTail_run (ExclPairLoad.exclArBit acqrel) 1#1 0#1 true _
    · -- elsz = 64, datasize = 128
      cases rt_unknown
      · -- rt_unknown = false
        have h64ne : ((64 : Nat) == 32) = false := rfl
        have h64ne' : (64 = 32) ↔ False := by decide
        simp only [Bool.false_eq_true, ↓reduceIte, h64ne, h64ne', bind_assoc]
        have hreads_run : ∀ u : State,
            (Mem_read (BitVec.addInt addr 0) 8
                (accExLDST0 .MemOp_LOAD acqrel (Rn.toNat != 31)
                  (adDraw (bumpState 4434 (bumpState 4433 s)))
                    (bumpState 4434 (bumpState 4433 s)).regs) >>= fun w13 =>
              X_set Rt.toNat 64 w13 >>= fun _ =>
              Mem_read (BitVec.addInt addr 8) 8
                (accExLDST0 .MemOp_LOAD acqrel (Rn.toNat != 31)
                  (adDraw (bumpState 4434 (bumpState 4433 s)))
                    (bumpState 4434 (bumpState 4433 s)).regs) >>= fun w14 =>
              X_set Rt2.toNat 64 w14 >>= fun _ =>
              readReg Register.SPESampleInFlight >>= fun w15 =>
                if w15 = true then SPESampleExtendedLoadStore (ExclPairLoad.exclArBit acqrel) 1#1
                    0#1 true else pure ()) u =
            (Prog.call (fun _ => .mem (.read (BitVec.addInt addr 0) 8
                (accExLDST0 .MemOp_LOAD acqrel (Rn.toNat != 31)
                  (adDraw (bumpState 4434 (bumpState 4433 s)))
                    (bumpState 4434 (bumpState 4433 s)).regs))) fun w13 =>
              setX Rt w13
                (.call (fun _ => .mem (.read (BitVec.addInt addr 8) 8
                  (accExLDST0 .MemOp_LOAD acqrel (Rn.toNat != 31)
                    (adDraw (bumpState 4434 (bumpState 4433 s)))
                      (bumpState 4434 (bumpState 4433 s)).regs))) fun w14 =>
                  setX Rt2 w14
                      (speExtendedTail (ExclPairLoad.exclArBit acqrel) 1#1 0#1 true))).run u := by
          intro u
          simp only [Prog.run_call, Call.run, Mem.Call.run]
          show EStateM.bind _ _ _ = _
          simp only [EStateM.bind]
          split
          · rename_i w13 u1 hr1
            simp only [hr1, setX, Prog.run_setRegs]
            refine (bind_okS (IsaWitness.Std.Regs.x_write64_total_spec Rt.toNat w13 u1 Rt.isLt)).trans ?_
            have h1 : (if Rt.toNat = 31 then u1 else
                { u1 with regs :=
                  { u1.regs with gpr := u1.regs.gpr.setIfInBounds Rt.toNat w13 } }) =
                { u1 with regs := writeX64 Rt w13 u1.regs } := by
              by_cases hz : Rt.toNat = 31 <;> simp [writeX64, hz]
            rw [h1]
            simp only [Prog.run_call, Call.run, Mem.Call.run]
            show EStateM.bind _ _ _ = _
            simp only [EStateM.bind]
            split
            · rename_i w14 u2 hr2
              simp only [hr2, setX, Prog.run_setRegs]
              refine (bind_okS (IsaWitness.Std.Regs.x_write64_total_spec Rt2.toNat w14 u2 Rt2.isLt)).trans ?_
              have h2 : (if Rt2.toNat = 31 then u2 else
                  { u2 with regs :=
                    { u2.regs with gpr := u2.regs.gpr.setIfInBounds Rt2.toNat w14 } }) =
                  { u2 with regs := writeX64 Rt2 w14 u2.regs } := by
                by_cases hz2 : Rt2.toNat = 31 <;> simp [writeX64, hz2]
              rw [h2]
              simpa only [ExclPairLoad.exclArBit]
                  using speExtendedTail_run (ExclPairLoad.exclArBit acqrel) 1#1 0#1 true _
            · rename_i e u2 hr2
              simp only [hr2]
          · rename_i e u1 hr1
            simp only [hr1]
        have hdb16 : (((Sail.Int.toNatChecked (((64 * 2 : Nat) : Int).ediv 8)) : Nat) : Int) = 16 :=
          rfl
        simp only [hdb16, bind_assoc]
        by_cases hal : (!IsAligned__1 addr 16) = true
        · simp only [hal, ↓reduceIte, bind_assoc]
          rw [Prog.run_call]
          simp only [Call.run, Exc.run, bind, EStateM.bind]
          cases hf : AlignmentFault _ s1 with
          | error e u0 => simp only [hf]
          | ok f u0 =>
            simp only [hf]
            cases ha : AArch64_Abort addr f u0 with
            | error e u1 => simp only [ha]
            | ok _ u1 =>
              simp only [ha]
              simpa only [ExclPairLoad.exclArBit, bind, EStateM.bind] using hreads_run u1
        · simp only [hal, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
          simpa only [ExclPairLoad.exclArBit] using hreads_run s1
      · -- rt_unknown = true, elsz = 64 (datasize = 128): ModelDefect.ldxpOverlap128
        have h64ne' : (64 = 32) ↔ False := by decide
        simp (config := { decide := true }) only [↓reduceIte, h64ne', Prog.run_call, Call.run,
          ModelDefect.run, ModelDefect.msg, ArmFull.assert, PreSail.assert, bind_assoc]
        rfl
  · rename_i e s1 hse
    simp only [hse]

theorem exclLoadPairCUProg_reads (bti : Bool) (acqrel : Bool) (elsz : Nat) (Rn Rt Rt2 : BitVec 5) :
    (exclLoadPairCUProg bti acqrel elsz Rn Rt Rt2).Reads ldstReads :=
  cuStep_reads _ _ _ fun _ =>
    eodW_reads btiReads_sub_ldstReads bti (exclLoadPairProg_reads acqrel elsz _ Rn Rt Rt2)

theorem exclLoadPairCU_run (bti : Bool) (acqrel : Bool) (elsz : Nat) (he : elsz = 32 ∨ elsz = 64)
    (Rn Rs Rt Rt2 : BitVec 5) (msg : String) (s : State) (hm : MemReady s)
    (hb : featureAt s.regs .FEAT_BTI = bti) :
    (((if (Rt.toNat == Rt2.toNat : Bool) then do
          let c ← ConstrainUnpredictable .Unpredictable_LDPOVERLAP
          ArmFull.assert
              ((c == Constraint.Constraint_UNKNOWN) ||
               ((c == Constraint.Constraint_UNDEF) || (c == Constraint.Constraint_NOP))) msg
          match c with
          | .Constraint_UNKNOWN => pure true
          | .Constraint_UNDEF => do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())
          | .Constraint_NOP => do __ArmCertEndOfDecode (); EndOfInstruction (); pure false
          | _ => pure false
        else pure false) >>= fun rt_unknown => do
      __ArmCertEndOfDecode ()
      execute_aarch64_instrs_memory_exclusive_pair acqrel (elsz * 2) elsz .MemOp_LOAD
        Rn.toNat true elsz false rt_unknown Rs.toNat Rt.toNat Rt2.toNat
            (Rn.toNat != 31)) : SailM Unit) s =
      (exclLoadPairCUProg bti acqrel elsz Rn Rt Rt2).run s := by
  unfold exclLoadPairCUProg
  refine cu_overlap_run .Unpredictable_LDPOVERLAP 1197 (Rt.toNat == Rt2.toNat) bti msg _ _ s
    (by simp [ConstrainUnpredictable,
              C47PickLDPOVERLAP]) hb hm.nRW hm.aa64el0 fun rt_unk t1 ht1 => ?_
  have hb1 : featureAt t1.regs .FEAT_BTI = bti := by rw [ht1]; exact hb
  have hm1 : MemReady t1 := memReady_of_regs_eq ht1 hm
  exact eod_bind bti _ _ t1 hb1 hm1.nRW hm1.aa64el0
    (exclLoadPair_run acqrel elsz he rt_unk Rn Rs Rt Rt2 t1 hm1)


end
end IsaWitness.Std.LdstKit.ExclPairLoad
