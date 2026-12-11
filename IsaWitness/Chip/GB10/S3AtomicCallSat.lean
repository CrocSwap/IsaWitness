/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CycleL2Sat
public import IsaWitness.Chip.GB10.CycleL2Cfg
public import IsaWitness.Std.Cycle.Proof.S3AtomicCall
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Chip.GB10.CycleL2Cfg
import all IsaWitness.Std.Cycle.Proof.S3AtomicCall
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import all IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicMemoryNoME
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.Arch.Memory.Internal.Atomic

/-!
# Satisfiability of `S3AtomicCall.memAtomic_runOK2` (GB10 Mapped Witness with `DataMemoryBacked`)

Instantiates all hypotheses of `memAtomic_runOK2` — including `hB : DataMemoryBacked sX` — on
GB10's mapped witness state `CycleL2Sat.Mapped.st false`, using `Mapped.dataBacked`.
VA `0#64` is mapped EL0 read-only (`AP[2:1] = 11`), so an atomic RMW (`write := true`) at
`0#64` faults cleanly on permission check, making `chunks` and `htags` vacuous while exercising
every hypothesis including `DataMemoryBacked`, `ExecInvW`, `InScope`, `AtomicAcc`, and `MemPremises`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic
open IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Chip.GB10.CycleL2Sat

namespace IsaWitness.Chip.GB10.S3AtomicCallSat
set_option autoImplicit false

public section

private noncomputable def witSt : IsaWitness.Std.State := Mapped.st false

private noncomputable def witCfg : Translate.Cfg := Mapped.wCfg false

private noncomputable def witAcc : AccessDescriptor :=
  { Mapped.wAcc false with
    acctype := .AccessType_GPR
    read := true
    write := true
    exclusive := false
    atomicop := true
    rcw := false
    acqsc := false
    acqpc := false
    relsc := false }

private theorem witSt_userReadyCycle : UserReadyCycle witSt := by
  obtain ⟨m, k, _, emu, el0, a64, see⟩ := Mapped.st_cfg (u := false)
  exact GB10.CycleL2Cfg.gb10_userReadyCycle witSt m k emu el0 a64 see

private theorem witSt_cycleExecReady : CycleExecReady witSt := by
  have hUR := witSt_userReadyCycle
  refine ⟨⟨hUR.cfg.debugOff,
    ⟨hUR.el0, hUR.aarch64, hUR.noAArch32Above, hUR.securityEncoding, hUR.aa64el0, hUR.census.pmuCounters⟩,
    hUR.cfg.cycleReady, fun h => by cases h⟩, ?_⟩
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem witSt_syncCfg : CycleSynchronousEntryConfig witSt.regs := by
  have hUR := witSt_userReadyCycle
  have hNoSme : featureAt witSt.regs .FEAT_SME = false := by decide +kernel
  refine ⟨⟨by decide +kernel, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    hNoSme, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    ⟨hUR.implementationParameters.1, fun h => by rw [hNoSme] at h; cases h⟩⟩,
    by decide +kernel, by decide +kernel⟩

private theorem witSt_execFrame : ExecFrame witSt.regs :=
  ⟨witSt_syncCfg, thisInstrA64_iff.2 rfl⟩

private theorem witSt_execInvW : ExecInvW [] witSt witSt := by
  obtain ⟨_, k, _, _, _, _, _⟩ := Mapped.st_cfg (u := false)
  exact execInvW_start [] witSt witSt_cycleExecReady witSt_execFrame k (by decide +kernel)

private def allFaults (alts : List Translate.Alt) : Bool :=
  alts.all fun a => match a.outcome with | .fault _ _ => true | _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem witAcc_inScope : InScope witSt 0#64 witAcc witCfg where
  cfg := Mapped.cfg_eq
  el0 := Mapped.inScope.el0
  nonsecure := Mapped.accNS
  kind := Or.inl rfl
  plain := by
    have hp := Mapped.inScope (u := false) |>.plain
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  s1on := by decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := Mapped.inScope.aa64el0
  noA32 := Mapped.inScope.noA32
  curSS := Mapped.curSS
  noSPE := Mapped.inScope.noSPE
  debugQuiet := Mapped.inScope.debugQuiet
  descMem := by
    intro a ha i hi
    have hAcc : accessOf witAcc true =
        { read := true, write := true, fetch := false, aligned := true } := rfl
    have hreads : (translate witCfg (memOf witSt) (accessOf witAcc true) 0#64).reads =
        [0, 0x1000, 0x2000, 0x3000] := by
      rw [witSt, Mapped.memOf_st, hAcc]; decide +kernel
    rw [hreads] at ha
    have hfetchReads : (translate witCfg (memOf witSt) (accessOf (Mapped.wAcc false) true) 0#64).reads =
        [0, 0x1000, 0x2000, 0x3000] := by
      rw [witSt, Mapped.memOf_st]; decide +kernel
    exact Mapped.descMem a (hfetchReads ▸ ha) i hi

private theorem witAcc_faults :
    ∀ alt ∈ (translate witCfg (memOf witSt) (accessOf witAcc (IsAligned__1 0#64 8)) 0#64).alts,
      ∃ kind level, alt.outcome = .fault kind level := by
  have hAl : IsAligned__1 0#64 8 = true := by decide
  have hAcc : accessOf witAcc (IsAligned__1 0#64 8) =
      { read := true, write := true, fetch := false, aligned := true } := by
    rw [hAl]; rfl
  have h : allFaults (translate witCfg (memOf witSt) (accessOf witAcc (IsAligned__1 0#64 8)) 0#64).alts = true := by
    rw [witSt, Mapped.memOf_st, hAcc]; decide +kernel
  intro alt hm
  have h1 := List.all_eq_true.1 h alt hm
  cases ho : alt.outcome with
  | ok _ _ _ _ => rw [ho] at h1; cases h1
  | fault k l => exact ⟨k, l, rfl⟩

private theorem witAtomic_takes_abort_aux {n : Nat} (hn : n = 8) (cmp op : BitVec (8 * n)) :
    ∃ final, MemAtomic 0#64 cmp op witAcc witSt =
      .error (.User (.Error_ExceptionTaken ())) final := by
  have hTaken : NormalOrTakenWith (ReadAbortDone [] witSt)
      (MemAtomic 0#64 cmp op witAcc) witSt (fun _ _ => False) := by
    unfold MemAtomic
    simp only [narrowWord]
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (s := witSt) (P := fun _ t => t = witSt) rfl rfl)) ?_
    intro _ t eq; subst t
    have supported : (n == 1 || (n == 2 || (n == 4 || (n == 8 || n == 16)))) = true := by subst hn; rfl
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert supported (P := fun _ t => t = witSt) rfl)) ?_
    intro _ t eq; subst t
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk (deadWord 1654 (8 * n)) (fun _ _ f => f)))
      fun _ p f1 => ?_
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk (deadWord 1655 (8 * n)) (fun _ _ f => f)))
      fun _ q f2 => ?_
    have first := f1.trans f2
    have mq : featureAt q.regs .FEAT_MTE2 = false := first.1 ▸ Mapped.memPremises.noMTE2
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run
      (Runs.bind (Runs.ofOk (v := false) (by unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, mq])
        (Runs.pure (P := fun b t => b = false ∧ t = q) ⟨rfl, rfl⟩)))) fun _ t eq => ?_
    obtain ⟨rfl, rfl⟩ := eq
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    have guard := exclusiveAtomicAlignment_run (va := 0#64) (n := n) witAcc_inScope.execEL0 witAcc_inScope.noA32
      witAcc_inScope.aa64el0 Mapped.memPremises rfl rfl witAcc_inScope.plain.2.2.2.1 rfl (by omega) first
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run guard) fun fault cut ⟨hFaultEq, nextFrame⟩ => ?_
    have f := first.trans nextFrame
    cases fault
    · simp only [Bool.false_eq_true, ite_false]
      let aligned := IsAligned__1 0#64 n
      have hFaults : ∀ alt ∈ (Translate.translate witCfg (Translate.memOf witSt)
          (Translate.accessOf witAcc aligned) 0#64).alts, ∃ kind level, alt.outcome = .fault kind level := by
        subst hn; exact witAcc_faults
      obtain ⟨ad, before, translated, checked, final, taken, hDone⟩ :=
        translateData_fault_taken_mem witAcc_inScope (.inl rfl) aligned hFaults
          (readAbort_entry witFp rfl witSt_execInvW aligned witAcc_inScope rfl) cut f
      exact .inr ⟨final, by rw [IsaWitness.Std.Regime.bind_okS translated]; simp only [checked, ite_true, bind, EStateM.bind, taken], hDone⟩
    · exfalso
      subst hn
      have hff : (!IsAligned__1 0#64 ((8 : Nat) : Int) && !inQuantity16Flag 0#64 8) = false := by decide
      rw [hff] at hFaultEq
      cases hFaultEq
  rcases hTaken with ⟨_, _, _, hFalse⟩ | ⟨final, hErr, _⟩
  · exact hFalse.elim
  · exact ⟨final, hErr⟩

private theorem witAtomic_takes_abort :
    ∃ final, MemAtomic 0#64 (0#64 : BitVec (8 * 8)) (0#64 : BitVec (8 * 8)) witAcc witSt =
      .error (.User (.Error_ExceptionTaken ())) final :=
  witAtomic_takes_abort_aux rfl 0#64 0#64

set_option maxRecDepth 100000 in
/-- **Non-vacuous satisfiability of `S3AtomicCall.memAtomic_runOK2`** on GB10's mapped witness
state `Mapped.st false`, exercising `hB : DataMemoryBacked sX` via `Mapped.dataBacked`. -/
theorem gb10_memAtomic_runOK2_sat :
    ∃ (W : Footprint) (sX u : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Translate.Cfg)
      (n : Nat) (compare operand : BitVec (8 * n)),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked sX ∧ ExecInvW W sX u ∧
      InScope u va acc c ∧ AtomicAcc acc ∧ MemPremises u ∧
      featureAt u.regs .FEAT_MTE_STORE_ONLY = false ∧ LdstKit.bigEnd u.regs = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
      (∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → DataChunk (applyUpdate c.ee u.mem alt.update) pa n) ∧
      (∀ old final, MemAtomic va compare operand acc u = .ok old final → final.tags = u.tags) := by
  have hA : AtomicAcc witAcc := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hChunks : ∀ alt ∈ (translate witCfg (memOf witSt) (accessOf witAcc (IsAligned__1 0#64 8)) 0#64).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → DataChunk (applyUpdate witCfg.ee witSt.mem alt.update) pa 8 := by
    intro alt hm pa a g p hok
    obtain ⟨k, l, hfl⟩ := witAcc_faults alt hm
    rw [hok] at hfl; cases hfl
  have hNoStoreOnly : featureAt witSt.regs .FEAT_MTE_STORE_ONLY = false := by decide +kernel
  have hLittle : LdstKit.bigEnd witSt.regs = false := by decide +kernel
  obtain ⟨final, hErr⟩ := witAtomic_takes_abort
  refine ⟨[], witSt, witSt, 0#64, witAcc, witCfg, 8, 0#64, 0#64,
    witFp, rfl, Mapped.dataBacked, witSt_execInvW, witAcc_inScope, hA, Mapped.memPremises,
    hNoStoreOnly, hLittle, Or.inr (Or.inr (Or.inr (Or.inl rfl))), hChunks, ?_⟩
  intro old f hok
  rw [hErr] at hok

/-- The GB10 witness is a genuine instance of `S3AtomicCall.memAtomic_runOK2`. -/
example : True := by
  obtain ⟨W, sX, u, va, acc, c, n, cmp, op, hW, ha, hB, hI, hs, hA, hm, hns, hl, hw, hch, ht⟩ :=
    gb10_memAtomic_runOK2_sat
  have _ := memAtomic_runOK2 hW ha hB hI cmp op hs hA hm hns hl hw (fun _ => hch) ht
  trivial


end

end IsaWitness.Chip.GB10.S3AtomicCallSat
