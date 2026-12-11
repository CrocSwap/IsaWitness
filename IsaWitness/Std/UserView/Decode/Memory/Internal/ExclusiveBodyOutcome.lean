/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Memory.Internal.ExclStoreCU
public import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTransferNoME
public import IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTransferNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import IsaWitness.Std.Base.Draw

public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferNoME
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
public import IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.BranchNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PlainMemoryOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicBodyOutcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
open IsaWitness.Std.Mem.ExclusiveMonitor

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.LdstKit.ExclStoreCU

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false


theorem cycleExecReady_monitorSet (s : State) (phase : CycleExecReady s) :
    CycleExecReady (monitorSetState s) := by
  let t := monitorSetState s
  obtain ⟨h, security⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  obtain ⟨u, before, _⟩ := edscr s ⟨rfl, rfl, rfl, rfl⟩
  rw [IsaWitness.Std.Exception.edscr_read_run] at before
  have decoded := (EStateM.Result.ok.inj before).1
  have agree : Agree branchReads s.regs t.regs := by
    let loc := Loc.bBool .__ExclusiveMonitorSet
    have copied : loc.copy t.regs s.regs = t.regs := rfl
    intro read member
    have checked : branchReads.all (fun k => !LocAlg.overlap k loc) = true := by decide +kernel
    have apart : LocAlg.overlap read loc = false := by
      have yes := List.all_eq_true.mp checked read member
      cases h : LocAlg.overlap read loc <;> simp_all
    rw [← copied, LocAlg.copy_comm _ _ apart, LocAlg.copy_self]
  have spe : Debug.Answers (StatisticalProfilingEnabled ()) t false :=
    answers_of_readAgreement
      (actionRequires_run (statisticalProfilingQuery ()) (fun _ hl => hl))
      (CycleReads.QueryAuto.ArmFull.Functions.StatisticalProfilingEnabled _)
      (CycleReads.sp_keep ()) agree h.off.speOff
  have brbe : Debug.Answers (BranchRecordAllowed s.regs.PSTATE.EL) t false :=
    answers_of_readAgreement (branchRecordAllowed_agreement (fun _ hl => hl) _)
      (CycleReads.QueryAuto.ArmFull.Functions.BranchRecordAllowed _)
      (CycleReads.br_keep _) agree h.off.brbeOff
  obtain ⟨u', raw, _⟩ := Debug.edeccr_answers s s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨v, zero, _⟩ := h.off.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
  have sameValue := (EStateM.Result.ok.inj (raw.symm.trans zero)).1
  have edscrT : Debug.Answers (EDSCR_read ()) t word := by
    have eq : IsaWitness.Std.Exception.edscrB t.regs = IsaWitness.Std.Exception.edscrB s.regs := rfl
    rw [← decoded, ← eq]
    exact Debug.edscr_answers t
  have edeccrT : Debug.Answers (EDECCR_read ()) t 0#32 := by
    have eq : Register.OSECCR_EL1.get t.regs = Register.OSECCR_EL1.get s.regs := rfl
    rw [← sameValue, ← eq]
    exact Debug.edeccr_answers t
  apply (cycleExecReady_iff t).2
  exact ⟨⟨⟨h.off.mdscr, ⟨⟨word, edscrT, hde, tda, status⟩, edeccrT, h.off.noHalt.edecr⟩,
      spe, h.off.speIdle, brbe⟩,
      ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding, h.user.aa64el0,
        h.user.pmuCounters⟩, ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩, security⟩



theorem exclLoadSingleProg_ready (acquire : Bool) (dsz regsize : Nat) (rn rt : BitVec 5) (s : State)
    (phase : CycleExecReady s) (stack : AtomicStackOutcome rn (exclusiveBaseState s))
    (monitor : ∀ va before, SimdMemoryAddress rn (exclusiveBaseState s) va before →
      (∃ t, AArch64_SetExclusiveMonitors va (dbytes dsz) before = .ok () t ∧ t.regs = (monitorSetState before).regs) ∨
        ∃ t, AArch64_SetExclusiveMonitors va (dbytes dsz) before = .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t)
    (memory : ∀ va before t, SimdMemoryAddress rn (exclusiveBaseState s) va before →
      AArch64_SetExclusiveMonitors va (dbytes dsz) before = .ok () t → t.regs = (monitorSetState before).regs →
      MemoryTransferOutcome (Mem_read va (dbytes dsz) (exclusiveAccess .MemOp_LOAD acquire (rn.toNat != 31) s))
        t CycleEpilogueReady) :
    MemoryBodyOutcome CycleExecReady ((exclLoadSingleProg acquire dsz regsize rn rt).run s) := by
  let access := exclusiveAccess .MemOp_LOAD acquire (rn.toNat != 31) s
  let body := fun va => (.call (fun _ => .mem (.setExclusive va (dbytes dsz))) fun _ =>
    .call (fun _ => .mem (.read va (dbytes dsz) access)) fun d =>
      setX rt (loadVal dsz regsize false (Sail.BitVec.castWidth d))
        (speExtendedTail (exclArBit acquire) 1#1 0#1 true) : Prog)
  have payload va before (atBase : SimdMemoryAddress rn (exclusiveBaseState s) va before) :
      MemoryBodyOutcome CycleExecReady ((body va).run before) := by
    simp only [body, Prog.run_call, Call.run, Mem.Call.run]
    rcases monitor va before atBase with ⟨t, set, effect⟩ | ⟨t, fault, ended⟩
    · simp only [set]
      rcases memory va before t atBase set effect with ⟨value, after, read, same⟩ | ⟨after, failed, ended⟩
      · change Mem_read va (dbytes dsz) access t = .ok value after at read
        simp only [read, setX, Prog.run_setRegs]
        have initial := cycleExecReady_sameRegs (atBase.regs.trans (exclusiveBaseState_regs s)) phase
        have afterReady := cycleExecReady_sameRegs (same.trans effect) (cycleExecReady_monitorSet before initial)
        have next := cycleExecReady_writeX64 after afterReady rt (loadVal dsz regsize false (Sail.BitVec.castWidth value))
        exact .inl ⟨(), _, speExtendedTail_ready _ _ _ _ _ next, next⟩
      · change Mem_read va (dbytes dsz) access t = .error (.User (.Error_ExceptionTaken ())) after at failed
        exact .inr ⟨after, by simp only [failed], ended⟩
    · exact .inr ⟨t, by simp only [fault], ended⟩
  simp only [exclLoadSingleProg, Prog.run_bump, accExLDSTProg, accDescProg_run]
  exact baseProg_memoryOutcome rn body (exclusiveBaseState s) stack payload


def ExclusiveStorePayloadOutcome (dsz : Nat) (rn : BitVec 5) (rnUnknown : Bool) (base : State)
    (access : AccessDescriptor) : Prop :=
  ∀ va before, ExclusiveStoreAddress rn rnUnknown base va before →
    ∀ prepared, prepared.regs = before.regs → prepared.mem = before.mem →
      MemoryTransferOutcome (AArch64_ExclusiveMonitorsPass va (dbytes dsz)) prepared CycleEpilogueReady ∧
      ∀ t (v : BitVec (dbytes dsz * 8)),
        AArch64_ExclusiveMonitorsPass va (dbytes dsz) prepared = .ok true t → t.regs = prepared.regs →
        MemoryTransferOutcome (Mem_set va (dbytes dsz) access v) t CycleEpilogueReady

private theorem exclBase_ready {rn : BitVec 5} (unknown : Bool) (k : BitVec 64 → Prog) (s : State)
    (stack : AtomicStackOutcome rn s) (memory : ∀ va t, ExclusiveStoreAddress rn unknown s va t → MemoryBodyOutcome CycleExecReady ((k va).run t)) :
    MemoryBodyOutcome CycleExecReady ((exclBaseProg rn unknown k).run s) := by
  by_cases ordinary : rn.toNat = 31 ∨ unknown = false
  · have exactBase : exclBaseProg rn unknown k = baseProg rn k := by
      rcases ordinary with sp | known
      · simp only [exclBaseProg, sp, ite_true]
      · simp only [exclBaseProg, known, Bool.false_eq_true, ite_false, ite_self]
    rw [exactBase]
    have payload va t (selected : SimdMemoryAddress rn s va t) := memory va t (by
      simpa only [ExclusiveStoreAddress, ite_eq_left ordinary] using selected)
    exact baseProg_memoryOutcome rn k s stack payload
  · have gpr : rn.toNat ≠ 31 := fun sp => ordinary (.inl sp)
    have unknownTrue : unknown = true := by cases unknown; exact False.elim (ordinary (.inr rfl)); rfl
    simp only [exclBaseProg, gpr, unknownTrue, ite_false, ite_true, Prog.run_choose, Undef.run]
    exact memory _ _ (by rw [ExclusiveStoreAddress, ite_eq_right ordinary]; exact ⟨rfl, rfl⟩)

theorem exclStoreSingleProg_ready (release : Bool) (dsz : Nat) (rnUnknown rtUnknown : Bool)
    (rn rs rt : BitVec 5) (s : State)
    (phase : CycleExecReady s) (stack : AtomicStackOutcome rn (exclusiveBaseState s))
    (memory : ExclusiveStorePayloadOutcome dsz rn rnUnknown (exclusiveBaseState s)
      (exclusiveAccess .MemOp_STORE release (rn.toNat != 31) s)) :
    MemoryBodyOutcome CycleExecReady ((exclStoreSingleProg release dsz rnUnknown rtUnknown rn rs rt).run s) := by
  simp only [exclStoreSingleProg, Prog.run_bump, accExLDSTProg, accDescProg_run]
  refine exclBase_ready rnUnknown _ (exclusiveBaseState s) stack ?_
  intro va before atBase
  have transfer (prepared : State) (value : BitVec dsz) (regs : prepared.regs = before.regs)
      (mem : prepared.mem = before.mem) :
      MemoryBodyOutcome CycleExecReady ((.call (fun _ => .mem (.exclusivePass va (dbytes dsz))) fun pass =>
        if pass then
          .call (fun _ => .mem (.write va (dbytes dsz) (exclusiveAccess .MemOp_STORE release (rn.toNat != 31) s)
            (Sail.BitVec.castWidth value))) fun _ =>
            .choose 2887 (.bits 1) fun status =>
              setX rs (Sail.BitVec.zeroExtend status 64)
                (speExtendedTail (exclArBit release) 1#1 0#1 false)
        else speSetDataVATail va (setX rs (Sail.BitVec.zeroExtend 1#1 64)
          (speExtendedTail (exclArBit release) 1#1 0#1 false)) : Prog).run prepared) := by
    obtain ⟨pass, write⟩ := memory va before atBase prepared regs mem
    simp only [Prog.run_call, Call.run, Mem.Call.run]
    rcases pass with ⟨b, t, passed, same⟩ | ⟨t, fault, ended⟩
    · have atT := cycleExecReady_sameRegs (same.trans (regs.trans (atBase.regs.trans (exclusiveBaseState_regs s)))) phase
      have noSPE := ((cycleExecReady_iff _).1 atT).1.off.speIdle
      cases b
      · simp only [passed, Bool.false_eq_true, ite_false, speSetDataVATail, Prog.run_test, noSPE, setX, Prog.run_setRegs]
        have next := cycleExecReady_writeX64 t atT rs (Sail.BitVec.zeroExtend 1#1 64)
        exact .inl ⟨(), _, speExtendedTail_ready _ _ _ _ _ next, next⟩
      · simp only [passed, ite_true, Prog.run_call, Call.run, Mem.Call.run]
        rcases write t (Sail.BitVec.castWidth value) passed same with ⟨⟨⟩, u, stored, kept⟩ | ⟨u, failed, ended⟩
        · simp only [stored, Prog.run_choose]
          have valid : (Undef.bits 1).Safe := trivial
          obtain ⟨status, draw⟩ := undef_pure (.bits 1) valid (nextLabel 2887 u) (bumpState 2887 u)
          simp only [draw, setX, Prog.run_setRegs]
          have atDraw := cycleExecReady_sameRegs ((bump_regs 2887 u).trans kept) atT
          have next := cycleExecReady_writeX64 _ atDraw rs (Sail.BitVec.zeroExtend status 64)
          exact .inl ⟨(), _, speExtendedTail_ready _ _ _ _ _ next, next⟩
        · exact .inr ⟨u, by simp only [failed], ended⟩
    · exact .inr ⟨t, by simp only [fault], ended⟩
  cases rtUnknown
  · simp only [Bool.false_eq_true, ite_false, Prog.run_peek]
    exact transfer before _ rfl rfl
  · simp only [ite_true, Prog.run_choose]
    exact transfer _ _ (bump_regs _ _) rfl

end IsaWitness.Std.UserView.Decode
end
