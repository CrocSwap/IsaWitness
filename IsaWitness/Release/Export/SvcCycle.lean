/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.ThisInstrA64
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.VectorBits81
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Cycle.Export.UserCycleParts
public import IsaWitness.ModelIface.Step.Export.UserFaultConfig
public import IsaWitness.ModelIface.Step.Export.InterruptView
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrame
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.Reach
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.SvcCycleSyndrome
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.EntryReturnEnd
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.Top
public import IsaWitness.ModelIface.Step.Export.UserSvcObserver
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleAssembly
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEpilogue
public import IsaWitness.ModelIface.Arch.Export.Vector81
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.Internal.Receipt.Transport
public import IsaWitness.ModelIface.Step.Interface.S3Undef
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Handoff.SvcCallEntry
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Handoff.BtiEntryCtx

open IsaWitness.Release.Export.FormInventory
open IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Step.Export.UserSvcObserver
public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Release IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.User.Entry
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal

namespace IsaWitness.Release.Export.SvcCycle
set_option autoImplicit false

private abbrev svcForm := Form.svc_aarch64_instrs_system_exceptions_runtime_svc

@[expose] def HostExit (pc : BitVec 64) (t : State) : Prop :=
  t.regs.PSTATE.EL ≠ 0#2 ∧ CycleEpilogueReady t ∧
    (((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 → elrAt t.regs = pc + 4#64)


/-- The EL0 regime moves with the configuration at one VA. -/
theorem regime_of_cfgEq [IsaWitness.ModelIface.Step.StepFacts] {s s' : State} {va : BitVec 64}
    {c : Translate.Cfg} (h : Translate.cfgAt s va = some c)
    (e : Translate.cfgAt s' va = Translate.cfgAt s va) :
    Translate.runVal (TranslationRegime EL0) s' = Translate.runVal (TranslationRegime EL0) s := by
  obtain ⟨_, f⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts h
  obtain ⟨_, f'⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts (e.trans h)
  rw [f.regime, f'.regime]

/-- An EL0 entry receipt to EL1/EL2 at an EL20 state: the target level, the EL0 configuration
at every VA, and the memory. -/
theorem keeps_of_receipt [IsaWitness.ModelIface.Step.StepFacts] {el : BitVec 2}
    {rec : ExceptionRecord} {ret : BitVec 64} {off : Int} {s t : State}
    (levels : el = EL1 ∨ el = EL2) (src : Iesb.Receipt Iesb.entrySub el rec ret off s t)
    (user : s.regs.PSTATE.EL = EL0) (a64 : s.regs.PSTATE.nRW = 0#1)
    {va0 : BitVec 64} {c : Translate.Cfg} (hc : Translate.cfgAt s va0 = some c)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) :
    (t.regs.PSTATE.EL = EL1 ∨ t.regs.PSTATE.EL = EL2) ∧
      (∀ va, Translate.cfgAt t va = Translate.cfgAt s va) ∧ t.mem = s.mem := by
  have cfg := fun va => IsaWitness.Std.Leak.AtEL.cfgAt_receipt user a64
    (IsaWitness.Std.Leak.AtEL.Irq.rmeOff_of_cfgAt hc) host levels src va
  obtain ⟨q, d, _, _, _, state, _, _, _, mem, _⟩ := src
  have ht : t.regs.PSTATE.EL = el := by
    rw [state]; simp only [entryPState, apply_ite ProcState.EL, ite_self]
  exact ⟨ht ▸ levels, cfg, mem⟩

section Host

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]

/-- The supervisor call with the receipt's frame and the SVC syndrome (EC `0x15`). -/
theorem hostCallFrame [hU : IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Step.UserSyncEnd.Facts] (imm : BitVec 16) (s : State)
    (ready : CycleExecReady s) (frame : ExecFrame s.regs)
    {va0 : BitVec 64} {c : Translate.Cfg} (hc : Translate.cfgAt s va0 = some c)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) :
    ∃ t, AArch64_CallSupervisor imm s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs._PC.extractLsb' 0 9 = 0#9 ∧ t.regs.gpr = s.regs.gpr ∧
      HostExit s.regs._PC t ∧ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 ∧
      (t.regs.PSTATE.EL = EL1 ∨ t.regs.PSTATE.EL = EL2) ∧
      (∀ va, Translate.cfgAt t va = Translate.cfgAt s va) ∧ t.mem = s.mem := by
  obtain ⟨next, entry, ⟨rec, kind, pa, step⟩, same, routed⟩ :=
    IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Handoff.SvcCallEntry.svc_handoff_with_record imm s ready.1.user
      (IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.ThisInstrA64.thisInstrA64_iff.mpr frame.2) ready.2 ready.1.off.mdscr.1
  have ctx := IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Handoff.BtiEntryCtx.branchTargetEntry_ctx s entry same ready.1.user ready.1.off
    ready.2.1 frame.1.2.1
  have quiet := IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Handoff.BtiEntryCtx.catchQuiet_of_off s entry ready.1.off same
  let el := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have levels : el = EL1 ∨ el = EL2 := by
    unfold el
    rw [undefTarget_eq]
    split
    · exact .inr rfl
    · exact .inl rfl
  have enc : entry.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [same.1, show s.regs.__ThisInstrEnc = .__A64 from frame.2]
    intro h; cases h
  obtain ⟨t, taken⟩ := IsaWitness.Std.Exception.takeException_el0_taken el rec
    (s.regs._PC + 4) 0 entry ctx quiet (by rw [same.1]; exact ready.1.user.el0)
    (by rw [same.1]; exact frame.1.1)
    ⟨.inl (by rw [kind]; simp [EntryReportKind]), fun _ => enc, pa⟩
  have obs := ((IsaWitness.Std.Exception.Iesb.takeException_observed el rec _ _ entry ctx quiet).2
    _ _ taken).2
  obtain ⟨_, _, _, saved, _, ps, _⟩ := id obs
  have ht : t.regs.PSTATE.EL = el := by
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
  have src : Iesb.Receipt Iesb.entrySub el rec (s.regs._PC + 4) 0 s t := by
    simpa only [List.append_nil] using hRT.receipt_transport_nil el rec (s.regs._PC + 4) 0
      levels s entry t ready.1.user.aarch64 same.1 same.2.1 same.2.2.1 obs
  have route : el = EL2 → ∃ u, EL2Enabled () s = .ok true u := by
    intro h
    have he := undefTarget_el2 (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27) h
    rw [IsaWitness.Std.Regime.el2Enabled_run]
    exact ⟨_, by rw [← he]⟩
  have ep : CycleEpilogueReady t := by
    obtain ⟨idle, ss⟩ := (IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEpilogue.cycleEpilogueReady_iff t).1
      (IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleAssembly.entry_epilogue_of_exec ready src levels route)
    exact ⟨idle, fun h => (IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleEpilogue.cycleEndRouting_iff t).1 (ss h)⟩
  have outcome : ExceptionOutcome .svc entry t :=
    ⟨el, rec, _, 0, levels, by rw [kind]; rfl, ht, obs, fun h => by rw [kind] at h; cases h⟩
  have hE := hU.see_same_ready same.1 same.2.1 same.2.2.1 same.2.2.2 ready
  have ec := (svc_cycle_syndrome hE.1.user (same.1 ▸ frame.2) outcome ep).1
  have kept : t.regs.gpr = s.regs.gpr := by
    obtain ⟨_, _, _, _, _, _, _, _, restore, _⟩ := src
    have h := entryKept_of_receipt (el := el) (extra := []) (s := s.regs) (t := t.regs)
      (levels.imp_right Or.inl) rfl (by simpa only [List.append_nil] using restore)
    exact congrArg (fun x => x.2.1) h
  refine ⟨t, by rw [routed, step]; exact taken, IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.VectorBits81.receiptSyncLow src, kept, ⟨?_, ep, ?_⟩, ec,
    keeps_of_receipt levels src ready.1.user.el0 ready.1.user.aarch64 hc host⟩
  · rw [ht]; rcases levels with h | h <;> rw [h] <;> decide
  · intro _
    unfold elrAt
    rw [ht]
    rcases levels with h | h <;> rw [h] at saved ⊢ <;> exact saved

variable [hU : IsaWitness.ModelIface.Step.S3Undef.Facts]
  [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]

open IsaWitness.Forms.Impl in
/-- The trap check and call with the frame. -/
theorem hostBodyFrame (x : Forms.System.Svc.Fields) (s : State) (ready : CycleExecReady s)
    (frame : ExecFrame s.regs) (host : SvcHost s)
    {va0 : BitVec 64} {c : Translate.Cfg} (hc : Translate.cfgAt s va0 = some c)
    (hreg : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) :
    ∃ t, (Forms.System.Svc.program.prog x).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs._PC.extractLsb' 0 9 = 0#9 ∧ t.regs.gpr = s.regs.gpr ∧
      HostExit s.regs._PC t ∧ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 ∧
      (t.regs.PSTATE.EL = EL1 ∨ t.regs.PSTATE.EL = EL2) ∧
      (∀ va, Translate.cfgAt t va = Translate.cfgAt s va) ∧ t.mem = s.mem := by
  obtain ⟨v, check, same⟩ := Decode.hostSvcCheck x.imm16 s ready.1.user host.1 host.2
  have hv := hU.see_same_ready same.1 same.2.1 same.2.2.1 same.2.2.2 ready
  have ev : ∀ va, Translate.cfgAt v va = Translate.cfgAt s va :=
    fun va => hU.see_same_cfgAt va same.1
  obtain ⟨t, call, low, kept, post, ec, lv, cf, mm⟩ := hostCallFrame x.imm16 v hv (same.1 ▸ frame)
    ((ev va0).trans hc) ((regime_of_cfgEq hc (ev va0)).trans hreg)
  refine ⟨t, ?_, low, by rw [same.1] at kept; exact kept,
    by rw [same.1] at post; exact post, ec, lv,
    fun va => (cf va).trans (ev va),
    mm.trans same.2.1⟩
  change (AArch64_CheckForSVCTrap x.imm16 >>= fun _ =>
    AArch64_CallSupervisor x.imm16 >>= fun _ => pure ()) s = _
  simp only [bind, EStateM.bind, check, call]

open IsaWitness.Forms.Impl in
/-- The SVC form's program from an executing state `s`
with `PSTATE.BTYPE = 0` (so no BTI fault) ends in an SVC exception entry (EC `0x15`) to EL1/EL2
that keeps `s`'s EL0 configuration and memory. -/
theorem hostProgramFrame {real : Type} [SailReal real] {s x : State}
    (h : ExecW x s) (host : SvcHost s) (hbt : s.regs.PSTATE.BTYPE = 0#2)
    (cs : Case Forms.System.Svc.Fields) (hc : cs ∈ Forms.System.Svc.data.cases)
    (fields : Forms.System.Svc.Fields)
    {va0 : BitVec 64} {c : Translate.Cfg} (hcs : Translate.cfgAt s va0 = some c)
    (hreg : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) :
    ∃ t, (cs.prog real fields).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs._PC.extractLsb' 0 9 = 0#9 ∧ t.regs.gpr = s.regs.gpr ∧
      HostExit s.regs._PC t ∧ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 ∧
      (t.regs.PSTATE.EL = EL1 ∨ t.regs.PSTATE.EL = EL2) ∧
      (∀ va, Translate.cfgAt t va = Translate.cfgAt s va) ∧ t.mem = s.mem := by
  let v := {s with regs := Register.SEE.set Forms.System.Svc.form.seeIndex s.regs}
  have ready : CycleExecReady v := hU.see_ready _ h.1
  have frame : ExecFrame v.regs := h.2.1
  have ev : ∀ va, Translate.cfgAt v va = Translate.cfgAt s va := fun va => hU.see_cfgAt s _ va
  have hcv : Translate.cfgAt v va0 = some c := (ev va0).trans hcs
  have hrv := (regime_of_cfgEq hcs (ev va0)).trans hreg
  have lift : ∀ t, (t.regs._PC.extractLsb' 0 9 = 0#9 ∧ t.regs.gpr = s.regs.gpr ∧
      HostExit s.regs._PC t ∧ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 ∧
      (t.regs.PSTATE.EL = EL1 ∨ t.regs.PSTATE.EL = EL2) ∧
      (∀ va, Translate.cfgAt t va = Translate.cfgAt v va) ∧ t.mem = v.mem) →
      (t.regs._PC.extractLsb' 0 9 = 0#9 ∧ t.regs.gpr = s.regs.gpr ∧
      HostExit s.regs._PC t ∧ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 ∧
      (t.regs.PSTATE.EL = EL1 ∨ t.regs.PSTATE.EL = EL2) ∧
      (∀ va, Translate.cfgAt t va = Translate.cfgAt s va) ∧ t.mem = s.mem) :=
    fun t ⟨lo, gp, p, e, l, cf, m⟩ => ⟨lo, gp, p, e, l, fun va => (cf va).trans (ev va), m⟩
  have nb : btiFault v = false := by
    have hb : v.regs.PSTATE.BTYPE = 0#2 := hbt
    simp [btiFault, hb]
  have body := hostBodyFrame fields v ready frame host hcv hrv
  change cs ∈ [_, _] at hc
  rcases List.mem_cons.mp hc with rfl | rest
  · obtain ⟨t, run, rest⟩ := body
    exact ⟨t, run, lift t rest⟩
  have eq := List.mem_singleton.mp rest
  subst cs
  change ∃ t, (if btiFault v then AArch64_BranchTargetException (pcBits v) >>=
      fun _ => (Forms.System.Svc.program.prog fields).run
    else (Forms.System.Svc.program.prog fields).run) v =
        .error (.User (.Error_ExceptionTaken ())) t ∧ _
  rw [nb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨t, run, rest⟩ := body
  exact ⟨t, run, lift t rest⟩


end Host

section Cycle

/-- The reach phase (prefix, fetch, decode prefix) keeps `PSTATE.BTYPE`. -/
theorem reachExec_btype [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    {canon inv : InventoryWitnesses} {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hCL : ArchFacts.CfgAtControlLocal) (hS4 : s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s f x dr w) :
    x.regs.PSTATE.BTYPE = s.regs.PSTATE.BTYPE := by
  obtain ⟨z, rf, fetch, mid⟩ := reach
  have F : IsaWitness.ModelIface.Arch.S3Fetch.Facts := inferInstance
  have E : IsaWitness.ModelIface.Step.S3ExecChain.Facts := inferInstance
  obtain ⟨regsF, cf, _, regs4, _⟩ :=
    IsaWitness.Std.Cycle.Proof.S3V2.fetchInstr_ok_facts_v2 hCL F.singleAlt hS4 H rf fetch
  obtain ⟨y, step, _, _, _, _, _, rest⟩ := E.userMid_step f .__A64 w cf
  have eq := (EStateM.Result.ok.inj (step.symm.trans mid)).2
  subst y
  have stable (l : Loc) (hd : ∀ k ∈ IsaWitness.ModelIface.Step.S3ExecChain.userMidFp,
      LocAlg.overlap l k = false) : l.copy x.regs f.regs = f.regs := by
    have comm := LocAlg.copy_restore_comm hd x.regs f.regs x.regs
    rw [rest, LocAlg.copy_self] at comm
    exact comm.trans rest
  have he := congrArg (fun r : Regs => r.PSTATE.BTYPE) (stable (.pstate .BTYPE) (by decide))
  simp only [Loc.copy, PField.set, PField.get] at he
  have midEq : f.regs.PSTATE.BTYPE = z.regs.PSTATE.BTYPE := by rw [regsF]; rfl
  exact he.trans (midEq.trans (by rw [regs4]; rfl))

private theorem sync_after_end {p : BitVec 64} (low : p.extractLsb' 0 9 = 0#9)
    (b : Bool) : (if b then p else p + 4#64).extractLsb' 7 2 = 0#2 := by
  have h := congrArg BitVec.toNat low
  cases b <;> apply BitVec.eq_of_toNat_eq <;>
    simp [Nat.shiftRight_eq_div_pow] at h ⊢ <;> omega

/-- The SVC entry and its cycle bookkeeping preserve all projected GPRs and
select the synchronous vector. The fetch may update the descriptor. -/
theorem svcCycle_af
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Step.UserSvc.Facts] [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} [facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory]
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : ArchFacts.CfgAtControlLocal) (hS4 : s4_fetchInstr_stmt)
    (H : S3HypFullG fullInventory inv s c acc) (cfg : CfgScope s)
    (scope : S3RunScope real @LandScopeQ357S inv s)
    (host : SvcHost s) (hw : Boundary.cycleSvcWord s ≠ none) (hbt : s.regs.PSTATE.BTYPE = 0#2)
    (hreg : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) :
    ∃ v, (__TopLevel (real := real) () : SailM Unit) s = .ok () v ∧
      (v.regs.PSTATE.EL = EL1 ∨ v.regs.PSTATE.EL = EL2) ∧
      v.regs._PC.extractLsb' 7 2 = 0#2 ∧ (projRegs v).gpr = (projRegs s).gpr ∧
      ((Boundary.entryEsr v).toNat >>> 26) % 64 = 21 ∧ (projRegs v).pc - 4#64 = (projRegs s).pc ∧
      (∀ va, Translate.cfgAt v va = Translate.cfgAt s va) ∧
      (∃ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
          s.regs._PC).alts, v.mem = Translate.applyUpdate c.ee s.mem alt.update) := by
  obtain ⟨req, p, u, draw, pending⟩ :
      ∃ req p u, cycleDraws s = .ok req p ∧ TakePendingInterrupts req p = .ok false u := by
    unfold Boundary.cycleSvcWord at hw
    cases h : Exception.SvcDecode.cycleA64Word s with
    | none => rw [h] at hw; exact (hw rfl).elim
    | some w => exact pendingFalse h
  obtain ⟨s2, drawn, s3, b, reset, pre, addr⟩ :=
    facts.s3_partPrefix inv s c acc H req p u draw pending
  have reach : ReachFetch s b drawn := ⟨req, p, u, s2, s3, draw, pending, reset, pre, addr⟩
  obtain ⟨fetch, _⟩ := facts.s3_partFetch inv s c acc H b drawn reach
  rcases fetch with ⟨alt, member, pa, a, g, k, f, _, out, fetched, _⟩ | ⟨_, _, _, bad, _⟩
  case inr =>
    exact (hw (cycleSvcWord_fetch_error H.ready.aarch64 H.hnoReset reach bad)).elim
  let w := altWord s c alt pa
  obtain ⟨d, cl⟩ := classify_of_word inv w (H.classified alt member pa a g k out)
    (H.witnessed alt member pa a g k out)
  obtain ⟨x, mid⟩ := facts.s3_partMid inv s c acc H b drawn w f reach fetched
  have atX : ReachExec s f x drawn w := ⟨b, reach, fetched, mid⟩
  obtain ⟨ready, halt, _⟩ := facts.s3_partReadyExec inv s c acc H f x drawn w d atX cl
  obtain ⟨cs, mem, ctx, decode⟩ := s3_decodeExecute_of_classify real inv w d cl x ready halt
  have form : ExecForm real inv w x x d cs := ⟨mem, ctx, .inl ⟨cl, rfl⟩⟩
  have svc := svcWord_of_reachExec H.ready.aarch64 H.hnoReset hw atX
  have user := (facts.reachExec_execInv H atX).1.1
  have hostX := svcHost_of_reachExec hCL hS4 host H atX
  have FH : IsaWitness.Std.SveV1.FetchHyp s c acc :=
    ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep, H.hnoReset, H.hnoIllegal, H.syncCfg,
      H.nonSecure, H.hdataBacked⟩
  have hIn : Translate.InScope s s.regs._PC acc c := by cases H.tr <;> assumption
  have dX : ∀ l ∈ ArchFacts.translationControlLocs,
      ∀ y ∈ IsaWitness.Std.Cycle.InstrFrame.prefixFp ++
        IsaWitness.Std.Cycle.InstrFrame.fetchFp ++ IsaWitness.ModelIface.Step.S3ExecChain.userMidFp,
      y.overlaps l = false := by decide +kernel
  have agX : Agree ArchFacts.translationControlLocs s.regs x.regs :=
    IsaWitness.Std.Cycle.InstrFrame.reachExec_agree dX hS4 FH atX
  have cfgX : ∀ va, Translate.cfgAt x va = Translate.cfgAt s va := fun va => hCL s x va agX
  have hcx : Translate.cfgAt x s.regs._PC = some c := (cfgX _).trans hIn.cfg
  have hrx := (regime_of_cfgEq hIn.cfg (cfgX _)).trans hreg
  obtain ⟨altF, inAF, memX⟩ :
      ∃ altF ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts, x.mem = Translate.applyUpdate c.ee s.mem altF.update := by
    obtain ⟨_, hCF, _, _, _, _, _, altF, inAF, _, _, _, _, _, hmF, _⟩ :=
      IsaWitness.Std.SveV1.fetchInstrOk IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt hS4 FH
        reach fetched
    obtain ⟨sX', hmid', _, hmX, _⟩ :=
      IsaWitness.ModelIface.Step.S3ExecChain.Facts.userMid_step f .__A64 w hCF
    have e : sX' = x := (EStateM.Result.ok.inj (hmid'.symm.trans mid)).2
    subst e
    exact ⟨altF, inAF, hmX.trans hmF⟩
  have bx : x.regs.PSTATE.BTYPE = 0#2 := (reachExec_btype hCL hS4 H atX).trans hbt
  obtain ⟨z, run, low, gp, ⟨ne, ep, pc⟩, ecZ, levZ, cfZ, memZ⟩ :
      ∃ t, (cs.prog real d.fields).run x =
      .error (.User (.Error_ExceptionTaken ())) t ∧ t.regs._PC.extractLsb' 0 9 = 0#9 ∧
      t.regs.gpr = x.regs.gpr ∧ HostExit x.regs._PC t ∧
      ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 ∧
      (t.regs.PSTATE.EL = EL1 ∨ t.regs.PSTATE.EL = EL2) ∧
      (∀ va, Translate.cfgAt t va = Translate.cfgAt x va) ∧ t.mem = x.mem := by
    have eq : fullInstance.data svcForm = some Forms.System.Svc.data := rfl
    have can : fullInventory svcForm =
        some (fullInstance.valid svcForm Forms.System.Svc.data eq).toWitness := by
      unfold fullInventory IsaWitness.Forms.Api.Instance.inventory
      split
      · rename_i d' hd
        cases Option.some.inj (hd.symm.trans eq)
        rfl
      · rename_i hd
        rw [eq] at hd
        cases hd
    obtain ⟨hf, he⟩ := decoded_svc can H.invCanon svc cl
    clear cl form decode
    obtain ⟨f', W, hi, x'⟩ := d
    dsimp only at hf he cs mem ⊢
    subst hf
    obtain rfl := eq_of_heq he
    exact hostProgramFrame (real := real) user hostX bx cs mem x' hcx hrx
  obtain ⟨v, _, _, finish, _⟩ := s3_partTaken_bound_finalV2 real inv s c acc H cfg
    f x x drawn w d cs atX form (scope f x x drawn w d cs atX form) z run ne
  have de := (decode (by
    intro e y he
    rw [run] at he
    cases he
    rfl)).trans run
  have top : (__TopLevel (real := real) () : SailM Unit) s = .ok () v := by
    refine topLevel_of_body real s H.ready.cfg.debugOff draw pending reset
      (userBody_err real pre ?_ (execHandler_taken drawn z) finish.1)
    dsimp only [w] at mid de
    simp only [bind, EStateM.bind, addr, fetched, mid, de]
  obtain ⟨eq, _, hel, esr⟩ := entryEnd_regs finish ep ne
  have dZ : ∀ l ∈ ArchFacts.translationControlLocs,
      ∀ y ∈ IsaWitness.ModelIface.Step.UserEndFrame.userEndFp,
      y.overlaps l = false := by decide +kernel
  have agZ : Agree ArchFacts.translationControlLocs z.regs v.regs :=
    IsaWitness.Std.Cycle.InstrFrame.agree_of_singletons fun l hl =>
      IsaWitness.ModelIface.Step.UserEndFrame.Facts.userEnd_agree z v ep.1 (fun hs => by
        have hr := ep.2 hs
        exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
          hr.2.2.2.2.2.2⟩)
        finish.1 l (dZ l hl)
  refine ⟨v, top, by rw [hel]; exact levZ,
    by rw [finish.2.1.pcAdvance]; exact sync_after_end low _, ?_, by rw [esr]; exact ecZ, ?_,
    fun va => (hCL z v va agZ).trans ((cfZ va).trans (cfgX va)),
    ⟨altF, inAF, finish.2.1.memPreserved.trans (memZ.trans memX)⟩⟩
  · rw [eq, ← projRegs_of_reachExec hCL hS4 H atX]
    funext i
    exact congrArg (fun r : Vector (BitVec 64) 31 => r[i]) gp
  have pz : (projRegs z).pc = elrAt z.regs := by simp [projRegs, ne]
  have px : (projRegs x).pc = x.regs._PC := by simp [projRegs, user.1.1.user.el0]
  rw [eq, pz, pc ecZ, ← px, projRegs_of_reachExec hCL hS4 H atX, BitVec.add_sub_cancel]


end Cycle
end IsaWitness.Release.Export.SvcCycle
end
