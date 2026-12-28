/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.SpAlign
public import IsaWitness.Release.SvcOnly.Read
public import IsaWitness.Release.Export.GuardActual
public import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public section
open IsaWitness.Release.Export.Faults (DirectEntryProjection ErrorCallQ FaultCase availableEL2 simpleKinds)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls)
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.ModelIface.Step.Export.UserFp
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects IsaWitness.Release.Export.Proof.Faults
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry

open IsaWitness.ModelIface.Step.S3CallSub
open IsaWitness.Std.Translate.Proof
open IsaWitness.Release.Export.Faults
open IsaWitness.Release.Instruction.Lanes IsaWitness.Release.Instruction.Syndrome
namespace IsaWitness.Release.Export.SvcOnly
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

theorem entry_nonSvc (s : State) (el : BitVec 2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int)
    (ns : rec.exceptype ≠ .Exception_SupervisorCall)
    (ni : rec.exceptype ≠ .Exception_IRQ) (nf : rec.exceptype ≠ .Exception_FIQ)
    (ready : CycleExecReady s) (frame : ExecFrame s.regs)
    (cuts : (el = EL1 ∨ el = EL2 ∨ el = EL3) ∧ haveEL s.regs el = true ∧
      (el = EL2 → SimdAccess.el2At s.regs = true) ∧ EntryLivenessKindExt rec.exceptype ∧
      rec.pavalid = false) :
    ∃ t, AArch64_TakeException el rec ret off s =
      .error (.User (.Error_ExceptionTaken ())) t ∧
      NonSvcExit t := by
  have user := ready.1.user
  have sync := frame.1
  obtain ⟨he, avail, enabled, kind, pa⟩ := cuts
  have nz : el ≠ EL0 := by rcases he with rfl | rfl | rfl <;> decide
  have same : Drive.Same s s := ⟨rfl, rfl, rfl, rfl⟩
  have route := fun h => routed ready (enabled h)
  have ctx := Decode.exceptionEntry_ctx_of_available s s same user
    (S4Proofs.HaltedOff.haltedAt_of_off ready.1.off) ready.2.1 sync.2.1 el nz avail (fun h => by
      obtain ⟨u, hu⟩ := route h
      exact (EStateM.Result.ok.inj ((IsaWitness.Std.Regime.el2Enabled_run s).symm.trans hu)).1)
  have quiet := IsaWitness.ModelIface.Arch.S3El3Traps.catchQuiet_of_off s s ready.1.off same
  have enc : s.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [show s.regs.__ThisInstrEnc = .__A64 from frame.2]
    intro eq; cases eq
  have taken : ∃ t, AArch64_TakeException el rec ret off s =
      .error (.User (.Error_ExceptionTaken ())) t := by
    rcases kind with hk | hk
    · exact IsaWitness.Std.Exception.takeException_el0_taken
        el rec ret off s ctx quiet user.el0 sync.1 ⟨hk, fun _ => enc, pa⟩
    · exact IsaWitness.ModelIface.Arch.S3El3Traps.takeException_el0_taken_sveSme
        el rec ret off s ctx quiet user.el0 sync.1 enc hk pa
  obtain ⟨t, run⟩ := taken
  have receipt := ((IsaWitness.Std.Exception.Iesb.takeException_observed
    el rec ret off s ctx quiet).2 _ _ run).2
  refine ⟨t, run, fun _ => ⟨?_, ?_⟩⟩
  · obtain ⟨idle, step⟩ := (cycleEpilogueReady_iff t).1
      (entry_epilogue_of_exec_at ready receipt he route)
    exact ⟨idle, fun hss => (cycleEndRouting_iff t).1 (step hss)⟩
  have ht : t.regs.PSTATE.EL = el := by
    obtain ⟨_, _, _, _, _, ps, _⟩ := receipt
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
  exact esr_ne_svc_of_receipt he ns ni nf ht receipt

theorem guard_nonSvc {s mid : State} (ready : CycleExecReady s)
    (frame : ExecFrame s.regs) (same : Drive.Same s mid)
    {el : BitVec 2} {rec : ExceptionRecord}
    (target : el = EL1 ∨ (el = EL2 ∧ SimdAccess.el2At s.regs = true) ∨ el = EL3)
    (kind : EntryLivenessKind rec.exceptype)
    (ns : rec.exceptype ≠ .Exception_SupervisorCall)
    (ni : rec.exceptype ≠ .Exception_IRQ) (nf : rec.exceptype ≠ .Exception_FIQ) (pa : rec.pavalid = false) :
    ∃ t, AArch64_TakeException el rec s.regs._PC 0 mid =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      NonSvcExit t := by
  have phase : CycleExecReady mid :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.see_same_ready
      same.1 same.2.1 same.2.2.1 same.2.2.2 ready
  exact entry_nonSvc mid el rec s.regs._PC 0 ns ni nf phase (same.1 ▸ frame) (by
    rw [same.1]
    rcases target with rfl | ⟨rfl, en⟩ | rfl
    · exact ⟨.inl rfl, rfl, fun h => absurd h (by decide), .inl kind, pa⟩
    · exact ⟨.inr (.inl rfl), availableEL2 en, fun _ => en, .inl kind, pa⟩
    · exact ⟨.inr (.inr rfl), ready.2.2.1, fun h => absurd h (by decide), .inl kind, pa⟩)

private theorem system_nonSvc {s : State} (ready : CycleExecReady s) (frame : ExecFrame s.regs)
    (el : BitVec 2) (ec : Int) (scope : PartTakenQ s (.exc (.systemAccessTrap el ec))) :
    ∃ t, (Call.exc (.systemAccessTrap el ec)).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      NonSvcExit t := by
  have facts : (ec = 0 ∨ ec = 7 ∨ ec = 24) ∧
      (el = EL1 ∨ (el = EL2 ∧ SimdAccess.el2At s.regs = true) ∨ el = EL3) := by
    rcases scope with ⟨kind, one | two⟩ | (bad | ⟨three, seven, _⟩)
    · exact ⟨kind, .inl one⟩
    · exact ⟨kind, .inr (.inl two)⟩
    · cases bad
    · exact ⟨.inr (.inl seven), .inr (.inr three)⟩
  have nz : el ≠ EL0 := by rcases facts.2 with rfl | ⟨rfl, _⟩ | rfl <;> decide
  have avail : haveEL s.regs el = true := by
    rcases facts.2 with rfl | ⟨rfl, en⟩ | rfl
    · rfl
    · exact availableEL2 en
    · exact ready.2.2.1
  have user := ready.1.user
  obtain ⟨next, mid, ⟨rec, k, pa, step⟩, same, run⟩ :=
    sysTrap0724_handoff el ec s user.el0 nz avail user.aarch64 user.aa64el0 facts.1
  have kind : EntryLivenessKind rec.exceptype := by
    rcases k with k | k | k <;> rw [k, IsaWitness.Std.Exception.entryLivenessKind_iff] <;> simp
  obtain ⟨t, taken, exit⟩ := guard_nonSvc ready frame same facts.2 kind
    (by rcases k with k | k | k <;> rw [k] <;> intro h <;> cases h)
    (by rcases k with k | k | k <;> rw [k] <;> intro h <;> cases h)
    (by rcases k with k | k | k <;> rw [k] <;> intro h <;> cases h) pa
  exact ⟨t, run.trans (by rw [step]; exact taken), exit⟩

private theorem fp_nonSvc (s : State) (target : BitVec 2) (ready : CycleExecReady s)
    (frame : ExecFrame s.regs) (premise : PartTakenQ s (.exc (.fpAccessTrap target))) :
    ∃ t, (Call.exc (.fpAccessTrap target)).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      NonSvcExit t := by
    have usr := ready.1.user
    obtain ⟨next, mid, ⟨rec, el, route, pa, step⟩, same, run⟩ :=
      fpTrap_handoff target s usr.noAArch32Above usr.aa64el0 usr.aarch64
    have lvl : el = EL1 ∨ (el = EL2 ∧ SimdAccess.el2At s.regs = true) ∨ el = EL3 := by
      rcases route with ⟨rfl, en, _⟩ | ⟨rfl, _⟩
      · exact .inr (.inl ⟨rfl, en⟩)
      rcases premise with (one | two) | (⟨three, _⟩ | bad)
      · exact .inl one
      · exact .inr (.inl two)
      · exact .inr (.inr three)
      · cases bad
    have kind : EntryLivenessKind rec.exceptype := by
      rcases route with ⟨_, _, k⟩ | ⟨_, k⟩ <;>
        rw [k, IsaWitness.Std.Exception.entryLivenessKind_iff] <;> simp
    obtain ⟨t, taken, exit⟩ := guard_nonSvc ready frame same lvl kind
      (by rcases route with ⟨_, _, k⟩ | ⟨_, k⟩ <;> rw [k] <;> intro h <;> cases h)
      (by rcases route with ⟨_, _, k⟩ | ⟨_, k⟩ <;> rw [k] <;> intro h <;> cases h)
      (by rcases route with ⟨_, _, k⟩ | ⟨_, k⟩ <;> rw [k] <;> intro h <;> cases h) pa
    exact ⟨t, run.trans (by rw [step]; exact taken), exit⟩

theorem guards_nonSvcCalls {W : Footprint} {x : State} :
    NonSvcCalls W [.fpAccessTrap, .systemAccessTrap, .softwareBreakpoint, .alignmentAbort] x := by
  intro α a s hk hi ha
  have scope := ha.scope
  have ready := hi.1.1.1
  have frame := hi.1.1.2.1
  cases a with
  | exc e =>
    cases e with
    | fpAccessTrap el =>
      obtain ⟨t, run, h⟩ := fp_nonSvc s el ready frame scope
      exact ⟨fun _ => runOK2_of_taken_nonSvc run h, fun _ => runOK2_of_taken_nonSvc run h⟩
    | systemAccessTrap el ec =>
      obtain ⟨t, run, h⟩ := system_nonSvc ready frame el ec scope
      exact ⟨fun _ => runOK2_of_taken_nonSvc run h, fun _ => runOK2_of_taken_nonSvc run h⟩
    | softwareBreakpoint imm =>
      have user := ready.1.user
      have hand := swBrk_handoff imm s user.el0 user.noAArch32Above user.aa64el0
      let el := if SimdAccess.el2At s.regs && (SimdAccess.hcrTge s.regs ||
        (_get_MDCR_EL2_Type_TDE (Register.MDCR_EL2.get s.regs) == 1#1)) then EL2 else EL1
      have he : el = 1#2 ∨ el = 2#2 ∧ SimdAccess.el2At s.regs = true := by
        unfold el
        split
        · rename_i h; exact .inr ⟨rfl, (Bool.and_eq_true_iff.mp h).1⟩
        · exact .inl rfl
      obtain ⟨t, run, h⟩ := routed_nonSvc ready frame he (kind := .Exception_SoftwareBreakpoint)
        (by simp [EntryReportKind]) (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) hand
      exact ⟨fun _ => runOK2_of_taken_nonSvc run h, fun _ => runOK2_of_taken_nonSvc run h⟩
    | alignmentAbort va acc =>
      have q : PartTakenQ s (.exc (.alignmentAbort va acc)) := scope
      rcases q with ⟨ls, data⟩ | (bad | bad)
      · obtain ⟨t, run, term⟩ := alignmentAbort_taken_with_terminal acc va ls
          (read_terminal hi.1.1 data s rfl)
        change (Exc.alignmentAbort va acc).run s = _ at run
        have h := readTerminal_nonSvc term
        exact ⟨fun _ => runOK2_of_taken_nonSvc run h, fun _ => runOK2_of_taken_nonSvc run h⟩
      · cases bad
      · cases bad
    | _ => simp [Call.kind, Exc.kind] at hk
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | _ => simp [Call.kind] at hk

end IsaWitness.Release.Export.SvcOnly
