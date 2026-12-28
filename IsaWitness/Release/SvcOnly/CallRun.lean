/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.Statement
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
public import IsaWitness.ModelIface.Step.Export.UserSyncEnd
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.EntryEndRegs
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.OtherCycleSyndrome
public import IsaWitness.Cycle.Export.UserFormGap
public import IsaWitness.Release.Export.ErrorCallScope
/-! Shared program-level reduction for `SyncEntry.taken`: if every call kind in a form's
declared call list preserves `ExecInvW` on normal returns and enters with `NonSvcExit` on
`Error_ExceptionTaken`, then the cycle cannot end with exception class 21. -/


@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.InstructionFacts IsaWitness.Release.Export.Faults
open IsaWitness.Cycle.Proof.User.Effects

set_option autoImplicit false
set_option maxRecDepth 8192

namespace IsaWitness.Release.Export.SvcOnly

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

/-- Postcondition on a synchronous exception entry state before `userEnd`:
epilogue-ready, and ESR.EC is not 21. -/
def NonSvcExit (t : State) : Prop :=
  t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ ((Boundary.entryEsr t).toNat >>> 26) % 64 ≠ 21

/-- Any `ReceiptMem` for an exception type other than SVC, IRQ, or FIQ has ESR.EC ≠ 21. -/
theorem esr_ne_svc_of_receiptMem {M : State → State → Prop} {sub : Exception.SubFootprints}
    {s t : State} {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    (level : el = 1#2 ∨ el = 2#2 ∨ el = 3#2)
    (ns : rec.exceptype ≠ .Exception_SupervisorCall)
    (ni : rec.exceptype ≠ .Exception_IRQ)
    (nf : rec.exceptype ≠ .Exception_FIQ)
    (ht : t.regs.PSTATE.EL = el)
    (hr : ReceiptMem M sub el rec ret off s t) :
    ((Boundary.entryEsr t).toNat >>> 26) % 64 ≠ 21 := by
  obtain ⟨q, _, reads, _, _, _, _, esr, _, _⟩ := hr
  have rep : reports rec = true := by
    unfold reports
    generalize rec.exceptype = e at ni nf ⊢
    cases e <;> first | rfl | exact absurd rfl ni | exact absurd rfl nf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, query, _⟩ := reads
  obtain ⟨_, ok, _⟩ := query rep
  have bounds : 0 ≤ q.ec ∧ q.ec < 64 ∧ q.ec ≠ 21 := by
    unfold entryExc at ok
    split at ok
    · exact non_svc_ec (e := .Exception_DataAbort)
        (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) ok
    · exact non_svc_ec ns ni nf ok
  have bank : Boundary.entryEsr t = t.regs.bank_BitVec_64 (esrOf el) := by
    unfold Boundary.entryEsr
    rw [ht]
    rcases level with rfl | rfl | rfl <;> rfl
  rw [bank, esr rep, esrValue_class, BitVec.toNat_ofInt]
  omega

/-- Any `Iesb.Receipt` for an exception type other than SVC, IRQ, or FIQ has ESR.EC ≠ 21. -/
theorem esr_ne_svc_of_receipt {sub : Exception.SubFootprints}
    {s t : State} {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    (level : el = 1#2 ∨ el = 2#2 ∨ el = 3#2)
    (ns : rec.exceptype ≠ .Exception_SupervisorCall)
    (ni : rec.exceptype ≠ .Exception_IRQ)
    (nf : rec.exceptype ≠ .Exception_FIQ)
    (ht : t.regs.PSTATE.EL = el)
    (hr : Exception.Iesb.Receipt sub el rec ret off s t) :
    ((Boundary.entryEsr t).toNat >>> 26) % 64 ≠ 21 := by
  obtain ⟨q, d, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hr
  exact esr_ne_svc_of_receiptMem (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags)
    level ns ni nf ht ⟨q, d, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩

/-- Transport `NonSvcExit` across `SyncEnd`. -/
theorem syncEnd_nonSvc {tE t : State} (hend : SyncEnd tE t) (h : NonSvcExit tE)
    (nz : t.regs.PSTATE.EL ≠ 0#2) : ((Boundary.entryEsr t).toNat >>> 26) % 64 ≠ 21 := by
  have ne : tE.regs.PSTATE.EL ≠ 0#2 := fun h0 => nz (hend.2.1.elPreserved.trans h0)
  obtain ⟨ep, nec⟩ := h ne
  rw [syncEnd_keeps_entryEsr hend ep ne]
  exact nec

/-- Helper to build `RunOK2` for a call that always raises `Error_ExceptionTaken ()`. -/
theorem runOK2_of_taken_nonSvc {Is Iw : State → Prop} {α : Type} {m : SailM α} {u t : State}
    (hrun : m u = .error (.User (.Error_ExceptionTaken ())) t)
    (h : NonSvcExit t) : RunOK2 Is Iw NonSvcExit (m u) := by
  rw [hrun]
  exact ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using h⟩

/-- Helper to weaken the strong normal invariant `ExecInvW` to `ExecW` on terminal calls. -/
theorem runOK2_execInvW_to_execW {W : Footprint} {sX : State} {α : Type}
    {r : EStateM.Result (Sail.Error exception) State α}
    (h : RunOK2 (ExecInvW W sX) (ExecW sX) NonSvcExit r) :
    RunOK2 (ExecW sX) (ExecW sX) NonSvcExit r := by
  cases r with
  | ok _ _ => exact h.1.1
  | error e _ => cases e <;> exact h

/-- Per-call obligation matching `S3V2Top.Leaves.prog_runOK_execInvTS_sets`. -/
def NonSvcCalls (W : Footprint) (ks : List CallKind) (sX : State) : Prop :=
  ∀ {α : Type} (c : Call α) u, c.kind ∈ ks → ExecInvW W sX u → ErrorCallQ u c →
    (¬ PartTakenTerm c → RunOK2 (ExecInvW W sX) (ExecW sX) NonSvcExit ((c.run : SailM α) u)) ∧
    (PartTakenTerm c → RunOK2 (ExecW sX) (ExecW sX) NonSvcExit ((c.run : SailM α) u))

theorem nonSvcCalls_of_mono {W : Footprint} {ks1 ks2 : List CallKind} {sX : State}
    (hsub : ∀ k ∈ ks1, k ∈ ks2) (h : NonSvcCalls W ks2 sX) :
    NonSvcCalls W ks1 sX :=
  fun c u hk => h c u (hsub _ hk)

private theorem raise_nonSvc {W : Footprint} {sX u : State} {e : exception}
    (hrk : RaiseKind.of e ∈ ([.undefined, .see, .exceptionTaken, .unpredictable] : List RaiseKind))
    (hu : ExecInvW W sX u) :
    RunOK2 (ExecInvW W sX) (ExecW sX) NonSvcExit
      (.error (.User e) u : EStateM.Result (Sail.Error exception) State Unit) := by
  have hall : AllowedExc e := by
    cases e <;> simp [RaiseKind.of, AllowedExc, IsSEE, IsUNDEFINED, IsUNPREDICTABLE,
      IsExceptionTaken] at hrk ⊢
  refine ⟨hall, ?_⟩
  split
  · intro nz
    exact absurd hu.1.1.1.1.user.el0 nz
  · exact hu.1.1

/-- If every call kind of `d` satisfies `NonSvcCalls`, then `SyncEntry.taken` on `d`
cannot enter with exception class 21. -/
theorem taken_ne_svc_of_nonSvcCalls {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {sF sX sExec tE : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (H : S3HypFullG fullInventory inv s c acc)
    (scope : S3RunScope real @LandScopeQ357S inv s)
    (reach : ReachExec s sF sX drawn w)
    (form : ExecForm real inv w sX sExec d cs)
    (hrun : (cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) tE)
    (hend : SyncEnd tE t) (nz : t.regs.PSTATE.EL ≠ 0#2)
    (hCalls : NonSvcCalls (censusWritesFp d.witness) d.witness.effects.calls sX) :
    ((Boundary.entryEsr t).toNat >>> 26) % 64 ≠ 21 := by
  have hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have hL : IsaWitness.Cycle.Proof.S3V2Top.Leaves := inferInstance
  have hc2 := hF.census_enc_v2 inv s c acc H d.form d.witness d.inInv
  have hInit : ExecInvW (censusWritesFp d.witness) sX sExec := (formGapCtx H reach form).2.1
  have hArgs : (cs.prog real d.fields).CallArgs @ErrorCallQ (fun _ => True) :=
    Prog.CallArgs.and (scope sF sX sExec drawn w d cs reach form)
      (hc2.2.2.2.1 real cs form.1 d.fields)
  have hRunOK : RunOK (ExecW sX) NonSvcExit ((cs.prog real d.fields).run sExec) :=
    hL.prog_runOK_execInvTS_sets sX (censusWritesFp d.witness) hc2.1.2.2.2.1
      (fun a u hk hi hq hnt => (hCalls a u hk hi hq).1 hnt)
      (fun a u hk hi hq ht => (hCalls a u hk hi hq).2 ht)
      (fun e u hrk hi => raise_nonSvc hrk hi)
      (cs.prog real d.fields)
      (hc2.2.1 real cs form.1 d.fields)
      (hc2.1.1 real cs form.1 d.fields)
      (d.witness.effects.calls_ok cs form.1 real d.fields)
      (hc2.2.2.1 real cs form.1 d.fields)
      (hF.drawsSafe_s3_free inv s c acc H d.form d.witness d.inInv real cs form.1 d.fields)
      (hF.framesOk_s3_free inv s c acc H d.form d.witness d.inInv real cs form.1 d.fields)
      hArgs sExec hInit
  rw [hrun] at hRunOK
  have hExit : NonSvcExit tE := by
    simpa [RunOK, IsExceptionTaken] using hRunOK.2
  exact syncEnd_nonSvc hend hExit nz


end IsaWitness.Release.Export.SvcOnly
