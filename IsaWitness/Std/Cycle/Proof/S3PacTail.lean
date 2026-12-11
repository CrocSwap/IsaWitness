/-
af2 (pipeline lane). Keyed PAC leaves, part 1 (S3PacKeyed is the doc hub): small run lemmas, the RC-only write
(`execInvW_of_rcOnly`), the EL2-trap / PAC-failure entries, the common keyed tail `keyedTail` and the generic
keyed-leaf lemma `runOK2_of_keyedPrefix`, the key / body definitions.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3PacEl3
public import IsaWitness.Std.Cycle.Proof.S3PacStrip
public import IsaWitness.Std.Cycle.Proof.S3PacBody
import all IsaWitness.Std.Cycle.Proof.S3PacBody
public import IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacEntry
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacCompute
import all IsaWitness.Std.UserView.Decode.Forms.Internal.PacCompute
import IsaWitness.Std.Kit.Tools.ProjectionFrame
import IsaWitness.Std.Arch.Translate.Internal.Draws
import all IsaWitness.Std.Cycle.Proof.S3PacEl3
import all IsaWitness.Std.Cycle.Proof.S3PacStrip
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import IsaWitness.Std.Arch.Exception.Internal.UndefEntry
import IsaWitness.Std.UserView.Decode.Handoff.Internal.TakeException
import IsaWitness.Std.UserView.Cycle.Internal.CycleProof


open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

public section

/-! ## Small run lemmas -/

private theorem undefPriority_notHalted' (s : IsaWitness.Std.State) (running : haltedAt s.regs = false) :
    EL3SDDUndefPriority () s = .ok false s := by
  simp only [EL3SDDUndefPriority, IsaWitness.Std.halted_run, running, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, EStateM.bind, pure, EStateM.pure]

private theorem undef_notHalted' (s : IsaWitness.Std.State) (running : haltedAt s.regs = false) :
    EL3SDDUndef () s = .ok false s := by
  simp only [EL3SDDUndef, IsaWitness.Std.halted_run, running, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, EStateM.bind, pure, EStateM.pure]

/-- A run that never returns normally passes its `RunOK2` through any continuation. -/
theorem runOK2_bind_notOk {α β : Type} {Is Iw E : IsaWitness.Std.State → Prop} {m : SailM α} {f : α → SailM β}
    {s : IsaWitness.Std.State} (hno : ∀ v t, m s ≠ .ok v t) (h : RunOK2 Is Iw E (m s)) :
    RunOK2 Is Iw E ((m >>= f) s) := by
  cases hm : m s with
  | ok v t => exact absurd hm (hno v t)
  | error e t =>
    rw [hm] at h
    have hb : (m >>= f) s = .error e t := by simp only [Bind.bind, EStateM.bind, hm]
    rw [hb]
    cases e <;> exact h

/-- `TrapPACUse el` at EL0 with `el` implemented never returns normally (it hands off to `AArch64_TakeException`). -/
theorem trapPAC_notOk (el : BitVec 2) (t : IsaWitness.Std.State) (el0 : t.regs.PSTATE.EL = EL0)
    (upper : el ≠ EL0) (avail : haveEL t.regs el = true) : ∀ v t', TrapPACUse el t ≠ .ok v t' := by
  obtain ⟨_, before, ⟨rec, _, _, rfl⟩, _, hEq⟩ := pacTrap_handoff el t el0 upper avail
  intro v t' h
  exact takeException_noOk el rec t.regs._PC 0 before v t' (hEq.symm.trans h)

/-! ## The RC-only write -/

/-- A run that changes only `RC` (registers) and keeps memory and tags keeps `ExecInvW` when `RC ∈ W`
(`RC ∈ s3DataLocs`, so `execInvW_set` applies). -/
theorem execInvW_of_rcOnly {W : Footprint} {sX u t : IsaWitness.Std.State} (hWd : W.Pairwise Exception.Disj)
    (hRC : Loc.field .RC ∈ W) (hI : ExecInvW W sX u)
    (hr : Register.RC.set (Register.RC.get u.regs) t.regs = u.regs) (hm : t.mem = u.mem) (htg : t.tags = u.tags) :
    ExecInvW W sX t := by
  let g : IsaWitness.Std.State → Regs → Regs := fun _ r => Register.RC.set (Register.RC.get t.regs) r
  have hfr : ∀ s, Footprint.Frames [.field .RC] (g s) := fun _ => by intro r; cases r; rfl
  have hset := execInvW_set W hWd g [.field .RC] (by simpa using hRC)
    (by rw [s3DataLocs_eq, censusDataLocs_eq]; decide +kernel) (by decide +kernel) hfr u hI
  refine execInvW_same (s := { u with regs := g u u.regs }) ?_ hm htg hset
  show t.regs = Register.RC.set (Register.RC.get t.regs) u.regs
  rw [← hr]
  generalize Register.RC.get u.regs = c
  generalize t.regs = r
  cases r; rfl

/-! ## Taken entries: EL2 PAC trap, PAC failure -/

/-- An EL1/EL2 entry handed off by `m` (a `Lead` to `AArch64_TakeException el rec pc 0`) ends in `ExcTakenDone`
(the EL2 branch of `wfxEl3Trap_of_el3TrapsAt`, generalized). -/
theorem pacEntry12_taken {W : Footprint} (hW : WriteFpOK W) {sX t : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (ht : ExecInvW W sX t) {m : SailM Unit} {kind : Exception}
    {el : BitVec 2} (hLive : EntryLivenessKind kind) (hFar : Exception.reportsFar kind = false)
    (hFarC : (ExceptionClass.ofException kind).writesFar = false)
    (hel : el = 1#2 ∨ el = 2#2) (hEl2 : el = 2#2 → (Regime.el2Enabled t).1 = true)
    (hLead : Lead m t (fun next => ∃ rec : ExceptionRecord, rec.exceptype = kind ∧ rec.pavalid = false ∧
      next = AArch64_TakeException el rec t.regs._PC 0)) :
    ∃ out, m t = .error (.User (.Error_ExceptionTaken ())) out ∧ ExcTakenDone W sX out := by
  obtain ⟨hExec, ⟨hSync, hA64Enc⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 ht).1).1
  obtain ⟨_, before, ⟨rec, hKind, hNoPa, rfl⟩, same, hEq⟩ := hLead
  have hEncNe : t.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [thisInstrA64_iff.1 hA64Enc]; intro h; cases h
  have hLive' : EntryLivenessKind rec.exceptype := by rw [hKind]; exact hLive
  have hFarC' : (ExceptionClass.ofException rec.exceptype).writesFar = false := by rw [hKind]; exact hFarC
  have hFar' : Exception.reportsFar rec.exceptype = false := by rw [hKind]; exact hFar
  obtain ⟨final, hTake, hEp, hRec, _, hEdscr⟩ :=
    taken_of_handoff_edscr t before el rec t.regs._PC 0 hExec hSync hEncNe same hel hEl2 hLive' hNoPa hFarC'
  exact ⟨final, hEq.trans hTake, excTakenDone_of_receipt hW ha64 ht hel hEp hFar' hRec hEdscr⟩

/-- The EL2 PAC trap (`HCR_EL2.API = 0` route): `TrapPACUse EL2` ends in `ExcTakenDone`. -/
theorem pacTrapEL2_taken {W : Footprint} (hW : WriteFpOK W) {sX t : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (ht : ExecInvW W sX t) (h2 : SimdAccess.el2At t.regs = true) :
    ∃ out, TrapPACUse EL2 t = .error (.User (.Error_ExceptionTaken ())) out ∧ ExcTakenDone W sX out := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 ht).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hav : haveEL t.regs EL2 = true := by
    rw [SimdAccess.haveEL2_eq t.regs cfg.noAArch32Above]
    have h := h2; unfold SimdAccess.el2At at h; exact (Bool.and_eq_true_iff.mp h).1
  exact pacEntry12_taken hW ha64 ht ((entryLivenessKind_iff _).2 (by simp)) rfl rfl (.inr rfl)
    (fun _ => el2Enabled_of_el2At hExec.1.user h2) (pacTrap_handoff EL2 t cfg.el0 (by decide) hav)

/-- A PAC authentication failure (FEAT_FPAC): `AArch64_PACFailException` routes to EL1 (or EL2 under
`HCR_EL2.TGE`) and ends in `ExcTakenDone`. -/
theorem pacFail_taken {W : Footprint} (hW : WriteFpOK W) {sX t : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (ht : ExecInvW W sX t) (code : BitVec 2) :
    ∃ out, AArch64_PACFailException code t = .error (.User (.Error_ExceptionTaken ())) out ∧
      ExcTakenDone W sX out := by
  obtain ⟨hExec, _, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 ht).1).1
  have hel : undefTarget (Regime.el2Enabled t).1 ((Register.HCR_EL2.get t.regs).getLsbD 27) = 1#2 ∨
      undefTarget (Regime.el2Enabled t).1 ((Register.HCR_EL2.get t.regs).getLsbD 27) = 2#2 := by
    rw [undefTarget_eq]; split
    · exact .inr rfl
    · exact .inl rfl
  exact pacEntry12_taken hW ha64 ht ((entryLivenessKind_iff _).2 (by simp)) rfl rfl hel
    (undefTarget_el2 _ _) (pacFail_handoff code t hExec.1.user)

/-! ## The common keyed tail and the generic keyed-leaf lemma -/

/-- The common tail of the 9 keyed leaves after their register-reading prefix (`pacTailA`, PacSigningControl.lean,
generalized: `k2` / `k3` are the leaf's draw sites after the EL2 / EL3 trap, `body` the leaf's computation;
`AddPACGA` has no Enable test and is this tail at `Enable = 1#1`, `gaTailF_eq`). -/
def keyedTail (k2 k3 : Nat) (x : BitVec 64) (Enable : BitVec 1) (TrapEL2 TrapEL3 : Bool) (body : SailM (BitVec 64)) :
    SailM (BitVec 64) := do
  if ((Enable == 0#1) : Bool)
  then (pure (x))
  else
    (do
      let w__30 ← (( do
        if ((TrapEL3 : Bool) : Bool)
        then
          (do
            (EL3SDDUndefPriority ()))
        else (pure false) ) : SailM Bool )
      if (w__30 : Bool)
      then sailThrow ((.Error_Undefined ()))
      else
        (do
          if (TrapEL2 : Bool)
          then
            (do
              (TrapPACUse EL2)
              (undefined_bitvector_at (← occLabel k2) 64))
          else
            (do
              if (TrapEL3 : Bool)
              then
                (do
                  let w__33 ← (( do (EL3SDDUndef ()) ) : SailM Bool )
                  if (w__33 : Bool)
                  then sailThrow ((.Error_Undefined ()))
                  else
                    (do
                      (TrapPACUse EL3)
                      (undefined_bitvector_at (← occLabel k3) 64)))
              else
                (do
                  body))))

/-- **The keyed tail.** -/
theorem keyedTail_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX t : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (ht : ExecInvW W sX t) (hP : PacEl3Trap W sX)
    {k2 k3 : Nat} {x : BitVec 64} {en : BitVec 1} {tr2 tr3 : Bool} {body : SailM (BitVec 64)}
    (h2 : tr2 = true → SimdAccess.el2At t.regs = true)
    (h3 : tr3 = true → SimdAccess.hasEL3 t.regs = true ∧
      _get_SCR_EL3_Type_API (Register.SCR_EL3.get t.regs) = 0#1)
    (hBody : tr2 = false → tr3 = false → RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (body t)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (keyedTail k2 k3 x en tr2 tr3 body t) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 ht).1).1
  have cfg := execConfig_of_ready hExec hSync
  have hHalt : haltedAt t.regs = false := haltedAt_of_off ((cycleExecReady_iff t).1 hExec).1.off
  have hPri := undefPriority_notHalted' t hHalt
  have hUnd := undef_notHalted' t hHalt
  -- EL2 trap: taken entry, through the trailing draw.
  have trap2 (h : SimdAccess.el2At t.regs = true) :
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
        ((TrapPACUse EL2 >>= fun _ => do undefined_bitvector_at (← occLabel k2) 64) t) := by
    obtain ⟨out, hrun, hDone⟩ := pacTrapEL2_taken hW ha64 ht h
    refine runOK2_bind_notOk (fun v t' e => by rw [hrun] at e; cases e) ?_
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by simp [AllowedExc, IsExceptionTaken],
      by simpa [IsExceptionTaken] using callTaken_of_done hDone⟩
  -- EL3 trap: decision 128, `PacEl3Trap`.
  have trap3 (h3a : SimdAccess.hasEL3 t.regs = true)
      (h3b : _get_SCR_EL3_Type_API (Register.SCR_EL3.get t.regs) = 0#1) :
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
        ((TrapPACUse EL3 >>= fun _ => do undefined_bitvector_at (← occLabel k3) 64) t) := by
    have hav : haveEL t.regs EL3 = true := (SimdAccess.haveEL3_eq t.regs cfg.noAArch32Above).trans h3a
    exact runOK2_bind_notOk (trapPAC_notOk EL3 t cfg.el0 (by decide) hav)
      (runOK2_weaken_taken (fun _ => callTaken_of_done) (hP t ht h3a h3b))
  by_cases hen : en = 0#1
  · subst hen
    have hrun : keyedTail k2 k3 x 0#1 tr2 tr3 body t = .ok x t := by
      simp only [keyedTail, beq_self_eq_true, ↓reduceIte, pure, EStateM.pure]
    rw [hrun]; exact ht
  · have hne : (en == 0#1) = false := beq_eq_false_iff_ne.2 hen
    cases tr2 <;> cases tr3
    · have hrun : keyedTail k2 k3 x en false false body t = body t := by
        simp only [keyedTail, hne, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure]
      rw [hrun]; exact hBody rfl rfl
    · obtain ⟨h3a, h3b⟩ := h3 rfl
      have hrun : keyedTail k2 k3 x en false true body t =
          (TrapPACUse EL3 >>= fun _ => do undefined_bitvector_at (← occLabel k3) 64) t := by
        simp only [keyedTail, hne, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, hPri, hUnd]
      rw [hrun]; exact trap3 h3a h3b
    · have hrun : keyedTail k2 k3 x en true false body t =
          (TrapPACUse EL2 >>= fun _ => do undefined_bitvector_at (← occLabel k2) 64) t := by
        simp only [keyedTail, hne, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure]
      rw [hrun]; exact trap2 (h2 rfl)
    · have hrun : keyedTail k2 k3 x en true true body t =
          (TrapPACUse EL2 >>= fun _ => do undefined_bitvector_at (← occLabel k2) 64) t := by
        simp only [keyedTail, hne, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, hPri]
      rw [hrun]; exact trap2 (h2 rfl)

/-- The prefix walk of a keyed leaf `m` at `u`: it reads registers only and lands on `keyedTail` with the leaf's
trap booleans (`tr2` = the EL0 EL2 condition `EL2Enabled ∧ HCR_EL2.API = 0 ∧ (TGE = 0 ∨ E2H = 0)`, `tr3` =
`HaveEL EL3 ∧ SCR_EL3.API = 0`). -/
def KeyedPrefix (m : SailM (BitVec 64)) (u : IsaWitness.Std.State) (body : SailM (BitVec 64)) : Prop :=
  ∃ (k2 k3 : Nat) (x : BitVec 64) (en : BitVec 1) (tr2 tr3 : Bool) (t : IsaWitness.Std.State),
    m u = keyedTail k2 k3 x en tr2 tr3 body t ∧ t.regs = u.regs ∧ t.mem = u.mem ∧ t.tags = u.tags ∧
    (tr2 = true → SimdAccess.el2At u.regs = true) ∧
    (tr3 = true → SimdAccess.hasEL3 u.regs = true ∧ _get_SCR_EL3_Type_API (Register.SCR_EL3.get u.regs) = 0#1)

/-- **The generic keyed-leaf lemma** (all 9 leaves). -/
theorem runOK2_of_keyedPrefix {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hI : ExecInvW W sX u) (hP : PacEl3Trap W sX)
    {m body : SailM (BitVec 64)} (hK : KeyedPrefix m u body)
    (hBody : ∀ t, ExecInvW W sX t → t.regs = u.regs →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (body t)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (m u) := by
  obtain ⟨k2, k3, x, en, tr2, tr3, t, hrun, hr, hm, htg, h2, h3⟩ := hK
  have ht : ExecInvW W sX t := execInvW_same hr hm htg hI
  rw [hrun]
  exact keyedTail_runOK2 hW ha64 ht hP (fun h => by rw [hr]; exact h2 h) (fun h => by rw [hr]; exact h3 h)
    (fun _ _ => hBody t ht hr)

/-! ## Keys and bodies -/

/-- The 128-bit key a keyed leaf reads (`APxxKeyHi_EL1 : APxxKeyLo_EL1`). -/
def pacKeyBits (k : PacKey) (r : Regs) : BitVec 128 :=
  match k with
  | .ia => Sail.BitVec.extractLsb (Register.APIAKeyHi_EL1.get r) 63 0 +++
      Sail.BitVec.extractLsb (Register.APIAKeyLo_EL1.get r) 63 0
  | .ib => Sail.BitVec.extractLsb (Register.APIBKeyHi_EL1.get r) 63 0 +++
      Sail.BitVec.extractLsb (Register.APIBKeyLo_EL1.get r) 63 0
  | .da => Sail.BitVec.extractLsb (Register.APDAKeyHi_EL1.get r) 63 0 +++
      Sail.BitVec.extractLsb (Register.APDAKeyLo_EL1.get r) 63 0
  | .db => Sail.BitVec.extractLsb (Register.APDBKeyHi_EL1.get r) 63 0 +++
      Sail.BitVec.extractLsb (Register.APDBKeyLo_EL1.get r) 63 0

/-- The generic key (`APGAKeyHi_EL1 : APGAKeyLo_EL1`). -/
def gaKeyBits (r : Regs) : BitVec 128 :=
  Sail.BitVec.extractLsb (Register.APGAKeyHi_EL1.get r) 63 0 +++
    Sail.BitVec.extractLsb (Register.APGAKeyLo_EL1.get r) 63 0

/-- Data key (`AddPAC` / `Auth` `data` argument). -/
def _root_.IsaWitness.Std.PacKey.isData : PacKey → Bool
  | .da | .db => true
  | .ia | .ib => false

/-- `Auth`'s `key_number`. -/
def _root_.IsaWitness.Std.PacKey.keyNum : PacKey → BitVec 1
  | .ib | .db => 1#1
  | .ia | .da => 0#1

theorem runOK2_of_rcFramed {α : Type} {W : Footprint} {sX t : IsaWitness.Std.State} {Iw E : IsaWitness.Std.State → Prop}
    (hWd : W.Pairwise Exception.Disj) (hRC : Loc.field .RC ∈ W) (ht : ExecInvW W sX t) {m : SailM α}
    (h : RcFramed m t) : RunOK2 (ExecInvW W sX) Iw E (m t) := by
  obtain ⟨v, t', hrun, hr, hm, htg⟩ := h
  rw [hrun]; exact execInvW_of_rcOnly hWd hRC ht hr hm htg

end

end IsaWitness.Std.Cycle.Proof
