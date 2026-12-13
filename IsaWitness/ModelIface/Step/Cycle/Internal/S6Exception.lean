/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S6
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySveFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryVectorOffsetFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySpsrFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntrySecurityState
import IsaWitness.ModelIface.Arch.Exception.Internal.RepSplit
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.S6Frames
import IsaWitness.ModelIface.Arch.Exception.Defs.EntryFps
import IsaWitness.ModelIface.Arch.Exception.Internal.Head5
import all IsaWitness.ModelIface.Arch.Exception.Internal.Entry

@[expose] public noncomputable section

/-!
# S6 Proof: Clean Exception-Entry Interface + FAR Conjunct

Discharges:
* `s6_exceptionEntry_receipt`: full `ExceptionReceiptOutcome` from
`Exception.Iesb.takeException_observed`.
* `s6_exceptionEntry_far`: `FAR_EL1`/`FAR_EL2` written to `rec.vaddress` when reporting a
FAR-bearing
  exception (`reports rec = true ∧ reportsFar rec.exceptype = true`), and preserved on IRQ/FIQ
  (`reports rec = false`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.UserView.LocAlg

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
/- NEW (SPRINT-90, CHEAP-60, D775/D782): verbatim port of v10 `Cycle/Proof/S6Exception`; the Arch
facts
it used from proof modules are named as fields of the landed `ArchFacts` classes
(`EntryIesbObserved`,
`EntrySecurityState`) and of the new `ArchFacts.Exception.Internal.S6Frames`; `EntrySeg2` is passed
as its existential; `s6_exceptionEntry_holds` at the end is new. -/
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [EntryIesbObserved.Facts] [EntrySecurityState.Facts]
  [S6Frames.Facts]

private theorem entryPState_EL (q : IsaWitness.Std.Exception.EntryQ) (el : BitVec 2) (p : ProcState)
    :
    (IsaWitness.Std.Exception.entryPState q el p).EL = el := by
  unfold IsaWitness.Std.Exception.entryPState
  cases q.mte <;> cases q.ssbs <;> cases q.bti <;> cases q.uao <;> cases q.panSet <;> cases q.nmi
      <;> rfl

/-- **S6 (proved from `Exception.Iesb.takeException_observed`).**
`AArch64_TakeException` to EL1 or EL2 never returns normally and, whenever observed, raises
`Error_ExceptionTaken ()` with the full `ExceptionReceiptOutcome` (target EL, `ExceptionClass`,
`ELR`, `SPSR`, `ESR`, `PC = VBAR + offset`, `PSTATE`, footprint restore, `mem`/`tags` preserved). -/
theorem s6_exceptionEntry_receipt
    (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State)
    (hc : IsaWitness.Std.Exception.Iesb.EntryCtx el s) (hq : IsaWitness.Std.Exception.CatchQuiet s)
        :
    (∀ v t, AArch64_TakeException el rec ret off s ≠ .ok v t) ∧
    ∀ (e : ArmFull.exception) (t : State),
      AArch64_TakeException el rec ret off s = .error (.User e) t →
      e = .Error_ExceptionTaken () ∧
      ExceptionReceiptOutcome (ExceptionClass.ofException rec.exceptype) s t := by
  have hobs := EntryIesbObserved.Facts.takeException_observed el rec ret off s hc hq
  refine ⟨hobs.1, fun e t hrun => ?_⟩
  obtain ⟨he, hrec⟩ := hobs.2 e t hrun
  refine ⟨he, el, rec, ret, off, hel, rfl, ?_, hrec⟩
  obtain ⟨q, d, -, -, -, hpstate, -⟩ := hrec
  rw [hpstate]
  exact entryPState_EL q el s.regs.PSTATE

private theorem copy_bank64_ne (l : Loc) (k : Bank_BitVec_64) (hne : l ≠ .bBitVec_64 k)
    (src dst : Regs) :
    (l.copy src dst).bank_BitVec_64 k = dst.bank_BitVec_64 k := by
  cases l with
  | bBitVec_64 j =>
    have hjk : j ≠ k := fun h => hne (congrArg Loc.bBitVec_64 h)
    simp [Loc.copy, hjk.symm]
  | field f => cases f <;> rfl
  | pstate p => cases p <;> rfl
  | _ => rfl

private theorem restore_bank64_not_mem (fp : Footprint) (k : Bank_BitVec_64)
    (hnot : Loc.bBitVec_64 k ∉ fp) (src dst : Regs) :
    (fp.restore src dst).bank_BitVec_64 k = dst.bank_BitVec_64 k := by
  induction fp generalizing dst with
  | nil => rfl
  | cons l ls ih =>
    have hne : l ≠ .bBitVec_64 k := fun h => hnot (by rw [h]; exact List.mem_cons_self ..)
    have hnot' : Loc.bBitVec_64 k ∉ ls := fun h => hnot (List.mem_cons_of_mem l h)
    change (Footprint.restore ls src (l.copy src dst)).bank_BitVec_64 k = dst.bank_BitVec_64 k
    rw [ih hnot' (l.copy src dst), copy_bank64_ne l k hne src dst]

attribute [local irreducible] Footprint.restore

private theorem far_eq_of_proj {fp : Footprint} {el : BitVec 2}
    (hnot : Loc.bBitVec_64 (IsaWitness.Std.Exception.farOf el) ∉ fp) {a b : State}
    (h : fp.restore default b.regs = fp.restore default a.regs) :
    b.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
      a.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) := by
  have h1 := congrArg (fun r : Regs => r.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el)) h
  rw [restore_bank64_not_mem fp _ hnot, restore_bank64_not_mem fp _ hnot] at h1
  exact h1

private theorem far_eq_of_preserves {α : Type} {fp : Footprint} {el : BitVec 2}
    (hnot : Loc.bBitVec_64 (IsaWitness.Std.Exception.farOf el) ∉ fp) {act : SailM α}
    (hfr : Preserves (fun s : State => fp.restore default s.regs) act)
    {a b : State} {x : α} (h : act a = .ok x b) :
    b.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
      a.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) := by
  have e := hfr a
  rw [h] at e
  exact far_eq_of_proj hnot e

private noncomputable def repTailPost (except : ExceptionRecord) (target_el : BitVec 2) : SailM Unit
    := do
  if (except.ipavalid : Bool)
  then
    (do
      let w__2 ← (( do readReg Register.HPFAR_EL2 ) : SailM (BitVec 64) )
      writeReg Register.HPFAR_EL2 (Sail.BitVec.updateSubrange w__2 47 4
        (Sail.BitVec.extractLsb except.ipaddress 55 12))
      let w__5 ← (( do
        if ((← do
             (IsSecureEL2Enabled ())) : Bool)
        then
          (do
            let w__4 ← (( do (CurrentSecurityState ()) ) : SailM SecurityState )
            (pure (((BEq.beq w__4 .SS_Secure) : Bool))))
        else (pure false) ) : SailM Bool )
      if (w__5 : Bool)
      then
        (do
          let w__6 ← (( do readReg Register.HPFAR_EL2 ) : SailM (BitVec 64) )
          writeReg Register.HPFAR_EL2 (Sail.BitVec.updateSubrange w__6 63 63 except.NS))
      else
        (do
          let w__7 ← (( do readReg Register.HPFAR_EL2 ) : SailM (BitVec 64) )
          writeReg Register.HPFAR_EL2 (Sail.BitVec.updateSubrange w__7 63 63 0#1)))
  else
    (do
      if ((target_el == EL2) : Bool)
      then
        (do
          let w__8 ← (( do readReg Register.HPFAR_EL2 ) : SailM (BitVec 64) )
          let w__9 ← (( do (__UNKNOWN_bits 44) ) : SailM (BitVec 44) )
          writeReg Register.HPFAR_EL2 (Sail.BitVec.updateSubrange w__8 47 4 w__9))
      else (pure (())))
  if (except.pavalid : Bool)
  then
    (do
      let faultaddr : (BitVec 64) := (Sail.BitVec.zeroExtend except.paddress.address 64)
      let w__10 ← (( do (HaveRME ()) ) : SailM Bool )
      let faultaddr : (BitVec 64) :=
        if (w__10 : Bool)
        then
          (let faultaddr : (BitVec 64) :=
            match except.paddress.paspace with
            | .PAS_Secure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b00#2)
            | .PAS_NonSecure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b10#2)
            | .PAS_Root => (Sail.BitVec.updateSubrange faultaddr 63 62 0b01#2)
            | .PAS_Realm => (Sail.BitVec.updateSubrange faultaddr 63 62 0b11#2)
          if ((BEq.beq except.exceptype .Exception_GPC) : Bool)
          then (Sail.BitVec.updateSubrange faultaddr 11 0 (Zeros (n := 12)))
          else faultaddr)
        else
          (BitVec.update faultaddr 63
            (Bit
              (if ((BEq.beq except.paddress.paspace .PAS_NonSecure) : Bool)
              then 1#1
              else 0#1)))
      (PFAR_set target_el faultaddr))
  else
    (do
      let w__14 ← (( do
        if ((← do
             (HavePFAR ())) : Bool)
        then (pure true)
        else
          (do
            (pure ((← do
                  (HaveRME ())) && ((target_el == EL3) : Bool)))) ) : SailM Bool )
      if (w__14 : Bool)
      then
        (do
          let w__15 ← (( do (__UNKNOWN_bits 64) ) : SailM (BitVec 64) )
          (PFAR_set target_el w__15))
      else (pure (())))

private def farBank (s : State) :=
  (s.regs.bank_BitVec_64 .FAR_EL1, s.regs.bank_BitVec_64 .FAR_EL2)

private theorem farBank_of_regs {α : Type} {act : SailM α}
    (h : Preserves (fun s : State => s.regs) act) : Preserves farBank act :=
  fun s => congrArg (fun r : Regs => (r.bank_BitVec_64 .FAR_EL1, r.bank_BitVec_64 .FAR_EL2)) (h s)

private theorem isSecureEL2_far : Preserves farBank (IsSecureEL2Enabled ()) := by
  intro s
  rw [IsaWitness.Std.Regime.isSecureEL2Enabled_run]
  simp only [stateOf, farBank]
  rw [IsaWitness.Std.Regime.isSecureEL2Enabled_regs]

private theorem unknownBits_far (n : Nat) : Preserves farBank (__UNKNOWN_bits n) := by
  intro s
  unfold __UNKNOWN_bits
  simp only [Bind.bind, EStateM.bind, Functor.map, EStateM.map, occLabel, PreSail.occLabel,
    PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get, get, getThe,
    MonadStateOf.get, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    Pure.pure, EStateM.pure, stateOf, farBank]

private theorem assert_far (b : Bool) (msg : String) : Preserves farBank (ArmFull.assert b msg) :=
    by
  intro s
  cases b <;> rfl

private theorem pfarSet_far (el : BitVec 2) (v : BitVec 64) : Preserves farBank (PFAR_set el v) :=
    by
  unfold PFAR_set
  refine bind_preserves _ _ _ ?_ (fun w => ?_)
  · refine bind_preserves _ _ _ (fun _ => rfl) (fun b => ?_)
    refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
    exact bind_preserves _ _ _ (fun _ => rfl) (fun _ => fun _ => rfl)
  · refine bind_preserves _ _ _ (assert_far _ _) (fun _ => ?_)
    refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
    refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
    refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
    intro s; rfl

private theorem repTailPost_far (except : ExceptionRecord) (target_el : BitVec 2) :
    Preserves farBank (repTailPost except target_el) := by
  unfold repTailPost
  dsimp only
  have hjp : Preserves farBank (if except.pavalid = true then
      (do
        let faultaddr : (BitVec 64) := (Sail.BitVec.zeroExtend except.paddress.address 64)
        let w__10 ← (( do (HaveRME ()) ) : SailM Bool )
        let faultaddr : (BitVec 64) :=
          if (w__10 : Bool)
          then
            (let faultaddr : (BitVec 64) :=
              match except.paddress.paspace with
              | .PAS_Secure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b00#2)
              | .PAS_NonSecure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b10#2)
              | .PAS_Root => (Sail.BitVec.updateSubrange faultaddr 63 62 0b01#2)
              | .PAS_Realm => (Sail.BitVec.updateSubrange faultaddr 63 62 0b11#2)
            if ((BEq.beq except.exceptype .Exception_GPC) : Bool)
            then (Sail.BitVec.updateSubrange faultaddr 11 0 (Zeros (n := 12)))
            else faultaddr)
          else
            (BitVec.update faultaddr 63
              (Bit
                (if ((BEq.beq except.paddress.paspace .PAS_NonSecure) : Bool)
                then 1#1
                else 0#1)))
        (PFAR_set target_el faultaddr))
      else
      (do
        let w__14 ← (( do
          if ((← do
               (HavePFAR ())) : Bool)
          then (pure true)
          else
            (do
              (pure ((← do
                    (HaveRME ())) && ((target_el == EL3) : Bool)))) ) : SailM Bool )
        if (w__14 : Bool)
        then
          (do
            let w__15 ← (( do (__UNKNOWN_bits 64) ) : SailM (BitVec 64) )
            (PFAR_set target_el w__15))
        else (pure (())))) := by
    refine ite_preserves _ _ _ _ ?_ ?_
    · refine bind_preserves _ _ _ (fun _ => rfl) (fun _ => pfarSet_far target_el _)
    · refine bind_preserves _ _ _ ?_ (fun _ => ?_)
      · refine bind_preserves _ _ _ (fun _ => rfl) (fun _ => ?_)
        refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
        exact bind_preserves _ _ _ (fun _ => rfl) (fun _ => fun _ => rfl)
      · refine ite_preserves _ _ _ _ ?_ (fun _ => rfl)
        exact bind_preserves _ _ _ (unknownBits_far 64) (fun _ => pfarSet_far target_el _)
  refine ite_preserves _ _ _ _ ?_ ?_
  · refine bind_preserves _ _ _ ?_ (fun _ => hjp)
    refine bind_preserves _ _ _ (fun _ => rfl) (fun _ => ?_)
    refine bind_preserves _ _ _ (fun _ => rfl) (fun _ => ?_)
    refine bind_preserves _ _ _ ?_ (fun _ => ?_)
    · refine bind_preserves _ _ _ isSecureEL2_far (fun _ => ?_)
      refine ite_preserves _ _ _ _ ?_ (fun _ => rfl)
      exact bind_preserves _ _ _ (farBank_of_regs EntrySecurityState.Facts.currentSecurity_regs)
        (fun _ => fun _ => rfl)
    · refine ite_preserves _ _ _ _ ?_ ?_
      · exact bind_preserves _ _ _ (fun _ => rfl) (fun _ => fun _ => rfl)
      · exact bind_preserves _ _ _ (fun _ => rfl) (fun _ => fun _ => rfl)
  · refine bind_preserves _ _ _ ?_ (fun _ => hjp)
    refine ite_preserves _ _ _ _ ?_ (fun _ => rfl)
    refine bind_preserves _ _ _ (fun _ => rfl) (fun _ => ?_)
    exact bind_preserves _ _ _ (unknownBits_far 44) (fun _ => fun _ => rfl)

private theorem repTail_eq_far_post (except : ExceptionRecord) (target_el : BitVec 2)
    (hfar : IsaWitness.Std.Exception.reportsFar except.exceptype = true) :
    IsaWitness.Std.Exception.repTail except target_el =
      (FAR_set target_el except.vaddress >>= fun _ => repTailPost except target_el) := by
  have hcond :
      (((BEq.beq except.exceptype .Exception_InstructionAbort) ||
        ((BEq.beq except.exceptype .Exception_PCAlignment) ||
          ((BEq.beq except.exceptype .Exception_DataAbort) ||
            ((BEq.beq except.exceptype .Exception_NV2DataAbort) ||
              ((BEq.beq except.exceptype .Exception_NV2Watchpoint) ||
                ((BEq.beq except.exceptype .Exception_GPC) ||
                  (BEq.beq except.exceptype .Exception_Watchpoint))))))) : Bool) = true := by
    revert hfar
    unfold IsaWitness.Std.Exception.reportsFar
    cases except.exceptype <;> decide
  funext s
  unfold IsaWitness.Std.Exception.repTail repTailPost
  dsimp only
  rw [hcond]
  simp only [ite_true]
  rfl

attribute [local irreducible] repTailPost

private theorem farSet_writes (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
    (v : BitVec 64) (s t : State) (h : FAR_set el v s = .ok () t) :
    t.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) = v := by
  rcases hel with rfl | rfl
  · unfold FAR_set at h
    have h' : writeReg Register.FAR_EL1 v s = .ok () t := by
      simpa [EL1, EL2, EL3] using h
    injection h' with _ ht
    subst ht
    rfl
  · unfold FAR_set at h
    have h' : writeReg Register.FAR_EL2 v s = .ok () t := by
      simpa [EL1, EL2, EL3] using h
    injection h' with _ ht
    subst ht
    rfl

private theorem far_not_mem_brbe (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2) :
    Loc.bBitVec_64 (IsaWitness.Std.Exception.farOf el) ∉ IsaWitness.Std.Exception.brbeFp := by
  rcases hel with rfl | rfl <;> decide

private theorem far_not_mem_sve (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2) :
    Loc.bBitVec_64 (IsaWitness.Std.Exception.farOf el) ∉ IsaWitness.Std.Exception.sveFp := by
  rcases hel with rfl | rfl <;> decide

private theorem far_not_mem_save (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2) :
    Loc.bBitVec_64 (IsaWitness.Std.Exception.farOf el) ∉ IsaWitness.Std.Exception.saveFootprint el
        := by
  rcases hel with rfl | rfl <;> decide

private theorem far_not_mem_post (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2) :
    Loc.bBitVec_64 (IsaWitness.Std.Exception.farOf el) ∉ IsaWitness.Std.Exception.postFootprint :=
        by
  rcases hel with rfl | rfl <;> decide

private theorem seg4brbe_far (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
    (rec : ExceptionRecord) (ret : BitVec 64) (vo : Int)
    {a b : State} (h : IsaWitness.Std.Exception.seg4brbe el rec ret vo a = .ok () b) :
    b.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
      a.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) := by
  unfold IsaWitness.Std.Exception.seg4brbe at h
  simp only [Bind.bind, EStateM.bind, HaveBRBExt, IsaWitness.Std.Exception.isFeatureImplemented_run]
      at h
  cases hbrb : featureAt a.regs .FEAT_BRBE
  · simp only [hbrb, Bool.false_eq_true, ite_false, pure, EStateM.pure] at h
    injection h with _ hab
    rw [hab]
  · simp only [hbrb, ite_true] at h
    obtain ⟨_, u0, h0, h1⟩ := IsaWitness.Std.Exception.bind_ok h
    simp only [pure, EStateM.pure] at h1
    injection h1 with _ hu0b
    subst hu0b
    obtain ⟨base, u, hv, hbr⟩ := IsaWitness.Std.Exception.bind_ok h0
    have hvregs : u.regs = a.regs := by
      have e := S6Frames.Facts.vbar_regs el
          a
      rw [hv] at e
      exact e
    have hbrfar := far_eq_of_preserves (far_not_mem_brbe el hel)
      (S6Frames.Facts.brbeEntry_frame rec
          ret
        (Sail.BitVec.extractLsb base 63 11 +++ integer_subrange vo 10 0) el rec.trappedsyscallinst)
            hbr
    rw [hbrfar, hvregs]

/-- **S6 (FAR conjunct).**
Under the ordinary-entry context and `CatchQuiet`, an observed exception entry to EL1 or EL2:
* writes `FAR_EL1`/`FAR_EL2 = rec.vaddress` whenever `reports rec = true` and `reportsFar
rec.exceptype = true`
  (covering `.instrAbort`, `.dataAbort`, `.alignment`, `.debug` watchpoint);
* preserves `FAR_EL1`/`FAR_EL2` on non-reporting entries (`reports rec = false`, i.e. IRQ/FIQ). -/
theorem s6_exceptionEntry_far
    (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State)
    (hc : IsaWitness.Std.Exception.Iesb.EntryCtx el s) (hq : IsaWitness.Std.Exception.CatchQuiet s)
    (e : ArmFull.exception) (t : State)
    (hrun : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    (IsaWitness.Std.Exception.reports rec = true →
      IsaWitness.Std.Exception.reportsFar rec.exceptype = true →
      t.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) = rec.vaddress) ∧
    (IsaWitness.Std.Exception.reports rec = false →
      t.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
        s.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el)) := by
  have hne0 : el ≠ 0#2 := by rcases hel with rfl | rfl <;> decide
  obtain ⟨s2, u, w, hr, hm, hs, same⟩ :=
    /- NEW (SPRINT-90, D775/D782): Arch [F] fact -/
        S6Frames.Facts.takeException_segment
        el rec ret off s t hc hq e hrun
  obtain ⟨s2', u', vo, u3, spsr, u3', rec', u4, u5, u6, h2, hmz, hvo, hsp, hrec', h4, h5, h6, hw6,
      -, -⟩ :=
    S6Frames.Facts.takeException_cuts_of_segment el rec ret off s hc hq e w ⟨s2, u, hr, hm, hs⟩
  have hrecEq : rec' = rec := by
    rw [hrec']
    unfold IsaWitness.Std.Exception.entryExc
    have hne3 : (el == 3#2) = false := by rcases hel with rfl | rfl <;> rfl
    simp only [hne3, Bool.and_false, Bool.false_eq_true, ite_false]
  rw [hrecEq] at h4 h5 h6
  have htregs : t.regs = u6.regs := (congrArg Prod.fst same).trans hw6
  have hfar5 : u5.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
      u4.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) :=
    far_eq_of_preserves (far_not_mem_save el hel)
      (S6Frames.Facts.head5_save el hne0 rec
          ret off false vo spsr) h5
  have hfar6 : u6.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
      u5.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) :=
    far_eq_of_preserves (far_not_mem_post el hel)
      (S6Frames.Facts.post5_post el rec ret
          off vo spsr) h6
  rw [IsaWitness.Std.Exception.seg4pre_split] at h4
  obtain ⟨_, u4a, hrp, hbr⟩ := IsaWitness.Std.Exception.bind_ok h4
  have hfar4 : u4.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
      u4a.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) :=
    seg4brbe_far el hel rec ret vo hbr
  have hfarTail : t.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
      u4a.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) := by
    rw [htregs, hfar6, hfar5, hfar4]
  constructor
  · intro hrep hrfar
    have hrp' : AArch64_ReportException rec el u3' = .ok () u4a := by
      unfold IsaWitness.Std.Exception.seg4rep at hrp
      have hcond : (!((rec.exceptype == .Exception_IRQ) || (rec.exceptype == .Exception_FIQ))) =
          true := hrep
      simp only [hcond, ite_true] at hrp
      exact hrp
    rw [IsaWitness.Std.Exception.report_split] at hrp'
    obtain ⟨_, u4h, _, hrt⟩ := IsaWitness.Std.Exception.bind_ok hrp'
    rw [repTail_eq_far_post rec el hrfar] at hrt
    obtain ⟨_, u4f, hfarSet, hpost⟩ := IsaWitness.Std.Exception.bind_ok hrt
    have hfarWritten : u4f.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) = rec.vaddress :=
      farSet_writes el hel rec.vaddress u4h u4f hfarSet
    have hpostKeep : farBank u4a = farBank u4f := by
      have e := repTailPost_far rec el u4f
      rw [hpost] at e
      exact e
    have hfarKept : u4a.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
        u4f.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) := by
      rcases hel with rfl | rfl
      · exact congrArg Prod.fst hpostKeep
      · exact congrArg Prod.snd hpostKeep
    rw [hfarTail, hfarKept, hfarWritten]
  · intro hnorep
    have hu4a : u4a = u3' := by
      unfold IsaWitness.Std.Exception.seg4rep at hrp
      have hcond : (!((rec.exceptype == .Exception_IRQ) || (rec.exceptype == .Exception_FIQ))) =
          false := hnorep
      simp only [hcond, Bool.false_eq_true, ite_false, pure, EStateM.pure] at hrp
      injection hrp with _ heq
      exact heq.symm
    have hfarMz : u'.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
        s2'.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) :=
      far_eq_of_preserves (far_not_mem_sve el hel) (IsaWitness.Std.Exception.mz_sve el) hmz
    have hvoRegs : u3.regs = u'.regs := by
      have e := IsaWitness.Std.Exception.voBlock_regs el off u'; rw [hvo] at e; exact e
    have hspRegs : u3'.regs = u3.regs := by
      have e := IsaWitness.Std.Exception.spsrBlock_regs el rec u3; rw [hsp] at e; exact e
    rw [hfarTail, hu4a, hspRegs, hvoRegs, hfarMz, h2]



/-- NEW (SPRINT-90): the signed Cycle [F] statement `s6_exceptionEntry_stmt`, from the verbatim
receipt and FAR theorems above (FAR: `reportsFar` excludes IRQ/FIQ, so it gives `reports rec`). -/
theorem s6_exceptionEntry_holds : s6_exceptionEntry_stmt := by
  intro el hel rec ret off s hc hq
  have hobs :=
    EntryIesbObserved.Facts.takeException_observed
      el rec ret off s hc hq
  refine ⟨hobs.1, fun e t hrun => ?_⟩
  obtain ⟨he, hrec⟩ := hobs.2 e t hrun
  have hEL : t.regs.PSTATE.EL = el := by
    obtain ⟨q, d, -, -, -, hpstate, -⟩ := hrec
    rw [hpstate]
    exact entryPState_EL q el s.regs.PSTATE
  have hfar := (s6_exceptionEntry_far el hel rec ret off s hc hq e t hrun).1
  -- Cycle's `farOf` and Arch's `Exception.farOf` agree on EL1/EL2 (they differ only at EL0).
  have hfo : farOf el = IsaWitness.Std.Exception.farOf el := by rcases hel with rfl | rfl <;> rfl
  have hrep : IsaWitness.Std.Exception.reportsFar rec.exceptype = true →
      IsaWitness.Std.Exception.reports rec = true := by
    unfold IsaWitness.Std.Exception.reports IsaWitness.Std.Exception.reportsFar
    cases rec.exceptype <;> decide
  refine ⟨he, el, rec, ret, off, hel, rfl, hEL, hrec, fun hrf => ?_⟩
  rw [hfo]
  exact hfar (hrep hrf) hrf

end IsaWitness.Std.Cycle.Proof
