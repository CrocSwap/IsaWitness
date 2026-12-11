/-
af2 (pipeline lane). Keyed PAC leaves, part 2: the register-reading prefixes (`keyedPre` for the 8 Enable-gated
leaves, `gaPre` for `AddPACGA`), the split lemmas, their runs, and the three `KeyedPrefix` lemmas.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3PacTail
import all IsaWitness.Std.Cycle.Proof.S3PacTail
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
/-! ## Prefix walks: one generic prefix for the 8 Enable-gated leaves, one for `AddPACGA` -/

/-- The register-reading prefix of the 8 Enable-gated keyed leaves (`pacPrefixA`, PacSigningControl.lean,
generalized over the draw sites `a b c`, the key reads `hi lo` and the SCTLR enable fields `e1 e2 e3`). -/
def keyedPre (a b c : Nat) (hi lo : SailM (BitVec 64)) (e1 e2 e3 : BitVec 64 → BitVec 1) :
    SailM (BitVec 128 × BitVec 1 × Bool × Bool) := do
  let TrapEL2 ← (( do (undefined_bool_at (← occLabel a) ()) ) : SailM Bool )
  let TrapEL3 ← (( do (undefined_bool_at (← occLabel b) ()) ) : SailM Bool )
  let Enable ← (( do (undefined_bitvector_at (← occLabel c) 1) ) : SailM (BitVec 1) )
  let w__0 ← (( do hi ) : SailM (BitVec 64) )
  let w__1 ← (( do lo ) : SailM (BitVec 64) )
  let key : (BitVec 128) :=
    ((Sail.BitVec.extractLsb w__0 63 0) +++ (Sail.BitVec.extractLsb w__1 63 0))
  let w__2 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  let questionMark := w__2.EL
  let (Enable, TrapEL2, TrapEL3) ← (( do
    if ((questionMark == EL0) : Bool)
    then
      (do
        let w__3 ← (( do (S1TranslationRegime__1 ()) ) : SailM (BitVec 2) )
        let IsEL1Regime : Bool := (w__3 == EL1)
        let w__6 ← (( do
          if (IsEL1Regime : Bool)
          then
            (do
              let w__4 ← (( do readReg Register.SCTLR_EL1 ) : SailM (BitVec 64) )
              (pure ((e1 w__4))))
          else
            (do
              let w__5 ← (( do readReg Register.SCTLR_EL2 ) : SailM (BitVec 64) )
              (pure ((e2 w__5)))) ) : SailM (BitVec 1) )
        let Enable := (w__6 : (BitVec 1))
        let w__13 ← (( do
          if ((← do
               if ((← do
                    (EL2Enabled ())) : Bool)
               then
                 (do
                   let w__8 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                   (pure ((((_get_HCR_EL2_Type_API w__8) == 0#1) : Bool))))
               else (pure false)) : Bool)
          then
            (do
              if ((← do
                   let w__10 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                   (pure ((((_get_HCR_EL2_Type_TGE w__10) == 0#1) : Bool)))) : Bool)
              then (pure true)
              else
                (do
                  let w__11 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                  (pure ((((_get_HCR_EL2_Type_E2H w__11) == 0#1) : Bool)))))
          else (pure false) ) : SailM Bool )
        let TrapEL2 := (w__13 : Bool)
        let w__16 ← (( do
          if ((← do
               (HaveEL EL3)) : Bool)
          then
            (do
              let w__15 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
              (pure ((((_get_SCR_EL3_Type_API w__15) == 0#1) : Bool))))
          else (pure false) ) : SailM Bool )
        let TrapEL3 := (w__16 : Bool)
        (pure ((Enable, TrapEL2, TrapEL3))))
    else
      (do
        if ((questionMark == EL1) : Bool)
        then
          (do
            let w__17 ← (( do readReg Register.SCTLR_EL1 ) : SailM (BitVec 64) )
            let Enable := ((e1 w__17) : (BitVec 1))
            let w__20 ← (( do
              if ((← do
                   (EL2Enabled ())) : Bool)
              then
                (do
                  let w__19 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                  (pure ((((_get_HCR_EL2_Type_API w__19) == 0#1) : Bool))))
              else (pure false) ) : SailM Bool )
            let TrapEL2 := (w__20 : Bool)
            let w__23 ← (( do
              if ((← do
                   (HaveEL EL3)) : Bool)
              then
                (do
                  let w__22 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
                  (pure ((((_get_SCR_EL3_Type_API w__22) == 0#1) : Bool))))
              else (pure false) ) : SailM Bool )
            let TrapEL3 := (w__23 : Bool)
            (pure ((Enable, TrapEL2, TrapEL3))))
        else
          (do
            if ((questionMark == EL2) : Bool)
            then
              (do
                let w__24 ← (( do readReg Register.SCTLR_EL2 ) : SailM (BitVec 64) )
                let Enable := ((e2 w__24) : (BitVec 1))
                let TrapEL2 : Bool := false
                let w__27 ← (( do
                  if ((← do
                       (HaveEL EL3)) : Bool)
                  then
                    (do
                      let w__26 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
                      (pure ((((_get_SCR_EL3_Type_API w__26) == 0#1) : Bool))))
                  else (pure false) ) : SailM Bool )
                let TrapEL3 := (w__27 : Bool)
                (pure ((Enable, TrapEL2, TrapEL3))))
            else
              (do
                if ((questionMark == EL3) : Bool)
                then
                  (do
                    let w__28 ← (( do readReg Register.SCTLR_EL3 ) : SailM (BitVec 64) )
                    let Enable := ((e3 w__28) : (BitVec 1))
                    let TrapEL2 : Bool := false
                    let TrapEL3 : Bool := false
                    (pure ((Enable, TrapEL2, TrapEL3))))
                else (pure ((Enable, TrapEL2, TrapEL3)))))) ) : SailM ((BitVec 1) × Bool × Bool) )
  pure (key, Enable, TrapEL2, TrapEL3)

/-- The tail as a function of the prefix's result. -/
def keyedTailF (k2 k3 : Nat) (x : BitVec 64) (body : BitVec 128 → SailM (BitVec 64))
    (fields : BitVec 128 × BitVec 1 × Bool × Bool) : SailM (BitVec 64) := do
  let (key, Enable, TrapEL2, TrapEL3) := fields
  keyedTail k2 k3 x Enable TrapEL2 TrapEL3 (body key)

theorem split_AddPACIA (x y : BitVec 64) :
    AddPACIA x y = keyedPre 1299 1300 1301 (readReg Register.APIAKeyHi_EL1) (readReg Register.APIAKeyLo_EL1)
      _get_SCTLR_EL1_Type_EnIA _get_SCTLR_EL2_Type_EnIA _get_SCTLR_EL3_Type_EnIA >>= keyedTailF 1303 1302 x (fun K => AddPAC x y K false) := by
  simp only [AddPACIA, keyedPre, keyedTailF, keyedTail, bind_assoc, pure_bind]

theorem split_AddPACIB (x y : BitVec 64) :
    AddPACIB x y = keyedPre 1304 1305 1306 (readReg Register.APIBKeyHi_EL1) (readReg Register.APIBKeyLo_EL1)
      _get_SCTLR_EL1_Type_EnIB _get_SCTLR_EL2_Type_EnIB _get_SCTLR_EL3_Type_EnIB >>= keyedTailF 1308 1307 x (fun K => AddPAC x y K false) := by
  simp only [AddPACIB, keyedPre, keyedTailF, keyedTail, bind_assoc, pure_bind]

theorem split_AddPACDA (x y : BitVec 64) :
    AddPACDA x y = keyedPre 1309 1310 1311 (readReg Register.APDAKeyHi_EL1) (readReg Register.APDAKeyLo_EL1)
      _get_SCTLR_EL1_Type_EnDA _get_SCTLR_EL2_Type_EnDA _get_SCTLR_EL3_Type_EnDA >>= keyedTailF 1313 1312 x (fun K => AddPAC x y K true) := by
  simp only [AddPACDA, keyedPre, keyedTailF, keyedTail, bind_assoc, pure_bind]

theorem split_AddPACDB (x y : BitVec 64) :
    AddPACDB x y = keyedPre 1314 1315 1316 (readReg Register.APDBKeyHi_EL1) (readReg Register.APDBKeyLo_EL1)
      _get_SCTLR_EL1_Type_EnDB _get_SCTLR_EL2_Type_EnDB _get_SCTLR_EL3_Type_EnDB >>= keyedTailF 1318 1317 x (fun K => AddPAC x y K true) := by
  simp only [AddPACDB, keyedPre, keyedTailF, keyedTail, bind_assoc, pure_bind]

theorem split_AuthIA (x y : BitVec 64) (c : Bool) :
    AuthIA x y c = keyedPre 1323 1324 1325 (readReg Register.APIAKeyHi_EL1) (readReg Register.APIAKeyLo_EL1)
      _get_SCTLR_EL1_Type_EnIA _get_SCTLR_EL2_Type_EnIA _get_SCTLR_EL3_Type_EnIA >>= keyedTailF 1327 1326 x (fun K => Auth x y K false 0#1 c) := by
  simp only [AuthIA, keyedPre, keyedTailF, keyedTail, bind_assoc, pure_bind]

theorem split_AuthIB (x y : BitVec 64) (c : Bool) :
    AuthIB x y c = keyedPre 1328 1329 1330 (readReg Register.APIBKeyHi_EL1) (readReg Register.APIBKeyLo_EL1)
      _get_SCTLR_EL1_Type_EnIB _get_SCTLR_EL2_Type_EnIB _get_SCTLR_EL3_Type_EnIB >>= keyedTailF 1332 1331 x (fun K => Auth x y K false 1#1 c) := by
  simp only [AuthIB, keyedPre, keyedTailF, keyedTail, bind_assoc, pure_bind]

theorem split_AuthDA (x y : BitVec 64) (c : Bool) :
    AuthDA x y c = keyedPre 1333 1334 1335 (readReg Register.APDAKeyHi_EL1) (readReg Register.APDAKeyLo_EL1)
      _get_SCTLR_EL1_Type_EnDA _get_SCTLR_EL2_Type_EnDA _get_SCTLR_EL3_Type_EnDA >>= keyedTailF 1337 1336 x (fun K => Auth x y K true 0#1 c) := by
  simp only [AuthDA, keyedPre, keyedTailF, keyedTail, bind_assoc, pure_bind]

theorem split_AuthDB (x y : BitVec 64) (c : Bool) :
    AuthDB x y c = keyedPre 1338 1339 1340 (readReg Register.APDBKeyHi_EL1) (readReg Register.APDBKeyLo_EL1)
      _get_SCTLR_EL1_Type_EnDB _get_SCTLR_EL2_Type_EnDB _get_SCTLR_EL3_Type_EnDB >>= keyedTailF 1342 1341 x (fun K => Auth x y K true 1#1 c) := by
  simp only [AuthDB, keyedPre, keyedTailF, keyedTail, bind_assoc, pure_bind]

private theorem skipState_mem'' (ks : List Nat) (s : IsaWitness.Std.State) : (skipState ks s).mem = s.mem := by
  induction ks generalizing s with | nil => rfl | cons k ks ih => exact ih (bumpState k s)

private theorem skipState_tags'' (ks : List Nat) (s : IsaWitness.Std.State) : (skipState ks s).tags = s.tags := by
  induction ks generalizing s with | nil => rfl | cons k ks ih => exact ih (bumpState k s)

private theorem bumpsState_mem'' (ks : List Nat) (s : IsaWitness.Std.State) :
    (BtiStep.bumpsState ks s).mem = s.mem ∧ (BtiStep.bumpsState ks s).tags = s.tags := by
  induction ks generalizing s with | nil => exact ⟨rfl, rfl⟩ | cons k ks ih => exact ih (bumpState k s)

/-- The EL0 run of `keyedPre` (`pacPrefixA_run` without its `host` premise: the regime, `EL2Enabled`, the HCR_EL2
bits and `HaveEL EL3` are case-split instead of fixed). -/
theorem keyedPre_run (a b c : Nat) (hi lo : SailM (BitVec 64)) (H L : Regs → BitVec 64)
    (hH : ∀ s : IsaWitness.Std.State, hi s = .ok (H s.regs) s)
    (hL : ∀ s : IsaWitness.Std.State, lo s = .ok (L s.regs) s)
    (e1 e2 e3 : BitVec 64 → BitVec 1) (s : IsaWitness.Std.State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    ∃ t, keyedPre a b c hi lo e1 e2 e3 s = .ok (
      Sail.BitVec.extractLsb (H s.regs) 63 0 +++ Sail.BitVec.extractLsb (L s.regs) 63 0,
      (if hostAt s.regs then e2 (Register.SCTLR_EL2.get s.regs) else e1 (Register.SCTLR_EL1.get s.regs)),
      (el2At s.regs && (_get_HCR_EL2_Type_API (Register.HCR_EL2.get s.regs) == 0#1) &&
        ((_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 0#1) ||
          (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s.regs) == 0#1))),
      haveEL s.regs EL3 && (_get_SCR_EL3_Type_API (Register.SCR_EL3.get s.regs) == 0#1)) t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  let start := skipState [a, b, c] s
  let A := skipState (LdstKit.regime0Sites s.regs) start
  let B := BtiStep.bumpsState (el2Sites s.regs) A
  have sameStart : start.regs = s.regs := skipState_regs _ _
  have sameA : A.regs = s.regs := (skipState_regs _ _).trans sameStart
  have sameB : B.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans sameA
  have memB : B.mem = s.mem :=
    (bumpsState_mem'' _ A).1.trans ((skipState_mem'' _ _).trans (skipState_mem'' _ _))
  have tagsB : B.tags = s.tags :=
    (bumpsState_mem'' _ A).2.trans ((skipState_tags'' _ _).trans (skipState_tags'' _ _))
  have s1 : S1TranslationRegime__1 () start = .ok (LdstKit.regime0 s.regs) A := by
    have el : (Register.PSTATE.get start.regs).EL = EL0 := sameStart.symm ▸ cfg.el0
    have query := LdstKit.s1Regime0_run' start (sameStart.symm ▸ cfg.noAArch32Above) (sameStart.symm ▸ cfg.aa64el0)
    rw [sameStart] at query
    simp only [S1TranslationRegime__1, Bind.bind, EStateM.bind, PreSail.readReg_apply, el, query, A]
  have el2 : EL2Enabled () A = .ok (el2At s.regs) B := by
    have query := el2Query_run A (sameA.symm ▸ cfg.noAArch32Above) (sameA.symm ▸ cfg.aa64el0)
    simpa only [sameA, B] using query
  have el3 : HaveEL EL3 B = .ok (haveEL s.regs EL3) B := by rw [Regime.haveEL_run, sameB]
  have p0 : (Register.PSTATE.get start.regs).EL = EL0 := sameStart.symm ▸ cfg.el0
  have init : bumpState c (bumpState b (bumpState a s)) = start := rfl
  refine ⟨B, ?_, sameB, memB, tagsB⟩
  cases host : hostAt s.regs <;> cases e2' : el2At s.regs <;>
    cases api2 : (_get_HCR_EL2_Type_API (Register.HCR_EL2.get s.regs) == 0#1) <;>
    cases tge : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 0#1) <;>
    cases e2h : (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s.regs) == 0#1) <;>
    cases has3 : haveEL s.regs EL3 <;>
    simp only [keyedPre, Bind.bind, EStateM.bind, occLabel_run, hH, hL,
      PreSail.undefined_bool_at, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, PreSail.readReg_apply, pure, EStateM.pure, init,
      s1, el2, el3, sameStart, sameA, sameB, p0, host, e2', api2, tge, e2h, has3, LdstKit.regime0, EL0, EL1, EL2,
      pstate_get, cfg.el0, Bool.false_eq_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.and_true,
      Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, beq_self_eq_true, BitVec.reduceBEq, ↓reduceIte]
  all_goals rfl

/-- A split leaf at an EL0 call state satisfies `KeyedPrefix`. -/
theorem keyedPrefix_of_split {leaf : SailM (BitVec 64)} {a b c k2 k3 : Nat} {hi lo : SailM (BitVec 64)}
    {e1 e2 e3 : BitVec 64 → BitVec 1} {x : BitVec 64} {body : BitVec 128 → SailM (BitVec 64)}
    (hsplit : leaf = keyedPre a b c hi lo e1 e2 e3 >>= keyedTailF k2 k3 x body)
    (H L : Regs → BitVec 64) (hH : ∀ s : IsaWitness.Std.State, hi s = .ok (H s.regs) s)
    (hL : ∀ s : IsaWitness.Std.State, lo s = .ok (L s.regs) s)
    {W : Footprint} {sX u : IsaWitness.Std.State} (hI : ExecInvW W sX u) :
    KeyedPrefix leaf u (body (Sail.BitVec.extractLsb (H u.regs) 63 0 +++ Sail.BitVec.extractLsb (L u.regs) 63 0)) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  obtain ⟨t, hrun, hr, hm, htg⟩ := keyedPre_run a b c hi lo H L hH hL e1 e2 e3 u cfg
  refine ⟨k2, k3, x, (if hostAt u.regs then e2 (Register.SCTLR_EL2.get u.regs) else e1 (Register.SCTLR_EL1.get u.regs)),
    (el2At u.regs && (_get_HCR_EL2_Type_API (Register.HCR_EL2.get u.regs) == 0#1) &&
      ((_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get u.regs) == 0#1) ||
        (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get u.regs) == 0#1))),
    (haveEL u.regs EL3 && (_get_SCR_EL3_Type_API (Register.SCR_EL3.get u.regs) == 0#1)), t, ?_, hr, hm, htg, ?_, ?_⟩
  · rw [hsplit, Regime.bind_okS hrun]; rfl
  · intro h; simp only [Bool.and_eq_true] at h; exact h.1.1
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨(SimdAccess.haveEL3_eq u.regs cfg.noAArch32Above).symm.trans h.1, h.2⟩

def gaPre : SailM (BitVec 128 × Bool × Bool) := do
  let TrapEL2 ← (( do (undefined_bool_at (← occLabel 1319) ()) ) : SailM Bool )
  let TrapEL3 ← (( do (undefined_bool_at (← occLabel 1320) ()) ) : SailM Bool )
  let isgeneric : Bool := true
  let w__0 ← (( do readReg Register.APGAKeyHi_EL1 ) : SailM (BitVec 64) )
  let w__1 ← (( do readReg Register.APGAKeyLo_EL1 ) : SailM (BitVec 64) )
  let APGAKey_EL1 : (BitVec 128) :=
    ((Sail.BitVec.extractLsb w__0 63 0) +++ (Sail.BitVec.extractLsb w__1 63 0))
  let w__2 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  let questionMark := w__2.EL
  let (TrapEL2, TrapEL3) ← (( do
    if ((questionMark == EL0) : Bool)
    then
      (do
        let w__9 ← (( do
          if ((← do
               if ((← do
                    (EL2Enabled ())) : Bool)
               then
                 (do
                   let w__4 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                   (pure ((((_get_HCR_EL2_Type_API w__4) == 0#1) : Bool))))
               else (pure false)) : Bool)
          then
            (do
              if ((← do
                   let w__6 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                   (pure ((((_get_HCR_EL2_Type_TGE w__6) == 0#1) : Bool)))) : Bool)
              then (pure true)
              else
                (do
                  let w__7 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                  (pure ((((_get_HCR_EL2_Type_E2H w__7) == 0#1) : Bool)))))
          else (pure false) ) : SailM Bool )
        let TrapEL2 := (w__9 : Bool)
        let w__12 ← (( do
          if ((← do
               (HaveEL EL3)) : Bool)
          then
            (do
              let w__11 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
              (pure ((((_get_SCR_EL3_Type_API w__11) == 0#1) : Bool))))
          else (pure false) ) : SailM Bool )
        let TrapEL3 := (w__12 : Bool)
        (pure ((TrapEL2, TrapEL3))))
    else
      (do
        if ((questionMark == EL1) : Bool)
        then
          (do
            let w__15 ← (( do
              if ((← do
                   (EL2Enabled ())) : Bool)
              then
                (do
                  let w__14 ← (( do readReg Register.HCR_EL2 ) : SailM (BitVec 64) )
                  (pure ((((_get_HCR_EL2_Type_API w__14) == 0#1) : Bool))))
              else (pure false) ) : SailM Bool )
            let TrapEL2 := (w__15 : Bool)
            let w__18 ← (( do
              if ((← do
                   (HaveEL EL3)) : Bool)
              then
                (do
                  let w__17 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
                  (pure ((((_get_SCR_EL3_Type_API w__17) == 0#1) : Bool))))
              else (pure false) ) : SailM Bool )
            let TrapEL3 := (w__18 : Bool)
            (pure ((TrapEL2, TrapEL3))))
        else
          (do
            if ((questionMark == EL2) : Bool)
            then
              (do
                let TrapEL2 : Bool := false
                let w__21 ← (( do
                  if ((← do
                       (HaveEL EL3)) : Bool)
                  then
                    (do
                      let w__20 ← (( do readReg Register.SCR_EL3 ) : SailM (BitVec 64) )
                      (pure ((((_get_SCR_EL3_Type_API w__20) == 0#1) : Bool))))
                  else (pure false) ) : SailM Bool )
                let TrapEL3 := (w__21 : Bool)
                (pure ((TrapEL2, TrapEL3))))
            else
              (let (TrapEL2, TrapEL3) : (Bool × Bool) :=
                if ((questionMark == EL3) : Bool)
                then
                  (let TrapEL2 : Bool := false
                  let TrapEL3 : Bool := false
                  (TrapEL2, TrapEL3))
                else (TrapEL2, TrapEL3)
              (pure ((TrapEL2, TrapEL3)))))) ) : SailM (Bool × Bool) )
  pure (APGAKey_EL1, TrapEL2, TrapEL3)

def gaTailF (x y : BitVec 64) (fields : BitVec 128 × Bool × Bool) : SailM (BitVec 64) := do
  let (APGAKey_EL1, TrapEL2, TrapEL3) := fields
  let isgeneric : Bool := true
  let w__23 ← (( do
    if ((TrapEL3 : Bool) : Bool)
    then
      (do
        (EL3SDDUndefPriority ()))
    else (pure false) ) : SailM Bool )
  if (w__23 : Bool)
  then sailThrow ((.Error_Undefined ()))
  else
    (do
      if (TrapEL2 : Bool)
      then
        (do
          (TrapPACUse EL2)
          (undefined_bitvector_at (← occLabel 1322) 64))
      else
        (do
          if (TrapEL3 : Bool)
          then
            (do
              let w__26 ← (( do (EL3SDDUndef ()) ) : SailM Bool )
              if (w__26 : Bool)
              then sailThrow ((.Error_Undefined ()))
              else
                (do
                  (TrapPACUse EL3)
                  (undefined_bitvector_at (← occLabel 1321) 64)))
          else
            (do
              let w__30 ← (( do
                (ComputePAC x y (Sail.BitVec.extractLsb APGAKey_EL1 127 64)
                  (Sail.BitVec.extractLsb APGAKey_EL1 63 0) isgeneric) ) : SailM (BitVec 64) )
              (pure (((Sail.BitVec.extractLsb w__30 63 32) +++ (Zeros (n := 32))))))))

theorem split_AddPACGA (x y : BitVec 64) : AddPACGA x y = gaPre >>= gaTailF x y := by
  simp only [AddPACGA, gaPre, gaTailF, bind_assoc, pure_bind]

theorem gaTailF_eq (x y : BitVec 64) (K : BitVec 128) (tr2 tr3 : Bool) :
    gaTailF x y (K, tr2, tr3) = keyedTail 1322 1321 x 1#1 tr2 tr3 (gaBody x y K) := by
  simp only [gaTailF, keyedTail, gaBody, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]

/-- The EL0 run of `gaPre` (no regime query: `EL2Enabled` runs at the post-draw state). -/
theorem gaPre_run (s : IsaWitness.Std.State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    ∃ t, gaPre s = .ok (gaKeyBits s.regs,
      (el2At s.regs && (_get_HCR_EL2_Type_API (Register.HCR_EL2.get s.regs) == 0#1) &&
        ((_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 0#1) ||
          (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s.regs) == 0#1))),
      haveEL s.regs EL3 && (_get_SCR_EL3_Type_API (Register.SCR_EL3.get s.regs) == 0#1)) t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  let start := skipState [1319, 1320] s
  let B := BtiStep.bumpsState (el2Sites s.regs) start
  have sameStart : start.regs = s.regs := skipState_regs _ _
  have sameB : B.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans sameStart
  have memB : B.mem = s.mem := (bumpsState_mem'' _ start).1.trans (skipState_mem'' _ _)
  have tagsB : B.tags = s.tags := (bumpsState_mem'' _ start).2.trans (skipState_tags'' _ _)
  have el2 : EL2Enabled () start = .ok (el2At s.regs) B := by
    have query := el2Query_run start (sameStart.symm ▸ cfg.noAArch32Above) (sameStart.symm ▸ cfg.aa64el0)
    simpa only [sameStart, B] using query
  have el3 : HaveEL EL3 B = .ok (haveEL s.regs EL3) B := by rw [Regime.haveEL_run, sameB]
  have p0 : (Register.PSTATE.get start.regs).EL = EL0 := sameStart.symm ▸ cfg.el0
  have init : bumpState 1320 (bumpState 1319 s) = start := rfl
  refine ⟨B, ?_, sameB, memB, tagsB⟩
  cases e2' : el2At s.regs <;>
    cases api2 : (_get_HCR_EL2_Type_API (Register.HCR_EL2.get s.regs) == 0#1) <;>
    cases tge : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 0#1) <;>
    cases e2h : (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s.regs) == 0#1) <;>
    cases has3 : haveEL s.regs EL3 <;>
    simp only [gaPre, gaKeyBits, Bind.bind, EStateM.bind, occLabel_run,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, PreSail.readReg_apply, pure, EStateM.pure, init,
      el2, el3, sameStart, sameB, p0, e2', api2, tge, e2h, has3, EL0, EL1, EL2,
      pstate_get, cfg.el0, Bool.false_eq_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.and_true,
      Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, beq_self_eq_true, BitVec.reduceBEq, ↓reduceIte]
  all_goals rfl

/-! ## The three prefix lemmas -/

private theorem readReg_ok {α : Type} (r : RegisterRef Regs α) (s : IsaWitness.Std.State) :
    readReg r s = .ok (r.get s.regs) s := by
  first | rfl | simp only [PreSail.readReg_apply]

/-- AddPACIA/IB/DA/DB at an EL0 call state. -/
theorem keyedPrefix_add {W : Footprint} {sX u : IsaWitness.Std.State} (hI : ExecInvW W sX u) (k : PacKey)
    (p m : BitVec 64) :
    KeyedPrefix ((PacOp.add k p m).run) u (AddPAC p m (pacKeyBits k u.regs) k.isData) := by
  cases k with
  | ia => exact keyedPrefix_of_split (split_AddPACIA p m) (fun r => Register.APIAKeyHi_EL1.get r)
            (fun r => Register.APIAKeyLo_EL1.get r) (readReg_ok _) (readReg_ok _) hI
  | ib => exact keyedPrefix_of_split (split_AddPACIB p m) (fun r => Register.APIBKeyHi_EL1.get r)
            (fun r => Register.APIBKeyLo_EL1.get r) (readReg_ok _) (readReg_ok _) hI
  | da => exact keyedPrefix_of_split (split_AddPACDA p m) (fun r => Register.APDAKeyHi_EL1.get r)
            (fun r => Register.APDAKeyLo_EL1.get r) (readReg_ok _) (readReg_ok _) hI
  | db => exact keyedPrefix_of_split (split_AddPACDB p m) (fun r => Register.APDBKeyHi_EL1.get r)
            (fun r => Register.APDBKeyLo_EL1.get r) (readReg_ok _) (readReg_ok _) hI

/-- AuthIA/IB/DA/DB at an EL0 call state. -/
theorem keyedPrefix_auth {W : Footprint} {sX u : IsaWitness.Std.State} (hI : ExecInvW W sX u) (k : PacKey)
    (p m : BitVec 64) (c : Bool) :
    KeyedPrefix ((PacOp.auth k p m c).run) u (Auth p m (pacKeyBits k u.regs) k.isData k.keyNum c) := by
  cases k with
  | ia => exact keyedPrefix_of_split (split_AuthIA p m c) (fun r => Register.APIAKeyHi_EL1.get r)
            (fun r => Register.APIAKeyLo_EL1.get r) (readReg_ok _) (readReg_ok _) hI
  | ib => exact keyedPrefix_of_split (split_AuthIB p m c) (fun r => Register.APIBKeyHi_EL1.get r)
            (fun r => Register.APIBKeyLo_EL1.get r) (readReg_ok _) (readReg_ok _) hI
  | da => exact keyedPrefix_of_split (split_AuthDA p m c) (fun r => Register.APDAKeyHi_EL1.get r)
            (fun r => Register.APDAKeyLo_EL1.get r) (readReg_ok _) (readReg_ok _) hI
  | db => exact keyedPrefix_of_split (split_AuthDB p m c) (fun r => Register.APDBKeyHi_EL1.get r)
            (fun r => Register.APDBKeyLo_EL1.get r) (readReg_ok _) (readReg_ok _) hI

/-- AddPACGA at an EL0 call state: no Enable test (`Enable = 1#1`), the generic key. -/
theorem keyedPrefix_ga {W : Footprint} {sX u : IsaWitness.Std.State} (hI : ExecInvW W sX u) (x y : BitVec 64) :
    KeyedPrefix ((PacOp.addGeneric x y).run) u (gaBody x y (gaKeyBits u.regs)) := by
  obtain ⟨hExec, ⟨hSync, _⟩, _, _, _, _⟩ := execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hI).1).1
  have cfg := execConfig_of_ready hExec hSync
  obtain ⟨t, hrun, hr, hm, htg⟩ := gaPre_run u cfg
  refine ⟨1322, 1321, x, 1#1,
    (el2At u.regs && (_get_HCR_EL2_Type_API (Register.HCR_EL2.get u.regs) == 0#1) &&
      ((_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get u.regs) == 0#1) ||
        (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get u.regs) == 0#1))),
    (haveEL u.regs EL3 && (_get_SCR_EL3_Type_API (Register.SCR_EL3.get u.regs) == 0#1)), t, ?_, hr, hm, htg, ?_, ?_⟩
  · change AddPACGA x y u = _
    rw [split_AddPACGA, Regime.bind_okS hrun, gaTailF_eq]
  · intro h; simp only [Bool.and_eq_true] at h; exact h.1.1
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨(SimdAccess.haveEL3_eq u.regs cfg.noAArch32Above).symm.trans h.1, h.2⟩

end

end IsaWitness.Std.Cycle.Proof
