/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Model.Regime

/-!
# S3: `CurrentSecurityState` summary for the system-register generator (decision 106)

The 35 open ICC/assert roots stop at the `SecurityStateAtEL` assertion (`03-v8_base.sail:4136`,
`EL != EL2 || EL2Enabled ()`), reached through `CurrentSecurityState ()`. In the strong mode the current EL is
`EL0` (`StepReady.user.el0`) and `FEAT_RME` is off (`NonSecureCycle`), so the assertion's first disjunct holds and the
call returns normally, changing only the draw counters. `SysGen.okS.ArmFull.Functions.CurrentSecurityState` is the
call-site form the generator looks up.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

private theorem bind_ok_me {ε α β : Type} {x : SailME ε α} {k : α → SailME ε β}
    {s s' : State} {a : α} (hx : (x : SailM (Except (Error exception ⊕ ε) α)) s = .ok (.ok a) s') :
    ((x >>= k : SailME ε β) : SailM (Except (Error exception ⊕ ε) β)) s = k a s' := by
  show EStateM.bind x (ExceptT.bindCont k) s = k a s'
  simp only [EStateM.bind, hx, ExceptT.bindCont]

private theorem lift_ok_me {ε α : Type} {x : SailM α} {s s' : State} {a : α}
    (hx : x s = .ok a s') :
    ((liftM x : SailME ε α) : SailM (Except (Error exception ⊕ ε) α)) s = .ok (.ok a) s' := by
  show EStateM.bind x (fun v => pure (Except.ok v)) s = .ok (.ok a) s'
  simp only [EStateM.bind, hx, pure, EStateM.pure]

/-- Same registers, memory and tags. -/
abbrev SameRMT (s t : State) : Prop := t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags

private theorem run_me_ok {α : Type} {m : SailME α α} {s : State}
    (h : ∃ v t, (m : SailM (Except (Error exception ⊕ α) α)) s = .ok (Except.ok v) t ∧ SameRMT s t) :
    ∃ v t, SailME.run m s = .ok v t ∧ SameRMT s t := by
  obtain ⟨v, t, hok, hst⟩ := h
  refine ⟨v, t, ?_, hst⟩
  unfold SailME.run PreSail.PreSailME.run
  exact Regime.bind_okS hok

/-- `SecurityStateAtEL EL0` returns normally with RME off, changing only the draw counters. -/
theorem securityStateAtEL0_same (s : State) (hrme : featureAt s.regs .FEAT_RME = false) :
    ∃ v t, SecurityStateAtEL EL0 s = .ok v t ∧ SameRMT s t := by
  let s1 := bumpState 503 s
  have hr1 : s1.regs = s.regs := rfl
  have hrme1 : HaveRME () s1 = .ok false s1 := by
    unfold HaveRME; rw [IsaWitness.Std.feature_run, hr1, hrme]
  have hel3 : HaveEL EL3 s1 = .ok (Regime.haveEL s.regs EL3) s1 := by
    rw [Regime.haveEL_run, hr1]
  have hsec : SecureOnlyImplementation () s1 = .ok true s1 := by
    unfold SecureOnlyImplementation __IMPDEF_boolean; exact Regime.secureOnly_run s1
  have ha32 : ELUsingAArch32 EL3 s1 = .ok (Regime.elUsing EL3 s1).1 (Regime.elUsing EL3 s1).2 :=
    Regime.elUsing_run EL3 s1 Regime.el3_ne
  have hstep0 : ((do let l ← liftM (occLabel 503); liftM (undefined_bitvector_at l 2) : SailME SecurityState (BitVec 2)) : SailM _) s =
      .ok (.ok (oracleChoiceSource.chooseAt (.bitvector 2) (ChoiceLabel.occ 503 (s.choiceOcc.getD 503 0)) s.choiceState)) s1 := rfl
  have hst : SameRMT s (Regime.elUsing EL3 s1).2 :=
    ⟨(Regime.elUsing_regs EL3 s1).trans hr1, elUsing_memG EL3 s1, elUsing_tagsG EL3 s1⟩
  unfold SecurityStateAtEL
  apply run_me_ok
  rw [bind_ok_me hstep0, bind_ok_me (lift_ok_me hrme1)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [bind_ok_me (lift_ok_me hel3)]
  cases Regime.haveEL s.regs EL3 with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    rw [bind_ok_me (lift_ok_me hsec)]
    exact ⟨_, _, rfl, hr1, rfl, rfl⟩
  | true =>
    have h3 : (EL0 == EL3) = false := rfl
    have h2 : (EL0 != EL2) = true := rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h3, h2]
    rw [bind_ok_me (show ((pure true : SailME SecurityState Bool) : SailM _) s1 = .ok (.ok true) s1 from rfl)]
    rw [bind_ok_me (lift_ok_me (show ArmFull.assert true "sail-inputs/03-v8_base.sail:4136.39-4136.40" s1 = .ok () s1 from rfl))]
    rw [bind_ok_me (lift_ok_me ha32)]
    cases (Regime.elUsing EL3 s1).1 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [bind_ok_me (lift_ok_me (show (readReg Register.SCR_EL3 : SailM (BitVec 64)) _ = .ok _ _ from rfl))]
      exact ⟨_, _, rfl, hst⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [bind_ok_me (lift_ok_me (show (readReg Register.SCR : SailM (BitVec 32)) _ = .ok _ _ from rfl))]
      exact ⟨_, _, rfl, hst⟩

/-- `CurrentSecurityState` keeps the strong mode: at EL0 with RME off it returns normally, changing only draws. -/
theorem currentSecurityState_ps {W : Footprint} {sX : State} : Ps W sX (CurrentSecurityState ()) := by
  intro s hs
  have hr := (cycleExecReady_iff s).1 hs.1.1.1
  have h0 : s.regs.PSTATE.EL = 0#2 := hr.1.user.el0
  have hrme : featureAt s.regs .FEAT_RME = false := hr.2.1
  have hrun : CurrentSecurityState () s = SecurityStateAtEL EL0 s := by
    unfold CurrentSecurityState
    rw [Regime.bind_okS (show (readReg Register.PSTATE : SailM ProcState) s = .ok s.regs.PSTATE s from rfl), h0]
    rfl
  obtain ⟨v, t, hok, h1, h2, h3⟩ := securityStateAtEL0_same s hrme
  rw [hrun, hok]
  exact execInvW_same h1 h2 h3 hs

/-- Call-site form for the generator (`SysGen.okS.<model constant>`: `WriteFpOK W`, `nRW = 0`, model arguments). -/
theorem okS.ArmFull.Functions.CurrentSecurityState {W : Footprint} {sX : State}
    (_hFp : WriteFpOK W) (_ha64 : sX.regs.PSTATE.nRW = 0#1) (u : Unit) : Ps W sX (CurrentSecurityState u) :=
  currentSecurityState_ps

end

end IsaWitness.Std.Cycle.Proof.SysGen
