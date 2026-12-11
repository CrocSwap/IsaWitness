/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Branch.GcsPlan
public import IsaWitness.Std.Model.Agree
public import IsaWitness.Std.Forms.System.DsbBody.Defs
import all IsaWitness.Std.Forms.System.DsbBody.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.Forms.Branch
namespace IsaWitness.Std.Forms.System.DsbBody

set_option autoImplicit false
set_option maxRecDepth 8192

private theorem allReads {r t : Regs} (h : Agree reads r t) :
    r.FeatureImpl = t.FeatureImpl ∧ r.TSTATE = t.TSTATE ∧
    r.bank_BitVec_64 .SCR_EL3 = t.bank_BitVec_64 .SCR_EL3 ∧
    r.bank_BitVec_64 .HCRX_EL2 = t.bank_BitVec_64 .HCRX_EL2 := by
  have tx := congrArg (fun q : Regs => q.TSTATE) (h (.field .TSTATE) (by decide))
  change r.TSTATE = t.TSTATE at tx
  exact ⟨agree_features h (by decide), tx,
    agree_b64 h _ (by decide), agree_b64 h _ (by decide)⟩

theorem prog_reads (alias : DSBAlias) (domain : MBReqDomain) (nxs : Bool) (types : MBReqTypes) :
    (prog alias domain nxs types).Reads reads := by
  have plain : ∀ n : Bool, (barrier domain types (fun _ => n)).Reads reads :=
    fun _ => .call (fun _ _ _ => rfl) (fun _ => .done)
  have sites : ∀ r t, Agree reads r t → extraSites r = extraSites t := by
    intro r t h
    obtain ⟨f, _, scr, _⟩ := allReads h
    simp only [extraSites, hcrxAvailable, el2Sites, hasEL2, hasEL3, nonSecure, secureEL2,
      featureAt_congr f, Register.SCR_EL3, Regs.ref_BitVec_64, scr]
    rfl
  have dynamic : (barrier domain types (fun s => effectiveNxs s.regs)).Reads reads := by
    refine .call ?_ (fun _ => .done)
    intro s t h
    obtain ⟨f, _, scr, hcrx⟩ := allReads h
    simp only [effectiveNxs, hcrxAvailable, el2At, hasEL2, hasEL3, nonSecure, secureEL2, secureEL2Allowed,
      featureAt_congr f, Register.SCR_EL3, Register.HCRX_EL2, Regs.ref_BitVec_64, scr, hcrx]
  cases alias
  case DSBAlias_SSBB => exact .call (fun _ _ _ => rfl) (fun _ => .done)
  case DSBAlias_PSSBB => exact .done
  case DSBAlias_DSB =>
    refine .test ?_ (.call (fun _ _ _ => rfl) (fun _ => .done)) ?_
    · intro s t h
      obtain ⟨f, tx, _, _⟩ := allReads h
      simp only [inTransaction, featureAt_congr f, tx]
    · cases nxs
      · exact .skip sites dynamic
      · exact plain true

private theorem endAfter {α : Type} (m : SailM α) (k : α → SailM Unit) (s : State)
    (h : ∀ a s, ∃ e t, k a s = .error e t) : ∃ e t, (m >>= k) s = .error e t := by
  cases q : m s with
  | ok v u => simpa only [bind, EStateM.bind, q] using h v u
  | error e u => exact ⟨e, u, by simp only [bind, EStateM.bind, q]⟩

private theorem transactionExits (s : State) : ∃ e t, Call.failDsbTransaction.run s = .error e t := by
  change ∃ e t, FailTransaction .TMFailure_ERR false s = .error e t
  unfold FailTransaction FailTransaction__1
  repeat' first | (exact ⟨_, _, rfl⟩) | (intro a) | (apply endAfter) | (split)

private noncomputable def normal (domain : MBReqDomain) (nXS : Bool) (types : MBReqTypes) : SailM Unit := do
  let w__4 ← (( do
    if (((! nXS) : Bool) : Bool)
    then
      (do
        (HaveFeatXS ()))
    else (pure false) ) : SailM Bool )
  let nXS ← (( do
    if (w__4 : Bool)
    then
      (do
        if ((← do
             if ((← do
                  if ((← do
                       let w__5 ← (( do readReg PSTATE ) : SailM ProcState )
                       (pure (((w__5.EL == EL0) : Bool)))) : Bool)
                  then (pure true)
                  else
                    (do
                      let w__6 ← (( do readReg PSTATE ) : SailM ProcState )
                      (pure (((w__6.EL == EL1) : Bool))))) : Bool)
             then
               (do
                 (IsHCRXEL2Enabled ()))
             else (pure false)) : Bool)
        then
          (do
            let w__10 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
            (pure ((((_get_HCRX_EL2_Type_FnXS w__10) == 1#1) : Bool))))
        else (pure false))
    else (pure (nXS)) ) : SailM Bool )
  ((Call.barrier (.Barrier_DSB { domain := domain, types := types, nXS := nXS })).run)

private theorem skipState_nil (s : State) : skipState [] s = s := rfl

private theorem normal_run (domain : MBReqDomain) (nxs : Bool) (types : MBReqTypes)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (if nxs then barrier domain types (fun _ => true)
      else Prog.skip extraSites (barrier domain types (fun s => effectiveNxs s.regs))).run s =
      normal domain nxs types s := by
  have hRead (t : State) : readReg HCRX_EL2 t = .ok (Register.HCRX_EL2.get t.regs) t := rfl
  have hEl : (Register.PSTATE.get s.regs).EL = EL0 := cfg.el0
  have hp := hcrxPlan s cfg
  cases nxs
  · cases hf : featureAt s.regs .FEAT_XS
    · simp only [Bool.false_eq_true, ↓reduceIte, normal, Bool.not_false, HaveFeatXS, feature_run, hf,
        bind, EStateM.bind, pure, EStateM.pure, Prog.run_skip, extraSites, Bool.false_and,
        skipState, List.foldl, barrier, Prog.run_call, effectiveNxs, Prog.run_done]
      rfl
    · cases hx : hcrxAvailable s.regs <;> cases h2 : el2At s.regs <;>
        simp only [Bool.false_eq_true, ↓reduceIte, normal, Bool.not_false, HaveFeatXS, feature_run, hf,
          bind, EStateM.bind, pure, EStateM.pure, Prog.run_skip, extraSites, hf, hx, h2, Bool.true_and,
          Bool.false_and, Bool.true_or, skipState_nil, barrier, Prog.run_call, effectiveNxs,
          Prog.run_done, PreSail.readReg_apply, hEl, beq_self_eq_true, hp, hRead,
          show skipState (el2Sites s.regs) s = BtiStep.bumpsState (el2Sites s.regs) s from rfl,
          BtiStep.bumpsState_regs, Call.run, PreSail.sail_barrier, PreSail.logEvent]
      all_goals try rfl
  · rfl

private noncomputable def model (alias' : DSBAlias) (domain : MBReqDomain)
    (nXS__arg : Bool) (types : MBReqTypes) : SailM Unit := do
  let nXS : Bool := nXS__arg
  match alias' with
  | .DSBAlias_SSBB =>
    (do
      ((Call.barrier (.Barrier_SSBB ())).run))
  | .DSBAlias_PSSBB => (pure ((SpeculativeStoreBypassBarrierToPA ())))
  | .DSBAlias_DSB =>
    (do
      let w__2 ← (( do
        if ((← do
             (HaveTME ())) : Bool)
        then
          (do
            let w__1 ← (( do readReg TSTATE ) : SailM TMState )
            (pure (((w__1.depth >b 0) : Bool))))
        else (pure false) ) : SailM Bool )
      if (w__2 : Bool)
      then
        (do
          ((Call.failDsbTransaction).run))
      else (pure (()))
      normal domain nXS types)

private theorem model_eq (alias : DSBAlias) (domain : MBReqDomain) (nxs : Bool) (types : MBReqTypes) :
    model alias domain nxs types = execute_aarch64_instrs_system_barriers_dsb alias domain nxs types := rfl

theorem prog_run (alias : DSBAlias) (domain : MBReqDomain) (nxs : Bool) (types : MBReqTypes)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (prog alias domain nxs types).run s =
      execute_aarch64_instrs_system_barriers_dsb alias domain nxs types s := by
  rw [← model_eq]
  cases alias
  case DSBAlias_SSBB => rfl
  case DSBAlias_PSSBB => rfl
  case DSBAlias_DSB =>
    have tx (t : State) : readReg TSTATE t = .ok t.regs.TSTATE t := rfl
    cases hf : featureAt s.regs .FEAT_TME <;> cases ht : (s.regs.TSTATE.depth >b 0) <;>
      simp only [prog, model, HaveTME, feature_run, hf, tx, ht, bind, EStateM.bind, Prog.run_test,
        inTransaction, pure, EStateM.pure, Bool.false_and, Bool.true_and, Bool.false_eq_true,
        ↓reduceIte, Prog.run_call, Prog.run_done]
    · exact normal_run domain nxs types s cfg
    · exact normal_run domain nxs types s cfg
    · exact normal_run domain nxs types s cfg
    · obtain ⟨e, t, h⟩ := transactionExits s
      simp only [h]

end IsaWitness.Std.Forms.System.DsbBody
