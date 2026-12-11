/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.VheWitness
public import IsaWitness.Std.Arch.Exception.LowerSecurity
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

/-- A released non-secure EL0 state reports its actual current security state. -/
theorem gb10_currentSecurity_el0_nonSecure (s : State) (user : Debug.UserCtx s) (ns : NonSecureCycle s.regs) :
    ∃ t, CurrentSecurityState () s = .ok .SS_NonSecure t ∧ t.regs = s.regs := by
  · obtain ⟨value, t, ran, rfl, same⟩ := show
        Runs (CurrentSecurityState ()) s (fun value t => value = .SS_NonSecure ∧ t.regs = s.regs) from by
      unfold CurrentSecurityState
      refine Runs.bind ⟨s.regs.PSTATE, s, rfl, ?_⟩
      exact securityLowerNS s _ ns.1 ns.2.1 ns.2.2 user.noAArch32Above user.aa64el0
        (by rw [user.el0]; decide) (fun h => by rw [user.el0] at h; cases h)
    exact ⟨t, ran, same⟩

private theorem hostQuery_true (s : State) (user : Debug.UserCtx s)
    (host : SimdAccess.hostAt s.regs = true) :
    ∃ t, ELIsInHost EL0 s = .ok true t ∧ t.regs = s.regs := by
  refine ⟨(elIsInHost0 s).2, ?_, elIsInHost0_regs s⟩
  have source := elIsInHost0_run s
  have facts := congrArg (·.1) (SimdAccess.hostSites_eq s user.noAArch32Above user.aa64el0)
  change (elIsInHost0 s).1 = SimdAccess.hostAt s.regs at facts
  rwa [facts, host] at source

/-- VHE and ordinary NonSecure EL0 give the model's EL2&0 translation regime. -/
theorem gb10_translationRegime_vhe (s : State) (user : Debug.UserCtx s)
    (ns : NonSecureCycle s.regs) (host : SimdAccess.hostAt s.regs = true) :
    ∃ t, TranslationRegime EL0 s = .ok .Regime_EL20 t ∧ t.regs = s.regs := by
  obtain ⟨u, secure, same⟩ := gb10_currentSecurity_el0_nonSecure s user ns
  obtain ⟨t, hosted, regs⟩ := hostQuery_true u (userCtx_congr user same) (same.symm ▸ host)
  refine ⟨t, ?_, regs.trans same⟩
  unfold TranslationRegime
  simp only [show (EL0 == EL3) = false from rfl,
    show (EL0 == EL2) = false from rfl, show (EL0 == EL1) = false from rfl,
    show (EL0 == EL0) = true from rfl, Bool.false_eq_true, ↓reduceIte, bind_assoc,
    Regime.bind_okS secure, Regime.bind_okS hosted, pure_bind,
    show (SecurityState.SS_NonSecure == SecurityState.SS_Secure) = false from rfl]
  rfl

theorem gb10_s1Regime_vhe (s : State) (user : Debug.UserCtx s)
    (has3 : haveEL s.regs EL3 = true) (host : SimdAccess.hostAt s.regs = true) :
    ∃ t, S1TranslationRegime EL0 s = .ok EL2 t ∧ t.regs = s.regs := by
  let checked := elUsing EL3 s
  have using64 : checked.1 = false := elUsing_false EL3 s user.noAArch32Above el3_ne
  have same : checked.2.regs = s.regs := elUsing_regs EL3 s
  obtain ⟨t, hosted, regs⟩ := hostQuery_true checked.2 (userCtx_congr user same) (same.symm ▸ host)
  have vhe : featureAt checked.2.regs .FEAT_VHE = true := by
    rw [same]
    unfold SimdAccess.hostAt at host
    simp only [Bool.and_eq_true] at host
    exact host.1.1
  have hostPair : elIsInHost0 checked.2 = (true, t) := by
    have primitive := elIsInHost0_run checked.2
    rw [hosted] at primitive
    exact Prod.ext ((EStateM.Result.ok.inj primitive).1.symm) ((EStateM.Result.ok.inj primitive).2.symm)
  refine ⟨t, ?_, regs.trans same⟩
  rw [s1Regime0_run]
  simp only [s1Regime0, has3, ↓reduceIte, show elUsing EL3 s = checked from rfl, using64,
    Bool.false_eq_true, vhe, hostPair]

end IsaWitness.Chip.GB10
end
