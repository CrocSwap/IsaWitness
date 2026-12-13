/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.RdFrames

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 (EntryQ field reads, per step): the vector-offset step reads lowerUsing32, the SPSR step
reads nvAdjCond,
the EXLOCK step reads GetCurrentEXLOCKEN; each with the value it writes. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem voBlock_lo (el : BitVec 2) (off : Int) (u : State) (vo : Int) (u' : State)
    (h : voBlock el off u = .ok vo u') :
    (u.regs.PSTATE.EL.toNat < el.toNat → ∃ (ua : State) (b : Bool) (ub : State), cfg ua = cfg u ∧
      lowerUsing32 el ua = .ok b ub ∧ vo = off + (if b then 0x600 else 0x400)) ∧
    (¬ u.regs.PSTATE.EL.toNat < el.toNat → vo = if u.regs.PSTATE.SP = 1#1 then off + 0x200 else off)
        := by
  rw [voBlock_eq2] at h
  obtain ⟨b0, hb⟩ := undef_pure Undef.bool trivial (nextLabel 719 u) (bumpState 719 u)
  simp only [Undef.run] at hb
  by_cases hlt : u.regs.PSTATE.EL.toNat < el.toNat
  · simp [voBlock2, bind, EStateM.bind, readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
      EStateM.get, hlt,
      occLabel_run, hb, pure, EStateM.pure] at h
    refine ⟨fun _ => ?_, fun hn => absurd hlt hn⟩
    cases hl : lowerUsing32 el (bumpState 719 u) with
    | ok b ub =>
      rw [hl] at h
      simp only [EStateM.Result.ok.injEq] at h
      exact ⟨bumpState 719 u, b, ub, rfl, hl, h.1.symm⟩
    | error e ub => rw [hl] at h; nomatch h
  · simp [voBlock2, bind, EStateM.bind, readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
      EStateM.get, hlt,
      pure, EStateM.pure] at h
    exact ⟨fun hp => absurd hp hlt, fun _ => h.1.symm⟩

theorem spsrBlock_nv (el : BitVec 2) (rec : ExceptionRecord) (u : State) (spsr : BitVec 64) (u' :
    State)
    (h : spsrBlock el rec u = .ok spsr u') :
    ∃ (psr : BitVec 64) (ua : State) (b : Bool) (ub : State),
      GetPSRFromPSTATE .AArch64_NonDebugState 64 u = .ok psr ua ∧ cfg ua = cfg u ∧
      nvAdjCond el ua = .ok b ub ∧
      spsrBti rec (if b then Sail.BitVec.updateSubrange psr 3 2 0b10#2 else psr) ub = .ok spsr u' :=
          by
  rw [spsrBlock_eq1] at h
  obtain ⟨psr, ua, h1, h⟩ := bind_ok h
  rw [spsrMid_eq] at h
  obtain ⟨sp, uc, h2, h3⟩ := bind_ok h
  obtain ⟨b, ub, h4, h5⟩ := bind_ok h2
  simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at h5
  obtain ⟨rfl, rfl⟩ := h5
  have hc := gpsr_cfg u; rw [h1] at hc
  exact ⟨psr, ua, b, ub, h1, hc, h4, h3⟩

theorem gcs5_exl (el : BitVec 2) (u : State) (u' : State) (h : gcs5 el u = .ok () u')
    (hg : HaveGCS () u = .ok true u) (hel : u.regs.PSTATE.EL = el) :
    ∃ (b : Bool) (ub : State), GetCurrentEXLOCKEN () u = .ok b ub ∧
      u'.regs.PSTATE = { ub.regs.PSTATE with EXLOCK := if b then 1#1 else 0#1 } := by
  cases hx : GetCurrentEXLOCKEN () u with
  | error e ub =>
    simp [gcs5, bind, EStateM.bind, hg, readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
        EStateM.get, hel,
      pure, EStateM.pure, hx] at h
  | ok b ub =>
    refine ⟨b, ub, rfl, ?_⟩
    cases b <;>
    simp [gcs5, bind, EStateM.bind, hg, readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
        EStateM.get, hel,
      pure, EStateM.pure, hx, writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet] at h ⊢
    all_goals (cases h; rfl)
end IsaWitness.Std.Exception
