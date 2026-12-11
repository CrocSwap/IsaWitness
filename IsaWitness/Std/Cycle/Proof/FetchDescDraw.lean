/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.Std.Arch.Fetch.FetchStmt
public import IsaWitness.Std.Arch.Memory.Internal.MpamIFetch

/-! The IFETCH access-descriptor query changes the oracle state. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Mem

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false


private theorem skipState_getD_ge (ks : List Nat) (s : State) (k : Nat) :
    s.choiceOcc.getD k 0 ≤ (skipState ks s).choiceOcc.getD k 0 := by
  induction ks generalizing s with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    refine Nat.le_trans ?_ (ih (bumpState j s))
    simp only [bumpState, Std.ExtHashMap.getD_insert]
    split <;> rename_i h
    · simp only [beq_iff_eq] at h; subst h; exact Nat.le_succ _
    · exact Nat.le_refl _


private theorem drawAccess (l : ChoiceLabel) (s : State) :
    ∃ a, undefined_AccessDescriptor l () s = .ok a s := by
  simp only [undefined_AccessDescriptor, undefined_AccessType, undefined_SecurityState,
    undefined_MemAtomicOp, undefined_CacheOp, undefined_CacheOpScope, undefined_CacheType,
    undefined_VARange, undefined_MPAMinfo, undefined_PARTIDspaceType,
    internal_pick_at, PreSail.internal_pick_at, bind, EStateM.bind, undefined_bool_at,
    PreSail.undefined_bool_at, undefined_bitvector_at, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]
  exact ⟨_, rfl⟩

public section

-- CORE: `NewAccDesc` draws at oracle site 769 first, and no later step lowers an occurrence count.
/-- The IFETCH descriptor query always advances the oracle occurrence count of site 769, so it never returns its
input state: `CreateAccDescIFetch () s = .ok acc s` has no solution at EL0 (AArch64, no AArch32 above EL0,
valid security encoding). A cycle statement should quantify the descriptor as `ifetchAcc s = some acc`. -/
theorem createAccDescIFetch_ne_self (s : State) (acc : AccessDescriptor)
    (hel : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hn : s.regs.PSTATE.nRW = 0#1) (valid : SecurityEncodingValid s.regs) :
    CreateAccDescIFetch () s ≠ .ok acc s := by
  let t := bumpState 769 s
  let u := security0State t
  have ht : t.regs = s.regs := bump_regs _ _
  have huEq : u = skipState (security0Sites t.regs) t := security0State_eq t (ht.symm ▸ h32)
  have hu : u.regs = s.regs := by rw [huEq]; exact (skipState_regs _ _).trans ht
  have sec : SecurityStateAtEL EL0 t = .ok (security0 s.regs) u := by
    rw [securityStateAtEL0_run t (ht.symm ▸ h32) (ht.symm ▸ valid), ht]
  have mpam : GenMPAMcurEL .AccessType_IFETCH u =
      .ok (mpamIFetch0 s.regs) (skipState (mpamIFetch0Sites s.regs) u) := by
    unfold GenMPAMcurEL
    have read : (readReg Register.PSTATE : SailM ProcState) u = .ok s.regs.PSTATE u := by
      change EStateM.Result.ok u.regs.PSTATE u = _
      rw [hu]
    simp only [bind, EStateM.bind, read, hel, genMpamIFetch_run _ h32 h64 u hu valid hn]
  obtain ⟨sample, draw⟩ := drawAccess (nextLabel 769 s) t
  have read : (readReg Register.PSTATE : SailM ProcState) t = .ok s.regs.PSTATE t := by
    change EStateM.Result.ok t.regs.PSTATE t = _
    rw [ht]
  intro h
  unfold CreateAccDescIFetch NewAccDesc at h
  simp only [bind, EStateM.bind, occLabel_run, show bumpState 769 s = t from rfl, draw,
    read, hel, sec, mpam, pure, EStateM.pure] at h
  have hs : skipState (mpamIFetch0Sites s.regs) u = s := (EStateM.Result.ok.inj h).2
  have hge : s.choiceOcc.getD 769 0 + 1 ≤ s.choiceOcc.getD 769 0 := by
    have h1 : t.choiceOcc.getD 769 0 = s.choiceOcc.getD 769 0 + 1 := by
      simp [t, bumpState]
    have h2 := skipState_getD_ge (security0Sites t.regs) t 769
    have h3 := skipState_getD_ge (mpamIFetch0Sites s.regs) u 769
    rw [← huEq] at h2
    rw [hs] at h3
    omega
  omega

end

end IsaWitness.Std.Cycle.Proof
