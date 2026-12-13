/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.BigEndian.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.BigEndian.Defs
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AtomicReads
public import IsaWitness.ModelIface.Core.P.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

public section

/-!
# LOAD/STORE kit: `BigEndian` at EL0

Evaluates `BigEndian acctype` at EL0 (`NormalEL0` / `MemReady`) when `acctype ≠ AccessType_NV2`:
bumps site `739`, skips `regime0Sites r ++ [667]` via `SCTLR_read__1 ()`, and reads
`_get_SCTLRType_E0E (sctlr0 r) != 0#1`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep IsaWitness.Std.MemStep
    IsaWitness.Std.Mem
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.BigEnd
noncomputable section

theorem bigEndState_regs (s : State) : (bigEndState s).regs = s.regs := by
  simp [bigEndState, skipState_regs, bump_regs]

theorem bigEndian_run (acctype : AccessType) (hNotNV2 : (acctype == AccessType.AccessType_NV2) =
    false)
    (s : State) (hm : MemReady s) :
    BigEndian acctype s = .ok (bigEnd0 s.regs) (bigEndState s) := by
  unfold BigEndian
  refine (bind_okS (s' := bumpState 739 s)
    (a := oracleChoiceSource.chooseAt .bool (nextLabel 739 s) s.choiceState) ?_).trans ?_
  · simp only [bind, EStateM.bind, occLabel_run, undefined_bool_at, PreSail.undefined_bool_at,
      PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get]
    rfl
  have hm1 : MemReady (bumpState 739 s) := memReady_of_regs_eq (s := s) rfl hm
  have hnv2 : (do pure ((← HaveNV2Ext ()) && (acctype == AccessType.AccessType_NV2))) (bumpState 739
      s) =
      .ok false (bumpState 739 s) := by
    unfold HaveNV2Ext
    refine (bind_okS (feature_run .FEAT_NV2 (bumpState 739 s))).trans ?_
    simp [hNotNV2, pure, EStateM.pure]
  refine (bind_okS hnv2).trans ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine (bind_okS (IsaWitness.Std.usingAArch32_run (bumpState 739 s) hm1.nRW hm1.aa64el0)).trans ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine (bind_okS (x := readReg Register.PSTATE) (a := (bumpState 739 s).regs.PSTATE)
    (s' := bumpState 739 s) rfl).trans ?_
  have hel : ((bumpState 739 s).regs.PSTATE.EL == EL0) = true := by simp [hm1.el0, EL0]
  simp only [hel, ↓reduceIte]
  refine (bind_okS (sctlr1_run (bumpState 739 s) hm1.el0 hm1.noAArch32Above hm1.aa64el0)).trans ?_
  rfl

theorem bigEndProg_run (acctype : AccessType) (hNotNV2 : (acctype == AccessType.AccessType_NV2) =
    false)
    (m : Bool → SailM Unit) (k : Bool → Prog) (s : State) (hm : MemReady s)
    (hk : m (bigEnd0 s.regs) (bigEndState s) = (k (bigEnd0 s.regs)).run (bigEndState s)) :
    (BigEndian acctype >>= m) s = (bigEndProg k).run s := by
  have hst : skipState (regime0Sites (bumpState 739 s).regs ++ [667]) (bumpState 739 s) =
      bigEndState s := by
    rw [skipState_append]; rfl
  simp only [bigEndProg, Prog.run_bump, Prog.run_skip, hst, Prog.run_peek, bigEndState_regs]
  exact (bind_okS (bigEndian_run acctype hNotNV2 s hm)).trans hk

theorem bigEnd0_agree {r₁ r₂ : Regs} (h : Agree ldstReads r₁ r₂) :
    bigEnd0 r₁ = bigEnd0 r₂ := by
  have hs1 :=
    agree_b64 h .SCTLR_EL1 (List.mem_append_right _ (by decide))
  have hs2 :=
    agree_b64 h .SCTLR_EL2 (List.mem_append_right _ (by decide))
  simp [bigEnd0, sctlr0, agree_hostAt h, Register.SCTLR_EL1, Register.SCTLR_EL2, Regs.ref_BitVec_64,
      hs1, hs2]

theorem bigEndProg_reads {k : Bool → Prog} (hk : ∀ b, (k b).Reads ldstReads) :
    (bigEndProg k).Reads ldstReads :=
  .bump <| .skip (fun _ _ h => by simp [regime0Sites, agree_hasEL3 h, agree_hostSites h]) <|
    .peek (fun _ _ h => bigEnd0_agree h) hk

theorem bigEndian_run' (acctype : AccessType) (hNotNV2 : (acctype == AccessType.AccessType_NV2) =
    false)
    (s : State) (hp : bigEndPre s.regs) :
    BigEndian acctype s = .ok (bigEnd0 s.regs) (bigEndState s) := by
  rcases hp with ⟨hel0, hnrw, h32, h64⟩
  unfold BigEndian
  refine (bind_okS (s' := bumpState 739 s)
    (a := oracleChoiceSource.chooseAt .bool (nextLabel 739 s) s.choiceState) ?_).trans ?_
  · simp only [bind, EStateM.bind, occLabel_run, undefined_bool_at, PreSail.undefined_bool_at,
      PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get]
    rfl
  have hnv2 : (do pure ((← HaveNV2Ext ()) && (acctype == AccessType.AccessType_NV2))) (bumpState 739
      s) =
      .ok false (bumpState 739 s) := by
    unfold HaveNV2Ext
    refine (bind_okS (feature_run .FEAT_NV2 (bumpState 739 s))).trans ?_
    simp [hNotNV2, pure, EStateM.pure]
  refine (bind_okS hnv2).trans ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine (bind_okS (IsaWitness.Std.usingAArch32_run (bumpState 739 s) hnrw h64)).trans ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine (bind_okS (x := readReg Register.PSTATE) (a := (bumpState 739 s).regs.PSTATE)
    (s' := bumpState 739 s) rfl).trans ?_
  have hel0' : (bumpState 739 s).regs.PSTATE.EL = 0#2 := hel0
  have hel : ((bumpState 739 s).regs.PSTATE.EL == EL0) = true := by simp [hel0', EL0]
  simp only [hel, ↓reduceIte]
  refine (bind_okS (sctlr1_run (bumpState 739 s) hel0 h32 h64)).trans ?_
  rfl

private theorem skipState_mem (ks : List Nat) (s : State) : (skipState ks s).mem = s.mem := by
  induction ks generalizing s with | nil => rfl | cons k ks ih => exact ih (bumpState k s)
private theorem skipState_tags (ks : List Nat) (s : State) : (skipState ks s).tags = s.tags := by
  induction ks generalizing s with | nil => rfl | cons k ks ih => exact ih (bumpState k s)
private theorem skipState_events (ks : List Nat) (s : State) : (skipState ks s).events = s.events :=
    by
  induction ks generalizing s with | nil => rfl | cons k ks ih => exact ih (bumpState k s)

private theorem skipState_with_regs (ks : List Nat) (s : State) (r : Regs) :
    skipState ks { s with regs := r } = { skipState ks s with regs := r } := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem bigEndState_with_regs (s : State) (r : Regs) (h : Agree ldstReads s.regs r) :
    bigEndState { s with regs := r } = { bigEndState s with regs := r } := by
  unfold bigEndState
  have hsites : regime0Sites r = regime0Sites s.regs := by
    simp [regime0Sites, agree_hasEL3 h, agree_hostSites h]
  change bumpState 667 (skipState (regime0Sites r) (bumpState 739 { s with regs := r })) = _
  rw [hsites]
  have h1 : bumpState 739 { s with regs := r } = { bumpState 739 s with regs := r } := rfl
  rw [h1, skipState_with_regs]
  rfl

-- (v2.5b) `BigEndian` never writes registers, from any state, on every result.
source_projection_frame bigEndian_regs_frame : fun (acctype : AccessType) =>
    BigEndian acctype using bigEndRegs

/-- `BigEndian acctype` (for `acctype ≠ AccessType_NV2`) as a v2.5 `RegQuery Bool` with declared
  reads `ldstReads`. -/
def bigEndianQuery (acctype : AccessType) (hNotNV2 : (acctype == AccessType.AccessType_NV2) = false)
    :
    RegQuery Bool where
  run := BigEndian acctype
  reads := ldstReads
  pre := bigEndPre
  declared := ⟨
    fun s hp => by
      exact ⟨bigEnd0 s.regs, bigEndState s, bigEndian_run' acctype hNotNV2 s hp,
        bigEndState_regs s, skipState_mem _ _, skipState_tags _ _, skipState_events _ _⟩,
    fun s r hp1 hp2 hag v s' hrun => by
      have h1 := bigEndian_run' acctype hNotNV2 s hp1
      rw [h1] at hrun; cases hrun
      have h2 := bigEndian_run' acctype hNotNV2 { s with regs := r } hp2
      rw [h2, bigEnd0_agree hag, bigEndState_with_regs s r hag]
  ⟩
  frame s := by
    have h := bigEndian_regs_frame acctype s
    revert h; cases BigEndian acctype s <;> exact id

end
end IsaWitness.Std.LdstKit.BigEnd
