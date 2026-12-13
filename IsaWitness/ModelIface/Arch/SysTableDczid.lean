/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.SysTableFgt

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Exact EL0 DCZID row, including the regime-dependent DZP adjustment and draw sites. -/
-- CORE: combine two successive architectural writes to the same GPR and transport the intervening
-- regime queries.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.Forms.AddSubShift
namespace IsaWitness.Std.SysTable
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

private theorem liftBind {α β ε : Type} (m : SailM α) (k : α → SailM β) :
    ((liftM m : SailME ε α) >>= fun v => liftM (k v)) = liftM (m >>= k) := by
  funext s
  cases h : m s <;>
    simp [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk,
        ExceptT.bind,
      ExceptT.bindCont, Functor.map, EStateM.map, Bind.bind, EStateM.bind, h]

private theorem liftIte {α ε : Type} (p : Prop) [Decidable p] (x y : SailM α) :
    (if p then liftM x else liftM y : SailME ε α) = liftM (if p then x else y) := by
  split <;> rfl

private theorem liftPure {α ε : Type} (v : α) : (pure v : SailME ε α) = liftM (pure v : SailM α) :=
    rfl

omit hMF in
def dczidTailMon (t : BitVec 5) : SailM Unit := do
  let p ← readReg Register.PSTATE
  if p.EL == EL0 then
    (do
      let host ← IsInHost ()
      if host then
        (do
          let x ← X_read t.toNat 64
          let sctlr ← readReg Register.SCTLR_EL2
          let dzp := if _get_SCTLR_EL2_Type_DZE sctlr == 0#1 then 1#1 else 0#1
          X_set t.toNat 64 (Sail.BitVec.updateSubrange x 4 4 dzp))
      else
        (do
          let x ← X_read t.toNat 64
          let prohibited ←
            (do
              let sctlr ← readReg Register.SCTLR_EL1
              if _get_SCTLR_EL1_Type_DZE sctlr == 0#1 then
                pure true
              else
                if (← EL2Enabled ()) then
                  (do let hcr ← readReg Register.HCR_EL2; pure (_get_HCR_EL2_Type_TDZ hcr == 1#1))
                else pure false)
          let dzp := if prohibited then 1#1 else 0#1
          X_set t.toNat 64 (Sail.BitVec.updateSubrange x 4 4 dzp)))
  else
    (do
      let p ← readReg Register.PSTATE
      if p.EL == EL1 then
        (do
          let x ← X_read t.toNat 64
          let prohibited ←
            (do
              if (← EL2Enabled ()) then
                (do let hcr ← readReg Register.HCR_EL2; pure (_get_HCR_EL2_Type_TDZ hcr == 1#1))
              else pure false)
          let dzp := if prohibited then 1#1 else 0#1
          X_set t.toNat 64 (Sail.BitVec.updateSubrange x 4 4 dzp))
      else pure ())

theorem dczidTailM_eq (t : BitVec 5) : SailME.run (dczidTail t) = dczidTailMon t := by
  simp only [dczidTail, liftPure, liftBind, liftIte, runLift, dczidTailMon]

omit hMF in
def noDczvaAt (r : Regs) : Bool :=
  if hostAt r then _get_SCTLR_EL2_Type_DZE (Register.SCTLR_EL2.get r) == 0#1
  else _get_SCTLR_EL1_Type_DZE (Register.SCTLR_EL1.get r) == 0#1 ||
    (el2At r && _get_HCR_EL2_Type_TDZ (Register.HCR_EL2.get r) == 1#1)

omit hMF in
def dczidTailSites (r : Regs) : List Nat :=
  hostSites r ++ (if !hostAt r && _get_SCTLR_EL1_Type_DZE (Register.SCTLR_EL1.get r) != 0#1 then
      el2Sites r else [])

omit hMF in
def putDzp (r : Regs) (v : BitVec 64) : BitVec 64 :=
  Sail.BitVec.updateSubrange v 4 4 (if noDczvaAt r then 1#1 else 0#1)

theorem dczidTail_el0 (t : BitVec 5) (s : State) (hel : s.regs.PSTATE.EL = EL0)
    (h32 : Regime.noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    SailME.run (dczidTail t) s =
      .ok () { (skipState (dczidTailSites s.regs) s) with
        regs := writeX64 t (putDzp s.regs (rd64 t s.regs)) s.regs } := by
  rw [dczidTailM_eq]
  let u := skipState (hostSites s.regs) s
  have hu : u.regs = s.regs := skipState_regs _ _
  have ho : IsInHost () s = .ok (hostAt s.regs) u := isInHost_run s hel h32 h64
  have he : EL2Enabled () u = .ok (el2At s.regs) (skipState (el2Sites s.regs) u) := by
    have h := el2Query_run u (by rwa [hu]) (by rwa [hu])
    change EL2Enabled () u = .ok (el2At u.regs) (skipState (el2Sites u.regs) u) at h
    rwa [hu] at h
  have hp : (Register.PSTATE.get s.regs).EL = EL0 := hel
  simp only [dczidTailMon, Bind.bind, EStateM.bind, PreSail.readReg_apply, hp, beq_self_eq_true,
    ↓reduceIte, ho]
  have hread := Regs.x_read64_total_spec t.toNat u t.isLt
  change X_read t.toNat 64 u = .ok (rd64 t u.regs) u at hread
  rw [hu] at hread
  have hs1 : (Register.SCTLR_EL1.get u.regs) = Register.SCTLR_EL1.get s.regs := by rw [hu]
  have hs2 : (Register.SCTLR_EL2.get u.regs) = Register.SCTLR_EL2.get s.regs := by rw [hu]
  have hreg : (skipState (el2Sites s.regs) u).regs = s.regs := (skipState_regs _ _).trans hu
  have hs1r : (Register.SCTLR_EL1.get u.regs) = Register.SCTLR_EL1.get s.regs := by rw [hu]
  have hs2r : (Register.SCTLR_EL2.get u.regs) = Register.SCTLR_EL2.get s.regs := by rw [hu]
  cases hh : hostAt s.regs <;>
    simp only [hh, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, ite_true, EStateM.bind,
      hread, PreSail.readReg_apply, EStateM.pure, hs1r, hs2r, dczidTailSites,
      Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and]
  · cases hd : (_get_SCTLR_EL1_Type_DZE (Register.SCTLR_EL1.get s.regs) == 0#1) <;>
      cases he2 : el2At s.regs <;>
      simp only [hd, he2, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, ite_true, he, hu,
        hreg, skipState_regs, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
        Bool.false_or, Bool.true_or, xSetSpec, putDzp, noDczvaAt, hh, EStateM.bind,
        PreSail.readReg_apply, pure, EStateM.pure, bne, not_false_eq_true, not_true_eq_false] <;>
      simp [skipState, List.foldl_append, u]
  · simp [dczidTailSites, putDzp, noDczvaAt, hh, xSetSpec, hu, u]

theorem writeX64_read_write (t : BitVec 5) (v : BitVec 64) (f : BitVec 64 → BitVec 64) (r : Regs) :
    writeX64 t (f (rd64 t (writeX64 t v r))) (writeX64 t v r) =
      writeX64 t (f v) r := by
  by_cases hz : t.toNat = 31
  · simp [writeX64, hz]
  · have ht : t.toNat < 31 := by have := t.isLt; omega
    have hg : ((r.gpr.setIfInBounds t.toNat v)[t.toNat]?).getD 0 = v := by
      simp [getElem?_pos, Vector.getElem_setIfInBounds, ht]
    simp [writeX64, rd64, hz, hg, Vector.setIfInBounds, Vector.set_set, ht]

omit hMF in
def dczidValue (r : Regs) : BitVec 64 := putDzp r (__get_DCZID_EL0 (Register.DCZID_EL0.get r))

omit hMF in
def dczidReads : List Loc :=
  [.bBitVec_64 .DCZID_EL0, .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2, .bBitVec_64 .HCR_EL2,
    .bBitVec_64 .SCR_EL3, .field .FeatureImpl]

theorem dczidValue_agree (r r' : Regs) (h : Agree dczidReads r r') : dczidValue r = dczidValue r' :=
    by
  have hbank (k : Bank_BitVec_64) (hk : .bBitVec_64 k ∈ dczidReads) :
      r.bank_BitVec_64 k = r'.bank_BitVec_64 k := by
    apply readBankAgree k r r'
    intro l hl
    rw [List.mem_singleton.mp hl]
    exact h _ hk
  have hf := congrArg Regs.FeatureImpl (h (.field .FeatureImpl) (by simp [dczidReads]))
  change r.FeatureImpl = r'.FeatureImpl at hf
  simp only [dczidValue, putDzp, noDczvaAt, hostAt, el2At, hostBits, hasEL2, hasEL3, nonSecure,
    secureEL2, secureEL2Allowed, featureAt, Register.DCZID_EL0, Register.SCTLR_EL1,
        Register.SCTLR_EL2,
    Register.HCR_EL2, Register.SCR_EL3, RegisterRef.get, Regs.ref_BitVec_64]
  simp only [hf, hbank .DCZID_EL0 (by simp [dczidReads]), hbank .SCTLR_EL1 (by simp [dczidReads]),
    hbank .SCTLR_EL2 (by simp [dczidReads]), hbank .HCR_EL2 (by simp [dczidReads]),
    hbank .SCR_EL3 (by simp [dczidReads])]
  rfl

omit hMF in
def dczidSites (r : Regs) : List Nat := fgtReadSites r ++ dczidTailSites r

omit hMF in
def dczidReadRow : SysRow :=
  readRow UserSysReg.dczid_el0 dczidReads dczidValue dczidValue_agree
    (fun r => accessReady r && !fgtAt r (dczidReadBit r)) dczidSites

private theorem skipWithRegs (sites : List Nat) (s : State) (r : Regs) :
    skipState sites { s with regs := r } = { skipState sites s with regs := r } := by
  induction sites generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

theorem dczidRead_cases (t : BitVec 5) (s : State) (h : accessReady s.regs = true) :
    dczidReadRow.run t s =
      if fgtAt s.regs (dczidReadBit s.regs) then (trapProg (fgtReadSites s.regs) EL2 24).run s
      else .ok () (readEffect dczidReadRow t s) := by
  obtain ⟨hel, _, aa64, h32, htme⟩ := accessReady_fields s.regs h
  simp only [SysRow.run]
  rw [Regime.bind_okS (checkSystemAccess_off _ _ _ _ _ _ _ s htme)]
  change AArch64_SysRegRead 3 3 0 0 7 t.toNat s = _
  let data (r : Regs) := __get_DCZID_EL0 (Register.DCZID_EL0.get r)
  rw [Wrappers.dczid_el0_read, fgtReadExact t s dczidReadBit data _ _ hel h32 aa64 (dczidRead_body ·
      t)]
  cases ht : fgtAt s.regs (dczidReadBit s.regs) <;>
    simp only [ht, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, ite_true]
  let afterRead := skipState (fgtReadSites s.regs) s
  let rₓ := writeX64 t (data s.regs) s.regs
  let sₓ := { afterRead with regs := rₓ }
  have hp : rₓ.PSTATE.EL = EL0 := (xSet_preservesEL _ _ _).trans hel
  have hf : rₓ.FeatureImpl = s.regs.FeatureImpl := by unfold rₓ writeX64; split <;> rfl
  have hf64 : featureAt rₓ .FEAT_AA64EL0 = true := (featureAt_congr hf _).trans aa64
  have hf32 : Regime.noAArch32Above rₓ := by
      simpa only [Regime.noAArch32Above, featureAt_congr hf] using h32
  have hsites : dczidTailSites rₓ = dczidTailSites s.regs := by unfold rₓ writeX64; split <;> rfl
  have hd (v : BitVec 64) : putDzp rₓ v = putDzp s.regs v := by unfold rₓ writeX64; split <;> rfl
  change SailME.run (dczidTail t) sₓ = _
  rw [dczidTail_el0 t sₓ hp hf32 hf64]
  change EStateM.Result.ok () { (skipState (dczidTailSites rₓ) sₓ) with
    regs := writeX64 t (putDzp rₓ (rd64 t rₓ)) rₓ } = _
  simp only [hsites, hd, sₓ, rₓ, skipWithRegs, writeX64_read_write,
    readEffect, dczidReadRow, readRow, dczidSites, skipState_append]
  rfl

theorem dczidRead_sound : dczidReadRow.Sound := by
  apply readSound dczidReadRow rfl
  intro t s h
  obtain ⟨hready, ht⟩ := fgtNoTrap accessReady dczidReadBit s h
  rw [dczidRead_cases t s hready, ht]
  rfl

theorem dczidRead_trap (t : BitVec 5) (s : State) (h : accessReady s.regs = true)
    (ht : fgtAt s.regs (dczidReadBit s.regs) = true) :
    dczidReadRow.run t s = (trapProg (fgtReadSites s.regs) EL2 24).run s := by
  rw [dczidRead_cases t s h, ht]
  rfl


end
end IsaWitness.Std.SysTable
