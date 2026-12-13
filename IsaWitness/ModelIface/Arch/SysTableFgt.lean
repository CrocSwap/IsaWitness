/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.SysTableFgt.Defs
import IsaWitness.ModelIface.Arch.SysTableFgt.Defs
public import IsaWitness.ModelIface.Arch.SysTableRows
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Fine-grained EL0 system-register traps and exact TPIDR/TPIDRRO rows. -/
-- CORE: factor the source FGT checks, preserving the exact EL2 query sites and exception-entry
-- state.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.SysTable
noncomputable section

theorem fgtModel_run (s : State) (trap : BitVec 1)
    (h32 : Regime.noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    fgtModel (Register.SCR_EL3.get s.regs) trap s =
      .ok (fgtAt s.regs trap) (skipState (el2Sites s.regs) s) := by
  let u := skipState (el2Sites s.regs) s
  have hu : u.regs = s.regs := skipState_regs _ _
  have he : EL2Enabled () s = .ok (el2At s.regs) u := el2Query_run s h32 h64
  have hf : IsFeatureImplemented .FEAT_FGT u = .ok (featureAt s.regs .FEAT_FGT) u := by
    rw [feature_run, hu]
  have hl : HaveEL EL3 u = .ok (hasEL3 s.regs) u := by rw [Regime.haveEL_run, hu, haveEL3_eq _ h32]
  cases heAt : el2At s.regs <;> cases hh : hostBits s.regs <;> cases hfeat : featureAt s.regs
      .FEAT_FGT <;>
    have hh' := hh <;> simp [hostBits] at hh' <;>
    simp [fgtModel, fgtAt, Bind.bind, EStateM.bind, he, heAt, hf, hl, hh, hh', hfeat,
      pure, EStateM.pure, PreSail.readReg_apply, hu, u]

theorem tpidrRead_body (el : BitVec 2) (t : BitVec 5) (s : State)
    (hel : s.regs.PSTATE.EL = EL0) :
    TPIDR_EL0_SysRegRead_512297cd575d98fa el 3#2 3#3 13#4 2#3 0#4 t.toNat s =
      (do let trap ← fgtModel (Register.SCR_EL3.get s.regs) (tpidrReadBit s.regs)
          if trap then AArch64_SystemAccessTrap EL2 24
          else (do let v ← readReg Register.TPIDR_EL0; X_set t.toNat 64 v) : SailM Unit) s := by
  rw [TPIDR_EL0_SysRegRead_512297cd575d98fa,
    Regime.bind_okS (show readReg Register.PSTATE s = .ok (Register.PSTATE.get s.regs) s from rfl),
    Regime.bind_okS (show readReg Register.SCR_EL3 s = .ok (Register.SCR_EL3.get s.regs) s from
                       rfl),
    Regime.bind_okS (show readReg Register.HFGRTR_EL2 s = .ok (Register.HFGRTR_EL2.get s.regs) s
                       from rfl)]
  simp only [pstate_get, hel, beq_self_eq_true, ↓reduceIte, fgtModel, tpidrReadBit, bind_assoc,
      pure_bind]
  rfl

theorem tpidrroRead_body (el : BitVec 2) (t : BitVec 5) (s : State)
    (hel : s.regs.PSTATE.EL = EL0) :
    TPIDRRO_EL0_SysRegRead_914a0b925fac624e el 3#2 3#3 13#4 3#3 0#4 t.toNat s =
      (do let trap ← fgtModel (Register.SCR_EL3.get s.regs) (tpidrroReadBit s.regs)
          if trap then AArch64_SystemAccessTrap EL2 24
          else (do let v ← readReg Register.TPIDRRO_EL0; X_set t.toNat 64 v) : SailM Unit) s := by
  rw [TPIDRRO_EL0_SysRegRead_914a0b925fac624e,
    Regime.bind_okS (show readReg Register.PSTATE s = .ok (Register.PSTATE.get s.regs) s from rfl),
    Regime.bind_okS (show readReg Register.SCR_EL3 s = .ok (Register.SCR_EL3.get s.regs) s from
                       rfl),
    Regime.bind_okS (show readReg Register.HFGRTR_EL2 s = .ok (Register.HFGRTR_EL2.get s.regs) s
                       from rfl)]
  simp only [pstate_get, hel, beq_self_eq_true, ↓reduceIte, fgtModel, tpidrroReadBit, bind_assoc,
      pure_bind]
  rfl

theorem tpidrWrite_body (el : BitVec 2) (t : BitVec 5) (s : State)
    (hel : s.regs.PSTATE.EL = EL0) :
    TPIDR_EL0_SysRegWrite_0cc7097850c46a2a el 3#2 3#3 13#4 2#3 0#4 t.toNat s =
      (do let trap ← fgtModel (Register.SCR_EL3.get s.regs) (tpidrWriteBit s.regs)
          if trap then AArch64_SystemAccessTrap EL2 24
          else (do let v ← X_read t.toNat 64; writeReg Register.TPIDR_EL0 v) : SailM Unit) s := by
  rw [TPIDR_EL0_SysRegWrite_0cc7097850c46a2a,
    Regime.bind_okS (show readReg Register.PSTATE s = .ok (Register.PSTATE.get s.regs) s from rfl),
    Regime.bind_okS (show readReg Register.SCR_EL3 s = .ok (Register.SCR_EL3.get s.regs) s from
                       rfl),
    Regime.bind_okS (show readReg Register.HFGWTR_EL2 s = .ok (Register.HFGWTR_EL2.get s.regs) s
                       from rfl)]
  simp only [pstate_get, hel, beq_self_eq_true, ↓reduceIte, fgtModel, tpidrWriteBit, bind_assoc,
      pure_bind]
  rfl

theorem dczidRead_body (el : BitVec 2) (t : BitVec 5) (s : State)
    (hel : s.regs.PSTATE.EL = EL0) :
    DCZID_EL0_SysRegRead_9bb2971f34b1558f el 3#2 3#3 0#4 7#3 0#4 t.toNat s =
      (do let trap ← fgtModel (Register.SCR_EL3.get s.regs) (dczidReadBit s.regs)
          if trap then AArch64_SystemAccessTrap EL2 24
          else (do let v ← readReg Register.DCZID_EL0; X_set t.toNat 64 (__get_DCZID_EL0 v)) : SailM
                 Unit) s := by
  rw [DCZID_EL0_SysRegRead_9bb2971f34b1558f,
    Regime.bind_okS (show readReg Register.PSTATE s = .ok (Register.PSTATE.get s.regs) s from rfl),
    Regime.bind_okS (show readReg Register.SCR_EL3 s = .ok (Register.SCR_EL3.get s.regs) s from
                       rfl),
    Regime.bind_okS (show readReg Register.HFGRTR_EL2 s = .ok (Register.HFGRTR_EL2.get s.regs) s
                       from rfl)]
  simp only [pstate_get, hel, beq_self_eq_true, ↓reduceIte, fgtModel, dczidReadBit, bind_assoc,
      pure_bind]
  rfl

theorem skipState_append (a b : List Nat) (s : State) :
    skipState (a ++ b) s = skipState b (skipState a s) :=
  List.foldl_append ..

theorem fgtReadExact (t : BitVec 5) (s : State)
    (bit : Regs → BitVec 1) (data : Regs → BitVec 64)
    (body : BitVec 2 → SailM Unit) (tail : SailME Unit Unit)
    (hel : s.regs.PSTATE.EL = EL0)
    (h32 : Regime.noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (body_run : ∀ el u, u.regs.PSTATE.EL = EL0 → body el u =
      (do
        let trap ← fgtModel (Register.SCR_EL3.get u.regs) (bit u.regs)
        if trap then AArch64_SystemAccessTrap EL2 24
        else (fun st => X_set t.toNat 64 (data st.regs) st) : SailM Unit) u) :
    rawRead t body tail s =
      if fgtAt s.regs (bit s.regs) then (trapProg (fgtReadSites s.regs) EL2 24).run s
      else
        let u := skipState (fgtReadSites s.regs) s
        SailME.run tail { u with regs := Forms.AddSubShift.writeX64 t (data s.regs) s.regs } := by
  rw [rawRead_run]
  let u := skipState [2895, 2896] s
  have hu : u.regs = s.regs := rfl
  have huEl : u.regs.PSTATE.EL = EL0 := hel
  have hq := fgtModel_run u (bit u.regs) h32 h64
  have hb := body_run s.regs.PSTATE.EL u huEl
  dsimp only [u] at hq hb
  simp only [Bind.bind, EStateM.bind] at hb ⊢
  rw [hb]
  erw [hq]
  rw [show (skipState [2895, 2896] s).regs = s.regs from rfl]
  cases h : fgtAt s.regs (bit s.regs) <;> simp only [h, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte,
    ite_true, fgtReadSites, skipState_append, skipState_regs]
  · rw [xSetSpec]
    simp only [skipState_regs]
  · rw [trapProg_run]
    cases ht : AArch64_SystemAccessTrap EL2 24 (skipState (el2Sites s.regs) u) with
    | ok v z => exact (Exception.Never.systemAccessTrap EL2 24 _ v z ht).elim
    | error e z => rw [skipState_append]; exact ht.symm

theorem fgtWriteExact (t : BitVec 5) (s : State) (bit : Regs → BitVec 1)
    (put : BitVec 64 → Regs → Regs) (body : BitVec 2 → SailM Unit)
    (hel : s.regs.PSTATE.EL = EL0) (nrw : s.regs.PSTATE.nRW = 0#1)
    (h32 : Regime.noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hpmu : PmuCountersWellFormed s.regs)
    (body_run : ∀ el u, u.regs.PSTATE.EL = EL0 → body el u =
      (do
        let trap ← fgtModel (Register.SCR_EL3.get u.regs) (bit u.regs)
        if trap then AArch64_SystemAccessTrap EL2 24
        else (fun w => .ok () { w with regs := put (Forms.AddSubShift.rd64 t w.regs) w.regs }) :
               SailM Unit) u) :
    rawWrite t body s =
      if fgtAt s.regs (bit s.regs) then (trapProg (fgtWriteSites s.regs) EL2 24).run s
      else
        let u := skipState (fgtWriteSites s.regs) s
        .ok () { u with regs := put (Forms.AddSubShift.rd64 t s.regs) s.regs } := by
  obtain ⟨mask, hm⟩ := pmuMask_run (bumpState 2897 s) hel nrw h32 h64 hpmu
  rw [rawWrite_run _ _ _ (pmuMaskSites s.regs) mask hm]
  let u := skipState (writeSites s.regs) s
  have hu : u.regs = s.regs := skipState_regs _ _
  have huEl : u.regs.PSTATE.EL = EL0 := by rwa [hu]
  have hu32 : Regime.noAArch32Above u.regs := by rwa [hu]
  have hu64 : featureAt u.regs .FEAT_AA64EL0 = true := by rwa [hu]
  have hb := body_run s.regs.PSTATE.EL u huEl
  change body s.regs.PSTATE.EL u = _
  rw [hb, Regime.bind_okS (fgtModel_run u (bit u.regs) hu32 hu64), hu, fgtWriteSites]
  cases hf : fgtAt s.regs (bit s.regs) <;>
    simp [hf, trapProg_run, skipState_append, u, skipState_regs]

open Forms.AddSubShift
open IsaWitness.Std.UserView.LocAlg

theorem readBankAgree (k : Bank_BitVec_64) (r r' : Regs)
    (h : Agree [.bBitVec_64 k] r r') : r.bank_BitVec_64 k = r'.bank_BitVec_64 k := by
  have hv := congrArg (fun x : Regs => x.bank_BitVec_64 k) (h (.bBitVec_64 k) (by simp))
  simpa only [Loc.copy, regmap_set_get] using hv

omit hMF in
def tpidrReadRow : SysRow :=
  readRow UserSysReg.tpidr_el0 [.bBitVec_64 .TPIDR_EL0] (Register.TPIDR_EL0.get)
    (readBankAgree _) (fun r => accessReady r && !fgtAt r (tpidrReadBit r)) fgtReadSites

omit hMF in
def tpidrroReadRow : SysRow :=
  readRow UserSysReg.tpidrro_el0 [.bBitVec_64 .TPIDRRO_EL0] (Register.TPIDRRO_EL0.get)
    (readBankAgree _) (fun r => accessReady r && !fgtAt r (tpidrroReadBit r)) fgtReadSites

theorem fgtNoTrap (ready : Regs → Bool) (bit : Regs → BitVec 1) (s : State)
    (h : (ready s.regs && !fgtAt s.regs (bit s.regs)) = true) :
    ready s.regs = true ∧ fgtAt s.regs (bit s.regs) = false := by
  simpa using h

theorem tpidrRead_cases (t : BitVec 5) (s : State) (h : accessReady s.regs = true) :
    tpidrReadRow.run t s =
      if fgtAt s.regs (tpidrReadBit s.regs) then (trapProg (fgtReadSites s.regs) EL2 24).run s
      else .ok () (readEffect tpidrReadRow t s) := by
  obtain ⟨hel, _, aa64, h32, htme⟩ := accessReady_fields s.regs h
  simp only [SysRow.run]
  rw [Regime.bind_okS (checkSystemAccess_off _ _ _ _ _ _ _ s htme)]
  change AArch64_SysRegRead 3 3 13 0 2 t.toNat s = _
  rw [Wrappers.tpidr_el0_read,
    fgtReadExact t s tpidrReadBit (Register.TPIDR_EL0.get) _ _ hel h32 aa64 (tpidrRead_body · t)]
  cases ht : fgtAt s.regs (tpidrReadBit s.regs) <;> simp only [ht, Bool.false_eq_true, Bool.true_eq,
      ↓reduceIte, ite_true]
  apply currentELTail_el0
  rw [show ({ (skipState (fgtReadSites s.regs) s) with
    regs := writeX64 t (Register.TPIDR_EL0.get s.regs) s.regs } : State).regs.PSTATE.EL =
    (writeX64 t (Register.TPIDR_EL0.get s.regs) s.regs).PSTATE.EL from rfl, xSet_preservesEL]
  exact hel

theorem tpidrRead_sound : tpidrReadRow.Sound := by
  apply readSound tpidrReadRow rfl
  intro t s h
  obtain ⟨hready, ht⟩ := fgtNoTrap accessReady tpidrReadBit s h
  rw [tpidrRead_cases t s hready, ht]
  rfl

theorem tpidrRead_trap (t : BitVec 5) (s : State) (h : accessReady s.regs = true)
    (ht : fgtAt s.regs (tpidrReadBit s.regs) = true) :
    tpidrReadRow.run t s = (trapProg (fgtReadSites s.regs) EL2 24).run s := by
  rw [tpidrRead_cases t s h, ht]
  rfl
theorem tpidrroRead_cases (t : BitVec 5) (s : State) (h : accessReady s.regs = true) :
    tpidrroReadRow.run t s =
      if fgtAt s.regs (tpidrroReadBit s.regs) then (trapProg (fgtReadSites s.regs) EL2 24).run s
      else .ok () (readEffect tpidrroReadRow t s) := by
  obtain ⟨hel, _, aa64, h32, htme⟩ := accessReady_fields s.regs h
  simp only [SysRow.run]
  rw [Regime.bind_okS (checkSystemAccess_off _ _ _ _ _ _ _ s htme)]
  change AArch64_SysRegRead 3 3 13 0 3 t.toNat s = _
  rw [Wrappers.tpidrro_el0_read,
    fgtReadExact t s tpidrroReadBit (Register.TPIDRRO_EL0.get) _ _ hel h32 aa64 (tpidrroRead_body ·
        t)]
  cases ht : fgtAt s.regs (tpidrroReadBit s.regs) <;> simp only [ht, Bool.false_eq_true,
      Bool.true_eq, ↓reduceIte, ite_true]
  apply currentELTail_el0
  rw [show ({ (skipState (fgtReadSites s.regs) s) with
    regs := writeX64 t (Register.TPIDRRO_EL0.get s.regs) s.regs } : State).regs.PSTATE.EL =
    (writeX64 t (Register.TPIDRRO_EL0.get s.regs) s.regs).PSTATE.EL from rfl, xSet_preservesEL]
  exact hel

theorem tpidrroRead_sound : tpidrroReadRow.Sound := by
  apply readSound tpidrroReadRow rfl
  intro t s h
  obtain ⟨hready, ht⟩ := fgtNoTrap accessReady tpidrroReadBit s h
  rw [tpidrroRead_cases t s hready, ht]
  rfl

theorem tpidrroRead_trap (t : BitVec 5) (s : State) (h : accessReady s.regs = true)
    (ht : fgtAt s.regs (tpidrroReadBit s.regs) = true) :
    tpidrroReadRow.run t s = (trapProg (fgtReadSites s.regs) EL2 24).run s := by
  rw [tpidrroRead_cases t s h, ht]
  rfl

theorem tpidrWrite_cases (t : BitVec 5) (s : State) (h : writeReady s.regs = true) :
    tpidrWriteRow.run t s =
      if fgtAt s.regs (tpidrWriteBit s.regs) then (trapProg (fgtWriteSites s.regs) EL2 24).run s
      else .ok () (writeEffect tpidrWriteRow t s) := by
  obtain ⟨ha, hp⟩ := writeReady_fields s.regs h
  obtain ⟨hel, nrw, aa64, h32, htme⟩ := accessReady_fields s.regs ha
  simp only [SysRow.run]
  rw [Regime.bind_okS (checkSystemAccess_off _ _ _ _ _ _ _ s htme)]
  change AArch64_SysRegWrite 3 3 13 0 2 t.toNat s = _
  have hb (el : BitVec 2) (u : State) (hu : u.regs.PSTATE.EL = EL0) :
      TPIDR_EL0_SysRegWrite_0cc7097850c46a2a el 3#2 3#3 13#4 2#3 0#4 t.toNat u =
        (do let trap ← fgtModel (Register.SCR_EL3.get u.regs) (tpidrWriteBit u.regs)
            if trap then AArch64_SystemAccessTrap EL2 24
            else (fun w => .ok () { w with regs := Register.TPIDR_EL0.set (rd64 t w.regs) w.regs })
                   :
          SailM Unit) u := by
    rw [tpidrWrite_body _ _ _ hu]
    have hx : (do let v ← X_read t.toNat 64; writeReg Register.TPIDR_EL0 v : SailM Unit) =
        (fun w => .ok () { w with regs := Register.TPIDR_EL0.set (rd64 t w.regs) w.regs }) := by
      funext w
      simp only [Bind.bind, EStateM.bind, Regs.x_read64_total_spec _ _ t.isLt]
      rfl
    simp only [hx]
  rw [Wrappers.tpidr_el0_write, fgtWriteExact t s tpidrWriteBit Register.TPIDR_EL0.set _ hel nrw h32
      aa64 hp hb]
  rfl

theorem tpidrWrite_sound : tpidrWriteRow.Sound := by
  apply writeSound tpidrWriteRow rfl
  intro t s h
  obtain ⟨hready, ht⟩ := fgtNoTrap writeReady tpidrWriteBit s h
  rw [tpidrWrite_cases t s hready, ht]
  rfl

theorem tpidrWrite_trap (t : BitVec 5) (s : State) (h : writeReady s.regs = true)
    (ht : fgtAt s.regs (tpidrWriteBit s.regs) = true) :
    tpidrWriteRow.run t s = (trapProg (fgtWriteSites s.regs) EL2 24).run s := by
  rw [tpidrWrite_cases t s h, ht]
  rfl


end
end IsaWitness.Std.SysTable
