/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Defs.MpamEL0
import IsaWitness.ModelIface.Core.P.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.P.Model.EndOfDecode

@[expose] public section

-- CORE: MPAM information of an EL0 access, as a function of the registers.
/-!
# MPAM information at EL0

`GenMPAMcurEL` at EL0, on a user-ready state, as a pure function of the registers (`mpam0`) and the
list of draw
sites it advances (`mpamSites`): every draw on its paths is overwritten before use, and every branch
reads only
registers. Used by the access-descriptor programs (schema v2.3.1b, F2).

Each `_run` lemma fixes the register file `r` (with no AArch32 above EL0 and AArch64 at EL0) and
holds for every state
with those registers.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem

noncomputable section

/-! ## Component equations -/

variable (r : Regs) (h32 : noAArch32Above r) (h64 : featureAt r .FEAT_AA64EL0 = true)

@[simp] theorem skipState_nil' (s : State) : skipState [] s = s := rfl

@[simp] theorem skipState_cons (k : Nat) (ks : List Nat) (s : State) :
    skipState (k :: ks) s = skipState ks (bumpState k s) := rfl

theorem skipState_append (a b : List Nat) (s : State) : skipState (a ++ b) s = skipState b
    (skipState a s) := by
  simp [skipState, List.foldl_append]

theorem ok_bind {α β : Type} {m : SailM α} {k : α → SailM β} {s s' : State} {a : α} (h : m s = .ok a
    s') :
    EStateM.bind m k s = k a s' := by
  simp only [EStateM.bind, h]

theorem mpam3_run (s : State) (hs : s.regs = r) : MPAM3_EL3_read () s = .ok (mpam3 r) s := by
  subst hs; rfl

theorem mpam1_run (s : State) (hs : s.regs = r) : MPAM1_EL1_read () s = .ok (mpam1 r) s := by
  subst hs
  unfold MPAM1_EL1_read mpam1
  cases h : haveEL s.regs EL3 <;>
    simp [bind, EStateM.bind, PreSail.readReg_apply, haveEL_run, h, mpam3_run s.regs s rfl, mpam3,
        mpam2,
      pure, EStateM.pure] <;> rfl

theorem highestEL_run (s : State) (hs : s.regs = r) :
    HighestEL () s = .ok (if haveEL r EL3 then EL3 else if haveEL r EL2 then EL2 else EL1) s := by
  subst hs
  unfold HighestEL
  cases h3 : haveEL s.regs EL3 <;> cases h2 : haveEL s.regs EL2 <;>
    simp [bind, EStateM.bind, haveEL_run, h3, h2, pure, EStateM.pure]

theorem mpamEnabled_run (s : State) (hs : s.regs = r) : MPAMisEnabled () s = .ok (mpamEnabled r) s
    := by
  subst hs
  unfold MPAMisEnabled mpamEnabled
  cases h3 : haveEL s.regs EL3 <;> cases h2 : haveEL s.regs EL2 <;>
    simp [h3, h2, bind, EStateM.bind, highestEL_run s.regs s rfl, mpam3_run s.regs s rfl, mpam1_run
        s.regs s rfl,
      PreSail.readReg_apply, pure, EStateM.pure, sail_ite_apply, mpam2, show (EL1 == EL3) = false by
          decide,
      show (EL2 == EL3) = false by decide, show (EL1 == EL2) = false by decide, show (EL1 == EL1) =
          true by decide,
      show (EL2 == EL2) = true by decide, show (EL3 == EL3) = true by decide] <;> rfl

include h32 h64 in
theorem el2_run (s : State) (hs : s.regs = r) :
    EL2Enabled () s = .ok (el2At r) (skipState (el2Sites r) s) := by
  subst hs
  rw [el2Enabled_run, el2EnabledSites s h32 h64]
  rfl

include h32 h64 in
theorem host_run (s : State) (hs : s.regs = r) :
    ELIsInHost EL0 s = .ok (hostAt r) (skipState (hostSites r) s) := by
  subst hs
  rw [elIsInHost0_run, hostSites_eq s h32 h64]
  rfl

theorem usePrimaryEL2_run (s : State) (hs : s.regs = r) : UsePrimarySpaceEL2 () s = .ok
    (usePrimaryEL2 r) s := by
  subst hs
  unfold UsePrimarySpaceEL2 usePrimaryEL2
  cases hh : (_get_MPAM3_EL3_Type_ALTSP_HEN (mpam3 s.regs) == 0#1) <;> cases he : mpamEnabled s.regs
      <;>
    simp [hh, he, bind, EStateM.bind, mpam3_run s.regs s rfl, mpamEnabled_run s.regs s rfl,
        PreSail.readReg_apply,
      pure, EStateM.pure, sail_ite_apply, mpam2] <;> rfl

include h32 h64 in
theorem usePrimaryEL10_run (s : State) (hs : s.regs = r) :
    UsePrimarySpaceEL10 () s = .ok (usePrimaryEL10 r) (skipState (usePrimaryEL10Sites r) s) := by
  subst hs
  unfold UsePrimarySpaceEL10 usePrimaryEL10 usePrimaryEL10Sites
  cases hh : (_get_MPAM3_EL3_Type_ALTSP_HEN (mpam3 s.regs) == 0#1) <;> cases he : mpamEnabled s.regs
      <;>
    cases ha : el2At s.regs <;>
    simp [hh, he, ha, bind, EStateM.bind, mpam3_run s.regs s rfl, mpamEnabled_run s.regs s rfl,
      el2_run s.regs h32 h64 s rfl, PreSail.readReg_apply, pure, EStateM.pure, sail_ite_apply,
          mpam2, skipState_regs] <;> rfl


include h32 h64 in
theorem altSecure0_run (s : State) (hs : s.regs = r) (p : PARTIDspaceType) :
    AltPIdSecure EL0 p s = .ok (altSecure0 r p) (skipState (altSecure0Sites r) s) := by
  subst hs
  unfold AltPIdSecure altSecure0 altSecure0Sites
  cases ha : el2At s.regs <;> cases hh : hostAt s.regs <;>
    by_cases hen : _get_MPAM3_EL3_Type_ALTSP_HEN (mpam3 s.regs) = 0#1 <;>
    simp [ha, hh, hen, bind, EStateM.bind, el2_run s.regs h32 h64, host_run s.regs h32 h64,
      usePrimaryEL2_run s.regs, usePrimaryEL10_run s.regs h32 h64,
      mpam3_run s.regs, el2_run s.regs h32 h64 s rfl,
      PreSail.readReg_apply, pure, EStateM.pure, sail_ite_apply, skipState_regs, skipState_append]
          <;>
    first | rfl | (split <;> rfl)

include h32 h64 in
theorem altRealm0_run (s : State) (hs : s.regs = r) (p : PARTIDspaceType) :
    AltPIdRealm EL0 p s = .ok (altRealm0 r p) (skipState (altRealm0Sites r) s) := by
  subst hs
  unfold AltPIdRealm altRealm0 altRealm0Sites
  cases hh : hostAt s.regs <;>
    simp [hh, bind, EStateM.bind, host_run s.regs h32 h64 s rfl,
      usePrimaryEL2_run s.regs, usePrimaryEL10_run s.regs h32 h64,
      pure, EStateM.pure, sail_ite_apply, skipState_regs, skipState_append] <;> rfl

include h32 h64 in
theorem altSpace0_run (s : State) (hs : s.regs = r) (sec : SecurityState) (hsec : sec ≠ .SS_Root)
    (p : PARTIDspaceType) :
    AltPARTIDspace EL0 sec p s = .ok (altSpace0 r sec p) (skipState (altSpace0Sites r sec p) s) :=
        by
  unfold AltPARTIDspace altSpace0 altSpace0Sites
  cases sec with
  | SS_NonSecure =>
    simp [bind, EStateM.bind, ArmFull.assert, PreSail.assert, pure, EStateM.pure, show EL0 ≠ EL3 by
        decide]
  | SS_Secure =>
    cases hp : (p == PARTIDspaceType.PIdSpace_NonSecure) <;>
      simp [hp, bind, EStateM.bind, ArmFull.assert, PreSail.assert, pure, EStateM.pure, show EL0 ≠
          EL3 by decide,
        altSecure0_run r h32 h64 s hs] <;>
      simp_all
  | SS_Root => exact absurd rfl hsec
  | SS_Realm =>
    simp [bind, EStateM.bind, ArmFull.assert, PreSail.assert, pure, EStateM.pure, show EL0 ≠ EL3 by
        decide,
      altRealm0_run r h32 h64 s hs]


include h32 h64 in
theorem getPartid_run (el : BitVec 2) (hel : el = EL0 ∨ el = EL1) (s : State) (hs : s.regs = r) :
    getMPAM_PARTID el false false s = .ok (partidOf el r) (skipState (el2Sites r) (bumpState 763 s))
        := by
  subst hs
  have he := el2_run (bumpState 763 s).regs h32 h64 (bumpState 763 s) rfl
  rcases hel with rfl | rfl <;>
    simp [getMPAM_PARTID, partidOf, bind, EStateM.bind, occLabel_run,
        PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, he, pure, EStateM.pure,
          PreSail.readReg_apply,
      mpam1_run _ _ (skipState_regs _ _), bump_regs, skipState_regs, EL0, EL1]

include h32 h64 in
theorem getPmg_run (el : BitVec 2) (hel : el = EL0 ∨ el = EL1) (s : State) (hs : s.regs = r) :
    getMPAM_PMG el false false s = .ok (pmgOf el r) (skipState (el2Sites r) (bumpState 764 s)) := by
  subst hs
  have he := el2_run (bumpState 764 s).regs h32 h64 (bumpState 764 s) rfl
  rcases hel with rfl | rfl <;>
    simp [getMPAM_PMG, pmgOf, bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, he, pure, EStateM.pure,
          PreSail.readReg_apply,
      mpam1_run _ _ (skipState_regs _ _), bump_regs, skipState_regs, EL0, EL1]


theorem fmod_bounds (n m : Int) (hn : 0 ≤ n) (hm : 0 < m) : 0 ≤ fmod_int n m ∧ fmod_int n m < m :=
    by
  have hd : fdiv_int n m = n.tdiv m := by
    unfold fdiv_int; simp [show ¬ n < 0 by omega, show ¬ m < 0 by omega]
  unfold fmod_int; rw [hd]
  show 0 ≤ n - m * n.tdiv m ∧ n - m * n.tdiv m < m
  rw [← Int.tmod_def]; exact ⟨Int.tmod_nonneg _ hn, Int.tmod_lt_of_pos _ hm⟩

/-- `MAP_vPARTID`'s assert always holds: `VPMR_MAX` has 3 bits, so the virtual PARTID is below 32.
  -/
theorem virt_bound (r : Regs) (v : BitVec 16) : 0 ≤ virtOf r v ∧ virtOf r v < 64 := by
  have ha := (_get_MPAMIDR_EL1_Type_VPMR_MAX (mpamidr r)).isLt
  have hs : ∀ a : Int, Int.shiftl a 2 = a * 2 * 2 := fun a => rfl
  unfold virtOf
  simp only [hs]
  split
  · have := fmod_bounds (BitVec.toNat v)
      ((BitVec.toNat (_get_MPAMIDR_EL1_Type_VPMR_MAX (mpamidr r)) : Int) * 2 * 2 + 3 + 1) (by omega)
          (by omega)
    constructor <;> omega
  · rename_i h; simp at h; constructor <;> omega

include h32 h64 in
theorem isVirtual_run (el : BitVec 2) (hel : el = EL0 ∨ el = EL1) (s : State) (hs : s.regs = r) :
    MPAMisVirtual el s = .ok (isVirtual el r) (skipState (isVirtualSites r) s) := by
  subst hs
  have he := el2_run s.regs h32 h64 s rfl
  unfold MPAMisVirtual isVirtual isVirtualSites
  rcases hel with rfl | rfl <;>
  by_cases hh : _get_MPAMIDR_EL1_Type_HAS_HCR (mpamidr s.regs) = 1#1 <;> cases ha : el2At s.regs <;>
  by_cases e0 : _get_MPAMHCR_EL2_Type_EL0_VPMEN (mpamhcr s.regs) = 1#1 <;>
  by_cases e1 : _get_MPAMHCR_EL2_Type_EL1_VPMEN (mpamhcr s.regs) = 1#1 <;>
  by_cases e2h : _get_HCR_EL2_Type_E2H (hcr2 s.regs) = 0#1 <;>
  by_cases tge : _get_HCR_EL2_Type_TGE (hcr2 s.regs) = 0#1 <;>
    simp_all [bind, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure, sail_ite_apply,
        skipState_regs,
      mpamidr, mpamhcr, hcr2, EL0, EL1]

theorem vpmw_run (vp : Int) (s : State) (hs : s.regs = r) :
    mapvpmw vp s = .ok (vpmwOf r vp) (bumpState 758 s) := by
  subst hs
  unfold mapvpmw vpmwOf
  simp only [bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt,
      get, getThe,
    MonadStateOf.get, EStateM.get]
  generalize fdiv_int vp 4 = w
  rcases (show w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ (w < 0 ∨ 7 < w) by
            omega)
    with h | h | h | h | h | h | h | h | h
  any_goals (subst h; rfl)
  rcases h with h | h
  · obtain ⟨n, rfl⟩ : ∃ n, w = Int.negSucc n := ⟨(-w - 1).toNat, by omega⟩
    rfl
  · obtain ⟨n, rfl⟩ : ∃ n : Nat, w = ((n + 8 : Nat) : Int) := ⟨(w - 8).toNat, by omega⟩
    rfl

theorem ite_apply_pos {σ τ : Type} {c : Prop} [Decidable c] (A B : σ → τ) (s : σ) (h : c) :
    (if c then A else B) s = A s := by simp [h]

theorem ite_apply_neg {σ τ : Type} {c : Prop} [Decidable c] (A B : σ → τ) (s : σ) (h : ¬c) :
    (if c then A else B) s = B s := by simp [h]

theorem assert_run (c : Bool) (h : c = true) (msg : String) (s : State) :
    (ArmFull.assert c msg : SailM Unit) s = .ok () s := by
  subst h; rfl

theorem mapV_run (v : BitVec 16) (s : State) (hs : s.regs = r) :
    MAP_vPARTID v s = .ok (mapV r v) (skipState (mapVSites r v) s) := by
  subst hs
  have hb := virt_bound s.regs v
  have hok : (decide (0 ≤ virtOf s.regs v) && decide (virtOf s.regs v < 64)) = true := by
      simp [hb.1, hb.2]
  let s2 := bumpState 760 (bumpState 759 s)
  unfold MAP_vPARTID
  refine (bind_okS (s' := bumpState 759 s) rfl).trans ?_
  refine (bind_okS (s' := s2) rfl).trans ?_
  refine (bind_okS (s' := s2) rfl).trans ?_
  refine (bind_okS (s' := s2) (assert_run _ hok _ s2)).trans ?_
  refine (bind_okS (s' := s2) rfl).trans ?_
  by_cases hv : vbit s.regs v = true
  · refine (bind_okS (s' := bumpState 758 s2) (a := (false, vpmwOf s.regs (virtOf s.regs v)))
      ?_).trans ?_
    · refine (ite_apply_pos _ _ _ hv).trans ?_
      exact (bind_okS (vpmw_run s.regs _ s2 rfl)).trans rfl
    · simp only [mapV, mapVSites, hv, ↓reduceIte]; rfl
  · by_cases h0 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (vpmv s.regs) 0]) == 1#1) = true
    · refine (bind_okS (s' := s2) (a := (false, BitVec.slice (Register.MPAMVPM0_EL2.get s.regs) 0
        16)) ?_).trans ?_
      · refine (ite_apply_neg _ _ _ hv).trans ?_
        refine (bind_okS (s' := s2) rfl).trans ?_
        exact (ite_apply_pos _ _ _ h0).trans rfl
      · simp only [mapV, mapVSites, hv, h0, ↓reduceIte, Bool.false_eq_true]; rfl
    · refine (bind_okS (s' := s2) (a := (true, DefaultPARTID)) ?_).trans ?_
      · refine (ite_apply_neg _ _ _ hv).trans ?_
        refine (bind_okS (s' := s2) rfl).trans ?_
        exact (ite_apply_neg _ _ _ h0).trans rfl
      · simp only [mapV, mapVSites, hv, h0, ↓reduceIte, Bool.false_eq_true]; rfl

include h32 h64 in
theorem genPartid_run (el : BitVec 2) (hel : el = EL0 ∨ el = EL1) (s : State) (hs : s.regs = r) :
    genPARTID el false false s = .ok (genPartid el r) (skipState (genPartidSites el r) s) := by
  subst hs
  have hg := getPartid_run s.regs h32 h64 el hel s rfl
  have hv := isVirtual_run s.regs h32 h64 el hel (skipState (el2Sites s.regs) (bumpState 763 s))
      (skipState_regs _ _)
  have hm := mapV_run s.regs (partidOf el s.regs)
    (skipState (isVirtualSites s.regs) (skipState (el2Sites s.regs) (bumpState 763 s))) (by
        simp [skipState_regs, bump_regs])
  unfold genPARTID genPartid genPartidSites
  by_cases hp : (BitVec.toNat (partidOf el s.regs)) > (BitVec.toNat
      (_get_MPAMIDR_EL1_Type_PARTID_MAX (mpamidr s.regs))) <;>
  cases hi : isVirtual el s.regs <;>
    simp_all [bind, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure, sail_ite_apply,
        skipState_regs,
      bump_regs, skipState_append, mpamidr] <;>
    (split <;> simp_all [skipState_append])

include h32 h64 in
theorem genPmg_run (el : BitVec 2) (hel : el = EL0 ∨ el = EL1) (perr : Bool) (s : State) (hs :
    s.regs = r) :
    genPMG el false false perr s = .ok (genPmg el perr r) (skipState (genPmgSites perr r) s) := by
  subst hs
  have hg := getPmg_run s.regs h32 h64 el hel s rfl
  unfold genPMG genPmg genPmgSites
  cases perr <;>
    simp_all [bind, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure, sail_ite_apply,
        skipState_regs,
      bump_regs, skipState_append, mpamidr]

theorem effEL_cases (r : Regs) : effEL r = EL0 ∨ effEL r = EL1 := by
  unfold effEL; split <;> simp

include h32 h64 in
theorem genMpam_run (p : PARTIDspaceType) (s : State) (hs : s.regs = r) :
    genMPAM EL0 false false p s = .ok (genMpam0 r p) (skipState (genMpam0Sites r) s) := by
  subst hs
  let s3 := bumpState 767 (bumpState 766 (bumpState 765 s))
  let s4 := skipState (el2Sites s.regs) s3
  have he := el2_run s.regs h32 h64 s3 rfl
  unfold genMPAM
  refine (bind_okS (s' := bumpState 765 s) rfl).trans ?_
  refine (bind_okS (s' := bumpState 766 (bumpState 765 s)) rfl).trans ?_
  refine (bind_okS (s' := s3) rfl).trans ?_
  refine (bind_okS (s' := s4) (a := gstplk s.regs) ?_).trans ?_
  · cases ha : el2At s.regs <;>
    by_cases hk : _get_MPAMHCR_EL2_Type_GSTAPP_PLK (mpamhcr s.regs) = 1#1 <;>
    by_cases ht : _get_HCR_EL2_Type_TGE (hcr2 s.regs) = 0#1 <;>
      simp_all [s4, s3, gstplk, skipState_regs, bump_regs, bind, EStateM.bind,
          PreSail.readReg_apply, pure, EStateM.pure, sail_ite_apply,
        mpamhcr, hcr2, show (EL0 == EL0) = true by decide] <;> rfl
  · refine (bind_okS (genPartid_run s.regs h32 h64 (effEL s.regs) (effEL_cases _) s4
      (by simp [s4, s3, skipState_regs, bump_regs]))).trans ?_
    refine (bind_okS (genPmg_run s.regs h32 h64 (effEL s.regs) (effEL_cases _) _ _
      (by simp [s4, s3, skipState_regs, bump_regs]))).trans ?_
    simp only [genMpam0, genMpam0Sites, skipState_append, skipState_cons, skipState_nil']
    rfl


/-! ### `SailME` steps -/

theorem bindME_ok {β α γ : Type} {x : SailME β α} {k : α → SailME β γ} {t t' : State} {a : α}
    (h : (x : SailM (Except (Sail.Error exception ⊕ β) α)) t = .ok (.ok a) t') :
    ((x >>= k : SailME β γ) : SailM (Except (Sail.Error exception ⊕ β) γ)) t =
      (k a : SailM (Except (Sail.Error exception ⊕ β) γ)) t' := by
  show (ExceptT.bind x k : SailM (Except (Sail.Error exception ⊕ β) γ)) t = _
  simp only [ExceptT.bind, ExceptT.mk, ExceptT.bindCont, bind, EStateM.bind, h]

theorem bindME_err {β α γ : Type} {x : SailME β α} {k : α → SailME β γ} {t t' : State}
    {e : Sail.Error exception ⊕ β}
    (h : (x : SailM (Except (Sail.Error exception ⊕ β) α)) t = .ok (.error e) t') :
    ((x >>= k : SailME β γ) : SailM (Except (Sail.Error exception ⊕ β) γ)) t = .ok (.error e) t' :=
        by
  show (ExceptT.bind x k : SailM (Except (Sail.Error exception ⊕ β) γ)) t = _
  simp only [ExceptT.bind, ExceptT.mk, ExceptT.bindCont, bind, EStateM.bind, h]
  rfl

theorem run_congr {β : Type} {m m' : SailME β β} {t t' : State}
    (h : (m : SailM (Except (Sail.Error exception ⊕ β) β)) t = (m' : SailM (Except (Sail.Error
        exception ⊕ β) β)) t') :
    PreSail.PreSailME.run m t = PreSail.PreSailME.run m' t' := by
  show EStateM.bind (ExceptT.run m) _ t = EStateM.bind (ExceptT.run m') _ t'
  simp only [EStateM.bind, ExceptT.run, h]

theorem runME_bind_ok {β α : Type} {x : SailME β α} {k : α → SailME β β} {t t' : State} {a : α}
    (h : (x : SailM (Except (Sail.Error exception ⊕ β) α)) t = .ok (.ok a) t') :
    PreSail.PreSailME.run (x >>= k) t = PreSail.PreSailME.run (k a) t' :=
  run_congr (bindME_ok h)

theorem runME_bind_inr {β α : Type} {x : SailME β α} {k : α → SailME β β} {t t' : State} {v : β}
    (h : (x : SailM (Except (Sail.Error exception ⊕ β) α)) t = .ok (.error (.inr v)) t') :
    PreSail.PreSailME.run (x >>= k) t = .ok v t' := by
  show EStateM.bind (ExceptT.run (x >>= k)) _ t = _
  simp only [EStateM.bind, ExceptT.run, bindME_err h]
  rfl

theorem runME_lift_ok {β : Type} {m : SailM β} {t t' : State} {a : β} (h : m t = .ok a t') :
    PreSail.PreSailME.run (liftM m : SailME β β) t = .ok a t' := by
  show EStateM.bind (ExceptT.run (liftM m : SailME β β)) _ t = _
  simp only [EStateM.bind, ExceptT.run, lift_ok (β := β) m t t' a h]
  rfl

theorem default_run (p : PARTIDspaceType) (s : State) :
    DefaultMPAMinfo p s = .ok (defaultInfo p) (bumpState 746 s) := by
  simp [DefaultMPAMinfo, defaultInfo, bind, EStateM.bind, occLabel_run, undefined_MPAMinfo,
    undefined_PARTIDspaceType, PreSail.internal_pick_at, PreSail.undefined_bitvector_at,
        PreSail.chooseAt, get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]

theorem security0State_eq (s : State) (h32 : noAArch32Above s.regs) :
    security0State s = skipState (security0Sites s.regs) s := by
  unfold security0State security0Sites
  cases hr : featureAt s.regs .FEAT_RME <;> cases h3 : haveEL s.regs EL3 <;> simp [hr, h3]
  rw [(elUsingSites EL3 (bumpState 503 s) h32 el3_ne)]
  simp only [bump_regs]
  by_cases hh : hasEL3 s.regs = true <;> simp only [hh, ↓reduceIte, Bool.false_eq_true] <;> rfl

theorem security0_ne_root (r : Regs) : security0 r ≠ .SS_Root := by
  unfold security0; repeat' split
  all_goals simp

include h32 h64 in
/-- `GenMPAMatEL` for a general-purpose data access at EL0, on a state whose security encoding is
valid and that runs
in AArch64. -/
theorem genMpamGPR_run (s : State) (hs : s.regs = r) (hv : SecurityEncodingValid r)
    (hn : r.PSTATE.nRW = 0#1) :
    GenMPAMatEL .AccessType_GPR EL0 s = .ok (mpamGPR0 r) (skipState (mpamGPR0Sites r) s) := by
  subst hs
  let s1 := bumpState 768 s
  let t1 := skipState (security0Sites s.regs) s1
  let t2 := skipState (p1Sites s.regs) t1
  have ht1 : t1.regs = s.regs := by simp [t1, s1, skipState_regs, bump_regs]
  have ht2 : t2.regs = s.regs := by simp [t2, ht1, skipState_regs]
  have hsec : SecurityStateAtEL EL0 s1 = .ok (security0 s.regs) t1 := by
    rw [securityStateAtEL0_run s1 h32 hv, security0State_eq s1 h32]; rfl
  have LF : ∀ (f : Feature) (t : State), t.regs = s.regs →
      IsFeatureImplemented f t = .ok (featureAt s.regs f) t := fun f t h => by rw [feature_run, h]
  have LR : ∀ {α : Type} (reg : RegisterRef Regs α) (t : State), t.regs = s.regs →
      ((liftM (readReg reg) : SailME MPAMinfo α) : SailM (Except (Sail.Error exception ⊕ MPAMinfo)
          α)) t =
        .ok (.ok (reg.get s.regs)) t := fun reg t h => by rw [lift_read, h]
  have hfin : ∀ (st : State) (v : MPAMinfo), v = mpamGPR0 s.regs → st = skipState (mpamGPR0Sites
      s.regs) s →
      (EStateM.Result.ok v st : EStateM.Result (Sail.Error exception) State MPAMinfo) =
        .ok (mpamGPR0 s.regs) (skipState (mpamGPR0Sites s.regs) s) := by
    intro st v h1 h2; rw [h1, h2]
  have hleaf : (sdefltOn s.regs && sdeflt s.regs) = false → defaultFirst s.regs = false →
      PreSail.PreSailME.run (do
        let w41 ← (liftM (MPAMisEnabled ()) : SailME MPAMinfo Bool)
        if (!w41) = true then liftM (DefaultMPAMinfo (p2 s.regs))
        else liftM (genMPAM EL0 false false (p2 s.regs))) t2 =
      .ok (mpamGPR0 s.regs) (skipState (mpamGPR0Sites s.regs) s) := by
    intro hsd hA
    refine (runME_bind_ok (lift_ok _ _ _ _ (mpamEnabled_run s.regs t2 ht2))).trans ?_
    by_cases hE : mpamEnabled s.regs = true
    · rw [if_neg (by simp [hE]), runME_lift_ok (genMpam_run s.regs h32 h64 _ t2 ht2)]
      apply hfin
      · simp [mpamGPR0, hA, hsd, hE]
      · simp [mpamGPR0Sites, hA, hsd, hE, t2, t1, s1, skipState_append]
    · rw [if_pos (by simpa using hE), runME_lift_ok (default_run _ _)]
      apply hfin
      · simp [mpamGPR0, hA, hsd, hE]
      · simp [mpamGPR0Sites, hA, hsd, hE, t2, t1, s1, skipState_append]
  unfold GenMPAMatEL SailME.run
  refine (runME_bind_ok (t' := s1)
    (a := oracleChoiceSource.chooseAt (.bitvector 2) (nextLabel 768 s) s1.choiceState) ?_).trans ?_
  · exact (bindME_ok (lift_ok _ _ _ _ (occLabel_run 768 s))).trans (lift_ok _ _ _ _ rfl)
  try dsimp only
  refine (runME_bind_ok (lift_ok _ _ _ _ hsec)).trans ?_
  try dsimp only
  refine (runME_bind_ok (a := defaultFirst s.regs) (t' := t1) ?_).trans ?_
  · by_cases hp : (PARTIDspaceFromSS (security0 s.regs) == PARTIDspaceType.PIdSpace_NonSecure) =
      true
    · refine (ite_apply_pos _ _ _ hp).trans ?_
      refine (bindME_ok (lift_ok _ _ _ _ (mpamEnabled_run s.regs t1 ht1))).trans ?_
      rw [show defaultFirst s.regs = !mpamEnabled s.regs by simp [defaultFirst, p0, hp]]; rfl
    · refine (ite_apply_neg _ _ _ hp).trans ?_
      rw [show defaultFirst s.regs = false by simp [defaultFirst, p0, hp]]; rfl
  try dsimp only
  by_cases hA : defaultFirst s.regs = true
  · rw [if_pos hA, runME_lift_ok (default_run _ _)]
    apply hfin
    · simp [mpamGPR0, hA, p0]
    · simp [mpamGPR0Sites, hA, t1, s1, skipState_append]
  rw [if_neg hA]
  refine (runME_bind_ok (lift_ok _ _ _ _ (usingAArch32_run t1 (by rw [ht1]; exact hn) (by
      rw [ht1]; exact h64)))).trans ?_
  try dsimp only
  refine (runME_bind_ok (a := (EL0, true)) (t' := t1) ?_).trans ?_
  · exact (ite_apply_neg _ _ _ (by decide)).trans rfl
  try dsimp only
  refine (runME_bind_ok (a := (false, false)) (t' := t1) rfl).trans ?_
  try dsimp only
  rw [if_neg (by decide)]
  refine (runME_bind_ok (a := altOn s.regs) (t' := t1) ?_).trans ?_
  · refine (bindME_ok (lift_ok _ _ _ _ (show HaveRME () t1 = _ from LF _ t1 ht1))).trans ?_
    by_cases hR : featureAt s.regs .FEAT_RME = true
    · refine (ite_apply_pos _ _ _ hR).trans ?_
      refine (bindME_ok (LR _ t1 ht1)).trans ?_
      rw [show altOn s.regs = (_get_MPAMIDR_EL1_Type_HAS_ALTSP (mpamidr s.regs) == 1#1) by
          simp [altOn, hR]]; rfl
    · refine (ite_apply_neg _ _ _ hR).trans ?_
      rw [show altOn s.regs = false by simp [altOn, hR]]; rfl
  try dsimp only
  refine (runME_bind_ok (a := p1 s.regs) (t' := t2) ?_).trans ?_
  · by_cases hal : altOn s.regs = true
    · refine (ite_apply_pos _ _ _ hal).trans ?_
      refine (lift_ok _ _ _ _ (altSpace0_run s.regs h32 h64 t1 ht1 _ (security0_ne_root _) _)).trans
          ?_
      simp [p1, p1Sites, hal, t2, p0]
    · refine (ite_apply_neg _ _ _ hal).trans ?_
      simp [p1, p1Sites, hal, t2, p0]; rfl
  try dsimp only
  refine (runME_bind_ok (a := forceOn s.regs) (t' := t2) ?_).trans ?_
  · refine (bindME_ok (lift_ok _ _ _ _ (show HaveMPAMv0p1Ext () t2 = _ from LF _ t2 ht2))).trans ?_
    by_cases hF : featureAt s.regs .FEAT_MPAMv0p1 = true
    · refine (ite_apply_pos _ _ _ hF).trans ?_
      refine (bindME_ok (LR _ t2 ht2)).trans ?_
      rw [show forceOn s.regs = (_get_MPAMIDR_EL1_Type_HAS_FORCE_NS (mpamidr s.regs) == 1#1) by
        simp [forceOn, hF]]; rfl
    · refine (ite_apply_neg _ _ _ hF).trans ?_
      rw [show forceOn s.regs = false by simp [forceOn, hF]]; rfl
  try dsimp only
  refine (runME_bind_ok (a := p2 s.regs) (t' := t2) ?_).trans ?_
  · by_cases hfo : forceOn s.regs = true
    · refine (ite_apply_pos _ _ _ hfo).trans ?_
      refine (bindME_ok (a := (_get_MPAM3_EL3_Type_FORCE_NS (mpam3 s.regs) == 1#1 &&
          security0 s.regs == SecurityState.SS_Secure)) (t' := t2) ?_).trans ?_
      · exact (bindME_ok (lift_ok _ _ _ _ (mpam3_run s.regs t2 ht2))).trans rfl
      simp only [p2, hfo, ↓reduceIte]; rfl
    · refine (ite_apply_neg _ _ _ hfo).trans ?_
      simp only [p2, hfo, ↓reduceIte, Bool.false_eq_true]; rfl
  try dsimp only
  refine (runME_bind_ok (a := sdefltOn s.regs) (t' := t2) ?_).trans ?_
  · refine (bindME_ok (lift_ok _ _ _ _ (show HaveMPAMv0p1Ext () t2 = _ from LF _ t2 ht2))).trans ?_
    try dsimp only
    by_cases hF : featureAt s.regs .FEAT_MPAMv0p1 = true
    · refine (ite_apply_pos _ _ _ hF).trans ?_
      refine (bindME_ok (a := true) (t' := t2) rfl).trans ?_
      refine (ite_apply_pos _ _ _ rfl).trans ?_
      refine (bindME_ok (LR _ t2 ht2)).trans ?_
      rw [show sdefltOn s.regs = (_get_MPAMIDR_EL1_Type_HAS_SDEFLT (mpamidr s.regs) == 1#1) by
        simp [sdefltOn, hF]]; rfl
    · refine (ite_apply_neg _ _ _ hF).trans ?_
      refine (bindME_ok (lift_ok _ _ _ _ (show HaveMPAMv1p1Ext () t2 = _ from LF _ t2 ht2))).trans
          ?_
      by_cases hF1 : featureAt s.regs .FEAT_MPAMv1p1 = true
      · refine (ite_apply_pos _ _ _ hF1).trans ?_
        refine (bindME_ok (LR _ t2 ht2)).trans ?_
        rw [show sdefltOn s.regs = (_get_MPAMIDR_EL1_Type_HAS_SDEFLT (mpamidr s.regs) == 1#1) by
          simp [sdefltOn, hF, hF1]]; rfl
      · refine (ite_apply_neg _ _ _ hF1).trans ?_
        rw [show sdefltOn s.regs = false by simp [sdefltOn, hF, hF1]]; rfl
  try dsimp only
  have hA' : defaultFirst s.regs = false := by simpa using hA
  by_cases hS : sdefltOn s.regs = true
  · rw [if_pos hS]
    by_cases hD : sdeflt s.regs = true
    · refine (runME_bind_inr (v := defaultInfo (p2 s.regs)) (t' := bumpState 746 t2) ?_).trans ?_
      · refine (bindME_ok (a := sdeflt s.regs) (t' := t2) ?_).trans ?_
        · exact (bindME_ok (lift_ok _ _ _ _ (mpam3_run s.regs t2 ht2))).trans rfl
        refine (ite_apply_pos _ _ _ hD).trans ?_
        refine (bindME_ok (lift_ok _ _ _ _ (default_run _ _))).trans ?_
        rfl
      apply hfin
      · simp [mpamGPR0, hA', hS, hD]
      · simp [mpamGPR0Sites, hA', hS, hD, t2, t1, s1, skipState_append]
    · refine (runME_bind_ok (a := ()) (t' := t2) ?_).trans ?_
      · refine (bindME_ok (a := sdeflt s.regs) (t' := t2) ?_).trans ?_
        · exact (bindME_ok (lift_ok _ _ _ _ (mpam3_run s.regs t2 ht2))).trans rfl
        exact (ite_apply_neg _ _ _ hD).trans rfl
      exact hleaf (by simp [hD]) hA'
  · rw [if_neg hS]
    exact hleaf (by simp [hS]) hA'

end

end IsaWitness.Std.Mem
