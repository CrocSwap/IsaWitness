/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Branch.Address.Defs
import all IsaWitness.Std.Kit.Branch.Address.Defs
public import IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.Forms.Branch.Core
public import IsaWitness.Std.Model.Agree

@[expose] public section

/-! Register-dependent address and draw plans for a taken EL0 branch. -/
open ArmFull ArmFull.Functions Sail
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Forms.Branch

set_option autoImplicit false
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false

-- CORE: every potential EL3 regime first checks its execution state. Readiness excludes
-- AArch32 above EL0, leaving EL1&0 or the EL2 host regime and retaining the query draws.
theorem s1Plan (s : State) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    s1Regime0 s = (regimeAt s.regs, BtiStep.bumpsState (regimeSites s.regs) s) := by
  let el3Sites := if hasEL3 s.regs then upperELSites s.regs else []
  have hn := BtiStep.bumpsState_regs el3Sites s
  have hh := hostSites_eq (BtiStep.bumpsState el3Sites s) (by rwa [hn]) (by rwa [hn])
  rw [hn] at hh
  have hel : EL3 ≠ EL0 := by decide
  have hu := elUsingSites EL3 s h32 hel
  cases h3 : hasEL3 s.regs <;> cases hv : featureAt s.regs .FEAT_VHE <;>
    simp [s1Regime0, regimeAt, regimeSites, upperELSites, haveEL3_eq _ h32,
      hu, hh, el3Sites, h3, hv, BtiStep.bumpsState_regs, BtiStep.bumpsState,
      List.foldl_append, bump_regs, hostAt, hostSites] at * <;> simp [hh]

private theorem regime_ne_el0 (r : Regs) : regimeAt r ≠ EL0 := by
  unfold regimeAt
  split <;> decide

private theorem bumps_append (a b : List Nat) (s : State) :
    BtiStep.bumpsState b (BtiStep.bumpsState a s) = BtiStep.bumpsState (a ++ b) s :=
  by simp only [BtiStep.bumpsState, List.foldl_append]

private theorem elUsingPlan (el : BitVec 2) (s : State) (h32 : noAArch32Above s.regs) (h : el ≠ EL0) :
    elUsing el s = (false, BtiStep.bumpsState (upperELSites s.regs) s) :=
  elUsingSites el s h32 h

-- CORE: the default TBID draw is dead when PAuth is absent. Both default draws
-- still advance before the nested regime query, including when the top byte is used.
theorem effectivePlan (target : BitVec 64) (s : State) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    effTbi0 target true s = (BitVec.ofBool (usesTopByte s.regs target),
      BtiStep.bumpsState (effectiveSites s.regs) s) := by
  let afterDefaults := bumpState 568 (bumpState 567 s)
  have hRegime := s1Plan afterDefaults h32 h64
  change s1Regime0 afterDefaults = (regimeAt s.regs,
    BtiStep.bumpsState (regimeSites s.regs) afterDefaults) at hRegime
  let afterRegime := BtiStep.bumpsState (regimeSites s.regs) afterDefaults
  have hSame : afterRegime.regs = s.regs := BtiStep.bumpsState_regs _ _
  have hUsing := elUsingPlan (regimeAt s.regs) afterRegime (by rwa [hSame]) (regime_ne_el0 _)
  rw [hSame] at hUsing
  let afterUsing := BtiStep.bumpsState (upperELSites s.regs) afterRegime
  have hRegs : afterUsing.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans hSame
  have hHost := hostSites_eq afterUsing (by rwa [hRegs]) (by rwa [hRegs])
  rw [hRegs] at hHost
  have hPre : tbiPre s = (regimeAt s.regs, afterRegime) := hRegime
  unfold effTbi0 tbiPair
  simp only [hPre, Prod.fst, Prod.snd, hUsing]
  have hOn : hostAt s.regs = true → featureAt s.regs .FEAT_VHE = true := by
    intro h
    simp [hostAt] at h
    exact h.1.1
  cases hh : hostAt s.regs with
  | false =>
      cases hp : featureAt s.regs .FEAT_PAuth <;>
        simp [regimeAt, usesTopByte, effectiveSites, hp, hh, EL1, EL2, EL3, BitVec.ofBool,
          afterUsing, afterRegime, afterDefaults, BtiStep.bumpsState, List.foldl_append]
  | true =>
      have hv := hOn hh
      simp only [afterUsing, afterRegime, afterDefaults, BtiStep.bumpsState] at hHost
      cases hp : featureAt s.regs .FEAT_PAuth <;>
        simp [regimeAt, usesTopByte, effectiveSites, hp, hv, hh, EL1, EL2, EL3, BitVec.ofBool, hHost,
          afterUsing, afterRegime, afterDefaults, BtiStep.bumpsState, List.foldl_append]

theorem addressPlan (target : BitVec 64) (s : State) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    branchAddr0 target s = (normalizedAddress s.regs target,
      BtiStep.bumpsState (addressSites s.regs) s) := by
  let afterRegime := BtiStep.bumpsState (regimeSites s.regs) s
  let afterUsing := BtiStep.bumpsState (upperELSites s.regs) afterRegime
  have hr := s1Plan s h32 h64
  have hSame : afterRegime.regs = s.regs := BtiStep.bumpsState_regs _ _
  have hu := elUsingPlan (regimeAt s.regs) afterRegime (by rwa [hSame]) (regime_ne_el0 _)
  rw [hSame] at hu
  have hRegs : afterUsing.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans hSame
  have he := effectivePlan target afterUsing (by rwa [hRegs]) (by rwa [hRegs])
  rw [hRegs] at he
  dsimp only [afterUsing, afterRegime] at hu he
  have hTop : addrTop0 target true s =
      (if BitVec.ofBool (usesTopByte s.regs target) == 1#1 then 55 else 63,
        BtiStep.bumpsState (effectiveSites s.regs) afterUsing) := by
    simp only [addrTop0, hr, Prod.fst, Prod.snd, hu, Bool.false_eq_true, ↓reduceIte, he, afterUsing, afterRegime]
  unfold branchAddr0
  rw [hTop]
  cases hb : usesTopByte s.regs target <;>
    simp (config := {decide := true}) [hb, normalizedAddress, bit55, BitVec.ofBool, addressSites,
      afterUsing, afterRegime, bumps_append, List.append_assoc, Sail.Int.toNatChecked]

private theorem branchAgreement {ls : List Loc} (mem : ∀ l ∈ branchReads, l ∈ ls)
    {r r' : Regs} (h : Agree ls r r') :
    r.FeatureImpl = r'.FeatureImpl ∧
    r.bank_BitVec_64 .SCR_EL3 = r'.bank_BitVec_64 .SCR_EL3 ∧
    r.bank_BitVec_64 .HCR_EL2 = r'.bank_BitVec_64 .HCR_EL2 ∧
    r.bank_BitVec_64 .TCR_EL1 = r'.bank_BitVec_64 .TCR_EL1 ∧
    r.bank_BitVec_64 .TCR_EL2 = r'.bank_BitVec_64 .TCR_EL2 :=
  ⟨agree_features h (mem _ (by decide)), agree_b64 h _ (mem _ (by decide)),
    agree_b64 h _ (mem _ (by decide)), agree_b64 h _ (mem _ (by decide)), agree_b64 h _ (mem _ (by decide))⟩

private theorem planReads {α : Type} {ls : List Loc} (mem : ∀ l ∈ branchReads, l ∈ ls)
    (observe : Regs → α)
    (usesRegisters : ∀ r r' : Regs, r.FeatureImpl = r'.FeatureImpl →
      r.bank_BitVec_64 .SCR_EL3 = r'.bank_BitVec_64 .SCR_EL3 →
      r.bank_BitVec_64 .HCR_EL2 = r'.bank_BitVec_64 .HCR_EL2 →
      r.bank_BitVec_64 .TCR_EL1 = r'.bank_BitVec_64 .TCR_EL1 →
      r.bank_BitVec_64 .TCR_EL2 = r'.bank_BitVec_64 .TCR_EL2 → observe r = observe r') :
    ReadsRegs ls observe := by
  intro r r' h
  obtain ⟨f, scr, hcr, tcr1, tcr2⟩ := branchAgreement mem h
  exact usesRegisters r r' f scr hcr tcr1 tcr2

theorem addressSites_reads {ls : List Loc} (mem : ∀ l ∈ branchReads, l ∈ ls) : ReadsRegs ls addressSites := by
  apply planReads mem
  intro r r' feat scr hcr _ _
  simp only [addressSites, effectiveSites, regimeSites, upperELSites, hostSites, hostAt, el2At,
    hostBits, el2Sites, hasEL2, hasEL3, nonSecure, secureEL2, secureEL2Allowed, featureAt_congr feat,
    Register.SCR_EL3, Register.HCR_EL2, Regs.ref_BitVec_64, scr, hcr]
  rfl

theorem normalizedAddress_reads {ls : List Loc} (mem : ∀ l ∈ branchReads, l ∈ ls) (target : BitVec 64) :
    ReadsRegs ls (fun r => normalizedAddress r target) := by
  apply planReads mem
  intro r r' feat scr hcr tcr1 tcr2
  simp only [normalizedAddress, usesTopByte, hostAt, el2At, hostBits,
    hasEL2, hasEL3, nonSecure, secureEL2, secureEL2Allowed, featureAt_congr feat,
    Register.SCR_EL3, Register.HCR_EL2, Register.TCR_EL1, Register.TCR_EL2, Regs.ref_BitVec_64, scr, hcr, tcr1, tcr2]
  rfl

theorem profileTarget_run (target address : BitVec 64) (kind : BranchType) (conditional : Bool) (s : State) :
    (profileTarget target address kind conditional).run s = takenTail target address kind conditional s := by
  let brbe : Call Unit := .profile (.brbeBranch kind conditional address)
  let spe : Call Unit := .profile (.speBranch target kind conditional true)
  have hTail (t : State) :
      (if featureAt t.regs .FEAT_SPE then
        (Prog.call (fun _ => spe) (fun _ => writeTarget address)).run t
       else (writeTarget address).run t) =
      (do
        if featureAt t.regs .FEAT_SPE then spe.run
        writeReg Register._PC address
        writeReg Register.__BranchTaken true : SailM Unit) t := by
    by_cases h : featureAt t.regs .FEAT_SPE = true
    · simp only [h, ↓reduceIte, Prog.run_call, bind, EStateM.bind]
      cases spe.run t <;> rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rfl
  by_cases h : (featureAt s.regs .FEAT_BRBE && recordsBranch kind) = true
  · simp only [profileTarget, testRegs, Prog.run_test, Prog.run_call, takenTail,
      bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h, ↓reduceIte]
    cases brbe.run s with
    | error => rfl
    | ok _ t =>
      simpa only [brbe, spe, Prog.run_call, bind, EStateM.bind] using hTail t
  · simp only [profileTarget, testRegs, Prog.run_test, takenTail,
      bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h, Bool.false_eq_true, ↓reduceIte]
    exact hTail s

theorem branchProg_run (target : BitVec 64) (kind : BranchType) (conditional : Bool)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    (branchProg target kind conditional).run s = BranchTo target kind conditional s := by
  rw [branchTo_run target kind conditional s ready]
  unfold branchProg takenBranch
  simp only [Prog.run_setRegs, Prog.run_skip, Prog.run_peek, skipState_regs, profileTarget_run]
  let hinted := { s with regs := Register.Branchtypetaken.set kind s.regs }
  have hp := addressPlan target hinted ready.noAArch32Above ready.aa64el0
  change _ = takenTail target (branchAddr0 target hinted).1 kind conditional (branchAddr0 target hinted).2
  rw [hp]
  rfl

private theorem writeTarget_reads {ls : List Loc} (address : BitVec 64) : (writeTarget address).Reads ls := by
  apply Prog.Reads.setRegs
  · intro s t r r' _ _ l member
    simp at member
    rcases member with h | h <;> subst l <;> rfl
  · exact .done

private theorem profileTarget_reads {ls : List Loc} (mem : ∀ l ∈ branchReads, l ∈ ls)
    (target address : BitVec 64) (kind : BranchType) (conditional : Bool) :
    (profileTarget target address kind conditional).Reads ls := by
  have feature (f : Feature) : ReadsRegs ls (fun r => featureAt r f) := by
    intro r r' h
    exact featureAt_congr (branchAgreement mem h).1 f
  unfold profileTarget
  apply testRegs_reads (fun _ _ h => congrArg (fun v => v && recordsBranch kind) (feature .FEAT_BRBE _ _ h))
  · apply Prog.Reads.call (fun _ _ _ => rfl)
    intro _
    exact testRegs_reads (feature .FEAT_SPE) (.call (fun _ _ _ => rfl) (fun _ => writeTarget_reads _))
      (writeTarget_reads _)
  · exact testRegs_reads (feature .FEAT_SPE) (.call (fun _ _ _ => rfl) (fun _ => writeTarget_reads _))
      (writeTarget_reads _)

theorem branchProg_reads {ls : List Loc} (mem : ∀ l ∈ branchReads, l ∈ ls)
    (target : BitVec 64) (kind : BranchType) (conditional : Bool) :
    (branchProg target kind conditional).Reads ls := by
  apply Prog.Reads.setRegs
  · intro s t r r' _ _ l member
    simp only [List.mem_singleton] at member
    subst l
    rfl
  · exact .skip (addressSites_reads mem) (.peek (normalizedAddress_reads mem target)
      (fun address => profileTarget_reads mem target address kind conditional))

end IsaWitness.Std.Forms.Branch
