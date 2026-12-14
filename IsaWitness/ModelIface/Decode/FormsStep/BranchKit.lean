/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.IntKit
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Branch.GcsPlan.Hcrx

/-!
# `FormsStep.BranchKit`: shared branch-target normalization & `branchProg_run`

Mechanically ported from `main:IsaWitness/Std/Forms/Branch/{Core,Address}.lean` and
`Core/P/Model/{Regime,SimdAccess}.lean` using `ModelFacts`.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.FormsStep.IntKit
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.BranchKit

/-! ## Definitions (matching `Forms.Branch.*` & `Core.P.Kit.Branch.*`) -/

def recordsBranch (kind : BranchType) : Bool :=
  (kind == .BranchType_DIR) || ((kind == .BranchType_INDIR) ||
    ((kind == .BranchType_DIRCALL) || ((kind == .BranchType_INDCALL) || (kind == .BranchType_RET))))

noncomputable def takenTail (target address : BitVec 64) (kind : BranchType)
    (conditional : Bool) : SailM Unit := do
  let s ← get
  if featureAt s.regs .FEAT_BRBE && recordsBranch kind then
    (Call.profile (.brbeBranch kind conditional address)).run
  let s ← get
  if featureAt s.regs .FEAT_SPE then
    (Call.profile (.speBranch target kind conditional true)).run
  writeReg Register._PC address
  writeReg Register.__BranchTaken true

noncomputable def takenBranch (target : BitVec 64) (kind : BranchType)
    (conditional : Bool) : SailM Unit := fun s =>
  let hinted := { s with regs := Register.Branchtypetaken.set kind s.regs }
  let (address, addressed) := Regime.branchAddr0 target hinted
  takenTail target address kind conditional addressed

def upperELSites (r : Regs) : List Nat :=
  if hasEL3 r then [490, 487, 488] else [487, 488]

def regimeSites (r : Regs) : List Nat :=
  (if hasEL3 r then upperELSites r else []) ++ hostSites r

def regimeAt (r : Regs) : BitVec 2 :=
  if hostAt r then EL2 else EL1

def effectiveSites (r : Regs) : List Nat :=
  [567, 568] ++ regimeSites r ++ upperELSites r ++ (if hostAt r then hostSites r else [])

def addressSites (r : Regs) : List Nat :=
  regimeSites r ++ upperELSites r ++ effectiveSites r

def usesTopByte (r : Regs) (target : BitVec 64) : Bool :=
  let host := hostAt r
  let upper := bit55 target
  let tcr := if host then Register.TCR_EL2.get r else Register.TCR_EL1.get r
  let tbi := if host then
      (if upper then _get_TCR_EL2_Type_TBI1 tcr else _get_TCR_EL2_Type_TBI0 tcr)
    else (if upper then _get_TCR_EL1_Type_TBI1 tcr else _get_TCR_EL1_Type_TBI0 tcr)
  let tbid := if host then
      (if upper then _get_TCR_EL2_Type_TBID1 tcr else _get_TCR_EL2_Type_TBID0 tcr)
    else (if upper then _get_TCR_EL1_Type_TBID1 tcr else _get_TCR_EL1_Type_TBID0 tcr)
  tbi == 1#1 && (!featureAt r .FEAT_PAuth || tbid == 0#1)

def normalizedAddress (r : Regs) (target : BitVec 64) : BitVec 64 :=
  if usesTopByte r target then
    if bit55 target then sign_extend (Sail.BitVec.extractLsb target 55 0) 64
    else Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb target 55 0) 64
  else target

def writeTarget (address : BitVec 64) : Prog :=
  .setRegs (fun _ r => { r with _PC := address, __BranchTaken := true })
    [.field ._PC, .field .__BranchTaken] .done

def profileTarget (target address : BitVec 64) (kind : BranchType) (conditional : Bool) : Prog :=
  let next := testRegs (fun r => featureAt r .FEAT_SPE)
    (.call (fun _ => .profile (.speBranch target kind conditional true)) (fun _ =>
        writeTarget address))
    (writeTarget address)
  testRegs (fun r => featureAt r .FEAT_BRBE && recordsBranch kind)
    (.call (fun _ => .profile (.brbeBranch kind conditional address)) (fun _ => next)) next

def branchProg (target : BitVec 64) (kind : BranchType) (conditional : Bool) : Prog :=
  .setRegs (fun _ => Register.Branchtypetaken.set kind) [.field .Branchtypetaken] <|
    .skip addressSites <|
      .peek (fun r => normalizedAddress r target) (fun address =>
          profileTarget target address kind conditional)

/-! ## Helper lemmas -/

theorem decodePrefix_run (see : Int) (occs : List Nat) (body : Prog) (s : State) :
    (BtiStep.decodePrefix see occs body).run s =
      (BtiStep.bumps occs body).run { s with regs := Register.SEE.set see s.regs } := rfl

theorem bumps_run_nil (body : Prog) (s : State) :
    (BtiStep.bumps [] body).run s = body.run s := rfl

theorem prog_test_run (c : State → Bool) (t e : Prog) (s : State) :
    (Prog.test c t e).run s = if c s then t.run s else e.run s := by
  simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  cases c s <;> rfl

theorem prog_peek_run {α : Type} (f : Regs → α) (k : α → Prog) (s : State) :
    (Prog.peek f k).run s = (k (f s.regs)).run s := rfl

theorem skipSites_run (sites : List Nat) (s : State) :
    skipSites sites s = .ok () (BtiStep.bumpsState sites s) := by
  induction sites generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [skipSites, BtiStep.bumpsState, List.foldl_cons, Bind.bind, EStateM.bind,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, bumpState]
    exact ih _

theorem prog_skip_run (sites : Regs → List Nat) (k : Prog) (s : State) :
    (Prog.skip sites k).run s = k.run (BtiStep.bumpsState (sites s.regs) s) := by
  simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    skipSites_run]

theorem prog_call_run {α : Type} (c : State → Call α) (k : α → Prog) (s : State) :
    (Prog.call c k).run s = EStateM.bind (c s).run (fun a => (k a).run) s := rfl

theorem bumpsState_regs (sites : List Nat) (s : State) :
    (BtiStep.bumpsState sites s).regs = s.regs := by
  induction sites generalizing s with
  | nil => rfl
  | cons _ ts ih => exact ih (bumpState _ s)

theorem bumpsState_append (a b : List Nat) (s : State) :
    BtiStep.bumpsState b (BtiStep.bumpsState a s) = BtiStep.bumpsState (a ++ b) s := by
  simp only [BtiStep.bumpsState, List.foldl_append]

private theorem extract64 (target : BitVec 64) :
    Sail.BitVec.extractLsb target 63 0 = target := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Sail.BitVec.extractLsb]; omega

private theorem sail_ite_apply {α : Type} (c : Bool) (t e : SailM α) (s : State) :
    ((if c then t else e) : SailM α) s = if c then t s else e s := by
  cases c <;> rfl

section Proofs
variable [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
variable [hSimd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]

theorem addrTop0_run (addr : BitVec 64) (isInstr : Bool) (s : State) (ok : addrTopOk s = true) :
    AddrTop addr isInstr EL0 s = .ok (addrTop0 addr isInstr s).1 (addrTop0 addr isInstr s).2 := by
  unfold AddrTop addrTop0
  simp only [bind, EStateM.bind, hReg.haveEL_run, haveEL, beq_self_eq_true, Bool.true_or,
    ↓reduceIte, ArmFull.assert, PreSail.assert, hReg.pure_apply, sail_ite_apply,
    hReg.s1Regime0_run, hReg.elUsing_run _ _ (hReg.s1Regime0_ne s)]
  cases hu : (elUsing (s1Regime0 s).1 (s1Regime0 s).2).1
  · have hok : effTbiOk (elUsing (s1Regime0 s).1 (s1Regime0 s).2).2 = true := by
      simpa [addrTopOk, hu] using ok
    simp [hu, hReg.effTbi0_run _ _ _ hok, hReg.pure_apply, EStateM.pure]
  · simp [hu, hReg.pure_apply, EStateM.pure]

private theorem addrTop0_range (addr : BitVec 64) (isInstr : Bool) (s : State) :
    (addrTop0 addr isInstr s).1 = 31 ∨ (addrTop0 addr isInstr s).1 = 55 ∨
      (addrTop0 addr isInstr s).1 = 63 := by
  unfold addrTop0; dsimp only
  split
  · simp
  · split <;> simp

theorem addrTopOk_of (s : State) (h : noAArch32Above s.regs) : addrTopOk s = true := by
  have h' : noAArch32Above (s1Regime0 s).2.regs := by rw [hReg.s1Regime0_regs]; exact h
  have h'' : noAArch32Above (elUsing (s1Regime0 s).1 (s1Regime0 s).2).2.regs := by
    rw [hReg.elUsing_regs, hReg.s1Regime0_regs]; exact h
  simp [addrTopOk, hReg.effTbiOk_of _ h'']

theorem branchAddr0_run (v : BitVec 64) (s : State) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) (ok : addrTopOk s = true) :
    AArch64_BranchAddr v EL0 s = .ok (branchAddr0 v s).1 (branchAddr0 v s).2 := by
  unfold AArch64_BranchAddr branchAddr0
  simp only [bind, EStateM.bind, hEnd.usingAArch32_run s nrw aa64, Bool.not_false, ArmFull.assert,
    PreSail.assert, ↓reduceIte, hReg.pure_apply, sail_ite_apply, addrTop0_run v true s ok]
  rcases addrTop0_range v true s with h | h | h <;>
    simp (config := {decide := true}) [h, hReg.pure_apply, EStateM.pure, EL0, EL1]

theorem hostSites_eq (s : State) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    elIsInHost0 s = (hostAt s.regs, BtiStep.bumpsState (hostSites s.regs) s) := by
  have hu := hSimd.elUsingSites EL2 s h32 hReg.el2_ne
  let sites := if hasEL3 s.regs then [490, 487, 488] else [487, 488]
  have hreg := bumpsState_regs sites s
  have he := hSimd.el2EnabledSites (BtiStep.bumpsState sites s) (by rwa [hreg]) (by rwa [hreg])
  rw [hreg] at he
  by_cases hv : featureAt s.regs .FEAT_VHE = true
  · unfold elIsInHost0
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hu, Prod.fst, Prod.snd,
      show (if hasEL3 s.regs then [490, 487, 488] else [487, 488]) = sites from rfl, he]
    cases ht : el2At s.regs <;>
      simp [hostAt, hostBits, hostSites, hv, ht, hreg, sites, BtiStep.bumpsState, List.foldl_append]
  · simp [elIsInHost0, hostAt, hostSites, hv, BtiStep.bumpsState]

theorem s1Plan (s : State) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    s1Regime0 s = (regimeAt s.regs, BtiStep.bumpsState (regimeSites s.regs) s) := by
  let el3Sites := if hasEL3 s.regs then upperELSites s.regs else []
  have hn := bumpsState_regs el3Sites s
  have hh := hostSites_eq (BtiStep.bumpsState el3Sites s) (by rwa [hn]) (by rwa [hn])
  rw [hn] at hh
  have hel : EL3 ≠ EL0 := by decide
  have hu := hSimd.elUsingSites EL3 s h32 hel
  cases h3 : hasEL3 s.regs <;> cases hv : featureAt s.regs .FEAT_VHE <;>
    simp [s1Regime0, regimeAt, regimeSites, upperELSites, hSimd.haveEL3_eq _ h32,
      hu, hh, el3Sites, h3, hv, bumpsState_regs, BtiStep.bumpsState,
      List.foldl_append, hReg.bump_regs, hostAt, hostSites] at * <;> simp [hh]

private theorem regime_ne_el0 (r : Regs) : regimeAt r ≠ EL0 := by
  unfold regimeAt; split <;> decide

theorem effectivePlan (target : BitVec 64) (s : State) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    effTbi0 target true s = (BitVec.ofBool (usesTopByte s.regs target),
      BtiStep.bumpsState (effectiveSites s.regs) s) := by
  let afterDefaults := bumpState 568 (bumpState 567 s)
  have hRegime := s1Plan afterDefaults h32 h64
  change s1Regime0 afterDefaults = (regimeAt s.regs,
    BtiStep.bumpsState (regimeSites s.regs) afterDefaults) at hRegime
  let afterRegime := BtiStep.bumpsState (regimeSites s.regs) afterDefaults
  have hSame : afterRegime.regs = s.regs := bumpsState_regs _ _
  have hUsing := hSimd.elUsingSites (regimeAt s.regs) afterRegime (by rwa [hSame]) (regime_ne_el0 _)
  rw [hSame] at hUsing
  change elUsing (regimeAt s.regs) afterRegime = (false, BtiStep.bumpsState (upperELSites s.regs)
      afterRegime) at hUsing
  let afterUsing := BtiStep.bumpsState (upperELSites s.regs) afterRegime
  have hRegs : afterUsing.regs = s.regs := (bumpsState_regs _ _).trans hSame
  have hHost := hostSites_eq afterUsing (by rwa [hRegs]) (by rwa [hRegs])
  rw [hRegs] at hHost
  have hPre : tbiPre s = (regimeAt s.regs, afterRegime) := hRegime
  unfold effTbi0 tbiPair
  simp only [hPre, Prod.fst, Prod.snd, hUsing]
  have hOn : hostAt s.regs = true → featureAt s.regs .FEAT_VHE = true := by
    intro h; simp [hostAt] at h; exact h.1.1
  cases hh : hostAt s.regs with
  | false =>
      cases hp : featureAt s.regs .FEAT_PAuth <;>
        simp [regimeAt, usesTopByte, effectiveSites, hp, hh, EL1, EL2, EL3,
          BitVec.ofBool, afterUsing, afterRegime, afterDefaults, BtiStep.bumpsState,
          List.foldl_append]
  | true =>
      have hv := hOn hh
      simp only [afterUsing, afterRegime, afterDefaults, BtiStep.bumpsState] at hHost
      cases hp : featureAt s.regs .FEAT_PAuth <;>
        simp [regimeAt, usesTopByte, effectiveSites, hp, hv, hh, EL1, EL2, EL3,
          BitVec.ofBool, hHost, afterUsing, afterRegime, afterDefaults, BtiStep.bumpsState,
          List.foldl_append]

theorem addressPlan (target : BitVec 64) (s : State) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    branchAddr0 target s = (normalizedAddress s.regs target,
      BtiStep.bumpsState (addressSites s.regs) s) := by
  let afterRegime := BtiStep.bumpsState (regimeSites s.regs) s
  let afterUsing := BtiStep.bumpsState (upperELSites s.regs) afterRegime
  have hr := s1Plan s h32 h64
  have hSame : afterRegime.regs = s.regs := bumpsState_regs _ _
  have hu := hSimd.elUsingSites (regimeAt s.regs) afterRegime (by rwa [hSame]) (regime_ne_el0 _)
  rw [hSame] at hu
  change elUsing (regimeAt s.regs) afterRegime = (false, BtiStep.bumpsState (upperELSites s.regs)
      afterRegime) at hu
  have hRegs : afterUsing.regs = s.regs := (bumpsState_regs _ _).trans hSame
  have he := effectivePlan target afterUsing (by rwa [hRegs]) (by rwa [hRegs])
  rw [hRegs] at he
  dsimp only [afterUsing, afterRegime] at hu he
  have hTop : addrTop0 target true s =
      (if BitVec.ofBool (usesTopByte s.regs target) == 1#1 then 55 else 63,
        BtiStep.bumpsState (effectiveSites s.regs) afterUsing) := by
    simp only [addrTop0, hr, Prod.fst, Prod.snd, hu, Bool.false_eq_true, ↓reduceIte,
      he, afterUsing, afterRegime]
  unfold branchAddr0
  rw [hTop]
  cases hb : usesTopByte s.regs target <;>
    simp (config := {decide := true}) [hb, normalizedAddress, bit55, BitVec.ofBool, addressSites,
      afterUsing, afterRegime, bumpsState_append, List.append_assoc, Sail.Int.toNatChecked]

theorem branchTo_run (target : BitVec 64) (kind : BranchType) (conditional : Bool)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    BranchTo target kind conditional s = takenBranch target kind conditional s := by
  let hinted := { s with regs := Register.Branchtypetaken.set kind s.regs }
  have hAddress := branchAddr0_run target hinted ready.aarch64 ready.aa64el0
    (addrTopOk_of hinted ready.noAArch32Above)
  unfold BranchTo takenBranch
  simp only [Hint_Branch, bind, EStateM.bind, PreSail.writeReg_apply]
  change _ = takenTail target (Regime.branchAddr0 target hinted).1 kind conditional
    (Regime.branchAddr0 target hinted).2
  simp only [Sail.BitVec.length, show (64 == 32) = false by rfl,
    show (64 == 64) = true by rfl, Bool.false_eq_true, ↓reduceIte]
  have hUse := hEnd.usingAArch32_run hinted ready.aarch64 ready.aa64el0
  have hEl : (Register.PSTATE.get hinted.regs).EL = EL0 := ready.el0
  dsimp only [hinted] at hAddress hUse hEl
  simp only [EStateM.bind, hUse, Bool.not_false, pure, EStateM.pure,
    ArmFull.assert, PreSail.assert, ↓reduceIte, PreSail.readReg_apply, hEl, extract64, hAddress,
    HaveBRBExt, hEnd.feature_run]
  generalize Regime.branchAddr0 target hinted = normalized
  rcases normalized with ⟨address, current⟩
  simp only [takenTail, recordsBranch, Call.run, ProfOp.run, bind, EStateM.bind,
    get, getThe, MonadStateOf.get, EStateM.get, HaveStatisticalProfiling]
  by_cases hRecord : (featureAt current.regs .FEAT_BRBE && recordsBranch kind) = true
  · simp only [recordsBranch] at hRecord
    simp only [hRecord, ↓reduceIte, EStateM.bind]
    cases hBRBE : BRBEBranch kind conditional address current with
    | error => rfl
    | ok _ recorded =>
        simp only [EStateM.get, hEnd.feature_run]
        by_cases hSpe : featureAt recorded.regs .FEAT_SPE = true
        · simp only [hSpe, ↓reduceIte, EStateM.bind]
          cases SPEBranch target kind conditional true recorded <;> rfl
        · simp only [hSpe, Bool.false_eq_true, ↓reduceIte, EStateM.bind]
  · simp only [recordsBranch] at hRecord
    simp only [hRecord, Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.get, hEnd.feature_run]
    by_cases hSpe : featureAt current.regs .FEAT_SPE = true
    · simp only [hSpe, ↓reduceIte, EStateM.bind]
      cases SPEBranch target kind conditional true current <;> rfl
    · simp only [hSpe, Bool.false_eq_true, ↓reduceIte, EStateM.bind]

theorem profileTarget_run (target address : BitVec 64) (kind : BranchType) (conditional : Bool)
    (s : State) :
    (profileTarget target address kind conditional).run s =
      takenTail target address kind conditional s := by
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
    · simp only [h, ↓reduceIte, prog_call_run, bind, EStateM.bind]
      cases spe.run t <;> rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rfl
  by_cases h : (featureAt s.regs .FEAT_BRBE && recordsBranch kind) = true
  · simp only [profileTarget, testRegs, prog_test_run, prog_call_run, takenTail,
      bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h, ↓reduceIte]
    cases brbe.run s with
    | error => rfl
    | ok _ t =>
      simpa only [brbe, spe, prog_call_run, bind, EStateM.bind] using hTail t
  · simp only [profileTarget, testRegs, prog_test_run, takenTail,
      bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h, Bool.false_eq_true,
      ↓reduceIte]
    exact hTail s

theorem branchProg_run (target : BitVec 64) (kind : BranchType) (conditional : Bool)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    (branchProg target kind conditional).run s = BranchTo target kind conditional s := by
  rw [branchTo_run target kind conditional s ready]
  unfold branchProg takenBranch
  simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    set, MonadStateOf.set, EStateM.set, skipSites_run, profileTarget_run]
  let hinted := { s with regs := Register.Branchtypetaken.set kind s.regs }
  have hp := addressPlan target hinted ready.noAArch32Above ready.aa64el0
  change _ = takenTail target (branchAddr0 target hinted).1 kind conditional
    (branchAddr0 target hinted).2
  rw [hp, bumpsState_regs]

end Proofs

end IsaWitness.ModelIface.Decode.FormsStep.BranchKit
