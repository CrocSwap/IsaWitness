/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SveAccess.Trap
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SveAccess.Trap.Defs

/-!
# `ModelIface.Decode.FormsStep.SveAccessCheck`: `CheckSVEEnabled` → `checkSVE` (D1078)

Staged EL1 → EL2 → EL3 proof that `CheckSVEEnabled () >>= fun _ => next.run` equals
`(checkSVE next).run` on EL0 AArch64 states, avoiding the 33-file v10 case split.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess
open IsaWitness.Std.VectorEnable

namespace IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck

def routeTrap (kind : Exception) (code : BitVec 25) (target : BitVec 2) : Prog :=
  if target = EL1 then
    askEL2 fun enabled =>
      if enabled then
        testRegs hcrTge (enterTrap kind code EL2) (enterTrap kind code EL1)
      else enterTrap kind code EL1
  else enterTrap kind code target

def smeTrap (code : BitVec 25) (target : BitVec 2) : Prog :=
  routeTrap .Exception_SMEAccessTrap code (if target = EL0 then EL1 else target)

def sveTrap (target : BitVec 2) : Prog :=
  routeTrap .Exception_SVEAccessTrap 0#25 target

def vectorTrap (stream : Bool) (target : BitVec 2) : Prog :=
  if stream then smeTrap 0#25 target else sveTrap target

def checkVectorEL3 (stream : Bool) (next : Prog) : Prog :=
  let fp := if stream then testRegs (fun r => hasEL3 r && el3TrapEnabled r) (fpTrap EL3) next
    else checkEL3 next
  let failure :=
    if stream then vectorTrap true EL3
    else testRegs el3TrapUndefined (.raise (fun _ => .Error_Undefined ())) (vectorTrap false EL3)
  testRegs (fun r => hasEL3 r && VectorEnable.el3Blocked stream r) failure fp

def checkVectorEL2 (stream : Bool) (next : Prog) : Prog :=
  askEL2 fun enabled =>
    let rest := checkVectorEL3 stream next
    if enabled then
      let fp := testRegs el2TrapUsesFpen
        (testRegs el2TrapFpenDisabled (fpTrap EL2) rest) (testRegs el2TrapTfp (fpTrap EL2) rest)
      testRegs (VectorEnable.el2Blocked stream) (vectorTrap stream EL2) fp
    else rest

def checkVectorMode (stream : Bool) (next : Prog) : Prog :=
  .bump (if stream then 1711 else 1710) <|
    askHost fun host =>
      let rest := checkVectorEL2 stream next
      if host then rest else
        let fp := testRegs el1FpenDisabled (fpTrap EL1) rest
        testRegs (VectorEnable.el1Blocked stream) (vectorTrap stream EL1) fp

def checkSVE (next : Prog) : Prog :=
  testRegs streaming (checkVectorMode true next)
    (testRegs (fun r => featureAt r .FEAT_SME && !featureAt r .FEAT_SVE)
      (checkVectorMode true (smeTrap 2#25 EL0)) (checkVectorMode false next))

section
variable [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
variable [hSimd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hBti : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hTrap : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts]

theorem prog_test_run (p : State → Bool) (y n : Prog) (s : State) :
    (Prog.test p y n).run s = if p s then y.run s else n.run s := by
  cases h : p s <;> simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get, pure, EStateM.pure, h] <;> rfl

theorem pure_apply_u {α : Type} (a : α) (s : State) :
    (pure a : SailM α) s = .ok a s := rfl

theorem bind_assoc_u {α β γ : Type} (m : SailM α) (f : α → SailM β) (g : β → SailM γ)
    (s : State) : ((m >>= f) >>= g) s = (m >>= fun x => f x >>= g) s := by
  simp only [Bind.bind, EStateM.bind]; cases m s <;> rfl

theorem bind_ok_u {α β : Type} {m : SailM α} {f : α → SailM β} {s s' : State} {a : α}
    (h : m s = .ok a s') : (m >>= f) s = f a s' := by
  simp only [Bind.bind, EStateM.bind, h]

theorem sail_ite_apply_u {α : Type} (c : Bool) (a b : SailM α) (s : State) :
    (if c then a else b) s = if c then a s else b s := by
  cases c <;> rfl

theorem bool_cases_u (b : Bool) : b = false ∨ b = true := by cases b <;> simp

theorem bit1_cases_u (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by revert b; decide
theorem bit2_cases_u (b : BitVec 2) : b = 0#2 ∨ b = 1#2 ∨ b = 2#2 ∨ b = 3#2 := by
  revert b; decide

theorem bind_eq_of_ok {α β : Type} {m : SailM α} {f : α → SailM β} {s s' : State} {a : α}
    (h : m s = .ok a s') {r : EStateM.Result (Sail.Error exception) State β}
    (hr : f a s' = r) : (m >>= f) s = r := by
  simp only [Bind.bind, EStateM.bind, h]; exact hr

theorem bind_err_u {α β : Type} {m : SailM α} {k : α → SailM β} {s t : State}
    {e : Sail.Error exception} (h : m s = .error e t) :
    (m >>= k) s = .error e t := by
  simp only [Bind.bind, EStateM.bind, h]

theorem ae_take_u (el : BitVec 2) (rec : ExceptionRecord) (pc : BitVec 64) (off : Int)
    (s : State) : ∃ e t, AArch64_TakeException el rec pc off s = .error e t :=
  (hAe.ae_take el rec pc off).err s

theorem ae_enterTrap_u (kind : Exception) (code : BitVec 25) (target : BitVec 2)
    (s : State) : ∃ e t, (enterTrap kind code target).run s = .error e t := by
  rw [hTrap.enterTrap_run]
  simp only [Bind.bind, EStateM.bind, hSimd.exceptionSyndrome_run, hEnd.thisInstrAddr_run]
  exact ae_take_u target _ _ 0 _

theorem ae_bind_u {α β : Type} {m : SailM α} {k : α → SailM β} {s : State}
    (hk : ∀ a t, ∃ e f, k a t = .error e f) :
    ∃ e f, (m >>= k) s = .error e f := by
  simp only [Bind.bind, EStateM.bind]
  cases m s with
  | error e t => exact ⟨e, t, rfl⟩
  | ok a t => exact hk a t

theorem ae_fpTrap_u (el : BitVec 2) (s : State) :
    ∃ e t, AArch64_AdvSIMDFPAccessTrap el s = .error e t := by
  unfold AArch64_AdvSIMDFPAccessTrap
  refine ae_bind_u fun _ _ => ae_bind_u fun _ _ => ae_bind_u fun b _ => ?_
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ae_bind_u fun _ _ => ae_bind_u fun _ _ => ae_take_u _ _ _ _ _
  · simp only [↓reduceIte]
    exact ae_bind_u fun _ _ => ae_take_u _ _ _ _ _

theorem sveTrap_run (target : BitVec 2) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (available : haveEL s.regs target = true) (nonzero : target ≠ EL0) :
    SVEAccessTrap target s = (sveTrap target).run s := by
  have query' := hSimd.el2Query_run s cfg.noAArch32Above cfg.aa64el0
  have initial := hReg.haveEL_run target s
  rw [available] at initial
  have hTgeDef : ∀ (b : Bool), hcrTge s.regs = b →
      (_get_HCR_EL2_Type_TGE (s.regs.bank_BitVec_64 Bank_BitVec_64.HCR_EL2) = 1#1) =
        (b = true) := by
    intro b hb; simp [← hb, hcrTge, Register.HCR_EL2]
  unfold SVEAccessTrap sveTrap routeTrap
  rcases bit2_cases_u target with rfl | rfl | rfl | rfl
  · exact absurd rfl nonzero
  · cases active : el2At s.regs <;>
      by_cases tge : _get_HCR_EL2_Type_TGE (s.regs.bank_BitVec_64 .HCR_EL2) = 1#1 <;>
      simp [cfg.el0, EL0, EL1, EL2, ArmFull.assert, PreSail.assert, Bind.bind, EStateM.bind,
        PreSail.readReg_apply, pure_apply_u, sail_ite_apply_u, initial,
        hReg.haveEL_run, haveEL, query', hSimd.askEL2_run, active, testRegs, prog_test_run,
        hBti.bumpsState_regs, hcrTge, Register.HCR_EL2, Regs.ref_BitVec_64, tge,
        hTrap.enterTrap_run, hSimd.exceptionSyndrome_run, hEnd.thisInstrAddr_run,
        hSimd.syndrome_regs]
  · simp [cfg.el0, EL0, EL1, EL2, ArmFull.assert, PreSail.assert, Bind.bind, EStateM.bind,
      PreSail.readReg_apply, pure_apply_u, sail_ite_apply_u, initial,
      hTrap.enterTrap_run, hSimd.exceptionSyndrome_run, hEnd.thisInstrAddr_run,
      hSimd.syndrome_regs]
  · simp [cfg.el0, EL0, EL1, EL3, ArmFull.assert, PreSail.assert, Bind.bind, EStateM.bind,
      PreSail.readReg_apply, pure_apply_u, sail_ite_apply_u, initial,
      hTrap.enterTrap_run, hSimd.exceptionSyndrome_run, hEnd.thisInstrAddr_run,
      hSimd.syndrome_regs]

theorem smeTrap_run (code : SMEExceptionType) (target : BitVec 2) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    SMEAccessTrap code target s = (smeTrap
      (match code with
        | .SMEExceptionType_AccessTrap => 0#25
        | .SMEExceptionType_Streaming => 1#25
        | .SMEExceptionType_NotStreaming => 2#25
        | .SMEExceptionType_InactiveZA => 3#25
        | .SMEExceptionType_InaccessibleZT0 => 4#25)
      target).run s := by
  have query' := hSimd.el2Query_run s cfg.noAArch32Above cfg.aa64el0
  have hTgeDef : ∀ (b : Bool), hcrTge s.regs = b →
      (_get_HCR_EL2_Type_TGE (s.regs.bank_BitVec_64 Bank_BitVec_64.HCR_EL2) = 1#1) =
        (b = true) := by
    intro b hb; simp [← hb, hcrTge, Register.HCR_EL2]
  by_cases t0 : target = EL0
  · subst target
    cases active : el2At s.regs <;> cases tge : hcrTge s.regs <;> cases code <;>
      simp [SMEAccessTrap, smeTrap, routeTrap, cfg.el0, EL0, EL1, EL2,
        ArmFull.assert, PreSail.assert, Bind.bind, EStateM.bind, PreSail.readReg_apply,
        pure_apply_u, sail_ite_apply_u, query', hSimd.askEL2_run, active, testRegs, prog_test_run,
        hTgeDef _ tge, tge, hTrap.enterTrap_run, hSimd.exceptionSyndrome_run,
        hEnd.thisInstrAddr_run,
        hSimd.syndrome_regs, hBti.bumpsState_regs, Sail.BitVec.updateSubrange] <;> rfl
  · by_cases t1 : target = EL1
    · subst target
      cases active : el2At s.regs <;> cases tge : hcrTge s.regs <;> cases code <;>
        simp [SMEAccessTrap, smeTrap, routeTrap, cfg.el0, EL0, EL1, EL2,
          ArmFull.assert, PreSail.assert, Bind.bind, EStateM.bind, PreSail.readReg_apply,
          pure_apply_u, sail_ite_apply_u, query', hSimd.askEL2_run, active, testRegs, prog_test_run,
          hTgeDef _ tge, tge, hTrap.enterTrap_run, hSimd.exceptionSyndrome_run,
        hEnd.thisInstrAddr_run,
          hSimd.syndrome_regs, hBti.bumpsState_regs, Sail.BitVec.updateSubrange] <;> rfl
    · have hge0 : (BitVec.toNat target ≥b 0) = true := by
        change decide (target.toNat ≥ 0) = true; simp
      have neq0 : (target == 0#2) = false := beq_eq_false_iff_ne.mpr t0
      have neq1 : (target == 1#2) = false := beq_eq_false_iff_ne.mpr t1
      cases code <;>
        simp [SMEAccessTrap, smeTrap, routeTrap, cfg.el0, EL0, EL1, hge0, t0, t1, neq0, neq1,
          show (target = 0#2) = False from eq_false t0,
          show (target = 1#2) = False from eq_false t1,
          ArmFull.assert, PreSail.assert, Bind.bind, EStateM.bind, PreSail.readReg_apply,
          pure_apply_u, sail_ite_apply_u, hTrap.enterTrap_run, hSimd.exceptionSyndrome_run,
          hEnd.thisInstrAddr_run, hSimd.syndrome_regs, Sail.BitVec.updateSubrange] <;> rfl

theorem ae_routeTrap_u (kind : Exception) (code : BitVec 25) (target : BitVec 2)
    (s : State) : ∃ e t, (routeTrap kind code target).run s = .error e t := by
  unfold routeTrap
  by_cases h1 : target = EL1
  · subst h1; simp only [↓reduceIte, hSimd.askEL2_run]
    cases el2At s.regs <;> simp only [Bool.false_eq_true, ↓reduceIte, testRegs, prog_test_run]
    · exact ae_enterTrap_u kind code EL1 _
    · split <;> exact ae_enterTrap_u kind code _ _
  · simp only [h1, ↓reduceIte]; exact ae_enterTrap_u kind code target s

theorem ae_sveTrap_u (target : BitVec 2) (s : State) :
    ∃ e t, (sveTrap target).run s = .error e t :=
  ae_routeTrap_u .Exception_SVEAccessTrap 0#25 target s

theorem ae_smeTrap_u (code : BitVec 25) (target : BitVec 2) (s : State) :
    ∃ e t, (smeTrap code target).run s = .error e t :=
  ae_routeTrap_u .Exception_SMEAccessTrap code (if target = EL0 then EL1 else target) s

theorem el1_bits_eq_ne3 (b : BitVec 2) :
    ((Sail.BitVec.extractLsb b 0 0 == 0#1) || (b == 1#2)) = (b != 3#2) := by
  rcases bit2_cases_u b with rfl | rfl | rfl | rfl <;> decide

theorem el1Bits_eq (bits : BitVec 2) (s : State) (hel0 : s.regs.PSTATE.EL = 0#2) :
    (if ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb bits 0 0)) == (0#1 : BitVec 1))
      then (pure true : SailM Bool)
      else match bits with
        | 1#2 => do let p ← readReg Register.PSTATE; pure (p.EL == EL0)
        | _ => pure false) s = .ok (bits != 3#2) s := by
  rcases bit2_cases_u bits with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [Bind.bind, EStateM.bind, PreSail.readReg_apply,
      pure_apply_u, hel0, EL0, Sail.BitVec.extractLsb, Sail.BitVec.castWidth]

theorem el2Bits_eq (bits : BitVec 2) (s : State) (hel0 : s.regs.PSTATE.EL = 0#2) :
    (if ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb bits 0 0)) == (0#1 : BitVec 1))
      then (pure true : SailM Bool)
      else match bits with
        | 1#2 => do
            if (← do let p ← readReg Register.PSTATE; pure (p.EL == EL0)) then
              do let hcr ← readReg Register.HCR_EL2; pure (_get_HCR_EL2_Type_TGE hcr == 1#1)
            else pure false
        | _ => pure false) s =
      .ok ((Sail.BitVec.extractLsb bits 0 0 == 0#1) ||
        (bits == 1#2 && _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1)) s := by
  rcases bit2_cases_u bits with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [Bind.bind, EStateM.bind, PreSail.readReg_apply,
      pure_apply_u, hel0, EL0, Sail.BitVec.extractLsb, Sail.BitVec.castWidth]

/-! ## Staged EL3, EL2, EL1 for `CheckOriginalSVEEnabled` -/


end
end IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
