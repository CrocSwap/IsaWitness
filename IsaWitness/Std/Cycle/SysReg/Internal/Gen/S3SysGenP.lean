/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
public import IsaWitness.Std.Cycle.Proof.FormErrorProjection
public import IsaWitness.Std.Cycle.Proof.QueryProjection
public import IsaWitness.Std.Cycle.Proof.SysTrapPC
public import IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGDefs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Model.BtiStep

/-! # Sysreg generator at the error-census invariants (burn-5, D411 / D412)

The one shared base for census-form (`ExecInvP` / start projection / `TakenRegs`) SYS proofs. `GP W sX` is
`G` at the census invariants. The generic `G` / `GE` atoms of `S3SysGenProbe` apply unchanged; this module gives
the `P`-suffixed instances of the atoms stated at `ExecInvW` (the `Ps` heads, the side lemmas, `okS` heads) that
the SYS dispatch and the by-VA cache leaves use, the trap head (`gp_systemAccessTrap`, by modsys's
`sysTrapPC_takenRegs`), and the two error ends (`gp_undef_at`, `gp_eoi`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

/-- `G` at the census invariants: ok keeps `ExecInvP W sX`, an untaken error keeps the start projection, a taken
one gives `TakenRegs sX`. -/
abbrev GP (W : Footprint) (sX : State) {α : Type} (m : SailM α) : Prop :=
  G (ExecInvP W sX) (ExecInvP W sX) (fun v => projRegs v = projRegs sX) (TakenRegs sX) m

/-- The census counterpart of `Ps` (it is `GP`; kept as a name so step rules can switch `g_of_ps` by name). -/
abbrev PsP (W : Footprint) (sX : State) {α : Type} (m : SailM α) : Prop := GP W sX m

theorem g_of_psP {α : Type} {m : SailM α} (h : PsP W sX m) : GP W sX m := h

/-! ## Side lemmas at `ExecInvP` -/

theorem sI_sameP : ∀ s u : State, u.regs = s.regs → u.mem = s.mem → u.tags = s.tags →
    ExecInvP W sX s → ExecInvP W sX u := fun _ _ hr hm ht h => execInvP_same hr hm ht h

theorem el0_of_execInvP {s : State} (h : ExecInvP W sX s) : s.regs.PSTATE.EL = 0#2 := el0_of_execInvW h.1

theorem haveEL3_of_execInvP {s : State} (h : ExecInvP W sX s) :
    IsaWitness.Std.Regime.haveEL s.regs EL3 = true := haveEL3_of_execInvW h.1

theorem cHaveRMEP {s : State} (h : ExecInvP W sX s) : HaveRME () s = .ok false s := cHaveRME h.1.1.1

theorem el2Enabled_fst_of_execInvP {s : State} (h : ExecInvP W sX s) :
    (Regime.el2Enabled s).1 = SimdAccess.el2At s.regs := el2Enabled_fst_of_execInvW h.1

theorem encNeT16_of_execInvP {s : State} (h : ExecInvP W sX s) : s.regs.__ThisInstrEnc ≠ .__T16 :=
  encNeT16_of_execInvW h.1

/-! ## `Ps` heads at `ExecInvP` -/

theorem ps_of_sameP {α : Type} {m : SailM α}
    (h : ∀ s, ∃ v t, m s = .ok v t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags) : PsP W sX m :=
  fun s hs => by
    obtain ⟨v, t, hr, h1, h2, h3⟩ := h s
    show RunOK2 _ _ _ (m s)
    rw [hr]; exact execInvP_same h1 h2 h3 hs

theorem ps_readRegP {α : Type} (r : RegisterRef Regs α) : PsP W sX (readReg r : SailM α) := fun _ hs => hs

theorem ps_occLabelP (n : Nat) : PsP W sX (PreSail.occLabel n : SailM ChoiceLabel) := ps_of_sameP (occLabel_same n)

theorem ps_isFeatureImplementedP (f : Feature) : PsP W sX (IsFeatureImplemented f) := fun u hI => by
  show RunOK2 _ _ _ (IsFeatureImplemented f u)
  unfold IsFeatureImplemented
  simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply]
  exact hI

theorem ps_el2EnabledP : PsP W sX (EL2Enabled ()) := fun u hI => by
  show RunOK2 _ _ _ (EL2Enabled () u)
  have hU := ((cycleExecReady_iff u).1 hI.1.1.1.1).1.user
  rw [Regime.el2Enabled_run u, SimdAccess.el2EnabledSites u hU.noAArch32Above hU.aa64el0]
  obtain ⟨hm, ht⟩ := SysOpsW.bumpsState_mem_tags (SimdAccess.el2Sites u.regs) u
  exact execInvP_same (BtiStep.bumpsState_regs _ _) hm ht hI

/-! ## `okS` heads at `ExecInvP` -/

theorem okP.ArmFull.Functions.ELIsInHost {Iw E : State → Prop} (el : BitVec 2) (h : el = EL0) :
    G (ExecInvP W sX) (ExecInvP W sX) Iw E (ArmFull.Functions.ELIsInHost el) := by
  subst h
  exact g_run_same (fun s _ => elIsInHost0_run s) (fun s => elIsInHost0_regs s) (fun s => elIsInHost0_memG s)
    (fun s => elIsInHost0_tagsG s) sI_sameP

/-! ## Ends -/

/-- An Undefined error at a state with the start's registers. -/
theorem gp_undef_at {α : Type} {s t : State} (hs : ExecInvP W sX s) (hr : t.regs = s.regs) :
    RunOK2 (ExecInvP W sX) (fun v => projRegs v = projRegs sX) (TakenRegs sX)
      (EStateM.Result.error (Sail.Error.User (exception.Error_Undefined ())) t : EStateM.Result _ State α) :=
  ⟨by simp [AllowedExc, IsUNDEFINED], by simpa [IsExceptionTaken] using projRegs_of_same hr hs⟩

/-- An `EndOfInstruction` at an EL0 state: `TakenRegs` is vacuous at EL0. -/
theorem gp_eoi {α : Type} {s : State} (hel : s.regs.PSTATE.EL = 0#2) :
    RunOK2 (ExecInvP W sX) (fun v => projRegs v = projRegs sX) (TakenRegs sX)
      (EStateM.Result.error (Sail.Error.User (exception.Error_ExceptionTaken ())) s : EStateM.Result _ State α) := by
  refine ⟨by simp [AllowedExc, IsExceptionTaken], ?_⟩
  simp only [IsExceptionTaken, ↓reduceIte]
  exact fun hne => absurd hel hne

/-- **The system-access trap head** (EL1, or EL2 with EL2 enabled; ec 0 / 7 / 24), by modsys's
`sysTrapPC_takenRegs`. -/
theorem gp_systemAccessTrap (target : BitVec 2) (ec : Int)
    (hT : ∀ s, ExecInvP W sX s → target = 1#2 ∨ (target = 2#2 ∧ (el2Enabled s).1 = true))
    (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24) : GP W sX (AArch64_SystemAccessTrap target ec) := fun s hs =>
  sysTrapPC_takenRegs hs.1.1.1 (projRegs_of_execInvP hs) (hT s hs) hEc

end

end IsaWitness.Std.Cycle.Proof.SysGen
