/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchRegs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.Arch.Interface.Fetch
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.S4
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Features

/-!
# [F] S3 Fetch + Post-Entry Epilogue Facts (D971)

Pure-Arch interface for `PartFetch`: mapped fetch, faulting fetch + epilogue post,
misaligned fetch + epilogue post, and pre-fetch prefix/address frame transport.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Arch.S3Fetch
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.SimdAccess IsaWitness.Std.Cycle
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

public section

/-- Pure register update on State. -/
abbrev setReg {τ : Type} (r : RegisterRef Regs τ) (v : τ) (s : IsaWitness.Std.State) :
    IsaWitness.Std.State := { s with regs := r.set v s.regs }

/-- The register update that sets `EDSCR.PipeAdv := 1` after the `MDCCSR` read overlay. -/
@[expose] noncomputable def pipeReg : RegisterRef Regs Unit where
  get := fun _ => ()
  set := fun _ r =>
    Register._EDSCR.set (_update_EDSCR_Type_PipeAdv (Exception.edscrB r) 1#1) r

/-- Non-step-gated fetch scope (foundational mirror of `FetchScopeNS`). -/
@[expose] def FetchScopeF (s : IsaWitness.Std.State) : Prop :=
  s.regs.PSTATE.EL = 0#2 ∧
  s.regs.PSTATE.nRW = 0#1 ∧
  s.regs.PSTATE.IL = 0#1 ∧
  s.regs._PC.toNat % 4 = 0 ∧
  _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
  ∃ (acc : AccessDescriptor) (c : Cfg),
    ifetchAcc s = some acc ∧ InScope s s.regs._PC acc c

/-- Epilogue-readiness postcondition matching `Step.S3SyncEnd.Facts.syncEnd_of_epilogueReady`. -/
@[expose] def FetchEntryPostF (s tE : IsaWitness.Std.State) : Prop :=
  Register.SPESampleInFlight.get tE.regs = false ∧
  (Register.ShouldAdvanceSS.get tE.regs = true →
    featureAt tE.regs .FEAT_RME = false ∧
    haveEL tE.regs EL3 = true ∧
    _get_SCR_EL3_Type_NS (Register.SCR_EL3.get tE.regs) = 1#1 ∧
    noAArch32Above tE.regs ∧
    featureAt tE.regs .FEAT_AA64EL0 = true ∧
    (tE.regs.PSTATE.EL = EL2 → el2At tE.regs = true) ∧
    _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get tE.regs) = 0#1) ∧
  Register.ShouldAdvanceIT.get tE.regs = false ∧
  Register.__BranchTaken.get tE.regs = true ∧
  Register._EDSCR.get tE.regs = Register._EDSCR.get s.regs

class Facts : Prop where
  s4_fetchInstr_mapped :
    ∀ (s : IsaWitness.Std.State), FetchScopeF s → ∀ (w : BitVec 32),
      fetchWord? s s.regs._PC = some w →
      ∃ t : IsaWitness.Std.State,
        (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) t
  fetchFault_entry_post :
    ∀ (s : IsaWitness.Std.State) (user : Debug.UserCtx s),
      haltedAt s.regs = false →
      _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1 →
      Register.SPESampleInFlight.get s.regs = false →
      CatchQuiet s →
      FetchScopeF s →
      ∀ (c : Cfg), cfgAt s s.regs._PC = some c →
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∃ kind level, alt.outcome = .fault kind level) →
      (∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
        ∀ k l, alt.outcome = .fault k l → alt.update = none) →
      CycleSynchronousEntryConfig s.regs →
      NonSecureCycle s.regs →
      Register.ShouldAdvanceIT.get s.regs = false →
      ∃ tE : IsaWitness.Std.State,
        (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
          .error (.User (.Error_ExceptionTaken ())) tE ∧
        Cycle.ExceptionOutcomeFrom Cycle.fetchEntryFp .instrAbort s tE ∧
        FetchEntryPostF s tE
  fetchAlign_entry_post :
    ∀ (s : IsaWitness.Std.State) (user : Debug.UserCtx s),
      haltedAt s.regs = false →
      _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1 →
      Register.SPESampleInFlight.get s.regs = false →
      CatchQuiet s →
      s.regs._PC.toNat % 4 ≠ 0 →
      CycleSynchronousEntryConfig s.regs →
      NonSecureCycle s.regs →
      Register.ShouldAdvanceIT.get s.regs = false →
      ∃ tE : IsaWitness.Std.State,
        (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
          .error (.User (.Error_ExceptionTaken ())) tE ∧
        Cycle.ExceptionOutcomeFrom Cycle.fetchEntryFp .alignment s tE ∧
        FetchEntryPostF s tE
  fetchWord_readWordLE :
    ∀ (s : IsaWitness.Std.State) (va : BitVec 64) (c : Cfg) (pa : Nat) (u : Option LeafUpdate),
      cfgAt s va = some c → va.toNat % 4 = 0 →
      okResult (translate c (memOf s) fetchAccess va) = some (pa, u) →
      (∀ i < 4, isMMIO (pa + i) = false) →
      (∀ i < 4, ((applyUpdate c.ee s.mem u).get? (pa + i)).isSome) →
      fetchWord? s va = some (readWordLE (applyUpdate c.ee s.mem u) pa)
  ifetchAcc_access :
    ∀ {s : IsaWitness.Std.State} {acc : AccessDescriptor},
      ifetchAcc s = some acc → accessOf acc true = fetchAccess
  singleAlt : ∀ (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64),
    (translate c m acc va).residuals = [] → (translate c m acc va).alts.length = 1
  faultNoUpdate : ∀ (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64) (alt : Alt)
    (k : FaultKind) (l : Nat), alt ∈ (translate c m acc va).alts →
    alt.outcome = .fault k l → (translate c m acc va).residuals = [] → alt.update = none
  fetchScopeF_of_same :
    ∀ {s t : IsaWitness.Std.State}, Drive.Same s t → FetchScopeF s → FetchScopeF t
  fetchScopeF_pipe :
    ∀ (s : IsaWitness.Std.State), FetchScopeF s → FetchScopeF (setReg pipeReg () s)
  fetchScopeF_it :
    ∀ (s : IsaWitness.Std.State) (b : Bool),
      FetchScopeF s → FetchScopeF (setReg Register.ShouldAdvanceIT b s)
  fetchScopeF_ss :
    ∀ (s : IsaWitness.Std.State) (b : Bool),
      FetchScopeF s → FetchScopeF (setReg Register.ShouldAdvanceSS b s)
  cfgAt_pref :
    ∀ (s s4 : IsaWitness.Std.State) (v : BitVec 32) (va : BitVec 64),
      s4.regs = (setReg Register.ShouldAdvanceSS true
        (setReg Register.ShouldAdvanceIT false (setReg Register._EDSCR v s))).regs →
      cfgAt s4 va = cfgAt s va
  fetchWord_pref :
    ∀ (s s4 : IsaWitness.Std.State) (v : BitVec 32) (va : BitVec 64),
      s4.regs = (setReg Register.ShouldAdvanceSS true
        (setReg Register.ShouldAdvanceIT false (setReg Register._EDSCR v s))).regs →
      s4.mem = s.mem →
      fetchWord? s4 va = fetchWord? s va
  pipeWrite_run :
    ∀ (s : IsaWitness.Std.State),
      EDSCR_write (_update_EDSCR_Type_PipeAdv (Exception.edscrB s.regs) 1#1) s =
        .ok () (setReg pipeReg () s)
  pipeEdscrStatus :
    ∀ (r : Regs),
      (Register._EDSCR.get (pipeReg.set () r)).extractLsb' 0 6 =
        (Register._EDSCR.get r).extractLsb' 0 6
  pipeHalted :
    ∀ (s : IsaWitness.Std.State),
      haltedAt s.regs = false → haltedAt (setReg pipeReg () s).regs = false
  haltedAt_of_off :
    ∀ {s : IsaWitness.Std.State}, Debug.Off s → haltedAt s.regs = false
  thisInstrAddr64_run :
    ∀ (s : IsaWitness.Std.State), (ThisInstrAddr 64 : SailM (BitVec 64)) s = .ok s.regs._PC s

end

end IsaWitness.ModelIface.Arch.S3Fetch
