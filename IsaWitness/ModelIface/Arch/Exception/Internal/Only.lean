/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.Only
import IsaWitness.ModelIface.Arch.Exception.Defs.Only
public import IsaWitness.ModelIface.Arch.Exception.Internal.Prefix
public import IsaWitness.ModelIface.Arch.Exception.Internal.Step1
public import IsaWitness.ModelIface.Arch.Exception.Internal.PreEq
public import IsaWitness.ModelIface.Arch.Exception.Internal.NoUserTail
public import IsaWitness.ModelIface.Arch.Exception.Internal.Catch
public import IsaWitness.ModelIface.Arch.Exception.Internal.Run

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 step 2 (only `Error_ExceptionTaken`): from the ordinary-entry context with no exception catch
configured,
every architectural exception `AArch64_TakeException` raises is `Error_ExceptionTaken`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option maxRecDepth 100000
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000

source_no_user mz_noUser : fun (el : BitVec 2) => MaybeZeroSVEUppers el
source_projection_frame mz_osec : fun (el : BitVec 2) => MaybeZeroSVEUppers el using osec
source_projection_frame pre2_osec : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) =>
  pre2 el rec ret off false false using osec

set_option maxHeartbeats 400000 in
/-- From AArch64 state, `UsingAArch32` returns `false` or fails a model assertion, leaving the state
  unchanged. -/
theorem usingAArch32_nrw0 (s : State) (h : s.regs.PSTATE.nRW = 0#1) :
    UsingAArch32 () s = .ok false s ∨ ∃ m, UsingAArch32 () s = .error (.Assertion m) s := by
  have hp : (Register.PSTATE.get s.regs).nRW = 0#1 := h
  rcases h0 : featureAt s.regs .FEAT_AA32EL0 <;> rcases h1 : featureAt s.regs .FEAT_AA64EL0 <;>
    rcases h2 : featureAt s.regs .FEAT_AA64EL1 <;> rcases h3 : featureAt s.regs .FEAT_AA64EL2 <;>
    rcases h4 : featureAt s.regs .FEAT_AA64EL3 <;>
    simp [UsingAArch32, HaveAArch32, HaveAArch64, bind, EStateM.bind, readReg, PreSail.readReg,
        pure,
      EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get, ArmFull.assert, PreSail.assert,
      throw, throwThe, MonadExceptOf.throw, EStateM.throw, isFeatureImplemented_run, hp, h, h0, h1,
          h2, h3, h4]

theorem query_feat (f : Feature) (b : Bool) (s : State) (h : IsFeatureImplemented f s = .ok b s) :
    featureAt s.regs f = b := by
  rw [isFeatureImplemented_run] at h
  cases h; rfl

/-- **E1 step 2.** Under the ordinary-entry context and `CatchQuiet`, the only architectural
exception entry raises
is `Error_ExceptionTaken`. -/
theorem takeException_onlyTaken (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off :
    Int) (s : State)
    (hc : EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) : e = .Error_ExceptionTaken ()
        := by
  have hEL : haveELB s.regs el = true := by
    have := hc.haveEL; unfold Query at this; rw [haveEL_run] at this; injection this
  obtain ⟨s1, h32, h1r, h1m, h1t, -⟩ := hc.targetA64
  have hH : haltedB s.regs = false := by
    have := hc.notHalted; unfold Query at this; rw [halted_run] at this; injection this
  have hI : featureAt s.regs .FEAT_IESB = false ∨
      ∃ v, QueryD (SCTLR_read el) s v ∧ _get_SCTLRType_IESB v = 0#1 ∧ featureAt s.regs
          .FEAT_DoubleFault = false := by
    rcases hc.noIesb with h0 | ⟨v, hv, hb, hd⟩
    · exact Or.inl (query_feat _ _ _ h0)
    · exact Or.inr ⟨v, hv, hb, query_feat _ _ _ hd⟩
  have hT : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0 := by
    rcases hc.noTx with h0 | h0
    · exact Or.inl (query_feat _ _ _ h0)
    · exact Or.inr h0
  obtain ⟨s2, h2r, -, -, heq⟩ := take_prefix_gen el rec ret off s s1 hEL h32 h1r h1m h1t hc.notBelow
      hH hI hT
  rw [heq] at h
  have hn2 : s2.regs.PSTATE.nRW = 0#1 := by rw [h2r]; exact hc.fromA64
  rcases usingAArch32_nrw0 s2 hn2 with hU | ⟨m, hU⟩
  · obtain ⟨u, hmz, hs2⟩ := takeTail_step el rec ret off s2 t e h hU (fun e' u =>
      mz_noUser el s2 e' u)
    have hou : osec u = osec s := by
      have := mz_osec el s2; rw [hmz] at this; exact this.trans (by simp [osec, h2r])
    rw [seg2_pre] at hs2
    rcases bind_error hs2 with hp | ⟨_, u', hp, hce⟩
    · exact absurd hp (pre2_noUser el rec ret off u e t)
    · have hou' : osec u' = osec s := by
        have := pre2_osec el rec ret off u; rw [hp] at this; exact this.trans hou
      have hq' : (u'.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32 := by
        have : u'.regs.bank_BitVec_64 .OSECCR_EL1 = s.regs.bank_BitVec_64 .OSECCR_EL1 := hou'
        rw [this]; exact hq
      obtain ⟨hcn, -⟩ := catch_quiet u' hq'
      simp only [catchEoi] at hce
      rcases bind_error hce with hk | ⟨_, u'', -, heoi⟩
      · exact absurd hk (hcn e t)
      · simp [EndOfInstruction, PreSail.sailThrow, sailThrow, throw, throwThe, MonadExceptOf.throw,
          EStateM.throw] at heoi
        exact heoi.1.symm
  · rw [takeTail_unfold] at h
    simp only [bind, EStateM.bind, hU] at h
    cases h

end IsaWitness.Std.Exception
