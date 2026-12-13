/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.VectorEnable.Defs
import IsaWitness.ModelIface.Core.P.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess

@[expose] public noncomputable section

-- CORE: The model's current-EL execution-state and SVE/SME enable queries preserve registers and
-- consume ordered draws.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.Std.VectorEnable

theorem secureBelow_eq (s : State) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    isSecureBelowEL3 s = (secureBelow s.regs, if hasEL3 s.regs then bumpState 490 s else s) := by
  cases h3 : hasEL3 s.regs <;> cases h2 : hasEL2 s.regs <;> cases hs : secureEL2 s.regs <;>
    simp [isSecureBelowEL3, secureBelow, scrGen, haveAArch64, h64,
      haveEL2_eq _ h32, haveEL3_eq _ h32, h3, h2, hs, secureEL2] <;>
    simp_all [secureEL2]

theorem knownEL0 (s : State) (secure : Bool) (h0 : s.regs.PSTATE.EL = EL0) :
    (elK EL0 secure s).1.1 = true := by
  unfold elK
  dsimp only
  repeat' split <;> simp_all [EL0, EL1, EL2, EL3]

theorem elStateCurrent_run (s : State) (secure : Bool) (h0 : s.regs.PSTATE.EL = EL0) :
    ELStateUsingAArch32 EL0 secure s =
      .ok (elK EL0 secure (bumpState 488 (bumpState 487 s))).1.2
        (elK EL0 secure (bumpState 488 (bumpState 487 s))).2 := by
  unfold ELStateUsingAArch32
  have hk := knownEL0 (bumpState 488 (bumpState 487 s)) secure h0
  simp only [bind, EStateM.bind, occLabel_run, PreSail.undefined_bool_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, pure_apply, elK_run,
    ArmFull.assert, PreSail.assert, sail_ite_apply, hk, ↓reduceIte]

theorem el0Mode_run (s : State) (h0 : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ELUsingAArch32 EL0 s = .ok (el0A32 s.regs) (BtiStep.bumpsState (el0Sites s.regs) s) := by
  have hs := elStateCurrent_run s (secureBelow s.regs) h0
  have hs3 := elStateCurrent_run (bumpState 490 s) (secureBelow s.regs) h0
  simp only [EL0] at hs hs3
  have he2 := haveEL2_eq s.regs h32
  have he3 := haveEL3_eq s.regs h32
  simp only [EL2, EL3] at he2 he3
  unfold ELUsingAArch32
  rw [bind_okS (isSecureBelowEL3_run s), secureBelow_eq s h32 h64]
  cases h3 : hasEL3 s.regs <;>
    cases h0f : featureAt s.regs .FEAT_AA32EL0 <;>
    simp [hs, hs3, h3, h0f, el0Sites, el0A32, elK, haveAArch64, h64, haveAArch32EL,
      he2, he3, EL0, EL1, EL2, EL3, h0, secureEL2, hostBits,
      BtiStep.bumpsState, bump_regs] <;> (repeat' split) <;>
    by_cases hn : s.regs.PSTATE.nRW = 1#1 <;> simp_all [hn, beq_iff_eq] <;> grind

theorem askEL0Mode_run (k : Bool → Prog) (s : State) :
    (askEL0Mode k).run s = (k (el0A32 s.regs)).run (BtiStep.bumpsState (el0Sites s.regs) s) := by
  have noA32 : featureAt s.regs .FEAT_AA32EL0 = false → el0A32 s.regs = false := by
    intro h
    simp [el0A32, h]
  cases h3 : hasEL3 s.regs <;> cases hf : featureAt s.regs .FEAT_AA32EL0 <;> cases hmode : el0A32
      s.regs <;>
    simp [askEL0Mode, SimdAccess.testRegs, h3, hf, hmode, el0Sites, BtiStep.run_bumps,
      BtiStep.bumpsState_regs, BtiStep.bumpsState, bump_regs] <;> simp_all

theorem queryMode_run (stream : Bool) (k : Bool → Prog) (s : State) :
    (queryMode stream k).run s =
      (k (enabledPlan stream s.regs).1).run (BtiStep.bumpsState (enabledPlan stream s.regs).2 s) :=
          by
  have hs (state : State) (rs : List Nat) :
      (List.foldl (fun st site => bumpState site st) state rs).regs = state.regs :=
    BtiStep.bumpsState_regs rs state
  cases a32 : el0A32 s.regs
  · cases host : hostAt s.regs <;> cases c1 : el1Blocked stream s.regs <;>
      cases h2 : el2At s.regs <;> cases c2 : el2Blocked stream s.regs <;>
      cases h3 : hasEL3 s.regs <;> cases c3 : el3Blocked stream s.regs <;>
      simp [queryMode, askEL0Mode_run, askHost_run, askEL2_run, SimdAccess.testRegs, enabledPlan,
        a32, host, c1, h2, c2, h3, c3, BtiStep.bumpsState_regs, BtiStep.bumpsState, bump_regs,
        List.foldl_append, hs]
  · simp [queryMode, askEL0Mode_run, enabledPlan, a32, BtiStep.bumpsState_regs, Regime.bump_regs,
      BtiStep.bumpsState]

theorem el0A32_reads {ls : List Loc} (mem : ∀ l ∈ accessReads, l ∈ ls)
    (state : ∀ l ∈ stateReads, l ∈ ls) : ReadsRegs ls el0A32 := by
  have hh2 : ReadsRegs ls hasEL2 := by simd_reads mem
  have hh3 : ReadsRegs ls hasEL3 := by simd_reads mem
  have hs2 : ReadsRegs ls secureEL2 := by simd_reads mem
  have hhost : ReadsRegs ls hostBits := by simd_reads mem
  intro r r' h
  have f := agree_features h (mem _ (by decide : Loc.field .FeatureImpl ∈ accessReads))
  have c : Register.SCR_EL3.get r = Register.SCR_EL3.get r' :=
    agree_b64 h .SCR_EL3 (mem _ (by decide : Loc.bBitVec_64 .SCR_EL3 ∈ accessReads))
  have hcr : Register.HCR_EL2.get r = Register.HCR_EL2.get r' :=
    agree_b64 h .HCR_EL2 (mem _ (by decide : Loc.bBitVec_64 .HCR_EL2 ∈ accessReads))
  have nr := agree_pstateField h .nRW (state _ (by decide : Loc.pstate .nRW ∈ stateReads))
  change r.PSTATE.nRW = r'.PSTATE.nRW at nr
  simp only [el0A32, secureBelow, hh2 _ _ h, hh3 _ _ h, hs2 _ _ h, hhost _ _ h, c, hcr,
    featureAt_congr f, nr]

theorem askEL0Mode_reads {ls : List Loc} (mem : ∀ l ∈ accessReads, l ∈ ls)
    (state : ∀ l ∈ stateReads, l ∈ ls) {k : Bool → Prog} (hk : ∀ b, (k b).Reads ls) :
    (askEL0Mode k).Reads ls := by
  let p := testRegs (fun r => featureAt r .FEAT_AA32EL0)
    (.bump 8 (testRegs el0A32 (k true) (k false))) (k false)
  have hp : p.Reads ls := testRegs_reads (by simd_reads mem)
    (.bump (testRegs_reads (el0A32_reads mem state) (hk true) (hk false))) (hk false)
  exact testRegs_reads (by simd_reads mem)
    (.bump (BtiStep.bumps_reads [487, 488] p hp)) (BtiStep.bumps_reads [487, 488] p hp)

theorem queryMode_reads {ls : List Loc} (mem : ∀ l ∈ accessReads, l ∈ ls)
    (state : ∀ l ∈ stateReads, l ∈ ls) (stream : Bool) {k : Bool → Prog} (hk : ∀ b, (k b).Reads ls)
        :
    (queryMode stream k).Reads ls := by
  have hr1 : ReadsRegs ls (el1Blocked stream) := by
    intro r r' h
    have c : Register.CPACR_EL1.get r = Register.CPACR_EL1.get r' :=
      agree_b64 h .CPACR_EL1 (mem _ (by decide : Loc.bBitVec_64 .CPACR_EL1 ∈ accessReads))
    simp only [el1Blocked, c]
  have hUses : ReadsRegs ls el2TrapUsesFpen := by simd_reads mem
  have hr2 : ReadsRegs ls (el2Blocked stream) := by
    intro r r' h
    have c : Register.CPTR_EL2.get r = Register.CPTR_EL2.get r' :=
      agree_b64 h .CPTR_EL2 (mem _ (by decide : Loc.bBitVec_64 .CPTR_EL2 ∈ accessReads))
    have hcr : Register.HCR_EL2.get r = Register.HCR_EL2.get r' :=
      agree_b64 h .HCR_EL2 (mem _ (by decide : Loc.bBitVec_64 .HCR_EL2 ∈ accessReads))
    simp only [el2Blocked, hUses _ _ h, c, hcr]
  have hh3 : ReadsRegs ls hasEL3 := by simd_reads mem
  have hr3 : ReadsRegs ls (fun r => hasEL3 r && el3Blocked stream r) := by
    intro r r' h
    have c : Register.CPTR_EL3.get r = Register.CPTR_EL3.get r' :=
      agree_b64 h .CPTR_EL3 (mem _ (by decide : Loc.bBitVec_64 .CPTR_EL3 ∈ accessReads))
    simp only [el3Blocked, hh3 _ _ h, c]
  let p := testRegs (fun r => hasEL3 r && el3Blocked stream r) (k false) (k true)
  have hp : p.Reads ls := testRegs_reads hr3 (hk false) (hk true)
  have he : (askEL2 fun enabled =>
      if enabled then testRegs (el2Blocked stream) (k false) p else p).Reads ls := by
    apply askEL2_reads mem
    intro enabled
    cases enabled
    · exact hp
    · exact testRegs_reads hr2 (hk false) hp
  unfold queryMode
  apply Prog.Reads.bump
  apply askEL0Mode_reads mem state
  intro a32
  cases a32
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply askHost_reads mem
    intro host
    cases host
    · exact testRegs_reads hr1 (hk false) he
    · exact he
  · exact hk false

theorem askEnabled_reads {ls : List Loc} (mem : ∀ l ∈ accessReads, l ∈ ls)
    (state : ∀ l ∈ stateReads, l ∈ ls) {k : Bool → Prog} (hk : ∀ b, (k b).Reads ls) :
    (askEnabled k).Reads ls := by
  unfold askEnabled
  exact testRegs_reads (by simd_reads mem) (queryMode_reads mem state true hk)
    (testRegs_reads (by simd_reads mem) (queryMode_reads mem state false hk) (hk false))

end IsaWitness.Std.VectorEnable
