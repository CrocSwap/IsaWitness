/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Translate
public import IsaWitness.ModelIface.Step.TwoRun.FetchPair
public import IsaWitness.ModelIface.Step.Shims

/-!
# Walk Congruence (b) W7 — Weakened Two-Run Pair & Register-Preservation Helpers

Provides:
- `translateAddress_ok_transfer`: shape agreement for identical non-register state (`SameNonReg`,
  including identical memory; CT-memory shape agreement under differing secret memory remains
  open / tracked with `tworun` StepPair lockstep).
- `translateAddress_pair_weak`: direct drop-in replacement for `walkLeak_of_releaseControls`
  requiring only `WalkRegsEq s1.regs s2.regs` instead of `UserContentRegsEq`.
- `congrGenMpamIfetch` / `congrCreateAccDescIFetch`: `WalkCongr` for instruction-fetch descriptor
  creation (`NewAccDesc .AccessType_IFETCH`).
- `WalkRegsEq` preservation helpers (`walkRegsEq_set_gpr`, `walkRegsEq_set_btype`,
  `walkRegsEq_set_step`, `walkRegsEq_fetchInstrRegs_none`, `walkRegsEq_of_sysBaseline_pair`)
  so `tworun` can drop `CC-TR-SYSREGEQ` without touching `ArmFull.Regs` internals.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Translate IsaWitness.Std.Kit.Closure
open IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false

/-- O12: `AArch64_TranslateAddress` shape agreement under `pubMem`-only memory agreement
    (tables public; secret memory outside `pubMem` may differ arbitrarily). -/
theorem translateAddress_ok_transfer_pubMem
    {pubMem : Nat → Prop} {s1 s2 t1 : State} {va : BitVec 64} {acc : AccessDescriptor}
    {aligned : Bool} {size : Int} {ad : AddressDescriptor}
    (hs1 : TScope s1) (hel : acc.el = EL0) (hsame : SamePub pubMem s1 s2)
    (hrun1 : AArch64_TranslateAddress va acc aligned size s1 = .ok ad t1)
    (hreads : ∀ pa ∈ (eventDelta s1 t1).flatMap readBytes, pubMem pa) :
    ∃ t2, AArch64_TranslateAddress va acc aligned size s2 = .ok ad t2 ∧ SamePub pubMem t1 t2 :=
  (translateAddress_walkCongr va acc aligned size hel).run pubMem s1 s2 t1 ad hs1 hsame hrun1 hreads

/-- Shape agreement for identical non-register state (`SameNonReg`, including memory). -/
theorem translateAddress_ok_transfer
    {s1 s2 t1 : State} {va : BitVec 64} {acc : AccessDescriptor} {aligned : Bool} {size : Int}
    {ad : AddressDescriptor}
    (hs1 : TScope s1) (hel : acc.el = EL0) (hsame : SameNonReg s1 s2)
    (hrun1 : AArch64_TranslateAddress va acc aligned size s1 = .ok ad t1) :
    ∃ t2, AArch64_TranslateAddress va acc aligned size s2 = .ok ad t2 ∧
      SamePub (fun _ => True) t1 t2 :=
  translateAddress_ok_transfer_pubMem hs1 hel (samePub_of_sameNonReg hsame) hrun1
    (fun _ _ => trivial)

/-- Direct drop-in two-run translation pair requiring only `WalkRegsEq` (not `UserContentRegsEq -/
theorem translateAddress_pair_weak
    {s1 s2 t1 t2 : State} {va : BitVec 64} {acc : AccessDescriptor} {aligned : Bool} {size : Int}
    {ad1 ad2 : AddressDescriptor}
    (hreg : runVal (TranslationRegime EL0) s1 = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s1.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s1.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s1.regs = false)
    (hrme : featureAt s1.regs .FEAT_RME = false)
    (hel : acc.el = EL0)
    (hwregs : WalkRegsEq s1.regs s2.regs)
    (hcs : s1.choiceState = s2.choiceState)
    (hocc : s1.choiceOcc = s2.choiceOcc)
    (hrun1 : AArch64_TranslateAddress va acc aligned size s1 = .ok ad1 t1)
    (hrun2 : AArch64_TranslateAddress va acc aligned size s2 = .ok ad2 t2)
    (hmem : ∀ pa ∈ (eventDelta s1 t1).flatMap readBytes, memOf s1 pa = memOf s2 pa) :
    ad1 = ad2 ∧ (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
      WalkRegsEq t1.regs t2.regs ∧ t1.choiceState = t2.choiceState ∧
      t1.choiceOcc = t2.choiceOcc ∧
      ∀ pa, memOf s1 pa = memOf s2 pa → memOf t1 pa = memOf t2 pa :=
  walkLeak_of_releaseControls_weak
    (fun s => runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
      _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (fun _ h => h)
    s1 s2 va acc aligned size ad1 ad2 t1 t2
    ⟨hreg, hmde, hhde⟩ htlb hrme hel hwregs hcs hocc hrun1 hrun2 hmem

/-- `WalkCongr` for `GenMPAMatEL .AccessType_IFETCH`. -/
theorem congrGenMpamIfetch (el : BitVec 2) :
    WalkCongr (_root_.ArmFull.Functions.GenMPAMatEL .AccessType_IFETCH el) := by
  unfold _root_.ArmFull.Functions.GenMPAMatEL
  refine congrRunE (congrBindE ?_ (fun _ => ?_))
  · exact congrBindE (congrLiftE (congrOccLabel 768))
      (fun label => congrLiftE (congrUnknownVector label 2))
  · refine congrBindE (congrLiftE (WalkCongrLeaf.ArmFull.Functions.SecurityStateAtEL el)) ?_
    intro security
    dsimp only
    walk_congr_step
    · change WalkCongrE (do
        let p ← liftM (ArmFull.readReg Register.PSTATE)
        liftM (_root_.ArmFull.Functions.ELFromM32 p.M) : SailME MPAMinfo (Bool × BitVec 2))
      refine congrPstateBindE (fun _ => rfl) fun p => ?_
      exact congrLiftE (WalkCongrLeaf.ArmFull.Functions.ELFromM32 p.M)
    · exact congrExceptCont _ _ (fun _ => congrPureE _)
    · exact congrPureE _
    · refine congrExceptCont _ _ ?_
      intro pair
      walk_congr_step

/-- `WalkCongr` for `CreateAccDescIFetch ()`. -/
theorem congrCreateAccDescIFetch : WalkCongr (CreateAccDescIFetch ()) :=
  congrNewDescriptorFromQueries .AccessType_IFETCH
    WalkCongrLeaf.ArmFull.Functions.SecurityStateAtEL
    (congrCurrentMPAM .AccessType_IFETCH congrGenMpamIfetch)

/-! ## `WalkRegsEq` preservation helpers for two-run callers -/

theorem walkRegsEq_set_gpr {r1 r2 : Regs} (h : WalkRegsEq r1 r2) (i : Nat) (v : BitVec 64) :
    WalkRegsEq r1 { r2 with gpr := r2.gpr.setIfInBounds i v } :=
  ⟨h.pstate, h.feat, h.variant, h.tstate, h.b64, h.b128, h.b32, h.b2,
   h.bInt, h.bBool, h.bVecBool32, h.bOptIrq, h.bSignal⟩

theorem walkRegsEq_set_btype {r1 r2 : Regs} (h : WalkRegsEq r1 r2) (b : Bool) :
    WalkRegsEq (Register.BTypeCompatible.set b r1) (Register.BTypeCompatible.set b r2) :=
  ⟨h.pstate, h.feat, h.variant, h.tstate, h.b64, h.b128, h.b32, h.b2,
   h.bInt, h.bBool, h.bVecBool32, h.bOptIrq, h.bSignal⟩

theorem walkRegsEq_set_step {r1 r2 : Regs} (h : WalkRegsEq r1 r2) (b : Bool) :
    WalkRegsEq (Register.__InstructionStep.set b r1) (Register.__InstructionStep.set b r2) := by
  refine ⟨h.pstate, h.feat, h.variant, h.tstate, h.b64, h.b128, h.b32, h.b2,
    h.bInt, ?_, h.bVecBool32, h.bOptIrq, h.bSignal⟩
  intro reg hreg
  have hne : reg ≠ .__InstructionStep := fun e => by subst e; cases hreg
  simpa only [Register.__InstructionStep, Regs.ref_Bool, RegMap.set, hne, ite_false] using
    h.bBool reg hreg

theorem walkRegsEq_fetchInstrRegs_none {r1 r2 : Regs} (h : WalkRegsEq r1 r2) :
    WalkRegsEq (fetchInstrRegs r1 none) (fetchInstrRegs r2 none) :=
  walkRegsEq_set_step (walkRegsEq_set_btype h false) false

theorem walkRegsEq_of_sysBaseline_pair {r0 r1 r2 : Regs}
    (h1 : WalkRegsEq (Register.SEE.set (Register.SEE.get r1) r0) r1)
    (h2 : WalkRegsEq (Register.SEE.set (Register.SEE.get r2) r0) r2)
    (hsee : Register.SEE.get r1 = Register.SEE.get r2) :
    WalkRegsEq r1 r2 := by
  rw [hsee] at h1
  exact walkRegsEq_trans (walkRegsEq_symm h1) h2

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
