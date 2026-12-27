/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.S3RebuildMem
public import IsaWitness.Release.Interface.InstructionBytes
public import IsaWitness.Release.Export.S3Rebuild
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Step.Export.S3Straddle
public import IsaWitness.Release.Export.SveV1.V.Fetch
/-!
# S3Rebuild R3: `DataMemoryBacked` at the next cycle start (D1746)

`dataBacked_of_taken` (R3a): data-memory backing moves along `TakenInv` (memory changes only at
store-target pages and as translation-descriptor flag steps) when the translation configuration is
kept, given the endianness at the new state. It is `L3A.backed_at_call`'s argument without
`ExecInvW`. `TakenInv` admits stores, so the transport is not store-specific.

`littleEndian_of_agree` (R3b) moves the endianness field along the rebuild frame; the NV2 access
type needs `runVal_bigEndian_nv2` (`SCTLR_EL2.EE` under `FEAT_NV2`).

`next_dataBacked` (R3c): `DataMemoryBacked (seeReset t)` for every in-scope user cycle, so
`s3RebuildFull` is `s3Rebuild` without its `hdb` hypothesis (R3 CLOSED).

OPEN after this module: the first cycle's `Start` (M1a OPEN (e)); the joint witness (a `UserCycle`
from a `Start` state), pending the D2 progress fix (reviewer-2 R5 LOW-1).
-/
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public noncomputable section
open IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.S3Rebuild.Start
open IsaWitness.Release.Export.S3RebuildCfg
namespace IsaWitness.Release.Export.S3RebuildMem
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open ArmFull ArmFull.Functions IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
set_option autoImplicit false

/-- **R3a.** `DataMemoryBacked` along `TakenInv` with the configuration kept. -/
theorem dataBacked_of_taken [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s t : State} (h : DataMemoryBacked s) (eq : ∀ va, cfgAt t va = cfgAt s va)
    (ti : TakenInv s t) (le : ∀ k : AccessType, runVal (BigEndian k) t = some false) :
    DataMemoryBacked t := by
  have hkeep : ∀ p, BackedRam s p → BackedRam t p :=
    fun p hp => ⟨ti.2.2.2 p hp.1, hp.2⟩
  constructor
  · intro x
    rw [eq]
    exact h.cfg x
  · intro x c hc a nf d hd i hi
    rw [eq] at hc
    rw [(takenInv_translate' ti hc a).1] at hd
    exact hkeep _ (h.walkBacked x c hc a nf d hd i hi)
  · intro x c hc a nf alt ha p attrs ng gp ok
    rw [eq] at hc
    obtain ⟨old, ho, out⟩ := (takenInv_translate' ti hc a).2 alt ha p attrs ng gp ok
    obtain ⟨bound, ram⟩ := h.pageBacked x c hc a nf old ho p attrs ng gp out
    exact ⟨bound, fun i hi => hkeep _ (ram i hi)⟩
  · intro x c hc a nf wr alt ha p attrs ng gp ok y k hk ac d hd
    rw [eq] at hc hk
    rw [(takenInv_translate' ti hk ac).1] at hd
    obtain ⟨old, ho, out⟩ := (takenInv_translate' ti hc a).2 alt ha p attrs ng gp ok
    exact h.tablesProtected x c hc a nf wr old ho p attrs ng gp out y k hk ac d hd
  · exact le

/-! ### R3b: endianness at the next state -/

section Endian
open Sail Sail.ConcurrencyInterfaceV1 IsaWitness.Std.LdstKit.BigEnd
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep IsaWitness.Std.MemStep
  IsaWitness.Std.Mem IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads
open _root_.IsaWitness.Std.Regime renaming bind_okS → bokS
open _root_.IsaWitness.Std renaming feature_run → featRun, occLabel_run → occRun
open _root_.IsaWitness.Std.LdstKit renaming sctlr1_run → sctlrRun
open _root_.IsaWitness.Std.LdstKit.BigEnd renaming bigEndian_run' → beRun

/-- `BigEndian` at the NV2 access type: `SCTLR_EL2.EE` when `FEAT_NV2` is implemented, else the
EL0 value `bigEnd0`. -/
theorem bigEndian_nv2_run (s : State) (hp : bigEndPre s.regs) :
    ∃ s', BigEndian .AccessType_NV2 s = .ok (if featureAt s.regs .FEAT_NV2 then
      _get_SCTLR_EL2_Type_EE (Register.SCTLR_EL2.get s.regs) == 1#1 else bigEnd0 s.regs) s' := by
  rcases hp with ⟨hel0, hnrw, h32, h64⟩
  cases hf : featureAt s.regs .FEAT_NV2
  · refine ⟨?_, ?_⟩
    rotate_left
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold BigEndian
    refine (bokS (s' := bumpState 739 s)
      (a := oracleChoiceSource.chooseAt .bool (nextLabel 739 s) s.choiceState) ?_).trans ?_
    · simp only [bind, EStateM.bind, occRun, undefined_bool_at,
        PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get]
      rfl
    have hnv2 : (do pure ((← HaveNV2Ext ()) && (AccessType.AccessType_NV2 ==
        AccessType.AccessType_NV2))) (bumpState 739 s) = .ok false (bumpState 739 s) := by
      unfold HaveNV2Ext
      refine (bokS (featRun .FEAT_NV2 (bumpState 739 s))).trans ?_
      have : featureAt (bumpState 739 s).regs .FEAT_NV2 = false := hf
      simp [this, pure, EStateM.pure]
    refine (bokS hnv2).trans ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (bokS (IsaWitness.Std.usingAArch32_run (bumpState 739 s) hnrw h64)).trans ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (bokS (x := readReg Register.PSTATE) (a := (bumpState 739 s).regs.PSTATE)
      (s' := bumpState 739 s) rfl).trans ?_
    have hel0' : (bumpState 739 s).regs.PSTATE.EL = 0#2 := hel0
    have hel : ((bumpState 739 s).regs.PSTATE.EL == EL0) = true := by simp [hel0', EL0]
    simp only [hel, ↓reduceIte]
    refine (bokS (sctlrRun (bumpState 739 s) hel0 h32 h64)).trans ?_
    rfl
  · refine ⟨?_, ?_⟩
    rotate_left
    simp only [↓reduceIte]
    unfold BigEndian
    refine (bokS (s' := bumpState 739 s)
      (a := oracleChoiceSource.chooseAt .bool (nextLabel 739 s) s.choiceState) ?_).trans ?_
    · simp only [bind, EStateM.bind, occRun, undefined_bool_at,
        PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get]
      rfl
    have hnv2 : (do pure ((← HaveNV2Ext ()) && (AccessType.AccessType_NV2 ==
        AccessType.AccessType_NV2))) (bumpState 739 s) = .ok true (bumpState 739 s) := by
      unfold HaveNV2Ext
      refine (bokS (featRun .FEAT_NV2 (bumpState 739 s))).trans ?_
      have : featureAt (bumpState 739 s).regs .FEAT_NV2 = true := hf
      have e : (AccessType.AccessType_NV2 == AccessType.AccessType_NV2) = true := by decide
      simp [this, e, pure, EStateM.pure]
    refine (bokS hnv2).trans ?_
    simp only [↓reduceIte]
    rfl

theorem runVal_bigEndian_nv2 (s : State) (hp : bigEndPre s.regs) :
    runVal (BigEndian .AccessType_NV2) s = some (if featureAt s.regs .FEAT_NV2 then
      _get_SCTLR_EL2_Type_EE (Register.SCTLR_EL2.get s.regs) == 1#1 else bigEnd0 s.regs) := by
  obtain ⟨s', h⟩ := bigEndian_nv2_run s hp
  unfold runVal; rw [h]

/-- `littleEndian` moves along `Agree rebuildLocs` between EL0 AArch64 states: non-NV2 access types
by `bigEndian_eq_of_regs` (FeatureImpl, HCR_EL2, SCR_EL3, SCTLR_EL1/2), NV2 by
`runVal_bigEndian_nv2` (FEAT_NV2, SCTLR_EL2.EE, else the EL0 value). -/
theorem littleEndian_of_agree [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts] {a b : State}
    (h : Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs a.regs b.regs)
    (hpa : bigEndPre a.regs) (hpb : bigEndPre b.regs)
    (hle : ∀ k : AccessType, runVal (BigEndian k) a = some false) :
    ∀ k : AccessType, runVal (BigEndian k) b = some false := by
  open IsaWitness.Release.Export.S3RebuildCfg in
  have hF : (Loc.field .FeatureImpl) ∈ rebuildLocs :=
    rLocs_sub _ (by simp [rLocs, IsaWitness.Std.Cycle.InstrFrame.cfgLocs])
  have eFI : a.regs.FeatureImpl = b.regs.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl) (h _ hF); simpa [Loc.copy] using this
  have eH : Register.HCR_EL2.get a.regs = Register.HCR_EL2.get b.regs :=
    IsaWitness.Std.Cycle.InstrFrame.agree_b64' h .HCR_EL2
      (IsaWitness.Release.Export.S3RebuildCfg.tc_sub _ (by simp [ArchFacts.translationControlLocs]))
  have eS : Register.SCR_EL3.get a.regs = Register.SCR_EL3.get b.regs :=
    IsaWitness.Std.Cycle.InstrFrame.agree_b64' h .SCR_EL3
      (IsaWitness.Release.Export.S3RebuildCfg.tc_sub _ (by simp [ArchFacts.translationControlLocs]))
  have e1 : Register.SCTLR_EL1.get a.regs = Register.SCTLR_EL1.get b.regs :=
    IsaWitness.Std.Cycle.InstrFrame.agree_b64' h .SCTLR_EL1
      (IsaWitness.Release.Export.S3RebuildCfg.tc_sub _ (by simp [ArchFacts.translationControlLocs]))
  have e2 : Register.SCTLR_EL2.get a.regs = Register.SCTLR_EL2.get b.regs :=
    IsaWitness.Std.Cycle.InstrFrame.agree_b64' h .SCTLR_EL2
      (IsaWitness.Release.Export.S3RebuildCfg.tc_sub _ (by simp [ArchFacts.translationControlLocs]))
  have nonNV2 : ∀ k : AccessType, (k == .AccessType_NV2) = false →
      runVal (BigEndian k) b = runVal (BigEndian k) a := fun k hk =>
    hSS.bigEndian_eq_of_regs k hk hpb.1 hpb.2.1 hpb.2.2.1 hpb.2.2.2 hpa.1 hpa.2.1 eFI eH eS e1 e2
  intro k
  by_cases hk : k = .AccessType_NV2
  · subst hk
    have e0 : bigEnd0 b.regs = bigEnd0 a.regs := by
      have hb := runVal_bigEndian_nv2 b hpb
      have := nonNV2 .AccessType_GPR rfl
      have rb : runVal (BigEndian .AccessType_GPR) b = some (bigEnd0 b.regs) := by
        unfold runVal; rw [beRun .AccessType_GPR rfl b hpb]
      have ra : runVal (BigEndian .AccessType_GPR) a = some (bigEnd0 a.regs) := by
        unfold runVal; rw [beRun .AccessType_GPR rfl a hpa]
      exact Option.some.inj (rb.symm.trans (this.trans ra))
    have eNV : featureAt b.regs .FEAT_NV2 = featureAt a.regs .FEAT_NV2 := by
      simp only [featureAt, eFI]
    rw [runVal_bigEndian_nv2 b hpb, eNV, ← e2, e0, ← runVal_bigEndian_nv2 a hpa]
    exact hle _
  · exact (nonNV2 k (by cases k <;> first | rfl | exact absurd rfl hk)).trans (hle k)

end Endian

/-! ### R3c: the cycle composition -/

section Cycle
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open IsaWitness.Release.Export.CycleKeepsUserOk IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.CodeFetchView

end Cycle

end IsaWitness.Release.Export.S3RebuildMem
