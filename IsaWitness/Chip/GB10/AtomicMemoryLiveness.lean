/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprPairLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicTransferNoME
import IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicMemoryNoME
import IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprPairLiveness
import all IsaWitness.Chip.GB10.ScalarIndexLiveness
import all IsaWitness.Chip.GB10.ReleaseReadBacking
import all IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicTransferNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.MemFeatureGate
public import IsaWitness.Std.Forms.LoadStore.Atomic.CAS
public import IsaWitness.Std.Forms.LoadStore.Atomic.SWP
public import IsaWitness.Std.Forms.LoadStore.Atomic.LDADD
public import IsaWitness.Std.Forms.LoadStore.Atomic.LDCLR
public import IsaWitness.Std.Forms.LoadStore.Atomic.LDEOR
public import IsaWitness.Std.Forms.LoadStore.Atomic.LDSET
import all IsaWitness.Std.Forms.LoadStore.Atomic.CAS
import all IsaWitness.Std.Forms.LoadStore.Atomic.SWP
import all IsaWitness.Std.Forms.LoadStore.Atomic.LDADD
import all IsaWitness.Std.Forms.LoadStore.Atomic.LDCLR
import all IsaWitness.Std.Forms.LoadStore.Atomic.LDEOR
import all IsaWitness.Std.Forms.LoadStore.Atomic.LDSET

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem IsaWitness.Std.LdstKit
open IsaWitness.Std.LdstKit.MemFeatureGate IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Forms.LoadStore.Atomic

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The actual LSE access uses the page tables, GB10 RAM, and the initial payload bytes. -/
def AtomicReleaseBacking (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) : Prop :=
  ∃ c : Cfg, InScope s va acc c ∧ MemPremises s ∧ LdstKit.bigEnd s.regs = false ∧
    ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        ReleaseRamReadBacking gb10 {s with mem := applyUpdate c.ee s.mem alt.update} n pa

private theorem atomicStackEntry {form : Form} (site : Nat) (cut : State) (rn : BitVec 5) (s : State)
    (decoded : cut.regs = (loadDecodeState form [] s).regs)
    (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    LoadStackEntry rn (atomicBaseState site cut) := by
  intro _ _
  let checked := spCheckState (atomicBaseState site cut)
  have same := (spChecked_regs _).trans ((atomicBaseState_regs site cut).trans decoded)
  obtain ⟨user, halted, quiet, _, profile⟩ := decodedLoadEntryInputs [] s checked same ready off encoding matched
  exact spAlignmentFault_taken_of_matches checked user halted quiet profile

private theorem atomicPayload_of_backing {form : Form} (site : Nat) (cut : State) (rn : BitVec 5) (s : State)
    (op : MemAtomicOp) (acquire release : Bool) {bits n : Nat} (word : bits = 8 * n)
    (width : n = 4 ∨ n = 8)
    (decoded : cut.regs = (loadDecodeState form [] s).regs)
    (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : ∀ va before, SimdMemoryAddress rn (atomicBaseState site cut) va before →
      AtomicReleaseBacking before va n (atomicAccess op acquire release (rn.toNat != 31) site cut)) :
    AtomicPayloadReady bits rn (atomicBaseState site cut)
      (atomicAccess op acquire release (rn.toNat != 31) site cut) := by
  subst bits
  intro va before selected cmp operand payloadAt sameRegs sameMem
  let acc := atomicAccess op acquire release (rn.toNat != 31) site cut
  have desc : AtomicAcc acc := atomicAcc_of_builder _ _ _ _ _ _
  have regs := sameRegs.trans (selected.regs.trans ((atomicBaseState_regs site cut).trans decoded))
  obtain ⟨user, halted, quiet, enc, profile⟩ :=
    decodedLoadEntryInputs [] s payloadAt regs ready off encoding matched
  obtain ⟨c, scope, memory, little, ram⟩ := backing va before selected
  have atCut := inScope_same_regs_mem scope sameRegs sameMem
  have atMemory : MemPremises payloadAt :=
    ⟨sameRegs ▸ memory.lse2, sameRegs ▸ memory.noMTE2,
      (runVal_regs (alignmentEnforced_det before scope.execEL0) sameRegs).trans memory.noAlignCheck⟩
  have noStoreOnly : featureAt payloadAt.regs .FEAT_MTE_STORE_ONLY = false :=
    featureAt_of_commonFeature (matchesChip_of_full profile) (by decide)
  have backingAt : memOf payloadAt = memOf before := by unfold memOf; rw [sameMem]
  have raw := memAtomic_normal_or_fault cmp operand atCut desc atMemory noStoreOnly (sameRegs ▸ little)
    (by omega) (by
      rw [backingAt]
      intro alt member pa attrs ng gp result
      obtain ⟨ordinary, _, bytes⟩ := releaseRead_backedConditions (by omega) (ram alt member pa attrs ng gp result)
      exact ⟨ordinary, by simpa only [Kit.Closure.UserOnly.ReadBacked, sameMem] using bytes⟩)
    (dataAbortEntry_at_matches desc.gpr user halted quiet enc profile payloadAt rfl)
  rcases raw with ⟨value, final, returned, _⟩ | fault
  · exact .inl ⟨value, final, returned⟩
  · exact .inr fault

private theorem lseGuard_noME (p : Prog) (s : State) (lse : featureAt s.regs .FEAT_LSE = true)
    (done : NoME p.run s ∧ NoSee (p.run s)) :
    NoME (featGuardProg .FEAT_LSE p).run s ∧ NoSee ((featGuardProg .FEAT_LSE p).run s) := by
  exact outcomes_of_eq (by simp only [featGuardProg, Prog.run_test, lse, ite_true]) done

private theorem atomicRangedDecode {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {spec : BtiStep.ExecSpec F}
    (dispatch : RangedBtiStep.DecodeEq encode body form [])
    (execute : MemStep.ExecEqM body spec) (x : F) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ordinary : let cut := loadDecodeState form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      NoME (spec.prog x).run cut ∧ NoSee ((spec.prog x).run cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine noME_a64_bti_at_of_guard x s ready off (dispatch real x _ s ready) ?_
    ((takenBtiEdge_iff _).1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched))
  dsimp only
  intro guard
  exact outcomes_of_eq (execute x (loadDecodeState form [] s)
    (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))) (ordinary guard)

private theorem atomicLdDecode {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {decode : Bool → F → Prog}
    (dispatch : EodCases.DecodeEq form encode decode [])
    (x : F) (s : State) (rn rs rt : BitVec 5) (op : MemAtomicOp) (acquire release isLoad : Bool)
    (site bits n : Nat) (word : bits = 8 * n) (width : n = 4 ∨ n = 8)
    (program : ∀ b, decode b x = lseBumpEodProg b site (atomicLdProg acquire release isLoad op bits bits rn rs rt))
    (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := bumpState site (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va n (atomicAccess op acquire release (rn.toNat != 31) 4367 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let flag := featureAt s.regs .FEAT_BTI
  let decoded := loadDecodeState form [] s
  let cut := bumpState site decoded
  let action := atomicLdProg acquire release isLoad op bits bits rn rs rt
  have result : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s = (decode flag x).run decoded := by
    simpa only [decoded, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps]
      using dispatch flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ decoded result ?_
  have atCut : cut.regs = decoded.regs := rfl
  obtain ⟨_, _, _, _, profile⟩ := decodedLoadEntryInputs [] s decoded rfl ready off encoding matched
  have lse : featureAt decoded.regs .FEAT_LSE = true := featureAt_of_commonFeature (matchesChip_of_full profile) (by decide)
  rw [program]
  have exactGate : (lseBumpEodProg flag site action).run decoded = (EodCases.eodW flag action).run cut := by
    simp only [lseBumpEodProg, Prog.run_test, lse, ite_true, Prog.run_bump, cut]
  refine outcomes_of_eq exactGate (eodProgram_noME flag action cut ?_ ?_ ?_)
  · rw [atCut]; dsimp only [decoded, loadDecodeState]; rw [BtiStep.bumpsState_regs]; rfl
  · exact indexedTakenBti_of_matches [] s cut atCut ready off encoding matched
  · intro guard
    exact atomicLdProg_noME acquire release isLoad op bits bits rn rs rt cut
      (atomicStackEntry 4367 cut rn s atCut ready off encoding matched)
      (atomicPayload_of_backing 4367 cut rn s op acquire release word width atCut
        ready off encoding matched (backing guard))

theorem gb10_cas_noME {real : Type} [SailReal real] (x : CAS.Fields) (s : State)
    (ready : UserReady CAS.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState CAS.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4027 cut) va before →
        AtomicReleaseBacking before va (dbytes (CAS.dsz x))
          (atomicAccess .MemAtomicOp_CAS (x.L == 1#1)
            (x.o0 == 1#1) (x.Rn.toNat != 31) 4027 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (CAS.encode x)) s := by
  have word : CAS.dsz x = 8 * dbytes (CAS.dsz x) := by unfold CAS.dsz; split <;> decide
  have width : dbytes (CAS.dsz x) = 4 ∨ dbytes (CAS.dsz x) = 8 := by unfold CAS.dsz; split <;> decide
  refine atomicRangedDecode CAS.decode_eq CAS.exec_eq x s ready off encoding matched ?_
  dsimp only
  intro guard
  let cut := loadDecodeState CAS.form [] s
  obtain ⟨_, _, _, _, profile⟩ := decodedLoadEntryInputs [] s cut rfl ready off encoding matched
  have lse : featureAt cut.regs .FEAT_LSE = true := featureAt_of_commonFeature (matchesChip_of_full profile) (by decide)
  exact lseGuard_noME _ cut lse (casSingleProg_noME (x.L == 1#1) (x.o0 == 1#1) (CAS.dsz x) (CAS.dsz x)
    x.Rn x.Rs x.Rt cut (atomicStackEntry 4027 cut x.Rn s rfl ready off encoding matched)
    (atomicPayload_of_backing 4027 cut x.Rn s .MemAtomicOp_CAS (x.L == 1#1) (x.o0 == 1#1)
      word width rfl ready off encoding matched (backing guard)))

theorem gb10_swp_noME {real : Type} [SailReal real] (x : SWP.Fields) (s : State)
    (ready : UserReady SWP.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState SWP.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 5017 cut) va before →
        AtomicReleaseBacking before va (dbytes (SWP.dsz x))
          (atomicAccess .MemAtomicOp_SWP ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 5017 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (SWP.encode x)) s := by
  have word : SWP.dsz x = 8 * dbytes (SWP.dsz x) := by unfold SWP.dsz; split <;> decide
  have width : dbytes (SWP.dsz x) = 4 ∨ dbytes (SWP.dsz x) = 8 := by unfold SWP.dsz; split <;> decide
  refine atomicRangedDecode SWP.decode_eq SWP.exec_eq x s ready off encoding matched ?_
  dsimp only
  intro guard
  let cut := loadDecodeState SWP.form [] s
  obtain ⟨_, _, _, _, profile⟩ := decodedLoadEntryInputs [] s cut rfl ready off encoding matched
  have lse : featureAt cut.regs .FEAT_LSE = true := featureAt_of_commonFeature (matchesChip_of_full profile) (by decide)
  exact lseGuard_noME _ cut lse (swpSingleProg_noME ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (SWP.dsz x) (SWP.dsz x)
    x.Rn x.Rs x.Rt cut (atomicStackEntry 5017 cut x.Rn s rfl ready off encoding matched)
    (atomicPayload_of_backing 5017 cut x.Rn s .MemAtomicOp_SWP ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1)
      word width rfl ready off encoding matched (backing guard)))

theorem gb10_ldadd_noME {real : Type} [SailReal real] (x : LDADD.Fields) (s : State)
    (ready : UserReady LDADD.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := bumpState 4368 (loadDecodeState LDADD.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va (dbytes (LDADD.dsz x))
          (atomicAccess AtomicOp.add.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDADD.encode x)) s := by
  have word : LDADD.dsz x = 8 * dbytes (LDADD.dsz x) := by unfold LDADD.dsz; split <;> decide
  have width : dbytes (LDADD.dsz x) = 4 ∨ dbytes (LDADD.dsz x) = 8 := by unfold LDADD.dsz; split <;> decide
  exact atomicLdDecode LDADD.decode_eq x s x.Rn x.Rs x.Rt AtomicOp.add.toMem
    ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
    4368 (LDADD.dsz x) (dbytes (LDADD.dsz x)) word width (fun _ => rfl) ready off encoding matched backing

theorem gb10_ldclr_noME {real : Type} [SailReal real] (x : LDCLR.Fields) (s : State)
    (ready : UserReady LDCLR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := bumpState 4371 (loadDecodeState LDCLR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va (dbytes (LDCLR.dsz x))
          (atomicAccess AtomicOp.clr.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDCLR.encode x)) s := by
  have word : LDCLR.dsz x = 8 * dbytes (LDCLR.dsz x) := by unfold LDCLR.dsz; split <;> decide
  have width : dbytes (LDCLR.dsz x) = 4 ∨ dbytes (LDCLR.dsz x) = 8 := by unfold LDCLR.dsz; split <;> decide
  exact atomicLdDecode LDCLR.decode_eq x s x.Rn x.Rs x.Rt AtomicOp.clr.toMem
    ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
    4371 (LDCLR.dsz x) (dbytes (LDCLR.dsz x)) word width (fun _ => rfl) ready off encoding matched backing

theorem gb10_ldeor_noME {real : Type} [SailReal real] (x : LDEOR.Fields) (s : State)
    (ready : UserReady LDEOR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := bumpState 4374 (loadDecodeState LDEOR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va (dbytes (LDEOR.dsz x))
          (atomicAccess AtomicOp.eor.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDEOR.encode x)) s := by
  have word : LDEOR.dsz x = 8 * dbytes (LDEOR.dsz x) := by unfold LDEOR.dsz; split <;> decide
  have width : dbytes (LDEOR.dsz x) = 4 ∨ dbytes (LDEOR.dsz x) = 8 := by unfold LDEOR.dsz; split <;> decide
  exact atomicLdDecode LDEOR.decode_eq x s x.Rn x.Rs x.Rt AtomicOp.eor.toMem
    ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
    4374 (LDEOR.dsz x) (dbytes (LDEOR.dsz x)) word width (fun _ => rfl) ready off encoding matched backing

theorem gb10_ldset_noME {real : Type} [SailReal real] (x : LDSET.Fields) (s : State)
    (ready : UserReady LDSET.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := bumpState 4377 (loadDecodeState LDSET.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (atomicBaseState 4367 cut) va before →
        AtomicReleaseBacking before va (dbytes (LDSET.dsz x))
          (atomicAccess AtomicOp.set.toMem ((x.A == 1#1) && (x.Rt != 31#5))
            (x.R == 1#1) (x.Rn.toNat != 31) 4367 cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (LDSET.encode x)) s := by
  have word : LDSET.dsz x = 8 * dbytes (LDSET.dsz x) := by unfold LDSET.dsz; split <;> decide
  have width : dbytes (LDSET.dsz x) = 4 ∨ dbytes (LDSET.dsz x) = 8 := by unfold LDSET.dsz; split <;> decide
  exact atomicLdDecode LDSET.decode_eq x s x.Rn x.Rs x.Rt AtomicOp.set.toMem
    ((x.A == 1#1) && (x.Rt != 31#5)) (x.R == 1#1) (x.Rt != 31#5)
    4377 (LDSET.dsz x) (dbytes (LDSET.dsz x)) word width (fun _ => rfl) ready off encoding matched backing


end IsaWitness.Chip.GB10
end
