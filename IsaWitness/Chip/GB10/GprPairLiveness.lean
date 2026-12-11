/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprStoreLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.PairAlignedCross
public import IsaWitness.Std.UserView.Decode.Memory.Internal.PairQuantity
public import IsaWitness.Std.UserView.Decode.Memory.Internal.PairNoME

import all IsaWitness.Chip.GB10.ReleaseReadBacking
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairQuantity
import IsaWitness.Std.Arch.Memory.Internal.StorePair

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.LdstKit IsaWitness.Std.Exception
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private theorem dataAbortEntry_at_matches {s : State} {acc : AccessDescriptor}
    (gpr : acc.acctype = .AccessType_GPR) (user : Debug.UserCtx s)
    (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (profile : MatchesChipFull gb10 s.regs) :
    ∀ t, t.regs = s.regs → DataAbortEntry t acc := by
  intro t regs va fault before shape access beforeRegs
  have same := beforeRegs.trans regs
  exact dataAbort_taken_of_matches va fault before (userCtx_congr user same) shape
    (by rw [access, gpr]; rfl) (same.symm ▸ halted) (by unfold CatchQuiet at *; rwa [same])
    (same.symm ▸ encoding) (same.symm ▸ profile)

/-- Successful chunks of an actual LSE2 pair read use the release backing in the state
where the model reads them. The size and order of the chunks follow its alignment test. -/
def GprPairReadReleaseBacking (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) : Prop :=
  ∃ c : Cfg, InScope s va acc c ∧ MemPremises s ∧ runVal (BigEndian acc.acctype) s = some false ∧
    (inQuantity16 va n →
      ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          ReleaseRamReadBacking gb10 {s with mem := applyUpdate c.ee s.mem alt.update} n pa) ∧
    (¬ inQuantity16 va n → isAligned va (n / 2) = true →
      let second := BitVec.addInt va (readHalf n)
      InScope s second acc c ∧
      (∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          ReleaseRamReadBacking gb10 {s with mem := applyUpdate c.ee s.mem alt.update} (readHalf n) pa) ∧
      (∀ low t, ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low t →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc true) second).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            ReleaseRamReadBacking gb10 {t with mem := applyUpdate c.ee t.mem alt.update} (readHalf n) pa)) ∧
    (¬ inQuantity16 va n → isAligned va (n / 2) = false →
      (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c) ∧
      (∀ i < n, ∀ aligned (t : State), t.regs = s.regs →
        CrossingReadMemory s c acc va n t.mem →
          ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
            ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
              ReleaseRamReadBacking gb10 {t with mem := applyUpdate c.ee t.mem alt.update} 1 pa))

theorem pairReadNormalOrFault {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (scope : GprPairReadReleaseBacking s va n acc) (data : DataLoadAcc acc)
    (gpr : acc.acctype = .AccessType_GPR) (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 8 ∨ n = 16)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    (∃ value final, Mem_read__2 va n acc true false s = .ok value final) ∨
      ∃ final, Mem_read__2 va n acc true false s = .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨c, path, memory, little, whole, halves, bytes⟩ := scope
  have entry := dataAbortEntry_at_matches gpr user halted quiet encoding matched
  by_cases qty : inQuantity16 va n
  · exact memRead2_pair_quantity_normal_or_fault path data gpr unordered memory width qty little
      (fun alt member pa attrs ng gp outcome =>
        releaseRead_backedConditions (by omega) (whole qty alt member pa attrs ng gp outcome)) (entry s rfl)
  · cases aligned : isAligned va (n / 2)
    · obtain ⟨lanes, backing⟩ := bytes qty aligned
      have modelAlign : IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = false :=
        (pairAlign width).trans aligned
      refine memRead2_gprByteCross_normal_or_fault path lanes gpr data memory unordered (by omega)
        true modelAlign qty ?_ (fun _ _ t regs _ => entry t regs)
      intro i hi branch t regs stable alt member pa attrs ng gp outcome
      exact releaseRead_backedConditions (by decide) (backing i hi branch t regs stable alt member pa attrs ng gp outcome)
    · have positive : 0 < readHalf n := by rw [readHalf_eq]; omega
      obtain ⟨secondScope, first, second⟩ := halves qty aligned
      refine memRead2_pairAlignedCross_normal_or_fault path data memory width aligned qty gpr little
        (fun alt member pa attrs ng gp outcome => releaseRead_backedConditions positive (first alt member pa attrs ng gp outcome))
        ?_ entry
      intro value t post
      obtain ⟨regs, reads, present⟩ := readPost_scopeFrame gpr post
      exact ⟨inScope_transport secondScope regs (reads _ _) present,
        fun alt member pa attrs ng gp outcome =>
          releaseRead_backedConditions positive (second value t post alt member pa attrs ng gp outcome)⟩


/-- The actual LSE2 pair-store payloads lie in RAM and, across quantities, preserve
the descriptors needed for the later chunks. -/
def GprPairStoreReleaseScope (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) : Prop :=
  ∃ c : Cfg, InScope s va acc c ∧ MemPremises s ∧ runVal (BigEndian acc.acctype) s = some false ∧
    (inQuantity16 va n →
      ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp → ∀ i < n, InRam gb10 (pa + i)) ∧
    (¬ inQuantity16 va n → isAligned va (n / 2) = true →
      let second := BitVec.addInt va (readHalf n)
      InScope s second acc c ∧
      (∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < readHalf n, InRam gb10 (pa + i)) ∧
          (∀ a ∈ (translate c (memOf s) (accessOf acc true) second).reads,
            ∀ i < readHalf n, ∀ j < 8, pa + i ≠ a + j)) ∧
      (∀ low t, StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low t →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc true) second).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            ∀ i < readHalf n, InRam gb10 (pa + i))) ∧
    (¬ inQuantity16 va n → isAligned va (n / 2) = false →
      (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c) ∧
      (∀ i < n, ∀ aligned (t : State), t.regs = s.regs →
        CrossingReadMemory s c acc va n t.mem →
          ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
            ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
              InRam gb10 pa ∧ ∀ j < n,
                ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
                  ∀ k < 8, pa ≠ a + k))

theorem pairStoreNormalOrFault {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (scope : GprPairStoreReleaseScope s va n acc) (store : StoreAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (value : BitVec (n * 8)) (width : n = 8 ∨ n = 16)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    (∃ final, Mem_set__2 va n acc true false value s = .ok () final) ∨
      ∃ final, Mem_set__2 va n acc true false value s = .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨c, path, memory, little, whole, halves, bytes⟩ := scope
  have entry := dataAbortEntry_at_matches gpr user halted quiet encoding matched
  by_cases qty : inQuantity16 va n
  · exact memSet2_pair_quantity_normal_or_fault path store gpr memory value width qty little
      (fun alt member pa attrs ng gp outcome =>
        ordinaryRamSpan (by omega) (whole qty alt member pa attrs ng gp outcome)) (entry s rfl)
  · cases aligned : isAligned va (n / 2)
    · obtain ⟨lanes, backing⟩ := bytes qty aligned
      have modelAlign : IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = false :=
        (pairAlign width).trans aligned
      refine memSet2_gprByteCross_normal_or_fault path lanes store memory gpr value (by omega)
        true modelAlign qty little ?_ entry
      intro i hi branch t regs stable alt member pa attrs ng gp outcome
      obtain ⟨ram, away⟩ := backing i hi branch t regs stable alt member pa attrs ng gp outcome
      obtain ⟨ordinary, bound⟩ := ordinaryRamSpan (pa := pa) (n := 1) (by decide)
        (fun k hk => by
          have zero : k = 0 := by omega
          simpa only [zero, Nat.add_zero] using ram)
      exact ⟨by simpa only [Nat.add_zero] using ordinary 0 (by decide), bound, away⟩
    · have positive : 0 < readHalf n := by rw [readHalf_eq]; omega
      obtain ⟨secondScope, first, second⟩ := halves qty aligned
      refine memSet2_pairAlignedCross_normal_or_fault path store memory gpr value width aligned qty little
        (fun alt member pa attrs ng gp outcome => ordinaryRamSpan positive (first alt member pa attrs ng gp outcome).1)
        ?_ entry
      intro low t post
      obtain ⟨regs, reads, present⟩ := storePost_scopeFrame gpr true low post _ _
        (fun alt member pa attrs ng gp outcome => (first alt member pa attrs ng gp outcome).2)
      exact ⟨inScope_transport secondScope regs reads present,
        fun alt member pa attrs ng gp outcome =>
          ordinaryRamSpan positive (second low t post alt member pa attrs ng gp outcome)⟩


private theorem pairStackEntry_of_matches {form : Form} (s t : State) (rn : BitVec 5)
    (regs : t.regs = (loadDecodeState form [] s).regs) (ready : UserReady form s)
    (off : Debug.Off s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    LoadStackEntry rn (pairBaseState t) := by
  intro _ _
  let checked := spCheckState (pairBaseState t)
  obtain ⟨user, halted, quiet, _, profile⟩ :=
    decodedLoadEntryInputs [] s checked ((pairSpState_regs t).trans regs) ready off encoding matched
  exact spAlignmentFault_taken_of_matches checked user halted quiet profile

private theorem pairTransfer_regs (s : State) (rn : BitVec 5) :
    (if rn.toNat = 31 then spCheckState (pairBaseState s) else pairBaseState s).regs = s.regs := by
  split
  · exact pairSpState_regs s
  · exact pairBaseState_regs s

open Forms.LoadStore.LdpOffset in
/-- The GB10 signed-offset pair load uses the actual decoder outcomes and backed RAM
for every successful chunk; translation, SP-alignment, and BTI use the actual entries. -/
theorem gb10_ldpOffset_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := ldpEntryState x s
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprPairReadReleaseBacking atRead (base + offset x) (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := ldpEntryState x s
  have cutRegs : cut.regs = (loadDecodeState form [] s).regs := by
    unfold cut ldpEntryState
    split
    · exact IsaWitness.Std.Regime.bump_regs _ _
    · rfl
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  refine ldpOffset_noME x s ready off lse
    (pairStackEntry_of_matches s cut x.Rn cutRegs ready off encoding matched) ?_ ?_
  · dsimp only
    intro ordinary
    unfold PairLoadReady
    dsimp only
    intro spOK
    let atRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
    have regs := (pairTransfer_regs cut x.Rn).trans cutRegs
    obtain ⟨user, halted, quiet, latch, profile⟩ :=
      decodedLoadEntryInputs [] s atRead regs ready off encoding matched
    have gpr : (pairLoadAccess (tc x) cut).acctype = .AccessType_GPR := rfl
    have data : DataLoadAcc (pairLoadAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl⟩
    exact pairReadNormalOrFault (backing ordinary spOK) data gpr rfl
      (by unfold dsz; split <;> decide) user halted quiet latch profile
  · apply (takenBtiEdge_iff cut).2
    intro _ _
    obtain ⟨user, halted, quiet, latch, profile⟩ :=
      decodedLoadEntryInputs [] s cut cutRegs ready off encoding matched
    obtain ⟨final, taken⟩ := gb10_branchTargetException_taken (pcBits cut) cut user halted quiet latch profile
    exact ⟨_, final, taken, rfl⟩

open Forms.LoadStore.StpOffset in
/-- The GB10 signed-offset pair store uses RAM for its actual payload chunks and
preserves descriptors of later chunks; every architectural exception uses actual entry. -/
theorem gb10_stpOffset_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := loadDecodeState form [] s
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 baseRead)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprPairStoreReleaseScope atWrite (base + offset x) (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := loadDecodeState form [] s
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  refine stpOffset_noME x s ready off lse
    (pairStackEntry_of_matches s cut x.Rn rfl ready off encoding matched) ?_
    (gb10_takenBtiEdge_of_matches [] s ready off encoding matched)
  dsimp only
  intro ordinary
  unfold PairStoreReady
  dsimp only
  intro spOK
  let baseRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  let sampled := bumpState 4459 baseRead
  let atWrite := bigEndState sampled
  have regs : atWrite.regs = cut.regs :=
    (frame_bigEndState sampled).1.trans (pairTransfer_regs cut x.Rn)
  obtain ⟨user, halted, quiet, latch, profile⟩ :=
    decodedLoadEntryInputs [] s atWrite regs ready off encoding matched
  have gpr : (pairStoreAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have acc : StoreAcc (pairStoreAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact pairStoreNormalOrFault (scope ordinary spOK) acc gpr _
    (by unfold dsz; split <;> decide) user halted quiet latch profile


end IsaWitness.Chip.GB10
end
