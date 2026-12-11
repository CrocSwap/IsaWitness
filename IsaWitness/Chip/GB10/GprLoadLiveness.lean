/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseReadBacking
public import IsaWitness.Chip.GB10.BtiLiveness

import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.LdstKit IsaWitness.Std.Exception
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The physical read contract for the actual non-writeback GPR load on GB10. -/
def GprReadReleaseBacking (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) : Prop :=
  ∃ c : Cfg, InScope s va acc c ∧
    (¬ inQuantity16 va n → ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c) ∧
    MemPremises s ∧ runVal (BigEndian acc.acctype) s = some false ∧
    (inQuantity16 va n →
      ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          ReleaseRamReadBacking gb10 {s with mem := applyUpdate c.ee s.mem alt.update} n pa) ∧
    (¬ inQuantity16 va n →
      ∀ i < n, ∀ aligned (t : State), t.regs = s.regs →
        CrossingReadMemory s c acc va n t.mem →
          ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
            ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
              ReleaseRamReadBacking gb10 {t with mem := applyUpdate c.ee t.mem alt.update} 1 pa)

private theorem spChecked_regs (s : State) : (spCheckState s).regs = s.regs := by
  simp only [spCheckState, skipState_regs, IsaWitness.Std.Regime.bump_regs]

private theorem loadBase_regs (first second : Nat) (s : State) :
    (loadBaseState first second s).regs = s.regs := by
  exact loadBaseState_regs first second s

private theorem decodedLoadEntryInputs {form : Form} (sites : List Nat) (s t : State)
    (regs : t.regs = (loadDecodeState form sites s).regs) (ready : UserReady form s)
    (off : Debug.Off s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    Debug.UserCtx t ∧ haltedAt t.regs = false ∧ CatchQuiet t ∧
      ThisInstrA64 t.regs ∧ MatchesChipFull gb10 t.regs := by
  have regsSee : t.regs = Register.SEE.set form.seeIndex s.regs := by
    simpa only [loadDecodeState, BtiStep.bumpsState_regs] using regs
  obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> rw [regsSee]
    all_goals assumption
  · rw [regsSee]
    exact haltedAt_of_off off
  · change (t.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32
    rw [regsSee]
    exact catchQuiet_of_off s s off ⟨rfl, rfl, rfl, rfl⟩
  · apply thisInstrA64_iff.2
    rw [regsSee]
    exact (thisInstrA64_iff (r := s.regs)).1 encoding
  · rw [regsSee]
    exact matched

private theorem loadStackEntry_of_matches {form : Form} (sites : List Nat) (s : State)
    (first second : Nat) (rn : BitVec 5) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    LoadStackEntry rn (loadBaseState first second (loadDecodeState form sites s)) := by
  intro _ _
  let checked := spCheckState (loadBaseState first second (loadDecodeState form sites s))
  have regs := (spChecked_regs _).trans (loadBase_regs first second (loadDecodeState form sites s))
  obtain ⟨user, halted, quiet, _, profile⟩ :=
    decodedLoadEntryInputs sites s checked regs ready off encoding matched
  exact spAlignmentFault_taken_of_matches checked user halted quiet profile

private theorem backedLoad_of_matches {form : Form} (sites : List Nat) (s : State)
    (first second : Nat) (tag : Bool) (rn : BitVec 5) (n : Nat) (offset : BitVec 64)
    (positive : 0 < n) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let decoded := loadDecodeState form sites s
      let atBase := loadBaseState first second decoded
      let atRead := if rn.toNat = 31 then spCheckState atBase else atBase
      let base := if rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 rn atRead.regs
      (rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset) n (loadAccess first second tag decoded)) :
    LoadReadReady rn n offset (loadBaseState first second (loadDecodeState form sites s))
      (loadAccess first second tag (loadDecodeState form sites s)) := by
  let decoded := loadDecodeState form sites s
  let atBase := loadBaseState first second decoded
  let atRead := if rn.toNat = 31 then spCheckState atBase else atBase
  intro stackOK
  have regs : atRead.regs = decoded.regs := by
    dsimp only [atRead]
    split
    · exact (spChecked_regs atBase).trans (loadBase_regs first second decoded)
    · exact loadBase_regs first second decoded
  obtain ⟨user, halted, quiet, latch, profile⟩ :=
    decodedLoadEntryInputs sites s atRead regs ready off encoding matched
  obtain ⟨c, scope, lanes, memory, little, whole, bytes⟩ := backing stackOK
  have gpr : (loadAccess first second tag decoded).acctype = .AccessType_GPR := rfl
  exact ⟨c, plainGprReadReady_of_releaseBacking positive scope lanes memory little
    gpr user halted quiet latch profile whole bytes⟩

open Forms.LoadStore.LdrhImmU in
/-- A GB10 unsigned-immediate halfword load reaches a normal return or an architectural
exception using the actually translated RAM and the model's three routed exception actions. -/
theorem gb10_ldrhImmU_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let decoded := loadDecodeState form [4489, 4490, 4491] s
      let atBase := loadUBaseState decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x)) (loadUAccess x.Rn decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrhImmU_noME x s ready off
    (loadStackEntry_of_matches [4489, 4490, 4491] s 4463 4464 x.Rn ready off encoding matched)
    ?_ (gb10_takenBtiEdge_of_matches [4489, 4490, 4491] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedLoad_of_matches [4489, 4490, 4491] s 4463 4464 (x.Rn.toNat != 31) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; decide) ready off encoding matched (backing ordinary)

open Forms.LoadStore.LdrImmU in
/-- The GB10 unsigned-immediate word or doubleword load shares the same actual RAM and exception paths. -/
theorem gb10_ldrImmU_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let decoded := ldrDecodeState s
      let atBase := loadUBaseState decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x)) (loadUAccess x.Rn decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldrImmU_noME x s ready off
    (loadStackEntry_of_matches [4471, 4472, 4473] s 4463 4464 x.Rn ready off encoding matched)
    ?_ ?_
  · dsimp only
    intro ordinary
    exact backedLoad_of_matches [4471, 4472, 4473] s 4463 4464 (x.Rn.toNat != 31) x.Rn
      (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; split <;> decide)
      ready off encoding matched (backing ordinary)
  · dsimp only
    intro _ _
    obtain ⟨user, halted, quiet, latch, profile⟩ :=
      decodedLoadEntryInputs [4471, 4472, 4473] s (ldrDecodeState s) rfl ready off encoding matched
    exact gb10_branchTargetException_taken _ _ user halted quiet latch profile

open Forms.LoadStore.Ldur in
/-- The GB10 unscaled load composes its signed-offset decoder with actual RAM and exception entry. -/
theorem gb10_ldur_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let decoded := loadDecodeState form [4616, 4617, 4618] s
      let atBase := loadBaseState 4614 4615 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + offset x) (dbytes (dsz x)) (loadAccess 4614 4615 (tc x) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ldur_noME x s ready off
    (loadStackEntry_of_matches [4616, 4617, 4618] s 4614 4615 x.Rn ready off encoding matched)
    ?_ (gb10_takenBtiEdge_of_matches [4616, 4617, 4618] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedLoad_of_matches [4616, 4617, 4618] s 4614 4615 (tc x) x.Rn
    (dbytes (dsz x)) (offset x) (by unfold dbytes dsz; split <;> decide)
    ready off encoding matched (backing ordinary)


end IsaWitness.Chip.GB10
end
