/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprLoadLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.StrNoME
public import IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross

import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StrNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.LdstKit IsaWitness.Std.Exception
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The translated payload of a plain store lies in GB10 RAM.
For crossing stores, the payload stays off descriptors used by each byte's walk. -/
def GprStoreReleaseScope (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) : Prop :=
  ∃ c : Cfg, InScope s va acc c ∧
    (¬ inQuantity16 va n → ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c) ∧
    MemPremises s ∧ runVal (BigEndian acc.acctype) s = some false ∧
    (inQuantity16 va n →
      ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp → ∀ i < n, InRam gb10 (pa + i)) ∧
    (¬ inQuantity16 va n →
      ∀ i < n, ∀ aligned (t : State), t.regs = s.regs →
        CrossingReadMemory s c acc va n t.mem →
          ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
            ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
              InRam gb10 pa ∧ ∀ j < n,
                ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
                  ∀ k < 8, pa ≠ a + k)

private theorem storeNormalOrFault {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (scope : GprStoreReleaseScope s va n acc) (store : StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR)
    (value : BitVec (n * 8)) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    (∃ final, Mem_set__2 va n acc false false value s = .ok () final) ∨
      ∃ final, Mem_set__2 va n acc false false value s = .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨c, path, lanes, memory, little, whole, bytes⟩ := scope
  have entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc := by
    intro t regs faultVA fault before shape access beforeRegs
    have same := beforeRegs.trans regs
    exact dataAbort_taken_of_matches faultVA fault before (userCtx_congr user same) shape
      (by rw [access, gpr]; rfl) (same.symm ▸ halted) (by unfold CatchQuiet at *; rwa [same])
      (same.symm ▸ encoding) (same.symm ▸ matched)
  by_cases quantity : inQuantity16 va n
  · exact memSet2_quantity_normal_or_fault path store memory gpr value width quantity little
      (fun alt member pa attrs ng gp outcome =>
        ordinaryRamSpan (by omega) (whole quantity alt member pa attrs ng gp outcome)) (entry s rfl)
  · have nonByte : n ≠ 1 := by
      intro one
      subst n
      exact quantity (inQuantity16_of (by omega) (by omega))
    refine memSet2_cross_normal_or_fault path (lanes quantity) store memory gpr value
      (width.resolve_left nonByte) quantity little ?_ entry
    intro i hi aligned t regs stable alt member pa attrs ng gp outcome
    obtain ⟨ram, away⟩ := bytes quantity i hi aligned t regs stable alt member pa attrs ng gp outcome
    obtain ⟨ordinary, bound⟩ := ordinaryRamSpan (pa := pa) (n := 1) (by decide)
      (fun k hk => by
        have zero : k = 0 := by omega
        simpa only [zero, Nat.add_zero] using ram)
    exact ⟨by simpa only [Nat.add_zero] using ordinary 0 (by decide), bound, away⟩

private theorem backedStore_of_matches {form : Form} (sites : List Nat) (s : State)
    (first second : Nat) (tag : Bool) (rn rt : BitVec 5) (dsz : Nat) (offset : BitVec 64)
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form sites s
      let atBase := loadBaseState first second decoded
      let atWrite := if rn.toNat = 31 then spCheckState atBase else atBase
      let base := if rn.toNat = 31 then atWrite.regs.SP_EL0 else rd64 rn atWrite.regs
      (rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atWrite (base + offset) (dbytes dsz) (storeAccess first second tag decoded)) :
    StoreWriteReady rn rt dsz offset (loadBaseState first second (loadDecodeState form sites s))
      (storeAccess first second tag (loadDecodeState form sites s)) := by
  let decoded := loadDecodeState form sites s
  let atBase := loadBaseState first second decoded
  let atWrite := if rn.toNat = 31 then spCheckState atBase else atBase
  intro stackOK
  have regs : atWrite.regs = decoded.regs := by
    dsimp only [atWrite]
    split
    · exact (spChecked_regs atBase).trans (loadBase_regs first second decoded)
    · exact loadBase_regs first second decoded
  obtain ⟨user, halted, quiet, latch, profile⟩ :=
    decodedLoadEntryInputs sites s atWrite regs ready off encoding matched
  have gpr : (storeAccess first second tag decoded).acctype = .AccessType_GPR := rfl
  have acc : StoreAcc (storeAccess first second tag decoded) :=
    ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact storeNormalOrFault (scope stackOK) acc gpr _ width user halted quiet latch profile

open Forms.LoadStore.StrImmU in
/-- The GB10 unsigned-immediate store executes in RAM or takes its actual architectural exception. -/
theorem gb10_strImmU_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4525, 4526, 4527] s
      let atBase := loadBaseState 4463 4464 decoded
      let atWrite := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atWrite.regs.SP_EL0 else rd64 x.Rn atWrite.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atWrite (base + offset x) (dbytes (dsz x))
          (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine strImmU_noME x s ready off
    (loadStackEntry_of_matches [4525, 4526, 4527] s 4463 4464 x.Rn ready off encoding matched)
    ?_ (gb10_takenBtiEdge_of_matches [4525, 4526, 4527] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedStore_of_matches [4525, 4526, 4527] s 4463 4464 (x.Rn.toNat != 31) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; split <;> decide) ready off encoding matched (scope ordinary)

open Forms.LoadStore.Stur in
/-- The GB10 unscaled store uses the signed-offset decoder and actual RAM and exception paths. -/
theorem gb10_stur_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let decoded := loadDecodeState form [4637, 4638, 4639] s
      let atBase := loadBaseState 4614 4615 decoded
      let atWrite := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atWrite.regs.SP_EL0 else rd64 x.Rn atWrite.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atWrite (base + offset x) (dbytes (dsz x))
          (storeAccess 4614 4615 (tc x) decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine stur_noME x s ready off
    (loadStackEntry_of_matches [4637, 4638, 4639] s 4614 4615 x.Rn ready off encoding matched)
    ?_ (gb10_takenBtiEdge_of_matches [4637, 4638, 4639] s ready off encoding matched)
  dsimp only
  intro ordinary
  exact backedStore_of_matches [4637, 4638, 4639] s 4614 4615 (tc x) x.Rn x.Rt (dsz x)
    (offset x) (by unfold dbytes dsz; split <;> decide) ready off encoding matched (scope ordinary)

end IsaWitness.Chip.GB10
end
