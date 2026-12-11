/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprPairLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferNoME
import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusivePayloadNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprPairLiveness
import all IsaWitness.Chip.GB10.ReleaseReadBacking
import all IsaWitness.Chip.GB10.ScalarIndexLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
public import IsaWitness.Std.Forms.LoadStore.Exclusive.LDXR
public import IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXR
public import IsaWitness.Std.Forms.LoadStore.Exclusive.STXR
public import IsaWitness.Std.Forms.LoadStore.Exclusive.STLXR
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDXR
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXR
import all IsaWitness.Std.Forms.LoadStore.Exclusive.STXR
import all IsaWitness.Std.Forms.LoadStore.Exclusive.STLXR

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.ExclStoreCU IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Forms.LoadStore.Exclusive

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Translation scope for the monitor's own untagged access. -/
def ExclusiveMonitorScope (op : MemOp) (s : State) (va : BitVec 64) : Prop :=
  ∃ c : Cfg, InScope s va (monitorAccess op s) c ∧ MemPremises s

/-- GB10 backing at the distinct exclusive load after its monitor has returned. -/
def ExclusiveReadBacking (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) : Prop :=
  ∃ c : Cfg, InScope s va acc c ∧ MemPremises s ∧ runVal (BigEndian acc.acctype) s = some false ∧
    (inQuantity16 va n → ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        ReleaseRamReadBacking gb10 {s with mem := applyUpdate c.ee s.mem alt.update} n pa)

/-- GB10 RAM scope at the distinct exclusive write after the monitor passes. -/
def ExclusiveWriteScope (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) : Prop :=
  ∃ c : Cfg, InScope s va acc c ∧ MemPremises s ∧ runVal (BigEndian acc.acctype) s = some false ∧
    (inQuantity16 va n → ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp → ∀ i < n, InRam gb10 (pa + i))

def ExclusiveLoadRelease (rn : BitVec 5) (n : Nat) (acquire : Bool) (cut : State) : Prop :=
  ∀ va before, SimdMemoryAddress rn (exclusiveBaseState cut) va before →
    ExclusiveMonitorScope .MemOp_LOAD (monitorSetState before) va ∧
      ∀ t, AArch64_SetExclusiveMonitors va n before = .ok () t →
        ExclusiveReadBacking t va n (exclusiveAccess .MemOp_LOAD acquire (rn.toNat != 31) cut)

def ExclusiveStoreRelease (rn : BitVec 5) (n : Nat) (release unknown : Bool) (cut : State) : Prop :=
  ∀ va before, ExclusiveStoreAddress rn unknown (exclusiveBaseState cut) va before →
    ∀ prepared, prepared.regs = before.regs → prepared.mem = before.mem →
      ExclusiveMonitorScope .MemOp_STORE prepared va ∧
        ∀ t, AArch64_ExclusiveMonitorsPass va n prepared = .ok true t →
          ExclusiveWriteScope t va n (exclusiveAccess .MemOp_STORE release (rn.toNat != 31) cut)

private theorem exclusiveStackEntry {form : Form} (cut : State) (rn : BitVec 5) (s : State)
    (decoded : cut.regs = (loadDecodeState form [] s).regs)
    (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    LoadStackEntry rn (exclusiveBaseState cut) := by
  intro _ _
  let checked := spCheckState (exclusiveBaseState cut)
  have regs := (spChecked_regs _).trans ((exclusiveBaseState_regs cut).trans decoded)
  obtain ⟨user, halted, quiet, _, profile⟩ :=
    decodedLoadEntryInputs [] s checked regs ready off encoding matched
  exact spAlignmentFault_taken_of_matches checked user halted quiet profile

private theorem monitorSet_user {s : State} (user : Debug.UserCtx s) : Debug.UserCtx (monitorSetState s) := by
  obtain ⟨el0, a64, no32, security, aa64, pmu⟩ := user
  exact ⟨el0, a64, no32, security, aa64, pmu⟩

private theorem monitorSet_encoding {s : State} (encoding : ThisInstrA64 s.regs) :
    ThisInstrA64 (monitorSetState s).regs :=
  thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)

private theorem exclusiveLoadBody {form : Form} (s cut : State) (rn rt : BitVec 5) (acquire : Bool) (dsz : Nat)
    (width : dbytes dsz = 4 ∨ dbytes dsz = 8)
    (decoded : cut.regs = (loadDecodeState form [] s).regs)
    (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : ExclusiveLoadRelease rn (dbytes dsz) acquire cut) :
    NoME (exclLoadSingleProg acquire dsz dsz rn rt).run cut ∧
      NoSee ((exclLoadSingleProg acquire dsz dsz rn rt).run cut) := by
  have monitor va before (selected : SimdMemoryAddress rn (exclusiveBaseState cut) va before) :
      (∃ t, AArch64_SetExclusiveMonitors va (dbytes dsz) before = .ok () t ∧ t.regs = (monitorSetState before).regs) ∨
      ∃ t, AArch64_SetExclusiveMonitors va (dbytes dsz) before = .error (.User (.Error_ExceptionTaken ())) t := by
    have regs := selected.regs.trans ((exclusiveBaseState_regs cut).trans decoded)
    obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs [] s before regs ready off encoding matched
    obtain ⟨c, scope, memory⟩ := (backing va before selected).1
    have security : SecurityEncodingValid (monitorSetState before).regs := by
      change SecurityEncodingValid before.regs
      rw [regs, loadDecodeState, BtiStep.bumpsState_regs]
      exact ready.securityEncoding
    exact setExclusive_normal_or_fault (n := dbytes dsz) scope memory security (by omega)
      (dataAbortEntry_at_matches rfl (s := monitorSetState before) (monitorSet_user user) halted quiet (monitorSet_encoding enc) profile _ rfl)
  refine exclLoadSingleProg_noME acquire dsz dsz rn rt cut
    (exclusiveStackEntry cut rn s decoded ready off encoding matched) ?_ ?_
  · intro va before selected
    rcases monitor va before selected with ⟨t, result, _⟩ | fault
    · exact .inl ⟨t, result⟩
    · exact .inr fault
  · intro va before t selected returned
    have effect : t.regs = (monitorSetState before).regs := by
      rcases monitor va before selected with ⟨actual, done, same⟩ | ⟨actual, failed⟩
      · rw [done] at returned
        cases returned
        exact same
      · rw [failed] at returned
        cases returned
    have regs := selected.regs.trans ((exclusiveBaseState_regs cut).trans decoded)
    obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs [] s before regs ready off encoding matched
    obtain ⟨c, scope, memory, little, ram⟩ := (backing va before selected).2 t returned
    have entry := dataAbortEntry_at_matches (s := monitorSetState before)
      (acc := exclusiveAccess .MemOp_LOAD acquire (rn.toNat != 31) cut) rfl (monitorSet_user user) halted quiet (monitorSet_encoding enc) profile
    rcases exclusiveMemRead_normal_or_fault scope rfl rfl rfl memory little (by omega)
      (fun qty alt member pa attrs ng gp result =>
        releaseRead_backedConditions (by omega) (ram qty alt member pa attrs ng gp result))
      (fun u same => entry u (same.trans effect)) with ⟨v, final, read, _⟩ | fault
    · exact .inl ⟨v, final, read⟩
    · exact .inr fault

private theorem exclusiveStoreBody {form : Form} (s cut : State) (rn rs rt : BitVec 5)
    (release rnUnknown rtUnknown : Bool) (dsz : Nat) (width : dbytes dsz = 4 ∨ dbytes dsz = 8)
    (decoded : cut.regs = (loadDecodeState form [] s).regs)
    (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : ExclusiveStoreRelease rn (dbytes dsz) release rnUnknown cut) :
    NoME (exclStoreSingleProg release dsz rnUnknown rtUnknown rn rs rt).run cut ∧
      NoSee ((exclStoreSingleProg release dsz rnUnknown rtUnknown rn rs rt).run cut) := by
  refine exclStoreSingleProg_noME release dsz rnUnknown rtUnknown rn rs rt cut
    (exclusiveStackEntry cut rn s decoded ready off encoding matched) ?_
  intro va before selected prepared preparation regsMem
  have regs := preparation.trans (selected.regs.trans ((exclusiveBaseState_regs cut).trans decoded))
  obtain ⟨user, halted, quiet, enc, profile⟩ :=
    decodedLoadEntryInputs [] s prepared regs ready off encoding matched
  obtain ⟨monitor, payload⟩ := backing va before selected prepared preparation regsMem
  obtain ⟨c, scope, memory⟩ := monitor
  have security : SecurityEncodingValid prepared.regs := by
    rw [regs, loadDecodeState, BtiStep.bumpsState_regs]
    exact ready.securityEncoding
  have passes := exclusivePass_normal_or_fault (n := dbytes dsz) scope memory security (by omega)
    (dataAbortEntry_at_matches rfl user halted quiet enc profile prepared rfl)
  refine ⟨?_, ?_⟩
  · rcases passes with ⟨b, t, returned, same⟩ | fault
    · exact .inl ⟨b, t, returned, same ▸ scope.noSPE⟩
    · exact .inr fault
  · intro t value pass
    have tRegs : t.regs = prepared.regs := by
      rcases passes with ⟨b, u, returned, same⟩ | ⟨u, failed⟩
      · rw [returned] at pass
        cases pass
        exact same
      · rw [failed] at pass
        cases pass
    obtain ⟨c, path, memory, little, ram⟩ := payload t pass
    let acc := exclusiveAccess .MemOp_STORE release (rn.toNat != 31) cut
    have entry := dataAbortEntry_at_matches (acc := acc) rfl user halted quiet enc profile
    rcases exclusiveMemStore_normal_or_fault path rfl rfl rfl memory value little (by omega)
      (fun qty alt member pa attrs ng gp result =>
        ordinaryRamSpan (by omega) (ram qty alt member pa attrs ng gp result))
      (fun u same => entry u (same.trans tRegs)) with ⟨final, written, _⟩ | fault
    · exact .inl ⟨final, written⟩
    · exact .inr fault

private theorem exclusiveLoadDecode {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {spec : BtiStep.ExecSpec F}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex []) (execute : MemStep.ExecEqM body spec)
    (x : F) (s : State) (rn rt : BitVec 5) (acquire : Bool) (dsz : Nat)
    (program : spec.prog x = exclLoadSingleProg acquire dsz dsz rn rt)
    (width : dbytes dsz = 4 ∨ dbytes dsz = 8)
    (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveLoadRelease rn (dbytes dsz) acquire cut) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine noME_a64_bti_at_of_guard x s ready off
    (dispatch real x _ s (BtiStep.ready_see form s ready)) ?_
    ((takenBtiEdge_iff _).1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched))
  dsimp only
  intro guard
  let cut := loadDecodeState form [] s
  have result := execute x cut (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))
  rw [program] at result
  exact outcomes_of_eq result
    (exclusiveLoadBody s cut rn rt acquire dsz width rfl ready off encoding matched (backing guard))

/-- State at the ordinary end-of-decode after both selected overlap draws. -/
def exclusiveStoreEodState (rn rs rt : BitVec 5) (s : State) : State :=
  let afterRt := if rs.toNat == rt.toNat then bumpState 1193 s else s
  if (rs.toNat == rn.toNat) && (rn.toNat != 31) then bumpState 1190 afterRt else afterRt

private theorem exclusiveStoreDecode {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {decode : Bool → F → Prog}
    (dispatch : EodCases.DecodeEq form encode decode [])
    (x : F) (s : State) (rn rs rt : BitVec 5) (release : Bool) (dsz : Nat)
    (program : ∀ b, decode b x = exclStoreCUProg b release dsz rn rs rt)
    (width : dbytes dsz = 4 ∨ dbytes dsz = 8)
    (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := exclusiveStoreEodState rn rs rt (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveStoreRelease rn (dbytes dsz) release ((rs.toNat == rn.toNat) && (rn.toNat != 31)) cut) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let flag := featureAt s.regs .FEAT_BTI
  let decoded := loadDecodeState form [] s
  let afterRt := if rs.toNat == rt.toNat then bumpState 1193 decoded else decoded
  let cut := exclusiveStoreEodState rn rs rt decoded
  have result : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s = (decode flag x).run decoded := by
    simpa only [decoded, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps]
      using dispatch flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_noME _ s off _ decoded result ?_
  have decodedFeature : featureAt decoded.regs .FEAT_BTI = flag := by
    dsimp only [decoded, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have rtRegs : afterRt.regs = decoded.regs := by dsimp only [afterRt]; split <;> rfl
  have endRegs : cut.regs = afterRt.regs := by dsimp only [cut, exclusiveStoreEodState, afterRt]; split <;> rfl
  have bti t (regs : t.regs = decoded.regs) :=
    indexedTakenBti_of_matches [] s t regs ready off encoding matched
  rw [program]
  unfold exclStoreCUProg
  let rtUnknown := rs.toNat == rt.toNat
  let rnUnknown := (rs.toNat == rn.toNat) && (rn.toNat != 31)
  refine exclusiveCu_selected_noME _ rtUnknown flag _ decoded decodedFeature bti ?_
  dsimp only
  refine exclusiveCu_selected_noME _ rnUnknown flag _ afterRt (rtRegs ▸ decodedFeature)
    (fun t same => bti t (same.trans rtRegs)) ?_
  dsimp only
  refine eodProgram_noME flag _ cut ((endRegs.trans rtRegs) ▸ decodedFeature) (bti cut (endRegs.trans rtRegs)) ?_
  intro ordinary
  have feature := (endRegs.trans rtRegs) ▸ decodedFeature
  exact exclusiveStoreBody s cut rn rs rt release rnUnknown rtUnknown dsz width
    (endRegs.trans rtRegs) ready off encoding matched
    (backing (ordinary.imp (fun no => feature.trans no) id))

theorem gb10_ldxr_noME {real : Type} [SailReal real] (x : LDXR.Fields) (s : State)
    (ready : UserReady LDXR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState LDXR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveLoadRelease x.Rn (dbytes (LDXR.dsz x)) false cut) :
    NoME (__DecodeExecute (real := real) .__A64 (LDXR.encode x)) s := by
  have width : dbytes (LDXR.dsz x) = 4 ∨ dbytes (LDXR.dsz x) = 8 := by unfold LDXR.dsz; split <;> decide
  exact exclusiveLoadDecode LDXR.decode_eq LDXR.exec_eq x s x.Rn x.Rt false (LDXR.dsz x) rfl
    width ready off encoding matched backing

theorem gb10_ldaxr_noME {real : Type} [SailReal real] (x : LDAXR.Fields) (s : State)
    (ready : UserReady LDAXR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState LDAXR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveLoadRelease x.Rn (dbytes (LDAXR.dsz x)) true cut) :
    NoME (__DecodeExecute (real := real) .__A64 (LDAXR.encode x)) s := by
  have width : dbytes (LDAXR.dsz x) = 4 ∨ dbytes (LDAXR.dsz x) = 8 := by unfold LDAXR.dsz; split <;> decide
  exact exclusiveLoadDecode LDAXR.decode_eq LDAXR.exec_eq x s x.Rn x.Rt true (LDAXR.dsz x) rfl
    width ready off encoding matched backing

theorem gb10_stxr_noME {real : Type} [SailReal real] (x : STXR.Fields) (s : State)
    (ready : UserReady STXR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := exclusiveStoreEodState x.Rn x.Rs x.Rt (loadDecodeState STXR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveStoreRelease x.Rn (dbytes (STXR.dsz x)) false
        ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)) cut) :
    NoME (__DecodeExecute (real := real) .__A64 (STXR.encode x)) s := by
  have width : dbytes (STXR.dsz x) = 4 ∨ dbytes (STXR.dsz x) = 8 := by unfold STXR.dsz; split <;> decide
  exact exclusiveStoreDecode STXR.decode_eq x s x.Rn x.Rs x.Rt false (STXR.dsz x) (fun _ => rfl)
    width ready off encoding matched backing

theorem gb10_stlxr_noME {real : Type} [SailReal real] (x : STLXR.Fields) (s : State)
    (ready : UserReady STLXR.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := exclusiveStoreEodState x.Rn x.Rs x.Rt (loadDecodeState STLXR.form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ExclusiveStoreRelease x.Rn (dbytes (STLXR.dsz x)) true
        ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)) cut) :
    NoME (__DecodeExecute (real := real) .__A64 (STLXR.encode x)) s := by
  have width : dbytes (STLXR.dsz x) = 4 ∨ dbytes (STLXR.dsz x) = 8 := by unfold STLXR.dsz; split <;> decide
  exact exclusiveStoreDecode STLXR.decode_eq x s x.Rn x.Rs x.Rt true (STLXR.dsz x) (fun _ => rfl)
    width ready off encoding matched backing


end IsaWitness.Chip.GB10
end
