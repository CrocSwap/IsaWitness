/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveDataObserved
public import IsaWitness.Chip.GB10.SvePatternFootprint
public import IsaWitness.Chip.GB10.SveFetchWB
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.Ld1bBrErrorEvents
public import IsaWitness.Chip.GB10.St1bBrErrorEvents
public import IsaWitness.Chip.GB10.Ld1bBiDecodeErrorEvents
public import IsaWitness.Chip.GB10.St1bBiDecodeErrorEvents
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Chip.GB10.SveFetchMatch
public import IsaWitness.Chip.GB10.SveScalarEvents
public import IsaWitness.Chip.GB10.DupEvents
public import IsaWitness.Chip.GB10.SveCountErrorEvents
public import IsaWitness.Chip.GB10.DupErrorEvents
public import IsaWitness.Chip.GB10.PtrueErrorEvents
public import IsaWitness.Chip.GB10.SveCycleEvents
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000

/-- Exceptional cycles contribute at most sixteen completed bytes.
Each observed row has the direction specified by the selected form. -/
theorem gb10_sve_exception_rows {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (above : final.regs.PSTATE.EL ≠ EL0) :
    let tr := dataVATraceV3 (eventDelta s final)
    tr.length ≤ 16 ∧ ∀ row ∈ tr, ∃ va wr, row = (some va,1,wr) ∧
      (if wr then p.key = st1bBrKey ∨ p.key = st1bBiKey
       else p.key = ld1bBrKey ∨ p.key = ld1bBiKey) := by
  dsimp only
  by_cases empty : dataVATraceV3 (eventDelta s final) = []
  · rw [empty]; simp
  obtain ⟨obs,_,key,_⟩ := gb10_sve_data_observed H matched host aligned view p hp hit ok empty
  obtain ⟨drawn,sF,sX,z,ex,reach,dec,_⟩ :=
    gb10_sve_pattern_error_mem H matched aligned view p hp hit ok obs above
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  obtain ⟨_,_,_,tr⟩ := gb10_sve_observed_events H reach q eq matched host aligned view ok
  rw [dec] at tr
  change dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta sX z) at tr
  rw [tr]
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have latch := inv.1.1.2.1.2
  have mt := sve_fetch_match H reach matched
  obtain ⟨hx,wx⟩ := sve_fetch_wb H reach aligned view host wb
  rw [← eq] at dec
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · have ready := sve_fetch_ready ld1bBr (by decide +kernel) rfl H reach
    obtain ⟨_,bound,rows⟩ := gb10_ld1bBr_error_events q sX sel ready phase latch mt ram access inv hx wx z dec
    rw [gb10_sve_length mt] at bound
    refine ⟨bound,?_⟩
    intro row h
    obtain ⟨va,eqRow⟩ := rows row h
    exact ⟨va,false,eqRow,.inl rfl⟩
  · have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
    obtain ⟨_,bound,rows⟩ := gb10_ld1bBi_error_events q sX sel ready phase latch mt ram access inv hx wx z dec
    refine ⟨bound,?_⟩
    intro row h
    obtain ⟨va,eqRow⟩ := rows row h
    exact ⟨va,false,eqRow,.inr rfl⟩
  · have ready := sve_fetch_ready st1bBr (by decide +kernel) rfl H reach
    obtain ⟨_,bound,rows⟩ := gb10_st1bBr_error_events q sX sel ready phase latch mt ram access inv hx wx z dec
    rw [gb10_sve_length mt] at bound
    refine ⟨bound,?_⟩
    intro row h
    obtain ⟨va,eqRow⟩ := rows row h
    exact ⟨va,true,eqRow,.inl rfl⟩
  · have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
    obtain ⟨_,bound,rows⟩ := gb10_st1bBi_error_events q sX sel ready phase latch mt ram access inv hx wx z dec
    refine ⟨bound,?_⟩
    intro row h
    obtain ⟨va,eqRow⟩ := rows row h
    exact ⟨va,true,eqRow,.inr rfl⟩

end IsaWitness.Chip.GB10
end
