/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiSPReady
public import IsaWitness.Chip.GB10.St1bBiSelectedRelease
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
public import IsaWitness.Chip.GB10.CycleWitness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Chip.GB10.OffWitness
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.St1bBiSPReady
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64

namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength

open St1bBiSP

/-- The aligned SP case is inhabited by an actual immediate-offset encoding
with a zero displacement, no active predicates and a cycle-ready GB10 state. -/
public theorem st1bBi_selected_sat :
    ∃ s : State, query.word = 0xe400e3e0#32 ∧ encode fields = query.word ∧
      (decoder Empty).select query = some st1bBiKey ∧
      Ready st1bBi s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
      (lengthAt s.regs).toNat = 128 ∧ fields.rn.toNat = 31 ∧ fields.imm4 = 0#4 ∧
      s.regs.SP_EL0 = 0#64 ∧ LdstKit.spBad s.regs = false ∧ pValue (pg fields) 16 s.regs = 0#16 ∧
      (∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e query.word s) ∧
      ∀ (real : Type) [SailReal real],
        DecoderOutcome (__DecodeExecute (real := real) .__A64 query.word) s ∧
        CntdTerminal (__DecodeExecute (real := real) .__A64 query.word) s := by
  let s := vheWitness (-1)
  have h := CntbRegistry.ready
  have r : Ready st1bBi s := by
    refine ⟨rfl,rfl,h.aa64el0,by decide +kernel,(by intro k hk; cases hk),
      h.noAArch32Above,?_,?_,?_⟩
    · have impl := h.implementationParameters
      unfold ImplementationParametersWellFormed at impl ⊢
      exact impl
    · unfold SecurityEncodingValid
      exact h.securityEncoding
    · obtain ⟨a,b,c,d,e,f,g⟩ := h.census
      exact ⟨a,b,c,d,e,f,⟨g.res0Walk,g.mairEncodings,g.gptConfig,g.realmEL2⟩⟩
  have enc : ThisInstrA64 s.regs := thisInstrA64_iff.2 rfl
  have mt := (vheWitnessMatches (-1)).full
  have phase : CycleExecReady s := by
    refine (cycleExecReady_iff s).2 ⟨vheWitness_stepReady,?_,?_,?_⟩
    · rfl
    · change featureAt s.regs .FEAT_EL3 = true
      rfl
    · change _get_SCR_EL3_Type_NS 0x30501#64 = 1#1
      decide
  have vl : (lengthAt s.regs).toNat = 128 := by decide +kernel
  have good : LdstKit.spBad s.regs = false := by decide +kernel
  have pm : pValue (pg fields) 16 s.regs = 0#16 := by decide +kernel
  have sel : (decoder Empty).select query = some st1bBiKey :=
    pattern_first masks_separated row_mem row_active
  refine ⟨s,rfl,encoding,sel,r,phase,enc,mt,vl,rfl,rfl,by decide +kernel,good,pm,
    (sve_selected_word query st1bBi row_mem sel r).2,?_⟩
  intro real _
  exact (gb10_st1bBi_selected_release (real := real) query fields s sel encoding r phase enc mt
    (.inr good) (by rw [vl]; exact pm)).2.2

end IsaWitness.Chip.GB10
