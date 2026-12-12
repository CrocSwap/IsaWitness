/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiSelectedRelease
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
public import IsaWitness.Chip.GB10.CycleWitness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Chip.GB10.OffWitness
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64

namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength

/-- LD1B Z0.B, P0/Z, [SP] at the GB10 VHE witness. -/
public theorem ld1bBi_selected_sat :
    ∃ (q : Query) (s : State), q.word = 0xa400a3e0#32 ∧ q.floor = -1 ∧
      (decoder Empty).select q = some ld1bBiKey ∧ Ready ld1bBi s ∧ CycleExecReady s ∧
      ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧ (lengthAt s.regs).toNat = 128 ∧
      s.regs.SP_EL0 = 0#64 ∧ LdstKit.spBad s.regs = false ∧ pValue 0 16 s.regs = 0#16 ∧
      (∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e q.word s) ∧
      ∀ (real : Type) [SailReal real], DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
        CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  let s := vheWitness (-1)
  have h := CntbRegistry.ready
  have r : Ready ld1bBi s := by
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
  let x : Fields := ⟨0,0,31,0⟩
  have vl : (lengthAt s.regs).toNat = 128 := by decide +kernel
  have good : LdstKit.spBad s.regs = false := by decide +kernel
  have pm : pValue (pg x) 16 s.regs = 0#16 := by decide +kernel
  have safe : x.rn.toNat ≠ 31 ∨ LdstKit.spBad s.regs = false := .inr good
  have pm' : pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) s.regs = 0 := by
    rw [vl]
    exact pm
  let row : Pattern model := ⟨ld1bBiKey,ld1bBi⟩
  have mem : row ∈ patterns := by simp [row,patterns]
  have hit : row.active 0xa400a3e0#32 (-1) := ⟨of_decide_eq_true rfl,by
    change 0xa400a3e0#32 &&& ld1bBi.mask = ld1bBi.value
    decide +kernel⟩
  let q : Query := ⟨0xa400a3e0#32,-1,row,mem,hit⟩
  have eq : encode x = q.word := by change encode x = 0xa400a3e0#32; decide +kernel
  have sel : (decoder Empty).select q = some ld1bBiKey := pattern_first masks_separated mem hit
  exact ⟨q,s,rfl,rfl,sel,r,phase,enc,mt,vl,by decide +kernel,good,pm,
    (sve_selected_word q ld1bBi mem sel r).2,fun real _ =>
      (gb10_ld1bBi_selected_release (real := real) q x s sel eq r phase enc mt safe pm').2.2⟩

end IsaWitness.Chip.GB10
