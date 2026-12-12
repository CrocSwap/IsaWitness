/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrSelectedRelease
public import IsaWitness.Chip.GB10.CycleWitness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Chip.GB10.OffWitness
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64

namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength

private theorem sp_word : encode ⟨0,0,31,0⟩ = 0xa40043e0#32 := by decide +kernel

public theorem ld1bBr_selected_sat :
    ∃ (q : Query) (x : Fields) (s : State), encode x = q.word ∧ q.word = 0xa40043e0#32 ∧
      (decoder Empty).select q = some ld1bBrKey ∧ Ready ld1bBr s ∧ CycleExecReady s ∧
      ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧ (lengthAt s.regs).toNat = 128 ∧
      x.rn.toNat = 31 ∧ x.rm ≠ 31#5 ∧ s.regs.SP_EL0 = 0#64 ∧ LdstKit.spBad s.regs = false ∧
      pValue (pg x) 16 s.regs = 0#16 ∧
      (∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e q.word s) ∧
      ∀ (real : Type) [SailReal real], DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
        CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  let s := vheWitness (-1)
  have h := (gb10_discharges_L1 (vheWitnessMatches (-1)) (vheWitnessMairReady (-1))).userReady
    .«CNTD_R_S__» rfl rfl (by decide) (by intro _ h; cases h)
  have r : Ready ld1bBr s := ⟨h.el0,h.aarch64,h.aa64el0,by decide +kernel,(by intro k hk; cases hk),
    h.noAArch32Above,h.implementationParameters,h.securityEncoding,h.census⟩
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
  let row : Pattern model := ⟨ld1bBrKey,ld1bBr⟩
  have mem : row ∈ patterns := by simp [patterns,row]
  have active : row.active (encode x) (-1) := ⟨of_decide_eq_true rfl,by
    change encode x &&& ld1bBr.mask = ld1bBr.value
    decide +kernel⟩
  let q : Query := ⟨encode x,-1,row,mem,active⟩
  have sel : (decoder Empty).select q = some ld1bBrKey := pattern_first masks_separated mem active
  have vl : (lengthAt s.regs).toNat = 128 := by decide +kernel
  have good : LdstKit.spBad s.regs = false := by decide +kernel
  have pm : pValue (pg x) 16 s.regs = 0#16 := by decide +kernel
  refine ⟨q,x,s,rfl,sp_word,sel,r,phase,enc,mt,vl,rfl,by decide +kernel,
    by decide +kernel,good,pm,(sve_selected_word q ld1bBr mem sel r).2,?_⟩
  intro real _
  exact (gb10_ld1bBr_selected_release (real := real) q x rfl s sel r phase enc mt
    (.inr ⟨.inr good,by rw [vl]; exact pm⟩)).2.2

end IsaWitness.Chip.GB10
