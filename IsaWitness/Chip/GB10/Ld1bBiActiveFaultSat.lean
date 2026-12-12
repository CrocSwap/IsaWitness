/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiActiveFaultRelease
public import IsaWitness.Chip.GB10.PtrueFinishOutcome
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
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

public theorem ld1bBi_active_fault_sat :
    ∃ (x : Fields) (s : State), Ready ld1bBi s ∧ CycleExecReady s ∧
      ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧ (lengthAt s.regs).toNat = 128 ∧
      x.rn.toNat = 31 ∧ s.regs.SP_EL0 = 1#64 ∧ LdstKit.spBad s.regs = true ∧
      Forms.Sve.Mask.anyActive (pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) s.regs) 8 = true ∧
      ∀ (real : Type) [SailReal real], DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
        CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let b := vheWitness (-1)
  let a := {b with regs := Register.SP_EL0.set 1 b.regs}
  let s := {a with regs := Forms.Sve.Write.updateP 0 1 a.regs}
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
  have basePhase : CycleExecReady b := by
    refine (cycleExecReady_iff b).2 ⟨vheWitness_stepReady,?_,?_,?_⟩
    · rfl
    · change featureAt b.regs .FEAT_EL3 = true
      rfl
    · change _get_SCR_EL3_Type_NS 0x30501#64 = 1#1
      decide
  let x : Fields := ⟨0,0,31,0⟩
  have vl : (lengthAt s.regs).toNat = 128 := by decide +kernel
  have phase : CycleExecReady s := updateP_ready 0 1 a (cycleExecReady_writeSP_EL0 b 1 basePhase)
  have good : LdstKit.spBad s.regs = true := by decide +kernel
  have active : Forms.Sve.Mask.anyActive (pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) s.regs) 8 = true := by
    rw [vl]
    decide +kernel
  exact ⟨x,s,r,phase,enc,mt,vl,rfl,rfl,good,active,fun real _ =>
    gb10_ld1bBi_active_fault_release x s r phase enc mt rfl good active⟩

end IsaWitness.Chip.GB10
