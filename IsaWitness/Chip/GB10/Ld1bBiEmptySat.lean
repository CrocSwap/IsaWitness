/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiEmptyOutcome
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

public theorem ld1bBi_empty_sat :
    ∃ (x : Fields) (s : State), Ready ld1bBi s ∧ CycleExecReady s ∧
      ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧ (lengthAt s.regs).toNat = 128 ∧
      x.rn.toNat ≠ 31 ∧ pValue (pg x) 16 s.regs = 0#16 ∧
      (∃ z : State, (finish x 128).run s = .ok () z ∧ z.mem = s.mem ∧ z.events = s.events ∧
        CycleExecReady z) ∧ ∀ (real : Type) [SailReal real],
        DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s := by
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
  let x := Ld1bRegistry.fields
  have vl : (lengthAt s.regs).toNat = 128 := by decide +kernel
  have baseReg : x.rn.toNat ≠ 31 := by decide +kernel
  have pm : pValue (pg x) 16 s.regs = 0#16 := by decide +kernel
  exact ⟨x,s,r,phase,enc,mt,vl,baseReg,pm,Ld1bRegistry.empty_finish x s phase baseReg pm,
    fun real _ => gb10_ld1bBi_empty_outcome x s r phase enc mt vl baseReg pm⟩

end IsaWitness.Chip.GB10
