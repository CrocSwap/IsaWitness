/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbRelease
public import IsaWitness.Chip.GB10.OffWitness
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64

namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Cntb IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

public theorem cntb_release_sat :
    ∃ s : State, Ready cntb s ∧ Debug.Off s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
      ∀ (x : Fields) (real : Type) [SailReal real],
        CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let s := vheWitness (-1)
  have h := CntbRegistry.ready
  have r : Ready cntb s := by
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
  exact ⟨s,r,vheWitness_off,enc,mt,fun x real _ => gb10_cntb_terminal x s r vheWitness_off enc mt⟩

end IsaWitness.Chip.GB10
