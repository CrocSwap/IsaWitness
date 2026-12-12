/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbSelectedRelease
public import IsaWitness.Chip.GB10.CycleWitness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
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

public theorem cntb_selected_sat :
    ∃ (q : Query) (s : State), (decoder Empty).select q = some cntbKey ∧
      Ready cntb s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
      (∃ e, lookup inventory cntbKey = some e ∧ WordResult e q.word s) ∧
      ∀ (real : Type) [SailReal real], DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
        CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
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
  have phase : CycleExecReady s := by
    refine (cycleExecReady_iff s).2 ⟨vheWitness_stepReady,?_,?_,?_⟩
    · rfl
    · change featureAt s.regs .FEAT_EL3 = true
      rfl
    · change _get_SCR_EL3_Type_NS 0x30501#64 = 1#1
      decide
  have sel : (decoder Empty).select CntbRegistry.query = some cntbKey :=
    pattern_first masks_separated CntbRegistry.row_mem CntbRegistry.row_active
  have res := sve_selected_word _ cntb CntbRegistry.row_mem sel r
  exact ⟨_,s,sel,r,phase,enc,mt,res.2,fun real _ =>
    (gb10_cntb_selected_release (real := real) _ s sel r phase enc mt).2.2⟩

end IsaWitness.Chip.GB10
