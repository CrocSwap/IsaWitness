/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveSiteSat
import all IsaWitness.Chip.GB10.SveSiteSat
import all IsaWitness.Chip.GB10.SveSiteFetch
import all IsaWitness.Chip.GB10.SveSiteImage
import all IsaWitness.Chip.GB10.SveSiteQuiet
import all IsaWitness.Chip.GB10.CycleEventsSat
import IsaWitness.Chip.GB10.SveReachFetch
import IsaWitness.Chip.GB10.SveFetchSuccess
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace SveSiteExample

private theorem other_quiet (w : BitVec 32)
    (hw : w ∈ [0x05e03800,0x25d8e3e0,0xa4004000,0xe4004000]) :
    CycleEventsSat.pendCheck (image w) = true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> decide +kernel

end SveSiteExample

/-- Four more SVE class representatives reach the decoder from a mapped
nonzero address. Both the fetch view and the observed word agree. -/
public theorem sve_other_sites (w : BitVec 32)
    (hw : w ∈ [0x05e03800,0x25d8e3e0,0xa4004000,0xe4004000]) :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      s.regs._PC = 0x0100000000000000#64 ∧ s.regs._PC.toNat % 4 = 0 ∧
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
      cycleA64Word s = some w ∧ fetchWord? s s.regs._PC = some w ∧
      ∃ sF sX drawn, ReachExec s sF sX drawn w := by
  obtain ⟨sF,sX,drawn,reach⟩ := SveSiteExample.receipt w (SveSiteExample.other_quiet w hw)
  have H := SveSiteExample.hyp w
  have mt : MatchesChipFull gb10 (SveSiteExample.image w).regs := (vheWitnessMatches (-1)).full
  exact ⟨_,_,_,rfl,(by rw [SveSiteExample.aligned]; decide +kernel),H,mt,
    sve_reach_observed H reach,SveSiteExample.fetch_view w,sF,sX,drawn,reach⟩

end IsaWitness.Chip.GB10
