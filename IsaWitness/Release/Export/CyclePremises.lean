/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Release.CyclePremises.Svc
import IsaWitness.Release.CyclePremises.Mov
import IsaWitness.Release.CyclePremises.Ldr
public import IsaWitness.Release.Export.SvcCycle
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Chip.Interface.GB10

/-! # One state meets the four premises of the theorems about one cycle

The theorems about one cycle of `__TopLevel` from EL0 ask for `S3HypFullG`, `CfgScope`, `WitnessedRetry` and
`S3RunScope`. Here is a state that meets all four together, with the full inventory, so these four premises don't
contradict each other. It is built by hand: registers, four table pages, and one page with the instruction. Its ID
registers, features and vector lengths agree with our record of a GB10 core (`MatchesChipFull`); other registers need
not. It is not read from a running system. -/

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
set_option autoImplicit false
namespace IsaWitness.Release.Export.CyclePremises

/-- For each of `svc #0`, `mov x8, #94` and `ldr x0, [sp]`: one state meets the four premises, fetches this word, and
agrees with our record of a GB10 core on the ID registers, the features and the vector lengths. -/
theorem cyclePremises_met (w : BitVec 32) (word : w = 0xd4000001#32 ∨ w = 0xd2800bc8#32 ∨ w = 0xf94003e0#32) :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG fullInventory fullInventory s c acc ∧ CfgScope s ∧ WitnessedRetry fullInventory s c acc ∧
      (∀ (real : Type) [SailReal real] [SailReal.Laws real],
        S3RunScope real @LandScopeQ357S fullInventory s) ∧
      Exception.SvcDecode.cycleA64Word s = some w ∧ Chip.MatchesChipFull Chip.GB10.gb10 s.regs ∧
      ModelTlbDisabled s ∧ ModelEmulatorOff s := by
  have all : Premises (stW w) config request ∧ pollSkips w = true := by
    rcases word with rfl | rfl | rfl
    · exact ⟨premises_svc, svc_pollSkips⟩
    · exact ⟨premises_mov, mov_pollSkips⟩
    · exact ⟨premises_ldr, ldr_pollSkips⟩
  exact ⟨stW w, config, request, all.1.hyp, all.1.cfg, all.1.retry, all.1.scope, stW_cycleA64Word all.2,
    (stW_regs w).symm ▸ chipMatchSt, tlbDisabled_of_regs (stW_regs w), emulatorOff_of_regs (stW_regs w)⟩

end IsaWitness.Release.Export.CyclePremises
