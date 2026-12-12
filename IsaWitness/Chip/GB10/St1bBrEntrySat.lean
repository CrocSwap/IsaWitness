/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
public import IsaWitness.Chip.GB10.SveWalkFrame
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

public import IsaWitness.Chip.GB10.St1bBrSelectedEntry
public import IsaWitness.Chip.GB10.SveEntryFamily
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 18000

/-- Every selected indexed store has a backed family of ready initial states. -/
public theorem st1bBr_entry_sat (q : Query) (sel : (decoder Empty).select q = some st1bBrKey)
    (m : BitVec 16) (b : BitVec 64) (z : BitVec 2048) :
    let s := {CntbRegistry.start with regs := Ld1bRegistry.regsAt m b (-1) (some z) CntbRegistry.start.regs}
    Ready st1bBr s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
    ∀ (real : Type) [SailReal real],
      (⟨st1bBrKey,st1bBr⟩ : Pattern model).active q.word q.floor ∧
      (∃ e, lookup inventory st1bBrKey = some e ∧ WordResult e q.word s) ∧
      DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  intro s
  obtain ⟨phase,enc,mt,ram,mem,inv⟩ := sve_entry_family m b z
  have h := CntbRegistry.ready
  have r : Ready st1bBr s := by
    refine ⟨rfl,rfl,h.aa64el0,by change (-1 : Int) < st1bBr.seeIndex; decide +kernel,(by intro k hk; cases hk),
      h.noAArch32Above,?_,?_,?_⟩
    · have impl := h.implementationParameters
      unfold ImplementationParametersWellFormed at impl ⊢
      exact impl
    · unfold SecurityEncodingValid
      exact h.securityEncoding
    · obtain ⟨a,b,c,d,e,f,g⟩ := h.census
      exact ⟨a,b,c,d,e,f,⟨g.res0Walk,g.mairEncodings,g.gptConfig,g.realmEL2⟩⟩
  exact ⟨r,phase,enc,mt,fun real _ =>
    gb10_st1bBr_selected_entry (real := real) q s sel r phase enc mt ram mem inv⟩

end IsaWitness.Chip.GB10
