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

public import IsaWitness.Chip.GB10.Ld1bBrSelectedEntry
public import IsaWitness.Chip.GB10.SveEntryFamily
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.VectorEnable.Defs
import all IsaWitness.Std.Model.SimdAccess
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 18000

/-- Every selected indexed load has a backed family of ready initial states. -/
public theorem ld1bBr_entry_sat (q : Query) (sel : (decoder Empty).select q = some ld1bBrKey)
    (m : BitVec 16) (b : BitVec 64) (z : BitVec 2048) :
    let s := {CntbRegistry.start with regs := Ld1bRegistry.regsAt m b (-1) (some z) CntbRegistry.start.regs}
    Forms.Sve.enabled s.regs = true ∧ SimdLength.lengthAt s.regs = 128 ∧
    VectorEnable.el2Blocked false s.regs = false ∧ VectorEnable.el3Blocked false s.regs = false ∧
    Ready ld1bBr s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
    ∀ (real : Type) [SailReal real],
      (⟨ld1bBrKey,ld1bBr⟩ : Pattern model).active q.word q.floor ∧
      (∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e q.word s) ∧
      DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  intro s
  obtain ⟨phase,enc,mt,ram,mem,inv⟩ := sve_entry_family m b z
  have h := CntbRegistry.ready
  have r : Ready ld1bBr s := by
    refine ⟨rfl,rfl,h.aa64el0,by change (-1 : Int) < ld1bBr.seeIndex; decide +kernel,(by intro k hk; cases hk),
      h.noAArch32Above,?_,?_,?_⟩
    · have impl := h.implementationParameters
      unfold ImplementationParametersWellFormed at impl ⊢
      exact impl
    · unfold SecurityEncodingValid
      exact h.securityEncoding
    · obtain ⟨a,b,c,d,e,f,g⟩ := h.census
      exact ⟨a,b,c,d,e,f,⟨g.res0Walk,g.mairEncodings,g.gptConfig,g.realmEL2⟩⟩
  refine ⟨?_,?_,?_,?_,r,phase,enc,mt,fun real _ =>
    gb10_ld1bBr_selected_entry (real := real) q s sel r phase enc mt ram mem inv⟩
  · exact (by decide +kernel : Forms.Sve.enabled CntbRegistry.start.regs = true)
  · exact (by decide +kernel : SimdLength.lengthAt CntbRegistry.start.regs = 128)
  · exact (by decide +kernel : VectorEnable.el2Blocked false CntbRegistry.start.regs = false)
  · exact (by decide +kernel : VectorEnable.el3Blocked false CntbRegistry.start.regs = false)

end IsaWitness.Chip.GB10
