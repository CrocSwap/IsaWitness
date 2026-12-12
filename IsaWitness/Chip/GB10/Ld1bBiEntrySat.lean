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

public import IsaWitness.Chip.GB10.Ld1bBiSelectedEntry
import IsaWitness.Chip.GB10.SveSelectedWord
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Forms.Sve.Length.Gate
public import IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Regime

namespace IsaWitness.Chip.GB10
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.SimdLength IsaWitness.Std.Regime
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 18000

/-- Every selected immediate-offset load has a backed family of ready initial states. -/
public theorem ld1bBi_entry_sat (q : Query) (sel : (decoder Empty).select q = some ld1bBiKey)
    (m : BitVec 16) (b : BitVec 64) (z : BitVec 2048) :
    let s := {CntbRegistry.start with regs := Ld1bRegistry.regsAt m b q.floor (some z) CntbRegistry.start.regs}
    Register.SEE.get s.regs = q.floor ∧ Ready ld1bBi s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
    DataMemoryBacked s ∧ Mem.Store.MemPremises s ∧ ExecInvW [] s s ∧
    Forms.Sve.enabled s.regs = true ∧ lengthAt s.regs = 128 ∧
    VectorEnable.el2Blocked false s.regs = false ∧
    (hasEL3 s.regs && VectorEnable.el3Blocked false s.regs) = false ∧
    ∀ (real : Type) [SailReal real],
      (⟨ld1bBiKey,ld1bBi⟩ : Pattern model).active q.word q.floor ∧
      (∃ e, lookup inventory ld1bBiKey = some e ∧ WordResult e q.word s) ∧
      DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  intro s
  have active := (sve_selected_word q ld1bBi Ld1bRegistry.row_mem sel (Ld1bRegistry.ready m b)).1
  have see : Register.SEE.get s.regs = q.floor := by
    change Register.SEE.get (Register.SEE.set q.floor _) = _
    simp only [Register.SEE, Regs.ref_Int_get, Regs.ref_Int_set, RegMap.set_same]
  have inv := Ld1bRegistry.inv_setup (u := s) m b q.floor (some z) rfl []
  have phase : CycleExecReady s := inv.1.1.1
  have enc : ThisInstrA64 s.regs := thisInstrA64_iff.2 rfl
  have mt : MatchesChipFull gb10 s.regs := (vheWitnessMatches (-1)).full
  have ram := Ld1bRegistry.ram_setup (u := s) m b q.floor (some z) rfl rfl
  have mem := Ld1bRegistry.mem_setup (u := s) m b q.floor (some z) rfl
  have h := CntbRegistry.ready
  have r : Ready ld1bBi s := by
    refine ⟨rfl,rfl,h.aa64el0,by rw [see]; exact active.1,(by intro k hk; cases hk),
      h.noAArch32Above,?_,?_,?_⟩
    · have impl := h.implementationParameters
      unfold ImplementationParametersWellFormed at impl ⊢
      exact impl
    · unfold SecurityEncodingValid
      exact h.securityEncoding
    · obtain ⟨a,b,c,d,e,f,g⟩ := h.census
      exact ⟨a,b,c,d,e,f,⟨g.res0Walk,g.mairEncodings,g.gptConfig,g.realmEL2⟩⟩
  have gate : Forms.Sve.enabled s.regs = true :=
    (by decide +kernel : Forms.Sve.enabled CntbRegistry.start.regs = true)
  have vl : lengthAt s.regs = 128 :=
    (by decide +kernel : lengthAt CntbRegistry.start.regs = 128)
  have el2 : VectorEnable.el2Blocked false s.regs = false :=
    (by decide +kernel : VectorEnable.el2Blocked false CntbRegistry.start.regs = false)
  have el3 : (hasEL3 s.regs && VectorEnable.el3Blocked false s.regs) = false :=
    (by decide +kernel : (hasEL3 CntbRegistry.start.regs &&
      VectorEnable.el3Blocked false CntbRegistry.start.regs) = false)
  exact ⟨see,r,phase,enc,mt,ram,mem,inv,gate,vl,el2,el3,fun real _ =>
    gb10_ld1bBi_selected_entry (real := real) q s sel r phase enc mt ram mem inv⟩

end IsaWitness.Chip.GB10
