/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveSelectedWord
public import IsaWitness.Chip.GB10.St1bBiSelectedEntry
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.CntbRegistryReady
public import IsaWitness.Chip.GB10.Ld1bRegistryInv
public import IsaWitness.Chip.GB10.St1bBiDecodeOutcome
public import IsaWitness.Chip.GB10.SveSelectedWord
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View
import IsaWitness.Std.Arch.Fetch.FetchWord
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Mask.Active
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdReg.Defs
public import IsaWitness.Chip.GB10.CycleWitness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Chip.GB10.OffWitness
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.CntbRegistryReady

import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength


open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW


open Cycle Cycle.Proof

/-- Each selected immediate store has a backed entry at its own SEE floor.
P0, X0 and the full Z0 register are independent parameters. -/
public theorem st1bBi_entry_sat (q : Query) (sel : (decoder Empty).select q = some st1bBiKey)
    (m : BitVec 16) (b : BitVec 64) (z : BitVec 2048) :
    let s := {CntbRegistry.start with regs := Ld1bRegistry.regsAt m b q.floor (some z) CntbRegistry.start.regs}
    Register.SEE.get s.regs = q.floor ∧ Ready st1bBi s ∧ CycleExecReady s ∧
    ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
    DataMemoryBacked s ∧ Mem.Store.MemPremises s ∧ ExecInvW [] s s ∧
    ∀ (real : Type) [SailReal real],
    (⟨st1bBiKey,st1bBi⟩ : Pattern model).active q.word q.floor ∧
    (∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e q.word s) ∧
    DecoderOutcome (__DecodeExecute (real := real) .__A64 q.word) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 q.word) s := by
  intro s
  have rowMem : (⟨st1bBiKey,st1bBi⟩ : Pattern model) ∈ patterns := by exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
  have active := selected_active q st1bBi rowMem sel
  have see : Register.SEE.get s.regs = q.floor := by
    change Register.SEE.get (Register.SEE.set q.floor _) = _
    simp only [Register.SEE, Regs.ref_Int_get, Regs.ref_Int_set, RegMap.set_same]
  have h := CntbRegistry.ready
  have r : Ready st1bBi s := by
    refine ⟨rfl,rfl,h.aa64el0,by rw [see]; exact active.1,(by intro k hk; cases hk),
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
  have ram := Ld1bRegistry.ram_setup (u := s) m b q.floor (some z) rfl rfl
  have backing := Ld1bRegistry.mem_setup (u := s) m b q.floor (some z) rfl
  have inv := Ld1bRegistry.inv_setup (u := s) m b q.floor (some z) rfl []
  have phase : CycleExecReady s := inv.1.1.1
  exact ⟨see,r,phase,enc,mt,ram,backing,inv,fun real _ =>
    gb10_st1bBi_selected_entry q s sel r phase enc mt ram backing inv⟩

end IsaWitness.Chip.GB10
