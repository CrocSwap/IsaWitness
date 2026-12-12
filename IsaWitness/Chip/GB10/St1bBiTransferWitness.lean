/- SPDX-License-Identifier: Apache-2.0 -/
module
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
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength


open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW

@[expose] public noncomputable def st1bBiTransferState : State :=
  {CntbRegistry.start with regs := Ld1bRegistry.regsAt 1 4094 (-1) (some 0xab) CntbRegistry.start.regs}

/-- One active ST1B byte at VA 4094 on the writable mapped page. -/
public theorem st1bBi_transfer_witness :
    ∃ (q : Query) (x : Fields) (s : State) (c : Translate.Cfg),
      s = st1bBiTransferState ∧ x = ⟨0,0,0,0,0⟩ ∧
      q.word = 0xe400e000#32 ∧ q.floor = -1 ∧ encode x = q.word ∧
      (decoder Empty).select q = some st1bBiKey ∧
      Ready st1bBi s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
      (lengthAt s.regs).toNat = 128 ∧ width x = 8 ∧ x.rn.toNat ≠ 31 ∧
      pValue (pg x) 16 s.regs = 1#16 ∧ zValue (zt x) 128 s.regs = 0xab#128 ∧
      Forms.Sve.Mask.anyActive (pValue (pg x) 16 s.regs) (width x) = true ∧
      address x.imm4.toInt (lanes x 128) (base x.rn s.regs) 0 = 4094#64 ∧
      cfgAt s 4094#64 = some c ∧
      okResult (translate c (memOf s) {fetch := false, read := false, write := true, aligned := true} 4094#64) =
        some (0x20ffe, none) ∧
      (∃ e, lookup inventory st1bBiKey = some e ∧ WordResult e q.word s) := by
  let x : Fields := ⟨0,0,0,0,0⟩
  let row : Pattern model := ⟨st1bBiKey,st1bBi⟩
  have mem : row ∈ patterns := by simp [row,patterns]
  have act : row.active 0xe400e000#32 (-1) := ⟨of_decide_eq_true rfl,by decide +kernel⟩
  let q : Query := ⟨0xe400e000#32,-1,row,mem,act⟩
  have sel : (decoder Empty).select q = some st1bBiKey := pattern_first masks_separated mem act
  let s := {CntbRegistry.start with regs := Ld1bRegistry.regsAt 1 4094 (-1) (some 0xab) CntbRegistry.start.regs}
  have h := CntbRegistry.ready
  have r : Ready st1bBi s := by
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
  have phase : CycleExecReady s :=
    (Ld1bRegistry.inv_setup (u := s) 1 4094 (-1) (some 0xab) rfl []).1.1.1
  have cfg : cfgAt s 4094#64 = some wCfg :=
    (Ld1bRegistry.cfg_setup (u := s) 1 4094 (-1) (some 0xab) rfl _).trans
      ((CntbRegistry.same_cfg _).trans ((cfgAt_sameVARange s1 4094#64 0#64 (by decide)).trans cfg_eq))
  refine ⟨q,x,s,wCfg,rfl,rfl,rfl,rfl,by change encode x = 0xe400e000#32; decide +kernel,sel,r,phase,enc,mt,?_,?_,?_,?_,?_,?_,?_,cfg,wrMapped,
    (sve_selected_word q st1bBi mem sel r).2⟩ <;> decide +kernel

end IsaWitness.Chip.GB10
