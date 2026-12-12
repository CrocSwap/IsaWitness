/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMemoryFetchSat
public import IsaWitness.Chip.GB10.SveTopSafe
public import IsaWitness.Chip.GB10.SveTopBtt
import IsaWitness.Chip.GB10.Ld1bBrReady
import IsaWitness.Chip.GB10.CntbRegistryReady

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Chip
namespace IsaWitness.Chip.GB10.SveFetchExample
set_option autoImplicit false

public theorem ld1bBr_top_sat :
    let q := Ld1bBrRegistry.query
    (decoder Empty).select q = some ld1bBrKey ∧
    ∃ (s sF sX : State) (c : Translate.Cfg) (acc : AccessDescriptor) (drawn : __InstrEnc × BitVec 32),
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some q.word ∧
      ReachExec s sF sX drawn q.word ∧
      SimdLength.lengthAt sX.regs = 128 ∧
      Forms.Sve.Mask.anyActive (Forms.Sve.Bytes.pValue (Forms.Sve.Ld1bBr.pg Ld1bBrRegistry.fields)
        16 sX.regs) 8 = true ∧
      (∃ e, lookup inventory ld1bBrKey = some e ∧ WordResult e q.word sX) ∧
      ∀ (real : Type) [SailReal real],
        NoME (__TopLevel (real := real) ()) s ∧ AvoidsSErrorAt (__TopLevel (real := real) ()) s ∧
          KeepsBtt (__TopLevel (real := real) ()) s := by
  obtain ⟨sel,s,sF,sX,c,acc,drawn,H,mp,mt,view,reach,vl,active,word,_⟩ := ld1bBr_fetch_sat
  refine ⟨sel,s,sF,sX,c,acc,drawn,H,mp,mt,view,reach,vl,active,word,?_⟩
  intro real _
  obtain ⟨_,good,safe⟩ := gb10_sve_top_safe (real := real) H reach mp Ld1bBrRegistry.query rfl mt
  exact ⟨good,safe,gb10_sve_top_btt H reach mp Ld1bBrRegistry.query rfl mt⟩

end IsaWitness.Chip.GB10.SveFetchExample
