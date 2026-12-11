/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.RegisterOffsetNoME
public import IsaWitness.Chip.GB10.GprStoreLiveness

import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprStoreLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.RegisterOffsetNoME

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.Forms.AddSubExtend (extendSites kind)
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

open Forms.LoadStore.LdrReg in
/-- The GB10 register-offset load uses the actual ExtendReg result and routed exceptions. -/
theorem gb10_ldrReg_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4548, 4549, 4550] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4548, 4549, 4550] else []
  let execSites := sites ++ extendSites
  refine ldrReg_noME x s ready off ?_ ?_ (gb10_takenBtiEdge_of_matches sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact loadStackEntry_of_matches execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4548, 4549, 4550] s
    exact backedLoad_of_matches execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)

open Forms.LoadStore.LdrbReg in
/-- The GB10 register-offset load uses the actual ExtendReg result and routed exceptions. -/
theorem gb10_ldrbReg_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4551, 4552, 4553] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4551, 4552, 4553] else []
  let execSites := sites ++ extendSites
  refine ldrbReg_noME x s ready off ?_ ?_ (gb10_takenBtiEdge_of_matches sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact loadStackEntry_of_matches execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4551, 4552, 4553] s
    exact backedLoad_of_matches execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)

open Forms.LoadStore.LdrhReg in
/-- The GB10 register-offset load uses the actual ExtendReg result and routed exceptions. -/
theorem gb10_ldrhReg_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4554, 4555, 4556] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4554, 4555, 4556] else []
  let execSites := sites ++ extendSites
  refine ldrhReg_noME x s ready off ?_ ?_ (gb10_takenBtiEdge_of_matches sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact loadStackEntry_of_matches execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4554, 4555, 4556] s
    exact backedLoad_of_matches execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)

open Forms.LoadStore.LdrsbReg in
/-- The GB10 register-offset load uses the actual ExtendReg result and routed exceptions. -/
theorem gb10_ldrsbReg_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4557, 4558, 4559] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4557, 4558, 4559] else []
  let execSites := sites ++ extendSites
  refine ldrsbReg_noME x s ready off ?_ ?_ (gb10_takenBtiEdge_of_matches sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact loadStackEntry_of_matches execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4557, 4558, 4559] s
    exact backedLoad_of_matches execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)

open Forms.LoadStore.LdrshReg in
/-- The GB10 register-offset load uses the actual ExtendReg result and routed exceptions. -/
theorem gb10_ldrshReg_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4560, 4561, 4562] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4560, 4561, 4562] else []
  let execSites := sites ++ extendSites
  refine ldrshReg_noME x s ready off ?_ ?_ (gb10_takenBtiEdge_of_matches sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact loadStackEntry_of_matches execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4560, 4561, 4562] s
    exact backedLoad_of_matches execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)

open Forms.LoadStore.LdrswReg in
/-- The GB10 register-offset load uses the actual ExtendReg result and routed exceptions. -/
theorem gb10_ldrswReg_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4563, 4564, 4565] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprReadReleaseBacking atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (loadAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4563, 4564, 4565] else []
  let execSites := sites ++ extendSites
  refine ldrswReg_noME x s ready off ?_ ?_ (gb10_takenBtiEdge_of_matches sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact loadStackEntry_of_matches execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4563, 4564, 4565] s
    exact backedLoad_of_matches execSites s 4546 4547 true x.Rn (dbytes (dsz x))
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)

open Forms.LoadStore.StrReg in
/-- The GB10 register-offset store uses the actual ExtendReg result and routed exceptions. -/
theorem gb10_strReg_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4569, 4570, 4571] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (storeAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4569, 4570, 4571] else []
  let execSites := sites ++ extendSites
  refine strReg_noME x s ready off ?_ ?_ (gb10_takenBtiEdge_of_matches sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact loadStackEntry_of_matches execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4569, 4570, 4571] s
    exact backedStore_of_matches execSites s 4546 4547 true x.Rn x.Rt (dsz x)
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)

open Forms.LoadStore.StrbReg in
/-- The GB10 register-offset store uses the actual ExtendReg result and routed exceptions. -/
theorem gb10_strbReg_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4572, 4573, 4574] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (storeAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4572, 4573, 4574] else []
  let execSites := sites ++ extendSites
  refine strbReg_noME x s ready off ?_ ?_ (gb10_takenBtiEdge_of_matches sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact loadStackEntry_of_matches execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4572, 4573, 4574] s
    exact backedStore_of_matches execSites s 4546 4547 true x.Rn x.Rt (dsz x)
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)

open Forms.LoadStore.StrhReg in
/-- The GB10 register-offset store uses the actual ExtendReg result and routed exceptions. -/
theorem gb10_strhReg_noME {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (scope : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4575, 4576, 4577] s
      let decoded := regOffsetState cut
      let atBase := loadBaseState 4546 4547 decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        GprStoreReleaseScope atRead (base + regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (dbytes (dsz x)) (storeAccess 4546 4547 true decoded)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let sites := if x.opt.getLsbD 1 then [4575, 4576, 4577] else []
  let execSites := sites ++ extendSites
  refine strhReg_noME x s ready off ?_ ?_ (gb10_takenBtiEdge_of_matches sites s ready off encoding matched)
  · dsimp only
    intro _
    rw [regOffsetState_afterDecode]
    exact loadStackEntry_of_matches execSites s 4546 4547 x.Rn ready off encoding matched
  · dsimp only
    intro legal ordinary
    rw [regOffsetState_afterDecode]
    let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4575, 4576, 4577] s
    exact backedStore_of_matches execSites s 4546 4547 true x.Rn x.Rt (dsz x)
      (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
      (by unfold dbytes dsz; first | decide | split <;> decide) ready off encoding matched
      (by simpa only [regOffsetState_afterDecode] using scope legal ordinary)

end IsaWitness.Chip.GB10
end
