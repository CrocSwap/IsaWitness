/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprMemoryOutcome
public import IsaWitness.Chip.GB10.ScalarOffsetLiveness
import all IsaWitness.Chip.GB10.GprMemoryOutcome
import IsaWitness.Std.UserView.Decode.Forms.Internal.BtiNoME
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.GprStoreLiveness
import all IsaWitness.Chip.GB10.ReleaseReadBacking
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PlainMemoryOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
import IsaWitness.Std.Kit.LoadStore.WbDecode
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME

import all IsaWitness.Std.Forms.LoadStore.Unsigned.Ldrb
import all IsaWitness.Std.Forms.LoadStore.Unsigned.Ldrsb
import all IsaWitness.Std.Forms.LoadStore.Unsigned.Ldrsh
import all IsaWitness.Std.Forms.LoadStore.Unsigned.Ldrsw
import all IsaWitness.Std.Forms.LoadStore.Unsigned.Strb
import all IsaWitness.Std.Forms.LoadStore.Unsigned.Strh
import all IsaWitness.Std.Forms.LoadStore.Unscaled.Ldurb
import all IsaWitness.Std.Forms.LoadStore.Unscaled.Ldurh
import all IsaWitness.Std.Forms.LoadStore.Unscaled.Ldursh
import all IsaWitness.Std.Forms.LoadStore.Unscaled.Ldursw
import all IsaWitness.Std.Forms.LoadStore.Unscaled.Sturb
import all IsaWitness.Std.Forms.LoadStore.Unscaled.Sturh
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Exception
open IsaWitness.Std.MemStep
open IsaWitness.Chip

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

open Forms.LoadStore.LdrbImmU in
theorem gb10_ldrbImmU_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [4480, 4481, 4482] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 (x.Rn.toNat != 31) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by unfold dsz; first | decide | (split <;> decide)
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off ?_ extra
  refine gb10_memoryBti_outcome (sites := [4480, 4481, 4482]) x s ready phase latch matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_
  dsimp only
  intro guard
  have executed := exec_eq x (loadDecodeState form [4480, 4481, 4482] s) (memReady_decode form.seeIndex [4480, 4481, 4482] (memReady_of ready))
  rw [executed]
  simpa only [execSpec, loadUProg, loadProg, wbTail, Bool.false_eq_true, ite_false] using
    (gprLoadBody_outcome [4480, 4481, 4482] s 4463 4464 (x.Rn.toNat != 31) (dsz x) (regsz x) false x.Rn x.Rt
    (offset x) width phase latch matched (backing guard))

open Forms.LoadStore.LdrsbImmU in
theorem gb10_ldrsbImmU_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [4498, 4499, 4500] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 (x.Rn.toNat != 31) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by unfold dsz; first | decide | (split <;> decide)
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off ?_ extra
  refine gb10_memoryBti_outcome (sites := [4498, 4499, 4500]) x s ready phase latch matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_
  dsimp only
  intro guard
  have executed := exec_eq x (loadDecodeState form [4498, 4499, 4500] s) (memReady_decode form.seeIndex [4498, 4499, 4500] (memReady_of ready))
  rw [executed]
  simpa only [execSpec, loadUProg, loadProg, wbTail, Bool.false_eq_true, ite_false] using
    (gprLoadBody_outcome [4498, 4499, 4500] s 4463 4464 (x.Rn.toNat != 31) (dsz x) (regsz x) true x.Rn x.Rt
    (offset x) width phase latch matched (backing guard))

open Forms.LoadStore.LdrshImmU in
theorem gb10_ldrshImmU_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [4507, 4508, 4509] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 (x.Rn.toNat != 31) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by unfold dsz; first | decide | (split <;> decide)
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off ?_ extra
  refine gb10_memoryBti_outcome (sites := [4507, 4508, 4509]) x s ready phase latch matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_
  dsimp only
  intro guard
  have executed := exec_eq x (loadDecodeState form [4507, 4508, 4509] s) (memReady_decode form.seeIndex [4507, 4508, 4509] (memReady_of ready))
  rw [executed]
  simpa only [execSpec, loadUProg, loadProg, wbTail, Bool.false_eq_true, ite_false] using
    (gprLoadBody_outcome [4507, 4508, 4509] s 4463 4464 (x.Rn.toNat != 31) (dsz x) (regsz x) true x.Rn x.Rt
    (offset x) width phase latch matched (backing guard))

open Forms.LoadStore.LdrswImmU in
theorem gb10_ldrswImmU_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [4516, 4517, 4518] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4463 4464 (x.Rn.toNat != 31) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by unfold dsz; first | decide | (split <;> decide)
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off ?_ extra
  refine gb10_memoryBti_outcome (sites := [4516, 4517, 4518]) x s ready phase latch matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_
  dsimp only
  intro guard
  have executed := exec_eq x (loadDecodeState form [4516, 4517, 4518] s) (memReady_decode form.seeIndex [4516, 4517, 4518] (memReady_of ready))
  rw [executed]
  simpa only [execSpec, loadUProg, loadProg, wbTail, Bool.false_eq_true, ite_false] using
    (gprLoadBody_outcome [4516, 4517, 4518] s 4463 4464 (x.Rn.toNat != 31) (dsz x) (regsz x) true x.Rn x.Rt
    (offset x) width phase latch matched (backing guard))

open Forms.LoadStore.StrbImmU in
theorem gb10_strbImmU_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [4534, 4535, 4536] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprStoreReleaseScope before (va + offset x) (dbytes (dsz x))
          (storeAccess 4463 4464 (x.Rn.toNat != 31) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by unfold dsz; first | decide | (split <;> decide)
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off ?_ extra
  refine gb10_memoryBti_outcome (sites := [4534, 4535, 4536]) x s ready phase latch matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_
  dsimp only
  intro guard
  have executed := exec_eq x (loadDecodeState form [4534, 4535, 4536] s) (memReady_decode form.seeIndex [4534, 4535, 4536] (memReady_of ready))
  rw [executed]
  simpa only [execSpec, storeUProg, storeProg, storeDataProg, wbTail, Bool.false_eq_true, ite_false] using
    (gprStoreBody_outcome [4534, 4535, 4536] s 4463 4464 (x.Rn.toNat != 31) (dsz x) x.Rn x.Rt
    (offset x) width phase latch matched (backing guard))

open Forms.LoadStore.StrhImmU in
theorem gb10_strhImmU_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [4543, 4544, 4545] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4463 4464 cut) va before →
        GprStoreReleaseScope before (va + offset x) (dbytes (dsz x))
          (storeAccess 4463 4464 (x.Rn.toNat != 31) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by unfold dsz; first | decide | (split <;> decide)
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off ?_ extra
  refine gb10_memoryBti_outcome (sites := [4543, 4544, 4545]) x s ready phase latch matched
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_
  dsimp only
  intro guard
  have executed := exec_eq x (loadDecodeState form [4543, 4544, 4545] s) (memReady_decode form.seeIndex [4543, 4544, 4545] (memReady_of ready))
  rw [executed]
  simpa only [execSpec, storeUProg, storeProg, storeDataProg, wbTail, Bool.false_eq_true, ite_false] using
    (gprStoreBody_outcome [4543, 4544, 4545] s 4463 4464 (x.Rn.toNat != 31) (dsz x) x.Rn x.Rt
    (offset x) width phase latch matched (backing guard))

open Forms.LoadStore.Ldurb in
theorem gb10_ldurb_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [4619, 4620, 4621] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4614 4615 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4614 4615 (tc x) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by unfold dsz; first | decide | (split <;> decide)
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off ?_ extra
  let after := loadDecodeState form [4619, 4620, 4621] s
  let code := loadProg 4614 4615 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false false (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have config : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapLD,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag code.run code after feature config.nRW config.aa64el0 rfl).symm
  refine gb10_memoryBti_outcome (sites := [4619, 4620, 4621]) (body := fun _ => code.run) x s ready phase latch matched dispatch ?_
  dsimp only
  intro guard
  exact gprLoadBody_outcome [4619, 4620, 4621] s 4614 4615 (tc x) (dsz x) (regsz x) false x.Rn x.Rt
    (offset x) width phase latch matched (backing guard)

open Forms.LoadStore.Ldurh in
theorem gb10_ldurh_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [4622, 4623, 4624] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4614 4615 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4614 4615 (tc x) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by unfold dsz; first | decide | (split <;> decide)
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off ?_ extra
  let after := loadDecodeState form [4622, 4623, 4624] s
  let code := loadProg 4614 4615 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false false (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have config : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapLD,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag code.run code after feature config.nRW config.aa64el0 rfl).symm
  refine gb10_memoryBti_outcome (sites := [4622, 4623, 4624]) (body := fun _ => code.run) x s ready phase latch matched dispatch ?_
  dsimp only
  intro guard
  exact gprLoadBody_outcome [4622, 4623, 4624] s 4614 4615 (tc x) (dsz x) (regsz x) false x.Rn x.Rt
    (offset x) width phase latch matched (backing guard)

open Forms.LoadStore.Ldursh in
theorem gb10_ldursh_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [4628, 4629, 4630] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4614 4615 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4614 4615 (tc x) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by unfold dsz; first | decide | (split <;> decide)
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off ?_ extra
  let after := loadDecodeState form [4628, 4629, 4630] s
  let code := loadProg 4614 4615 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false false false (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have config : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapLD,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag code.run code after feature config.nRW config.aa64el0 rfl).symm
  refine gb10_memoryBti_outcome (sites := [4628, 4629, 4630]) (body := fun _ => code.run) x s ready phase latch matched dispatch ?_
  dsimp only
  intro guard
  exact gprLoadBody_outcome [4628, 4629, 4630] s 4614 4615 (tc x) (dsz x) (regsz x) true x.Rn x.Rt
    (offset x) width phase latch matched (backing guard)

open Forms.LoadStore.Ldursw in
theorem gb10_ldursw_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [4631, 4632, 4633] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4614 4615 cut) va before →
        GprReadReleaseBacking before (va + offset x) (dbytes (dsz x))
          (loadAccess 4614 4615 (tc x) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by unfold dsz; first | decide | (split <;> decide)
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off ?_ extra
  let after := loadDecodeState form [4631, 4632, 4633] s
  let code := loadProg 4614 4615 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false false false (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have config : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapLD,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag code.run code after feature config.nRW config.aa64el0 rfl).symm
  refine gb10_memoryBti_outcome (sites := [4631, 4632, 4633]) (body := fun _ => code.run) x s ready phase latch matched dispatch ?_
  dsimp only
  intro guard
  exact gprLoadBody_outcome [4631, 4632, 4633] s 4614 4615 (tc x) (dsz x) (regsz x) true x.Rn x.Rt
    (offset x) width phase latch matched (backing guard)

open Forms.LoadStore.Sturb in
theorem gb10_sturb_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [4640, 4641, 4642] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4614 4615 cut) va before →
        GprStoreReleaseScope before (va + offset x) (dbytes (dsz x))
          (storeAccess 4614 4615 (tc x) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by unfold dsz; first | decide | (split <;> decide)
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off ?_ extra
  let after := loadDecodeState form [4640, 4641, 4642] s
  let code := storeProg 4614 4615 (dsz x) x.Rn x.Rt (offset x) false false false false (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have config : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapST,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag code.run code after feature config.nRW config.aa64el0 rfl).symm
  refine gb10_memoryBti_outcome (sites := [4640, 4641, 4642]) (body := fun _ => code.run) x s ready phase latch matched dispatch ?_
  dsimp only
  intro guard
  exact gprStoreBody_outcome [4640, 4641, 4642] s 4614 4615 (tc x) (dsz x) x.Rn x.Rt
    (offset x) width phase latch matched (backing guard)

open Forms.LoadStore.Sturh in
theorem gb10_sturh_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (ready : UserReady form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := loadDecodeState form [4643, 4644, 4645] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ va before, SimdMemoryAddress x.Rn (loadBaseState 4614 4615 cut) va before →
        GprStoreReleaseScope before (va + offset x) (dbytes (dsz x))
          (storeAccess 4614 4615 (tc x) cut))
    (extra : ∀ t, (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () t → Extra t) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  have width : dbytes (dsz x) = 1 ∨ dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by unfold dsz; first | decide | (split <;> decide)
  have off := ((cycleExecReady_iff s).1 phase).1.off
  apply gb10_memoryDecode_selected (encode x) s off ?_ extra
  let after := loadDecodeState form [4643, 4644, 4645] s
  let code := storeProg 4614 4615 (dsz x) x.Rn x.Rt (offset x) false false false false (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have config : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapST,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag code.run code after feature config.nRW config.aa64el0 rfl).symm
  refine gb10_memoryBti_outcome (sites := [4643, 4644, 4645]) (body := fun _ => code.run) x s ready phase latch matched dispatch ?_
  dsimp only
  intro guard
  exact gprStoreBody_outcome [4643, 4644, 4645] s 4614 4615 (tc x) (dsz x) x.Rn x.Rt
    (offset x) width phase latch matched (backing guard)


end IsaWitness.Chip.GB10
end
