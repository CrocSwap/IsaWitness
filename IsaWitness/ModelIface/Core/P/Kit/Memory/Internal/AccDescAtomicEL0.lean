/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Defs.AccDescAtomicEL0
import IsaWitness.ModelIface.Core.P.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescEL0
import IsaWitness.ModelIface.Core.P.Model.ModelGenRun

@[expose] public section

/-!
# EL0 access descriptors for Ordered, LOR, RCpc, LSE Atomic, and Exclusive accesses

Reuses `IsaWitness.Std.Mem`'s `adDraw`, `accSites`, `securityStateAtEL_run'`, `genMpamCur_run`,
and `tmeFlag` from `AccDescEL0` to give exact program forms and run theorems for all five
non-plain-GPR builders:
* `CreateAccDescAcqRel`  (`LDAR*`, `STLR*`)
* `CreateAccDescLOR`     (`LDLAR*`, `STLLR*`)
* `CreateAccDescLDAcqPC` (`LDAPR*`)
* `CreateAccDescAtomicOp`(`CAS*`, `LDADD*`..`LDUMIN*`, `SWP*`)
* `CreateAccDescExLDST`  (`LDXR*`, `LDAXR*`, `STXR*`, `STLXR*`, `LDXP`, `LDAXP`, `STXP`, `STLXP`)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem

noncomputable section

theorem newAccDescGPR_run (s : State)
    (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs
        .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1) :
    NewAccDesc .AccessType_GPR s =
      .ok (newAccDescGPR0 (adDraw s) s.regs) (skipState (accSites s.regs) (bumpState 769 s)) := by
  let s1 := bumpState 769 s
  let t1 := skipState (security0Sites s.regs) s1
  have ht1 : t1.regs = s.regs := by simp [t1, s1, skipState_regs, bump_regs]
  unfold NewAccDesc
  simp only [bind_assoc]
  refine (bind_okS (occLabel_run 769 s)).trans ?_
  refine (bind_okS (adDraw_eq s)).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
  refine (bind_okS (securityStateAtEL_run' _ h0 s1 h32 hv)).trans ?_
  refine (bind_okS (genMpamCur_run s.regs t1 ht1 h0 h32 h64 hv hn)).trans ?_
  simp only [accSites, skipState_append, newAccDescGPR0, pure, EStateM.pure]; rfl

private theorem tmeExpr_run (t : State) (r : Regs) (ht : t.regs = r) :
    (do
      if ← HaveTME () then
        let w__1 ← readReg Register.TSTATE
        pure (w__1.depth >b 0)
      else pure false : SailM Bool) t = .ok (tmeFlag r) t := by
  refine (bind_okS (show HaveTME () t = .ok (featureAt r .FEAT_TME) t by
    rw [HaveTME, feature_run, ht])).trans ?_
  cases hT : featureAt r .FEAT_TME
  · simp [tmeFlag, hT, pure, EStateM.pure]
  · simp [tmeFlag, hT, bind, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure, ht]

theorem accDescProg_run (f : AccessDescriptor → Regs → AccessDescriptor) (k : AccessDescriptor →
    Prog) (s : State) :
    (accDescProg f k).run s =
      (k (f (adDraw s) s.regs)).run (skipState (accSites s.regs) (bumpState 769 s)) := by
  simp only [accDescProg, Prog.run_choose, Undef.run, ModelGen.run_AccessDescriptor, adDraw_eq,
      Prog.run_skip, Prog.run_peek,
    bump_regs, skipState_regs]

theorem createAccDescAcqRel_run (memop : MemOp) (tagchecked : Bool) (s : State)
    (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs
        .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1) :
    CreateAccDescAcqRel memop tagchecked s =
      .ok (accAcqRel0 memop tagchecked (adDraw s) s.regs) (skipState (accSites s.regs) (bumpState
          769 s)) := by
  unfold CreateAccDescAcqRel
  refine (bind_okS (newAccDescGPR_run s h0 h32 h64 hv hn)).trans ?_
  have ht : (skipState (accSites s.regs) (bumpState 769 s)).regs = s.regs := by
      simp [skipState_regs, bump_regs]
  refine (bind_okS (tmeExpr_run _ s.regs ht)).trans ?_
  rfl

theorem createAccDescLOR_run (memop : MemOp) (tagchecked : Bool) (s : State)
    (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs
        .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1) :
    CreateAccDescLOR memop tagchecked s =
      .ok (accLOR0 memop tagchecked (adDraw s) s.regs) (skipState (accSites s.regs) (bumpState 769
          s)) := by
  unfold CreateAccDescLOR
  refine (bind_okS (newAccDescGPR_run s h0 h32 h64 hv hn)).trans ?_
  have ht : (skipState (accSites s.regs) (bumpState 769 s)).regs = s.regs := by
      simp [skipState_regs, bump_regs]
  refine (bind_okS (tmeExpr_run _ s.regs ht)).trans ?_
  rfl

theorem createAccDescLDAcqPC_run (tagchecked : Bool) (s : State)
    (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs
        .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1) :
    CreateAccDescLDAcqPC tagchecked s =
      .ok (accLDAcqPC0 tagchecked (adDraw s) s.regs) (skipState (accSites s.regs) (bumpState 769 s))
          := by
  unfold CreateAccDescLDAcqPC
  refine (bind_okS (newAccDescGPR_run s h0 h32 h64 hv hn)).trans ?_
  have ht : (skipState (accSites s.regs) (bumpState 769 s)).regs = s.regs := by
      simp [skipState_regs, bump_regs]
  refine (bind_okS (tmeExpr_run _ s.regs ht)).trans ?_
  rfl

theorem createAccDescAtomicOp_run (modop : MemAtomicOp) (acquire release tagchecked : Bool) (s :
    State)
    (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs
        .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1) :
    CreateAccDescAtomicOp modop acquire release tagchecked s =
      .ok (accAtomicOp0 modop acquire release tagchecked (adDraw s) s.regs)
        (skipState (accSites s.regs) (bumpState 769 s)) := by
  unfold CreateAccDescAtomicOp
  refine (bind_okS (newAccDescGPR_run s h0 h32 h64 hv hn)).trans ?_
  have ht : (skipState (accSites s.regs) (bumpState 769 s)).regs = s.regs := by
      simp [skipState_regs, bump_regs]
  refine (bind_okS (tmeExpr_run _ s.regs ht)).trans ?_
  rfl

theorem createAccDescExLDST_run (memop : MemOp) (acqrel tagchecked : Bool) (s : State)
    (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs
        .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1) :
    CreateAccDescExLDST memop acqrel tagchecked s =
      .ok (accExLDST0 memop acqrel tagchecked (adDraw s) s.regs)
        (skipState (accSites s.regs) (bumpState 769 s)) := by
  unfold CreateAccDescExLDST
  refine (bind_okS (newAccDescGPR_run s h0 h32 h64 hv hn)).trans ?_
  have ht : (skipState (accSites s.regs) (bumpState 769 s)).regs = s.regs := by
      simp [skipState_regs, bump_regs]
  refine (bind_okS (tmeExpr_run _ s.regs ht)).trans ?_
  rfl


end
end IsaWitness.Std.Mem
