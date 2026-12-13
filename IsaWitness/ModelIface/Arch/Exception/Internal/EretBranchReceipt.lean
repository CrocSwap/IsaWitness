/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretAfterPstate
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretAfterPstate
public import IsaWitness.ModelIface.Arch.Exception.Internal.PreEq
public import IsaWitness.ModelIface.Arch.Exception.Internal.PcFrames
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretTailFrames
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryRestore
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.RdFrames
public import IsaWitness.ModelIface.Arch.Exception.Internal.Trace
public import IsaWitness.ModelIface.Arch.Translate.Internal.Decode

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open ArmFull.Register ArmFull.BranchType
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.Regime IsaWitness.Std.UserView.LocAlg

namespace IsaWitness.Std.Exception.Iesb

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 1500000

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

omit hMF in
private def returnAddress (new_pc spsr : BitVec 64) (illegal_psr_state : Bool) : SailM (BitVec 64)
    := do
  let new_pc ← (( do
    if ((illegal_psr_state && ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access spsr 4)])) == 1#1))
        : Bool)
    then
      (do
        let unknownHigh ← (( do (__UNKNOWN_bits 32) ) : SailM (BitVec 32) )
        let new_pc := ((Sail.BitVec.updateSubrange new_pc 63 32 unknownHigh) : (BitVec 64))
        let unknownLow ← (( do (__UNKNOWN_bits 2) ) : SailM (BitVec 2) )
        let new_pc := ((Sail.BitVec.updateSubrange new_pc 1 0 unknownLow) : (BitVec 64))
        (pure (new_pc)))
    else
      (do
        let aarch32Target ← (( do (UsingAArch32 ()) ) : SailM Bool )
        if (aarch32Target : Bool)
        then
          (do
            let targetPstate ← (( do readReg PSTATE ) : SailM ProcState )
            let new_pc : (BitVec 64) :=
              if ((targetPstate.T == 1#1) : Bool)
              then (BitVec.update new_pc 0 (Bit 0#1))
              else (Sail.BitVec.updateSubrange new_pc 1 0 0b00#2)
            (pure (new_pc)))
        else
          (do
            let aarch64TargetPstate ← (( do readReg PSTATE ) : SailM ProcState )
            (AArch64_BranchAddr new_pc aarch64TargetPstate.EL))) ) : SailM (BitVec 64) )
  pure new_pc

omit hMF in
public def eretBranchAndCatch (new_pc : BitVec 64) (source_el : BitVec 2) : SailM Unit := do
  let hasBrbe ← (( do (HaveBRBExt ()) ) : SailM Bool )
  if (hasBrbe : Bool)
  then
    (do
      (BRBEExceptionReturn new_pc source_el))
  else (pure (()))
  let returningToAarch32 ← (( do (UsingAArch32 ()) ) : SailM Bool )
  if (returningToAarch32 : Bool)
  then
    (do
      let resetSme ← (( do
        if ((← do
             (HaveSME ())) : Bool)
        then
          (do
            let smePstate ← (( do readReg PSTATE ) : SailM ProcState )
            (pure (((smePstate.SM == 1#1) : Bool))))
        else (pure false) ) : SailM Bool )
      if (resetSme : Bool)
      then
        (do
          (ResetSVEState ()))
      else (pure (()))
      let branch_conditional : Bool := false
      (BranchTo (Sail.BitVec.extractLsb new_pc 31 0) BranchType_ERET branch_conditional))
  else
    (do
      (BranchToAddr new_pc BranchType_ERET))
  (CheckExceptionCatch false)

omit hMF in
public def eretSignalEvent (s : State) : State :=
  { s with regs := Register.EventRegister.set 1#1 s.regs }

private theorem usingAArch32_a64 (s : State) (a64 : haveAArch64 s.regs = true)
    (nrw : s.regs.PSTATE.nRW = 0#1) : UsingAArch32 () s = .ok false s := by
  cases feature : featureAt s.regs .FEAT_AA32EL0 <;>
    simp [UsingAArch32, HaveAArch32, isFeatureImplemented_run, haveAArch64_run,
      bind, EStateM.bind, PreSail.readReg_apply, nrw, a64, feature, ArmFull.assert, PreSail.assert,
          pure, EStateM.pure]

private theorem returnAddress_a64 (s : State) (pc spsr : BitVec 64) (illegal : Bool)
    (a64 : haveAArch64 s.regs = true) (nrw : s.regs.PSTATE.nRW = 0#1)
    (toA64 : spsr.getLsbD 4 = false) :
    returnAddress pc spsr illegal s = AArch64_BranchAddr pc s.regs.PSTATE.EL s := by
  have bit4 : BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access spsr 4]) = 0#1 := by
    rw [IsaWitness.Std.Translate.Proof.bit_access _ _ (by decide), toA64]
    rfl
  have width := usingAArch32_a64 s a64 nrw
  have b4 : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access spsr 4]) == 1#1) = false := by
    rw [bit4]
    rfl
  simp only [returnAddress, b4, Bool.and_false, Bool.false_eq_true, ite_false, bind, EStateM.bind,
    width, PreSail.readReg_apply]
  rfl

public theorem eretAfterPstate_address {spsr source : BitVec 64} {el : BitVec 2} {illegal : Bool}
    {s t : State} (a64 : haveAArch64 s.regs = true) (nrw : s.regs.PSTATE.nRW = 0#1)
    (toA64 : spsr.getLsbD 4 = false) (run : eretAfterPstate source spsr el illegal s = .ok () t) :
    ∃ (target : BitVec 64) (u : State),
      AArch64_BranchAddr source s.regs.PSTATE.EL (eretSignalEvent s) = .ok target u ∧
      rmte u = rmte (eretSignalEvent s) ∧
      eretBranchAndCatch target el u = .ok () t := by
  have event : SendEventLocal () s = .ok () (eretSignalEvent s) := rfl
  have cut : eretAfterPstate source spsr el illegal s =
      (returnAddress source spsr illegal >>= fun target => eretBranchAndCatch target el)
          (eretSignalEvent s) := by
    simp only [eretAfterPstate, returnAddress, eretBranchAndCatch, bind_assoc, pure_bind,
        ite_bind_eq]
    rw [bind_okS event]
  rw [cut] at run
  obtain ⟨target, u, address, tailRun⟩ := bind_ok run
  rw [returnAddress_a64 (eretSignalEvent s) source spsr illegal
    (show haveAArch64 (eretSignalEvent s).regs = true from a64)
    (show (eretSignalEvent s).regs.PSTATE.nRW = 0#1 from nrw) toA64] at address
  change AArch64_BranchAddr source s.regs.PSTATE.EL (eretSignalEvent s) = .ok target u at address
  have keep := branchAddr_rmte source s.regs.PSTATE.EL (eretSignalEvent s)
  rw [address] at keep
  exact ⟨target, u, address, keep, tailRun⟩

omit hMF in
private def branchAnnounced (s : State) : State :=
  { s with regs := Register.Branchtypetaken.set .BranchType_ERET s.regs }

private theorem branchToAddr64 {s t : State} (pc : BitVec 64)
    (a64 : haveAArch64 s.regs = true) (nrw : s.regs.PSTATE.nRW = 0#1)
    (run : BranchToAddr pc .BranchType_ERET s = .ok () t) :
    t.regs = Register.__BranchTaken.set true (Register._PC.set pc (branchAnnounced s).regs) ∧
    t.mem = s.mem ∧ t.tags = s.tags := by
  have hint : Hint_Branch .BranchType_ERET s = .ok () (branchAnnounced s) := rfl
  have width := usingAArch32_a64 (branchAnnounced s)
    (show haveAArch64 (branchAnnounced s).regs = true from a64)
    (show (branchAnnounced s).regs.PSTATE.nRW = 0#1 from nrw)
  have span : Sail.BitVec.extractLsb pc 63 0 = pc := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Sail.BitVec.extractLsb, hi]
  unfold BranchToAddr at run
  simp (config := { decide := true }) only [bind_assoc, Sail.BitVec.length, Nat.reduceBEq,
    Bool.false_eq_true, ite_false, ite_true, span] at run
  rw [bind_okS hint] at run
  simp only [bind, EStateM.bind, width, Bool.not_false,
    ArmFull.assert, PreSail.assert, ite_true, pure, EStateM.pure] at run
  change EStateM.Result.ok ()
    { branchAnnounced s with regs := Register.__BranchTaken.set true (Register._PC.set pc
        (branchAnnounced s).regs) } = .ok () t at run
  cases run
  exact ⟨rfl, rfl, rfl⟩

omit hMF in
private def branchInputs (r : Regs) := (r.PSTATE, r.FeatureImpl, r.bank_BitVec_64 .OSECCR_EL1)

omit hMF in
private def changesBranchInputs : Loc → Bool
  | .pstate _ | .nzcv | .field .FeatureImpl | .bBitVec_64 .OSECCR_EL1 => true
  | _ => false

private theorem copy_branchInputs (loc : Loc) (before after : Regs)
    (keep : changesBranchInputs loc = false) :
    branchInputs (loc.copy before after) = branchInputs after := by
  cases loc
  case pstate => cases keep
  case nzcv => cases keep
  case field f => cases f <;> first | rfl | cases keep
  case bBitVec_64 k =>
    by_cases different : k = .OSECCR_EL1
    · subst k
      cases keep
    · simp [branchInputs, Loc.copy, RegMap.set, Ne.symm different]
  all_goals rfl

private theorem restore_branchInputs (fp : Footprint) (before after : Regs)
    (keep : ∀ loc ∈ fp, changesBranchInputs loc = false) :
    branchInputs (fp.restore before after) = branchInputs after := by
  induction fp generalizing after with
  | nil => rfl
  | cons loc rest ih =>
      change branchInputs (Footprint.restore rest before (loc.copy before after)) = branchInputs
          after
      rw [ih _ (fun k hk => keep _ (List.mem_cons_of_mem _ hk)),
        copy_branchInputs _ _ _ (keep _ List.mem_cons_self)]

private theorem brbe_inputs (before after : Regs) :
    branchInputs (brbeFp.restore before after) = branchInputs after := by
  apply restore_branchInputs
  intro loc member
  have all : (brbeFp.all fun l => !changesBranchInputs l) = true := by decide
  have one := List.all_eq_true.mp all loc member
  cases h : changesBranchInputs loc <;> simp_all

omit hMF in
/-- The architectural return footprint includes the local event and the announced branch type. -/
public def eretObservedFootprint : Footprint :=
  eretFootprint (.bBool .__InstructionStep :: .field .Branchtypetaken ::
    .bBitVec_1 .EventRegister :: brbeFp)

private theorem observedDisjoint : eretObservedFootprint.Pairwise Disj := by
  unfold eretObservedFootprint Disj
  decide

source_projection_frame brbeReturn_memTags :
  (fun (pc : BitVec 64) (el : BitVec 2) => BRBEExceptionReturn pc el) using
    (fun (s : State) => (s.mem, s.tags))

omit hMF in
private def maybeReturnRecord (pc : BitVec 64) (el : BitVec 2) : SailM Unit := do
  if ← HaveBRBExt () then BRBEExceptionReturn pc el else pure ()

private theorem maybeRecord_frame {pc : BitVec 64} {el : BitVec 2} {s t : State}
    (run : maybeReturnRecord pc el s = .ok () t) :
    brbeFp.restore s.regs t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  have feature : HaveBRBExt () s = .ok (featureAt s.regs .FEAT_BRBE) s := feature_run _ _
  unfold maybeReturnRecord at run
  rw [bind_okS feature] at run
  cases enabled : featureAt s.regs .FEAT_BRBE
  · simp only [enabled, Bool.false_eq_true, ite_false] at run
    change EStateM.Result.ok () s = .ok () t at run
    cases run
    exact ⟨restore_self _ _, rfl, rfl⟩
  · simp only [enabled, ite_true] at run
    have regs := brbeReturn_frame pc el s
    have memtags := brbeReturn_memTags pc el s
    rw [run] at regs memtags
    exact ⟨restore_of_proj _ (by decide) _ _ _ regs, congrArg Prod.fst memtags, congrArg Prod.snd
        memtags⟩

private theorem branchWrites_restore (pc : BitVec 64) (r : Regs) :
    eretObservedFootprint.restore r
        (Register.__BranchTaken.set true (Register._PC.set pc (Register.Branchtypetaken.set
            .BranchType_ERET r))) = r := by
  have taken (u : Regs) :
      eretObservedFootprint.restore r (Register.__BranchTaken.set true u) =
          eretObservedFootprint.restore r u :=
    restore_copy_mem observedDisjoint (show Loc.field .«__BranchTaken» ∈ eretObservedFootprint by
      unfold eretObservedFootprint; decide) r { u with __BranchTaken := true } u
  have writePc (u : Regs) :
      eretObservedFootprint.restore r (Register._PC.set pc u) = eretObservedFootprint.restore r u :=
    restore_copy_mem observedDisjoint (show Loc.field ._PC ∈ eretObservedFootprint by
      unfold eretObservedFootprint; decide) r { u with _PC := pc } u
  have hint :
      eretObservedFootprint.restore r (Register.Branchtypetaken.set .BranchType_ERET r) =
        eretObservedFootprint.restore r r :=
    restore_copy_mem observedDisjoint (show Loc.field .Branchtypetaken ∈ eretObservedFootprint by
      unfold eretObservedFootprint; decide) r { r with Branchtypetaken := .BranchType_ERET } r
  rw [taken, writePc, hint, restore_self]

public theorem eretBranchAndCatch_frame {s t : State} (pc : BitVec 64) (el : BitVec 2)
    (a64 : haveAArch64 s.regs = true) (nrw : s.regs.PSTATE.nRW = 0#1) (quiet : CatchQuiet s)
    (run : eretBranchAndCatch pc el s = .ok () t) :
    t.regs._PC = pc ∧ t.regs.PSTATE = s.regs.PSTATE ∧ t.regs.Branchtypetaken = .BranchType_ERET ∧
      eretObservedFootprint.restore s.regs t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  have decompose : eretBranchAndCatch pc el = (do
      maybeReturnRecord pc el
      let returningToAarch32 ← UsingAArch32 ()
      if returningToAarch32 then
        let resetSme ← if ← HaveSME () then pure ((← readReg PSTATE).SM == 1#1) else pure false
        if resetSme then ResetSVEState ()
        BranchTo (Sail.BitVec.extractLsb pc 31 0) .BranchType_ERET false
      else BranchToAddr pc .BranchType_ERET
      CheckExceptionCatch false) := by
    simp only [eretBranchAndCatch, maybeReturnRecord, bind_assoc, ite_bind_eq, pure_bind]
  rw [decompose] at run
  obtain ⟨⟨⟩, u, recordRun, tailRun⟩ := bind_ok run
  obtain ⟨recordRegs, recordMem, recordTags⟩ := maybeRecord_frame recordRun
  have related := congrArg branchInputs recordRegs
  rw [brbe_inputs] at related
  have pstateU : u.regs.PSTATE = s.regs.PSTATE := congrArg Prod.fst related
  have featuresU : u.regs.FeatureImpl = s.regs.FeatureImpl := congrArg (fun q => q.2.1) related
  have osccrU : u.regs.bank_BitVec_64 .OSECCR_EL1 = s.regs.bank_BitVec_64 .OSECCR_EL1 :=
    congrArg (fun q => q.2.2) related
  have a64U : haveAArch64 u.regs = true := by
    unfold haveAArch64 featureAt at a64 ⊢
    rw [featuresU]
    exact a64
  have nrwU : u.regs.PSTATE.nRW = 0#1 := pstateU ▸ nrw
  rw [bind_okS (usingAArch32_a64 u a64U nrwU)] at tailRun
  simp only [Bool.false_eq_true, ite_false] at tailRun
  obtain ⟨⟨⟩, v, branchRun, catchRun⟩ := bind_ok tailRun
  obtain ⟨branchRegs, branchMem, branchTags⟩ := branchToAddr64 pc a64U nrwU branchRun
  have quietV : CatchQuiet v := by
    unfold CatchQuiet at quiet ⊢
    rw [branchRegs]
    change (u.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32
    rw [osccrU]
    exact quiet
  have catchFrame := catch_return_keeps quietV catchRun
  have catchRegs : t.regs = v.regs := congrArg Prod.fst catchFrame
  have catchMem : t.mem = v.mem := congrArg (fun q => q.2.1) catchFrame
  have catchTags : t.tags = v.tags := congrArg (fun q => q.2.2) catchFrame
  have frameRecord : eretObservedFootprint.restore s.regs u.regs = s.regs :=
    restore_mono brbeFp (by decide) _ (by unfold eretObservedFootprint; decide)
      observedDisjoint _ _ recordRegs
  have frameBranch : eretObservedFootprint.restore u.regs v.regs = u.regs := by
    rw [branchRegs]
    exact branchWrites_restore pc u.regs
  refine ⟨?_, ?_, ?_, ?_, catchMem.trans (branchMem.trans recordMem),
    catchTags.trans (branchTags.trans recordTags)⟩
  · rw [catchRegs, branchRegs]
    rfl
  · rw [catchRegs, branchRegs]
    exact pstateU
  · rw [catchRegs, branchRegs]
    rfl
  · rw [catchRegs]
    exact restore_trans observedDisjoint _ _ _ frameRecord frameBranch
end
end
end IsaWitness.Std.Exception.Iesb
