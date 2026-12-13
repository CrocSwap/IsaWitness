/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.CatchSplit
public import IsaWitness.ModelIface.Arch.Exception.Feat
public import IsaWitness.ModelIface.Arch.Exception.Internal.Tail
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.NoUser

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The catch check after the vector branch, under `CatchQuiet` (`OSECCR_EL1[31:0] = 0`): no
architectural
exception, registers, memory and tags kept (`catch_quiet`). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option maxRecDepth 100000
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000

omit hMF in
/-- Registers, memory and tags (everything but the choice counters, cycle count and output). -/
def rmt (s : State) := (s.regs, s.mem, s.tags)

source_projection_frame catchPre_rmt : catchPre using rmt
source_no_user catchPre_noUser : catchPre

theorem zb32 (i : Nat) : (0#32 : BitVec 32)[i]! = false := by
  by_cases hi : i < 32
  · simp [getElem!_pos, hi]
  · simp [getElem!_neg, hi]

theorem upd_full32 (r y : BitVec 32) : Sail.BitVec.updateSubrange r 31 0 y = y := by
  ext i hi
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.getElem_or,
    BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft, hi]

/-- With no exception catch configured, the halting tail of the catch check does nothing but draw.
  -/
theorem catchRest_quiet (e : Bool) (ss : SecurityState) (w : Bool) (u : State)
    (hq : (u.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32) :
    ∃ v, catchRest e ss w u = .ok () v ∧ rmt v = rmt u := by
  cases w
  · exact ⟨u, rfl, rfl⟩
  · obtain ⟨b, hb⟩ := undef_pure Undef.bool trivial (nextLabel 704 u) (bumpState 704 u)
    simp only [Undef.run] at hb
    have hE : Sail.BitVec.updateSubrange (u.regs.bank_BitVec_32 ._EDECCR) 31 0
        (Sail.BitVec.slice (u.regs.bank_BitVec_64 .OSECCR_EL1) 0 32) = 0#32 := by
      simp only [Sail.BitVec.slice, upd_full32, hq]
    have hbr : (bumpState 704 u).regs = u.regs := rfl
    refine ⟨bumpState 704 u, ?_, rfl⟩
    rcases hf : featureAt u.regs .FEAT_Debugv8p2 <;>
    simp [catchRest, bind, EStateM.bind, occLabel_run, hb, isFeatureImplemented_run,
        HaveExtendedECDebugEvents,
      EDECCR_read, readReg, PreSail.readReg, pure, EStateM.pure, get, getThe, MonadStateOf.get,
          EStateM.get,
      hf, hE, hbr, Sail.BitVec.access]
    all_goals (repeat rw [zb32])
    all_goals (rw [if_neg (by revert e; decide)]; rfl)

/-- **Catch check under CatchQuiet.** With `OSECCR_EL1[31:0] = 0` at the state where the check runs,
the catch check
raises no architectural exception, and on success keeps registers, memory and tags. -/
theorem catch_quiet (u : State) (hq : (u.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32) :
    (∀ e t, CheckExceptionCatch true u ≠ .error (.User e) t) ∧
      ∀ t, CheckExceptionCatch true u = .ok () t → rmt t = rmt u := by
  rw [catch_split]
  simp only [bind, EStateM.bind]
  rcases hp : catchPre u with ⟨p, u1⟩ | ⟨err, u1⟩
  · have hr : rmt u1 = rmt u := by
      have := catchPre_rmt u
      rw [hp] at this
      exact this
    have hq1 : (u1.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32 := by
      have : u1.regs = u.regs := congrArg Prod.fst hr
      rw [this]; exact hq
    obtain ⟨v, hv, hvr⟩ := catchRest_quiet true p.1 p.2 u1 hq1
    show (∀ e t, catchRest true p.1 p.2 u1 ≠ .error (.User e) t) ∧ ∀ t, catchRest true p.1 p.2 u1 =
        .ok () t → rmt t = rmt u
    rw [hv]
    refine ⟨fun e t h => (nomatch h), fun t h => ?_⟩
    cases h
    exact hvr.trans hr
  · show (∀ e t, EStateM.Result.error err u1 ≠ (.error (.User e) t : EStateM.Result _ State Unit)) ∧
      ∀ t, (EStateM.Result.error err u1 : EStateM.Result _ State Unit) = .ok () t → rmt t = rmt u
    refine ⟨fun e t h => ?_, fun t h => (nomatch h)⟩
    cases h
    exact catchPre_noUser u e u1 hp

end IsaWitness.Std.Exception
