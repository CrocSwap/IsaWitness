/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.A64Tail
import IsaWitness.ModelIface.Arch.Exception.Defs.A64Tail
public import IsaWitness.ModelIface.Arch.Exception.Internal.Head5

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 footprint: AArch64 forms of `tail5`'s mode-dispatched setters. Under the facts `tail5` itself
establishes
(`PSTATE.EL = el`, `PSTATE.nRW = 0`), `SPSR_set` and `ELR_set__1` equal single-register writes
(`spsrAt_k`,
`ELR_ELk`), so `tail5 k` equals the branch-free `tail5At_k`, which `source_footprint_frame` can
frame without
seeing the unreachable AArch32 banked-SPSR branches. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception

set_option maxHeartbeats 8000000

theorem usingAArch32_val (u u' : State) (b : Bool) (h : UsingAArch32 () u = .ok b u') :
    b = (u.regs.PSTATE.nRW == 1#1) := by
  rcases h0 : featureAt u.regs .FEAT_AA32EL0 <;> rcases h1 : featureAt u.regs .FEAT_AA64EL0 <;>
    rcases h2 : featureAt u.regs .FEAT_AA64EL1 <;> rcases h3 : featureAt u.regs .FEAT_AA64EL2 <;>
    rcases h4 : featureAt u.regs .FEAT_AA64EL3 <;> rcases h5 : u.regs.PSTATE.nRW == 1#1 <;>
    simp [UsingAArch32, HaveAArch32, HaveAArch64, bind, EStateM.bind, readReg, PreSail.readReg,
        pure,
      EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get, ArmFull.assert, PreSail.assert,
      throw, throwThe, MonadExceptOf.throw, EStateM.throw, isFeatureImplemented_run, pstate_get,
      h0, h1, h2, h3, h4, h5] at h <;> simp_all

theorem usingAArch32_stateOf (u : State) :
    IsaWitness.Std.Kit.Core.ObservationFrame.stateOf (UsingAArch32 () u) = u := by
  rcases h0 : featureAt u.regs .FEAT_AA32EL0 <;> rcases h1 : featureAt u.regs .FEAT_AA64EL0 <;>
    rcases h2 : featureAt u.regs .FEAT_AA64EL1 <;> rcases h3 : featureAt u.regs .FEAT_AA64EL2 <;>
    rcases h4 : featureAt u.regs .FEAT_AA64EL3 <;> rcases h5 : u.regs.PSTATE.nRW == 1#1 <;>
    simp [UsingAArch32, HaveAArch32, HaveAArch64, bind, EStateM.bind, readReg, PreSail.readReg,
        pure,
      EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get, ArmFull.assert, PreSail.assert,
      throw, throwThe, MonadExceptOf.throw, EStateM.throw, isFeatureImplemented_run, pstate_get,
      IsaWitness.Std.Kit.Core.ObservationFrame.stateOf, h0, h1, h2, h3, h4, h5]

theorem spsr_set_at1 (v : BitVec 64) (s : State) (hel : s.regs.PSTATE.EL = 1#2)
    (hrw : s.regs.PSTATE.nRW = 0#1) : SPSR_set (N := 64) v s = spsrAt1 v s := by
  have hp : Register.PSTATE.get s.regs = s.regs.PSTATE := rfl
  unfold SPSR_set spsrAt1
  simp only [bind, EStateM.bind]
  rcases hu : UsingAArch32 () s with ⟨b, u⟩ | ⟨e, u⟩
  · have hus := usingAArch32_state s u b hu
    have hb := usingAArch32_val s u b hu
    subst hus
    simp [hrw] at hb
    subst hb
    simp [readReg, PreSail.readReg, writeReg, PreSail.writeReg, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
          ArmFull.assert,
      PreSail.assert, hp, hel, EL0, EL1, EL2, EL3, upd_full64, EStateM.bind, EStateM.get,
          EStateM.set,
      set, MonadStateOf.set, bind]
  · rfl

theorem elr_set_at1 (v : BitVec 64) (s : State) (hel : s.regs.PSTATE.EL = 1#2) :
    ELR_set__1 v s = writeReg Register.ELR_EL1 v s := by
  have hp : Register.PSTATE.get s.regs = s.regs.PSTATE := rfl
  simp [ELR_set__1, ELR_set, bind, EStateM.bind, readReg, PreSail.readReg, pure, EStateM.pure, get,
      getThe,
    MonadStateOf.get, EStateM.get, ArmFull.assert, PreSail.assert, hp, hel, EL0, EL1, EL2, EL3]

theorem tail5At1_split (ret spsr : BitVec 64) :
    tail5At1 ret spsr = (pst5At1 >>= fun _ => UsingAArch32 () >>= fun _ => wr5At1 ret spsr) := by
  simp only [tail5At1, pst5At1, spsrAt1, wr5At1, bind_assoc]

theorem tail5_at1 (ret spsr : BitVec 64) (s : State) : tail5 1#2 ret spsr s = tail5At1 ret spsr s :=
    by
  rw [tail5_eq]
  have e : tail5At1 ret spsr s = (spsrAt1 spsr >>= fun _ => writeReg Register.ELR_EL1 ret)
      { s with regs := Register.PSTATE.set { s.regs.PSTATE with EL := 1#2, nRW := 0#1, SP := 1#1 }
                 s.regs } := rfl
  rw [e]
  generalize hs' : ({ s with regs := Register.PSTATE.set
                               { s.regs.PSTATE with EL := 1#2, nRW := 0#1, SP := 1#1 } s.regs } :
                               State) = s'
  have h1 : s'.regs.PSTATE.EL = 1#2 := by subst hs'; rfl
  have h2 : s'.regs.PSTATE.nRW = 0#1 := by subst hs'; rfl
  show EStateM.bind (SPSR_set (N := 64) spsr) (fun _ => ELR_set__1 ret) s' =
    EStateM.bind (spsrAt1 spsr) (fun _ => writeReg Register.ELR_EL1 ret) s'
  simp only [EStateM.bind]
  rw [spsr_set_at1 spsr s' h1 h2]
  rcases hr : spsrAt1 spsr s' with ⟨_, u⟩ | ⟨e, u⟩
  · have hu : u.regs.PSTATE.EL = 1#2 := by
      unfold spsrAt1 at hr
      simp only [bind, EStateM.bind] at hr
      rcases hb : UsingAArch32 () s' with ⟨b, w⟩ | ⟨e, w⟩ <;> rw [hb] at hr
      · have := usingAArch32_state s' w b hb
        subst this
        simp [writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
            EStateM.modifyGet] at hr
        cases hr
        exact h1
      · cases hr
    exact elr_set_at1 ret u hu
  · rfl

theorem spsr_set_at2 (v : BitVec 64) (s : State) (hel : s.regs.PSTATE.EL = 2#2)
    (hrw : s.regs.PSTATE.nRW = 0#1) : SPSR_set (N := 64) v s = spsrAt2 v s := by
  have hp : Register.PSTATE.get s.regs = s.regs.PSTATE := rfl
  unfold SPSR_set spsrAt2
  simp only [bind, EStateM.bind]
  rcases hu : UsingAArch32 () s with ⟨b, u⟩ | ⟨e, u⟩
  · have hus := usingAArch32_state s u b hu
    have hb := usingAArch32_val s u b hu
    subst hus
    simp [hrw] at hb
    subst hb
    simp [readReg, PreSail.readReg, writeReg, PreSail.writeReg, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
          ArmFull.assert,
      PreSail.assert, hp, hel, EL0, EL1, EL2, EL3, upd_full64, EStateM.bind, EStateM.get,
          EStateM.set,
      set, MonadStateOf.set, bind]
  · rfl

theorem elr_set_at2 (v : BitVec 64) (s : State) (hel : s.regs.PSTATE.EL = 2#2) :
    ELR_set__1 v s = writeReg Register.ELR_EL2 v s := by
  have hp : Register.PSTATE.get s.regs = s.regs.PSTATE := rfl
  simp [ELR_set__1, ELR_set, bind, EStateM.bind, readReg, PreSail.readReg, pure, EStateM.pure, get,
      getThe,
    MonadStateOf.get, EStateM.get, ArmFull.assert, PreSail.assert, hp, hel, EL0, EL1, EL2, EL3]

theorem tail5At2_split (ret spsr : BitVec 64) :
    tail5At2 ret spsr = (pst5At2 >>= fun _ => UsingAArch32 () >>= fun _ => wr5At2 ret spsr) := by
  simp only [tail5At2, pst5At2, spsrAt2, wr5At2, bind_assoc]

theorem tail5_at2 (ret spsr : BitVec 64) (s : State) : tail5 2#2 ret spsr s = tail5At2 ret spsr s :=
    by
  rw [tail5_eq]
  have e : tail5At2 ret spsr s = (spsrAt2 spsr >>= fun _ => writeReg Register.ELR_EL2 ret)
      { s with regs := Register.PSTATE.set { s.regs.PSTATE with EL := 2#2, nRW := 0#1, SP := 1#1 }
                 s.regs } := rfl
  rw [e]
  generalize hs' : ({ s with regs := Register.PSTATE.set
                               { s.regs.PSTATE with EL := 2#2, nRW := 0#1, SP := 1#1 } s.regs } :
                               State) = s'
  have h1 : s'.regs.PSTATE.EL = 2#2 := by subst hs'; rfl
  have h2 : s'.regs.PSTATE.nRW = 0#1 := by subst hs'; rfl
  show EStateM.bind (SPSR_set (N := 64) spsr) (fun _ => ELR_set__1 ret) s' =
    EStateM.bind (spsrAt2 spsr) (fun _ => writeReg Register.ELR_EL2 ret) s'
  simp only [EStateM.bind]
  rw [spsr_set_at2 spsr s' h1 h2]
  rcases hr : spsrAt2 spsr s' with ⟨_, u⟩ | ⟨e, u⟩
  · have hu : u.regs.PSTATE.EL = 2#2 := by
      unfold spsrAt2 at hr
      simp only [bind, EStateM.bind] at hr
      rcases hb : UsingAArch32 () s' with ⟨b, w⟩ | ⟨e, w⟩ <;> rw [hb] at hr
      · have := usingAArch32_state s' w b hb
        subst this
        simp [writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
            EStateM.modifyGet] at hr
        cases hr
        exact h1
      · cases hr
    exact elr_set_at2 ret u hu
  · rfl

theorem spsr_set_at3 (v : BitVec 64) (s : State) (hel : s.regs.PSTATE.EL = 3#2)
    (hrw : s.regs.PSTATE.nRW = 0#1) : SPSR_set (N := 64) v s = spsrAt3 v s := by
  have hp : Register.PSTATE.get s.regs = s.regs.PSTATE := rfl
  unfold SPSR_set spsrAt3
  simp only [bind, EStateM.bind]
  rcases hu : UsingAArch32 () s with ⟨b, u⟩ | ⟨e, u⟩
  · have hus := usingAArch32_state s u b hu
    have hb := usingAArch32_val s u b hu
    subst hus
    simp [hrw] at hb
    subst hb
    simp [readReg, PreSail.readReg, writeReg, PreSail.writeReg, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
          ArmFull.assert,
      PreSail.assert, hp, hel, EL0, EL1, EL2, EL3, upd_full64, EStateM.bind, EStateM.get,
          EStateM.set,
      set, MonadStateOf.set, bind]
  · rfl

theorem elr_set_at3 (v : BitVec 64) (s : State) (hel : s.regs.PSTATE.EL = 3#2) :
    ELR_set__1 v s = writeReg Register.ELR_EL3 v s := by
  have hp : Register.PSTATE.get s.regs = s.regs.PSTATE := rfl
  simp [ELR_set__1, ELR_set, bind, EStateM.bind, readReg, PreSail.readReg, pure, EStateM.pure, get,
      getThe,
    MonadStateOf.get, EStateM.get, ArmFull.assert, PreSail.assert, hp, hel, EL0, EL1, EL2, EL3]

theorem tail5At3_split (ret spsr : BitVec 64) :
    tail5At3 ret spsr = (pst5At3 >>= fun _ => UsingAArch32 () >>= fun _ => wr5At3 ret spsr) := by
  simp only [tail5At3, pst5At3, spsrAt3, wr5At3, bind_assoc]

theorem tail5_at3 (ret spsr : BitVec 64) (s : State) : tail5 3#2 ret spsr s = tail5At3 ret spsr s :=
    by
  rw [tail5_eq]
  have e : tail5At3 ret spsr s = (spsrAt3 spsr >>= fun _ => writeReg Register.ELR_EL3 ret)
      { s with regs := Register.PSTATE.set { s.regs.PSTATE with EL := 3#2, nRW := 0#1, SP := 1#1 }
                 s.regs } := rfl
  rw [e]
  generalize hs' : ({ s with regs := Register.PSTATE.set
                               { s.regs.PSTATE with EL := 3#2, nRW := 0#1, SP := 1#1 } s.regs } :
                               State) = s'
  have h1 : s'.regs.PSTATE.EL = 3#2 := by subst hs'; rfl
  have h2 : s'.regs.PSTATE.nRW = 0#1 := by subst hs'; rfl
  show EStateM.bind (SPSR_set (N := 64) spsr) (fun _ => ELR_set__1 ret) s' =
    EStateM.bind (spsrAt3 spsr) (fun _ => writeReg Register.ELR_EL3 ret) s'
  simp only [EStateM.bind]
  rw [spsr_set_at3 spsr s' h1 h2]
  rcases hr : spsrAt3 spsr s' with ⟨_, u⟩ | ⟨e, u⟩
  · have hu : u.regs.PSTATE.EL = 3#2 := by
      unfold spsrAt3 at hr
      simp only [bind, EStateM.bind] at hr
      rcases hb : UsingAArch32 () s' with ⟨b, w⟩ | ⟨e, w⟩ <;> rw [hb] at hr
      · have := usingAArch32_state s' w b hb
        subst this
        simp [writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
            EStateM.modifyGet] at hr
        cases hr
        exact h1
      · cases hr
    exact elr_set_at3 ret u hu
  · rfl

end IsaWitness.Std.Exception
