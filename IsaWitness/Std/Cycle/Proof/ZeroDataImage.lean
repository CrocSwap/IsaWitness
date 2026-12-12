/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1NonMem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallPure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysCore
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysFrames.F03
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkNoExplicit
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkTranslate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleTranslateAux
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Translate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Oracle
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Descriptor
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.MPAM
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Kit.SysTableCore
import IsaWitness.Std.Model.Closure.Core.Defs
import IsaWitness.Std.Kit.LoadStore.RegOffset
import IsaWitness.Std.Arch.Exception.Feat
import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame

public import IsaWitness.Std.Cycle.Proof.ZeroWalkTyped
public import IsaWitness.Std.Cycle.Proof.ZeroLoopImage
public import IsaWitness.Std.Cycle.Proof.DcVa.DcZvaFrame
import all IsaWitness.Std.Cycle.Proof.DcVa.Zva
import all IsaWitness.Std.Arch.Translate.Defs.L2.Loop
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1DcZva
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import IsaWitness.Std.Cycle.Proof.S3PacKeyed

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Cycle.Proof.DcVa
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 40000

/-- The real descriptor update and the zero block are distinct memory effects. -/
@[expose] public def ZeroBlockImage (s t : State) (x : BitVec 64) (acc : AccessDescriptor) : Prop :=
  let n := zvaSize s.regs
  let va := Align_bits x n
  ∃ c ad u up es, DcScope s va acc c ∧
    AArch64_TranslateAddress va acc true n (bumpState 1677 s) = .ok ad u ∧ IsFault ad = false ∧
    FrameUpd c.ee s u es up ∧ DcLog (translate c (memOf s) (accessOf acc true) va) es up ∧
    ZeroImage ad.paddress.address n u t

private theorem advanceZero {α β : Type} {x : SailM α} {k : α → SailM β} {s t u : State} {a : α} {b : β}
    (h : (x >>= k) s = .ok b t) (hx : x s = .ok a u) : k a u = .ok b t :=
  (bind_okS hx).symm.trans h

public theorem zeroData_image {W : Footprint} {sX s t : State} {x : BitVec 64} {acc : AccessDescriptor}
    (gap : GapCtx W sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (desc : DcZeroDesc s.regs acc)
    (h : AArch64_DataMemZero x (Align_bits x (zvaSize s.regs)) acc (zvaSize s.regs) s = .ok () t) :
    ZeroBlockImage s t x acc := by
  let z := bumpState 1677 s
  let n := zvaSize s.regs
  let va := Align_bits x n
  obtain ⟨_, _, _, _, _, mte, tme⟩ := zero_controls gap inv host
  obtain ⟨c, scope, _⟩ := dcZero_scope gap inv va acc desc
  have iz : ExecInvW W sX z := execInvW_same (s := s) rfl rfl rfl inv
  obtain ⟨ad, u, tr, _, up, es, _, fr, _, log, _⟩ :=
    translateAddress_cache_log (scope.same_regs_mem (t := z) rfl rfl) n
  have ok : IsFault ad = false := by
    have hm : HaveMTE2Ext () z = .ok false z := by rw [HaveMTE2Ext, feature_run, show z.regs = s.regs from rfl, mte]
    unfold AArch64_DataMemZero at h
    have h1 := advanceZero (u := z) h rfl
    have h2 := advanceZero (u := z) (a := false) h1 (by rw [bind_okS hm]; rfl)
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at h2
    have h3 := advanceZero (u := z) (a := false) h2 (by rw [bind_okS hm]; rfl)
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at h3
    have hc := advanceZero h3 tr
    split at hc
    · exfalso
      obtain ⟨_, _, o7, _⟩ := bind_ok_elim hc
      obtain ⟨_, _, _, hab⟩ := bind_ok_elim o7
      split at hab <;> exact abort_noOk _ _ _ _ _ hab
    · exact Bool.eq_false_iff.mpr (by assumption)
  have bytes := zvaStoreFrame_of_scope s1translate_cache gap (dcZero_scope gap) acc x z ad u iz desc tr ok
  have hr : u.regs = s.regs := fr.1
  obtain ⟨v, hv, img⟩ := zeroLoop_image (regval := x) mte (hr.symm ▸ tme) hr tr ok bytes
  rw [h] at hv
  cases hv
  exact ⟨c, ad, u, up, es, scope, tr, ok, fr, log, img⟩

end IsaWitness.Std.Leak

