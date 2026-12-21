/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.Decode.Memory.ExclusiveMonitorNoMEDefs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TypedMemDefs
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ExclusiveMonitorNoME
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedMonitorTraceV3
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedMemDefs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.NoSveTraceEq
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.AbortNoOk

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor
open IsaWitness.Std.Mem IsaWitness.Std.Exception
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem monitorAddress_traceV3 {s : State} {va : BitVec 64} {n : Nat} {op : MemOp} {C : Cfg}
    {α : Type} {next : AddressDescriptor → SailM α} {v : α} {t : State}
    (walk3 : ∀ (u m : State) (ad : AddressDescriptor), u.regs = s.regs → u.mem = s.mem →
      AArch64_TranslateAddress va (StepInt.monitorAccess op s) (IsAligned__1 va n) n u = .ok ad m →
      dataVATraceV3 (eventDelta u m) = [])
    (scope : InScope s va (StepInt.monitorAccess op s) C) (memory : MemPremises s)
    (security : SecurityEncodingValid s.regs) (bound : n ≤ 16)
    (h : addressCheck op va n next s = .ok v t) :
    ∃ ad u, EventsPrefix s u ∧ dataVATraceV2 (eventDelta s u) = [] ∧ dataVATraceV3 (eventDelta s u)
      = [] ∧
      next ad u = .ok v t := by
  let acc := StepInt.monitorAccess op s
  have gpr : acc.acctype = .AccessType_GPR := rfl
  have noLs64 : acc.ls64 = false := rfl
  unfold addressCheck at h
  have mk := createAccDescExLDST_run op false false s scope.execEL0 scope.noA32 scope.aa64el0
    security scope.aarch64
  rw [bind_okS mk] at h
  let prepared := skipState (accSites s.regs) (bumpState 769 s)
  have frame : Frame s prepared := (Store.frame_bump 769 s).trans (frame_skip _ _)
  obtain ⟨fb, cut, hg, -, effect⟩ := exclusiveAtomicAlignment_run (va := va) (n := n) scope.execEL0
    scope.noA32
    scope.aa64el0 memory gpr rfl noLs64 rfl bound frame
  have atCut := frame.trans effect
  obtain ⟨fb', cut', hg', h⟩ := bind_ok_elim h
  have e : (EStateM.Result.ok fb' cut' : EStateM.Result _ State Bool) = .ok fb cut := hg'.symm.trans
    hg
  injection e with e1 e2
  subst e1 e2
  cases fb'
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨ad, u, ht, hk⟩ := bind_ok_elim h
    change AArch64_TranslateAddress va (StepInt.monitorAccess op s) (IsAligned__1 va n) (n : Int)
      cut' = .ok ad u at ht
    have hu := inScope_same_regs_mem scope atCut.1 atCut.2.1
    obtain ⟨ad', u', he, _, _, evs, _, walk, _⟩ :=
      translateAddress_with_fault_shape hu (IsAligned__1 va n) n
    rw [ht] at he
    cases he
    have p : EventsPrefix cut' u := by
      refine ⟨evs, ?_⟩
      have eq := walk.2.2.1
      unfold leafBase at eq
      split at eq <;> exact eq
    have e3 := walk3 cut' u ad atCut.1 atCut.2.1 ht
    have len := dataVATraceV3_length (eventDelta cut' u)
    rw [e3, List.length_nil] at len
    have e := List.length_eq_zero_iff.mp
      (show (dataVATraceV2 (eventDelta cut' u)).length = 0 by omega)
    refine ⟨ad, u, (EventsPrefix.of_eq atCut.2.2.1).trans p, ?_, ?_, hk⟩
    · unfold eventDelta at e
      rw [atCut.2.2.1] at e
      exact e
    · unfold eventDelta at e3
      rw [atCut.2.2.1] at e3
      exact e3
  · obtain ⟨f, u1, -, h1⟩ := bind_ok_elim h
    obtain ⟨_, u2, h3, -⟩ := bind_ok_elim h1
    exact (Leak.abort_noOk va f _ _ _ h3).elim

end IsaWitness.Std.Leak.TypedMem
