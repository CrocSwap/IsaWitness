/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Trace.WalkV3.Scope.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.StxrFail.WalkEventX.Defs
public import IsaWitness.ModelIface.Step.Decode.Memory.ExclusiveMonitorNoMEDefs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TypedMemDefs
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ExclusiveMonitorNoME
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedMonitorTraceV3
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedMemDefs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.NoSveTraceEq
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.AbortNoOk
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.StxrFail.WalkEventX
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.StxrFail.Frames
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.StxrFail.Insn
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Base

/-!
# Monitor address check: no SME/DCZero/GCS write (Lane CO, O-StxrFail scoped route)

`monitorAddress_traceV3` (`UserMonitorWalk`) with the walk property strengthened from
`dataVATraceV3 = []` to `WalkEventX` (`WalkEventV3` and no SME/DCZero/GCS write). The walk
property comes from `translateAddress_walkEventX` (`StxrFail.WalkEventX`, an instance of the CT
lane's generic walk closure `translateAddress_walkEventP`).
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor
open IsaWitness.Std.Mem IsaWitness.Std.Exception
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]

/-- `walkEventsOfRegs` for `WalkEventX`. -/
theorem walkEventsXOfRegs {s u m : State} (ctrl : V3Scope.TScope s) (hr : u.regs = s.regs)
    {va : BitVec 64} {acc : AccessDescriptor} {aligned : Bool} {size : Int}
    {ad : AddressDescriptor} (el : acc.el = EL0)
    (run : AArch64_TranslateAddress va acc aligned size u = .ok ad m) :
    EventsPrefix u m ∧ ∀ e ∈ eventDelta u m, WalkEventX e := by
  have h : V3Scope.TScope u := by apply V3Scope.TScope.ofRegs ctrl <;> rw [hr]
  exact translateAddress_walkEventX va acc aligned size el u m ad
    h.1.1 h.1.2 h.2.1 h.2.2.1 h.2.2.2 run

theorem monitorAddress_walkX {s : State} {va : BitVec 64} {n : Nat} {op : MemOp} {C : Cfg}
    {α : Type} {next : AddressDescriptor → SailM α} {v : α} {t : State}
    (walkX : ∀ (u m : State) (ad : AddressDescriptor), u.regs = s.regs → u.mem = s.mem →
      AArch64_TranslateAddress va (StepInt.monitorAccess op s) (IsAligned__1 va n) n u = .ok ad m →
      ∀ e ∈ eventDelta u m, WalkEventX e)
    (scope : InScope s va (StepInt.monitorAccess op s) C) (memory : MemPremises s)
    (security : SecurityEncodingValid s.regs) (bound : n ≤ 16)
    (h : addressCheck op va n next s = .ok v t) :
    ∃ ad u, EventsPrefix s u ∧ (∀ e ∈ eventDelta s u, WalkEventX e) ∧ next ad u = .ok v t := by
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
    have e3 := walkX cut' u ad atCut.1 atCut.2.1 ht
    refine ⟨ad, u, (EventsPrefix.of_eq atCut.2.2.1).trans p, ?_, hk⟩
    unfold eventDelta at e3
    rw [atCut.2.2.1] at e3
    exact e3
  · obtain ⟨f, u1, -, h1⟩ := bind_ok_elim h
    obtain ⟨_, u2, h3, -⟩ := bind_ok_elim h1
    exact (Leak.abort_noOk va f _ _ _ h3).elim

end IsaWitness.Std.Leak.TypedMem
