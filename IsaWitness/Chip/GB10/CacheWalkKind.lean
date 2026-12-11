/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Translate.Internal.S1Walk
import all IsaWitness.Std.Arch.Translate.Internal.S1Walk
import all IsaWitness.Std.Arch.Translate.Internal.L2.S1Top

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime

namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option Elab.async false

private theorem runEq {α : Type} {p q : SailME α α} {s : State} (h : ExceptT.run p s = ExceptT.run q s) :
    SailME.run p s = SailME.run q s := by
  unfold SailME.run PreSail.PreSailME.run
  simp only [Bind.bind, EStateM.bind, h]

private theorem bindEq {α β ε : Type} {m : SailME ε α} {p q : α → SailME ε β} {s : State}
    (same : RunsE m s (fun v t => ExceptT.run (p v) t = ExceptT.run (q v) t) (fun _ _ => True)) :
    ExceptT.run (m >>= p) s = ExceptT.run (m >>= q) s := by
  obtain ⟨r, t, ran, h⟩ := same
  cases r with
  | ok v =>
    simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, EStateM.bind] at ran h ⊢
    rw [ran]
    exact h
  | error e =>
    simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, EStateM.bind] at ran ⊢
    rw [ran]

/-- With the TLB disabled and hardware access-flag updates enabled, changing
the initiating access kind leaves the actual stage-one walk unchanged. -/
theorem s1Walk_kind_of_ha {n : Nat} (f : FaultRecord) (wp : S1TTWParams) (va : BitVec 64)
    (regime : Regime) (acc : AccessDescriptor) (kind : AccessType) (s : State)
    (tlb : Register.__tlb_enabled.get s.regs = false) (ha : wp.ha = 1#1) :
    AArch64_S1Walk f wp va regime {acc with acctype := kind} n s =
      AArch64_S1Walk f wp va regime acc n s := by
  have read (top : Bool) (range : VARange) :
      CreateAccDescS1TTW top range {acc with acctype := kind} = CreateAccDescS1TTW top range acc := rfl
  have update :
      CreateAccDescTTEUpdate {acc with acctype := kind} = CreateAccDescTTEUpdate acc := rfl
  have noAf : (wp.ha == 0#1) = false := by rw [ha]; rfl
  unfold AArch64_S1Walk
  simp only [read, update, noAf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
  apply runEq
  refine bindEq (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ _ g1 =>
    RunsE.liftFrame (FrameOk.undefBool _) fun _ t2 g2 => ?_))
  refine bindEq (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ _ g3 =>
    RunsE.liftFrame (FrameOk.undefBool _) fun _ t4 g4 => ?_))
  refine bindEq (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ _ g5 =>
    RunsE.liftFrame (FrameOk.undefTLBC _) fun _ t6 g6 => ?_))
  refine bindEq (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ _ g7 =>
    RunsE.liftFrame (FrameOk.undefTLBR _) fun _ t8 g8 => ?_))
  have frame := g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans g8))))))
  have tlb8 : (readReg Register.__tlb_enabled : SailM Bool) t8 = .ok false t8 := by
    change EStateM.Result.ok (Register.__tlb_enabled.get t8.regs) t8 = _
    rw [frame.1, tlb]
  refine bindEq (RunsE.lift ⟨false, t8, tlb8, ?_⟩)
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]


open IsaWitness.Std.Translate

/-- The checked 64-bit table-walk engine applies to cache accesses with the
same backing contract once the TLB is off and hardware AF updates are enabled. -/
theorem backedCacheWalk (c : Cfg) (wp : S1TTWParams) (regime : Regime)
    (acc : AccessDescriptor) (va : BitVec 64) (s0 s : State)
    (env : WalkEnv c wp regime s0) (PR : Permissions → TablePerms → Prop)
    (preserves : ∀ p tp (d : BitVec 64) p', PR p tp → env.TP p d p' → PR p' (tp.add d.toNat))
    (entry : S1Env env acc va PR) (same : s.regs = s0.regs)
    (security : acc.ss = .SS_NonSecure) (ha : wp.ha = 1#1)
    (epd : c.epd = false) (level : c.startLevel ≤ 3)
    (f : FaultRecord) (initial : f.statuscode = .Fault_None)
    (backing : ∀ a ∈ (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1, DescPresent s a) :
    Runs (AArch64_S1Walk f wp va regime acc 64) s (fun r t => ∃ evs, FrameEv s t evs ∧
      ReadsLog (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1 evs ∧
      WalkOut env PR f (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).2 r) := by
  have off : Register.__tlb_enabled.get s.regs = false := by
    have ran := entry.tlbOff s same
    change EStateM.Result.ok (Register.__tlb_enabled.get s.regs) s = .ok false s at ran
    exact (EStateM.Result.ok.inj ran).1
  have ordinary : S1Env env {acc with acctype := .AccessType_GPR} va PR := by
    cases entry
    constructor <;> assumption
  have checked := s1walk_runs c wp regime _ va s0 s env PR preserves ordinary same security
    (by constructor <;> intro h <;> cases h)
    epd level f initial backing
  obtain ⟨value, t, ran, post⟩ := checked
  exact ⟨value, t, (s1Walk_kind_of_ha f wp va regime acc .AccessType_GPR s off ha).symm.trans ran, post⟩


end IsaWitness.Chip.GB10.CacheMaintenance
end
