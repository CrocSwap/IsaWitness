/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.Cycle.Interface.S3.CensusDefs
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public noncomputable section
/-! # IsaWitness.Cycle.Interface.Kit

NEW (SPRINT-90, D849/D821, cycle-design): the v10 Cycle Kit vocabulary (`ExecInvW`, `ExecW`, `WriteFpOK`,
`TakenInv`, `ThisInstrA64` and their deps), verbatim (v10 branch boss-restore/evidence), each in its v10
namespace. Moved here from `Step.Leak.Defs.LeakVocab` (which imports this module) so that Cycle Proof
modules and Step can share one copy (C2, C13). -/
set_option autoImplicit false

-- v10 IsaWitness/Std/Cycle/Proof/TakenMemStepsDefs.lean
namespace IsaWitness.Std.Cycle
open Sail ArmFull IsaWitness.Std
def OkWritePage (s : State) (a : Nat) : Prop :=
  ∃ (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access), Translate.cfgAt s va = some c ∧
    acc.write = true ∧ ∃ alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts,
      ∃ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp ∧ a / 4096 = pa / 4096
end IsaWitness.Std.Cycle

-- v10 IsaWitness/Std/Cycle/Proof/TakenMemStepsDefs.lean
namespace IsaWitness.Std.Cycle
open Sail ArmFull IsaWitness.Std
def DescStep (c : Translate.Cfg) (d d' : BitVec 64) : Prop :=
  Translate.FlagsOnly d d' ∧ (d.toNat.testBit 10 = true → d'.toNat.testBit 10 = true) ∧
  (c.ha = false → d'.toNat.testBit 10 = d.toNat.testBit 10) ∧
  (c.dbmWritable d.toNat = true ∨ d'.toNat.testBit 7 = d.toNat.testBit 7)
end IsaWitness.Std.Cycle

-- v10 IsaWitness/Std/Cycle/Proof/TakenMemStepsDefs.lean
namespace IsaWitness.Std.Cycle
open Sail ArmFull IsaWitness.Std
def TakenInv (s e : State) : Prop :=
  e.tags = s.tags ∧
  (∀ a : Nat, e.mem.get? a ≠ s.mem.get? a →
    OkWritePage s a ∨
    ∃ (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access), Translate.cfgAt s va = some c ∧
      ∃ d ∈ (Translate.translate c (Translate.memOf s) acc va).reads, d ≤ a ∧ a < d + 8) ∧
  (∀ (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access), Translate.cfgAt s va = some c →
    ∀ d ∈ (Translate.translate c (Translate.memOf s) acc va).reads,
      DescStep c (Translate.readDesc (Translate.memOf s) c.ee d) (Translate.readDesc
          (Translate.memOf e) c.ee d)) ∧
  (∀ a : Nat, (s.mem.get? a).isSome → (e.mem.get? a).isSome)
end IsaWitness.Std.Cycle

-- v10 IsaWitness/Std/UserView/Cycle/Internal/ThisInstrA64.lean
namespace IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def ThisInstrA64 (r : Regs) : Prop := r.«__ThisInstrEnc» = .__A64
end IsaWitness.Std.UserView

-- v10 IsaWitness/Std/Cycle/Kit/Frame/Defs/ExecFrame.lean
namespace IsaWitness.Std.Cycle.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView
def ExecFrame (r : ArmFull.Regs) : Prop := CycleSynchronousEntryConfig r ∧ ThisInstrA64 r
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness/Std/Cycle/Kit/Step/Defs/RunOK2.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def ExecW (sX u : State) : Prop :=
  CycleExecReady u ∧ ExecFrame u.regs ∧ KernelMaintainedCfg u.regs ∧ Register.ShouldAdvanceIT.get
      u.regs = false ∧
    (∀ va, Translate.cfgAt u va = Translate.cfgAt sX va) ∧ Cycle.TakenInv sX u
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness/Std/Cycle/Kit/Step/Defs/RunOK2.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def ExecInv (sX u : State) : Prop :=
  ExecW sX u ∧ Agree Exception.Iesb.entryReadLocs sX.regs u.regs
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness/Std/Cycle/Kit/Step/Defs/RunOK2.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.UserView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def ExecInvW (W : Footprint) (sX u : State) : Prop :=
  ExecInv sX u ∧ W.restore sX.regs u.regs = sX.regs
end IsaWitness.Std.Cycle.Proof

-- v10 IsaWitness/Std/Cycle/Kit/Receipt/Defs/ReadAbort.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.UserView.Decode
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
def WriteFpOK (W : Footprint) : Prop :=
  IsaWitness.Std.Cycle.Proof.S3CensusFpCore.WriteFpOKDedup W ∧ W.Pairwise Disj ∧ W.Nodup
end IsaWitness.Std.Cycle.Proof
