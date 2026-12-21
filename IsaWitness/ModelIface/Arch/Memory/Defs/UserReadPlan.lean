/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreStmt

@[expose] public noncomputable section
namespace IsaWitness.Std.Mem.Store
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
/-- Successful read plan with the full register frame. The published outer
contract uses only the data-memory, PSTATE, and configuration projections. -/
structure ReadPlanPost (s : State) {n : Nat} (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (value : BitVec (n * 8)) (t : State) : Prop where
  regs : t.regs = s.regs
  mem : t.mem = planUpd c.ee plan s.mem n
  bytes : ∀ i < n, value.extractLsb' (8 * i) 8 = planByte c.ee plan s.mem i
  choice : t.choiceState = s.choiceState
  cycles : t.cycleCount = s.cycleCount
  output : t.sailOutput = s.sailOutput

/-- Premises needed by either translated chunk of a planned load. -/
def ChunkReadReady (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg)
    (aligned : Bool) (count : Nat) : Prop :=
  ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
    ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < count, isMMIO (pa + i) = false) ∧
      pa + count ≤ 2 ^ 56 ∧ ∀ i < count, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome

/-- Two translated chunks, low before high, with the actual intermediate state. -/
def HalvesReadPost (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg)
    (aligned : Bool) (k : Nat) (value : BitVec ((k + k) * 8)) (t : State) : Prop :=
  ∃ low high : BitVec (k * 8), ∃ middle : State,
    value = Sail.BitVec.castWidth (high.append low) ∧
    ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee k low middle ∧
    ReadPost middle (translate c (memOf middle) (accessOf acc aligned)
      (va + BitVec.ofNat 64 k)) c.ee k high t


def ReadCallPlan : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (pair : Bool) (c : Cfg)
    (plan : List (Nat × Option LeafUpdate)),
    InScope s va acc c → DataLoadAcc acc → MemPremises s →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) → (pair = true → n = 8 ∨ n = 16) →
    (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c) →
    readPlan s va n = some plan → PlanOk s va acc n plan →
    (∀ i < n, ((planUpd c.ee plan s.mem (i + 1)).get? (plan.getD i (0, none)).1).isSome) →
    runVal (BigEndian acc.acctype) s = some false →
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va n = true) →
    ∃ v t, (IsaWitness.Std.Call.mem (Mem.Call.readP va n acc pair)).run s = .ok v t ∧
      (pair = false → (IsaWitness.Std.Call.mem (Mem.Call.read va n acc)).run s = .ok v t) ∧
      (∀ l : {l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false},
        CallFootprintFrames.memOutside t l = CallFootprintFrames.memOutside s l) ∧
      t.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt t x = cfgAt s x) ∧
      (∀ i < n, v.extractLsb' (8 * i) 8 = planByte c.ee plan s.mem i) ∧
      t.mem = planUpd c.ee plan s.mem n ∧
      t.choiceState = s.choiceState ∧ t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput


end IsaWitness.Std.Mem.Store
