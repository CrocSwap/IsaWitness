/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.Internal.MemoryStoreTerminal
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic.AtomicVisible
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.S3WBMap
public import IsaWitness.Cycle.Export.UserTranslationFacts
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.WalkQuietBoth
public import IsaWitness.ModelIface.Step.Export.UserFaultConfig
public import IsaWitness.Release.Export.UserReadAlignProjection
public import IsaWitness.Release.Export.UserWalkReadLog

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
open IsaWitness.Release.Instruction.Atomic IsaWitness.Std.Release
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable [IsaWitness.ModelIface.Step.StepFacts]
  [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [sl : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
  [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [db : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]

omit db in
theorem fault_update_frame {s e t : State} (inv : TakenInv s e) (sep : ReadDescDisjoint s)
    {va : BitVec 64} {c : Cfg} (cfg : cfgAt s va = some c)
    {acc : Access} (data : acc.fetch = false) {a : Alt}
    (ha : a ∈ (translate c (memOf e) acc va).alts)
    (mem : t.mem = applyUpdate c.ee e.mem a.update)
    {q : BitVec 64} (same : cfgAt t q = cfgAt s q) {b : BitVec 8}
    (seen : el0ReadByte? t q = some b) :
    ∃ pa, el0ReadPA? s q = some pa ∧ e.mem.get? pa = some b ∧
      el0ReadByte? s q = s.mem.get? pa := by
  have final : TakenInv s { t with tags := s.tags } := by
    cases hu : a.update with
    | none =>
      rw [hu] at mem
      exact takenInv_congr' mem inv.1.symm inv
    | some u =>
      rw [hu] at mem
      exact takenInv_update_at' inv cfg ha hu inv.1.symm mem
  obtain ⟨pa, addr, value, old⟩ := visible_after_taken final sep same seen
  refine ⟨pa, addr, ?_, old⟩
  have away : OutsideLeafWrite a.update pa := by
    intro u hu i hi
    obtain ⟨_, rd, _⟩ := asf.walkUpdateIsFlags c (memOf e) acc va a u ha hu
    rw [(takenInv_translate' inv cfg acc).1, sl.reads_acc_irrel c (memOf s) acc readAccess va data]
      at rd
    exact Ne.symm (sep q va c pa cfg addr u.addr rd i hi)
  rw [mem] at value
  exact (asf.applyUpdate_get?_outside c.ee e.mem a.update pa away).symm.trans value

variable {W : Footprint} {sX s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c :
  Cfg}

end IsaWitness.Std.Leak
