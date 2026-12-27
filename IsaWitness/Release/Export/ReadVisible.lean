/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Cycle.Export.UserReadMap
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.AsyncDescWrites
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.AsyncReadOutside
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.FlatStoreRanges
public import IsaWitness.Cycle.Export.UserTranslationFacts
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.AsyncScope
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccMemory
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccRegs
public import IsaWitness.ModelIface.Arch.Export.UserAsync
public import IsaWitness.ModelIface.Arch.Export.UserFetchDraw
public import IsaWitness.Release.Export.Proof.Translation.AsyncCode
public import IsaWitness.Cycle.Export.UserCallBacking
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.Release.Export.Proof.Entry.ResetRun

@[expose] public noncomputable section
open IsaWitness.Release.Export.Assumptions
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate IsaWitness.Std.Mem IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Translation IsaWitness.Release.Export.Proof.Translation IsaWitness.Std.Release IsaWitness.Std.Leak
open IsaWitness.Cycle.Proof.User.Entry IsaWitness.Release.Export.Proof.Entry

namespace IsaWitness.Memory.Translation
set_option autoImplicit false
variable {s t : State}

theorem read_frame (cfg : ∀ x, cfgAt t x = cfgAt s x) (mem : t.mem = s.mem) :
    (ReadDescDisjoint s → ReadDescDisjoint t) ∧
    ∀ P, ReadPAInjOn s P → ReadPAInjOn t P := by
  have same : memOf t = memOf s := by funext a; simp only [memOf, mem]
  have eq (x) : Translate.el0ReadPA? t x = Translate.el0ReadPA? s x := by
    unfold Translate.el0ReadPA?
    rw [cfg, same]
  constructor
  · intro dis x y c p hc hp a ha
    rw [cfg] at hc
    rw [eq] at hp
    rw [same] at ha
    exact dis x y c p hc hp a ha
  · intro P inj x hx y p px py
    rw [eq] at px py
    exact inj x hx y p px py

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  {ws : List (Nat × BitVec 8)}

section
variable [ft : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]

end

variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  {acc : AccessDescriptor} {c : Cfg} {canon inv : InventoryWitnesses}

end IsaWitness.Memory.Translation
