/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TripleFamilyDefs
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Structure.LaneTripleStart
public import IsaWitness.Release.Export.Proof.Structure.LaneTripleCycle
public import IsaWitness.Release.Export.StructureTop
public import IsaWitness.Release.Export.TripleRun
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Lanes.LaneSplitReach
public import IsaWitness.Cycle.Export.UserReadMap
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import IsaWitness.Release.Export.Proof.ProjOfExec
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
import IsaWitness.ModelIface.Step.Export.UserSvcObserver
import IsaWitness.ModelIface.Arch.Export.S4
public import IsaWitness.Release.Export.LaneTripleStartScope
public import IsaWitness.Release.Export.UserSimdStructL5AP5
import IsaWitness.ModelIface.Step.Export.UserZScope
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.Release.Instruction.Lanes IsaWitness.Release.Export.Memory.Lanes IsaWitness.Cycle.Proof.User.Structure IsaWitness.Release.Export.Proof.Structure
open IsaWitness.Std.LdstKit IsaWitness.Std.SimdReg
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.Export.Memory.Triple
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Std.Cycle.Proof.S3V2
open IsaWitness.Forms.Impl.Forms.SimdStructure
open IsaWitness.Std.Exception.SvcDecode
variable {s f x t : State} {c : Cfg} {acc : AccessDescriptor}
    {dr : __InstrEnc × BitVec 32} {w : BitVec 32}

open IsaWitness.Release.Export.LaneTripleStartScope
open IsaWitness.Std.Kit.Closure.WKeep (W)

private theorem agree_control_Z (s : State) (z : Vector (BitVec 2048) 32) :
    Agree ArchFacts.translationControlLocs s.regs (W Register._Z z s).regs := by
  intro l hl
  have hz : ∀ i : Fin 32, Loc.z i ∉ ArchFacts.translationControlLocs := by decide
  have hv : ∀ i : Fin 32, Loc.vlow i ∉ ArchFacts.translationControlLocs := by decide
  have hne : ∀ i, l ≠ .z i ∧ l ≠ .vlow i := fun i =>
    ⟨fun eq => hz i (eq ▸ hl), fun eq => hv i (eq ▸ hl)⟩
  have hcopy : ∀ (l : Loc), (∀ i, l ≠ .z i ∧ l ≠ .vlow i) →
      l.copy s.regs (W Register._Z z s).regs = (W Register._Z z s).regs := by
    intro l' h'
    have eq := LocAlg.copy_self l' (W Register._Z z s).regs
    cases l' with
    | z i => exact ((h' i).1 rfl).elim
    | vlow i => exact ((h' i).2 rfl).elim
    | field f => cases f <;> exact eq
    | _ => exact eq
  exact hcopy l hne

private theorem cfgAt_Z (s : State) (z : Vector (BitVec 2048) 32) (va : BitVec 64) :
    cfgAt (W Register._Z z s) va = cfgAt s va :=
  IsaWitness.Export.C2.cfgAtControlLocal s (W Register._Z z s) va (agree_control_Z s z)

theorem Image.start (h : Image s c) (a b : BitVec 128) : Image (tripleStart s a b) c := by
  let z := (s.regs._Z.set 0 (BitVec.zeroExtend 2048 a)).set 1 (BitVec.zeroExtend 2048 b)
  have cfg : ∀ v, cfgAt (tripleStart s a b) v = cfgAt s v := cfgAt_Z s z
  exact ⟨h.base,h.data.same cfg rfl,h.fetch,h.bt,h.clear,
    h.simd.host,h.simd.el,h.simd.uses,h.simd.disabled,h.simd.trap,h.simd.stream⟩

end IsaWitness.Release.Export.Memory.Triple
