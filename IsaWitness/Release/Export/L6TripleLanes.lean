/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6TripleContext
public import IsaWitness.Release.Export.L6LaneTripleStartScope
public import IsaWitness.Release.Export.L6SimdStructL5AP5
import IsaWitness.ModelIface.Step.Export.L6TriplePut
import IsaWitness.ModelIface.Arch.Export.L6EntryVlow
import IsaWitness.ModelIface.Step.Export.L6Svc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.L6EntryFlags
import IsaWitness.ModelIface.Step.Export.L6Bti
import IsaWitness.ModelIface.Step.Export.L6SyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Release.Export.L6Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.L6
open IsaWitness.Release.L6.L5A IsaWitness.Cycle.Proof.L6.L5D
open IsaWitness.Std.LdstKit IsaWitness.Std.SimdReg
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.L6.Triple
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

variable {s x : State} {a : AccessDescriptor} {va : BitVec 64}

def LowPage (x : State) (va : BitVec 64) : Prop :=
  ∃ c pa, cfgAt x va = some c ∧
    okResult (translate c (memOf x) Mem.Store.readAccess va) = some (pa, none) ∧
    (∀ i < 8, isMMIO (pa + i) = false ∧ x.mem.get? (pa + i) = some 0#8) ∧
    pa + 8 ≤ 2 ^ 56

def Layout (x : State) : Prop :=
  LowPage x 0xff0#64 ∧ LowPage x 0xff8#64 ∧
  ∃ c, cfgAt x 0x1000#64 = some c ∧
    ∀ a ∈ (translate c (memOf x) Mem.Store.readAccess 0x1000#64).alts,
      ∃ k l, a.outcome = .fault k l

structure Access (x : State) (a : AccessDescriptor) : Prop where
  ready : ExecW x x
  back : DataMemoryBacked x
  memory : MemPremises x
  data : DataLoadAcc a
  simd : a.acctype = .AccessType_ASIMD
  scope : ∀ va, ∃ c, InScope x va a c

theorem accessOfQuery (r : ExecInv x x) (b : DataMemoryBacked x) (m : MemPremises x)
    (d : DataLoadAcc a) (ty : a.acctype = .AccessType_ASIMD) (q : ReadQ x 8 a) :
    Access x a := by
  refine ⟨r.1,b,m,d,ty,?_⟩
  intro va
  have hi : ExecInvW ([] : Footprint) x x := ⟨r,rfl⟩
  have l : IsaWitness.Cycle.Proof.S3V2Top.Leaves := inferInstance
  have p := l.memReadPremise_of_readQ_any (va := va) b m hi q
  rcases p with ⟨c,h,_⟩ | ⟨c,h,_⟩ | ⟨c,h,_⟩ | ⟨c,h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨c,h,_⟩
  all_goals first | exact ⟨c,h⟩ | cases h

theorem Access.kind (h : Access x a) : accessOf a true = Mem.Store.readAccess := by
  unfold accessOf
  rw [h.simd,h.data.read,h.data.write]
  rfl

abbrev sz : StructureSize := ⟨true,.double⟩

private theorem clear (i : Fin 32) (hi lo : BitVec 64)
    (old : (projRegs s).vlow i = hi +++ lo) :
    structureElemPut sz 0 (readV i sz.bits s.regs) 0#64 = hi +++ 0#64 := by
  change structureElemPut sz 0 ((projRegs s).vlow i) 0#64 = _
  rw [old]
  exact IsaWitness.ModelIface.Step.Export.L6TriplePut.putZero hi lo

theorem one (h : Access x a) (e : AtLane x s) (page : LowPage x va)
    (addr : va = 0xff0#64 ∨ va = 0xff8#64) (i : Fin 32) (hi lo : BitVec 64)
    (old : (projRegs s).vlow i = hi +++ lo) :
    ∃ t, AtLane x t ∧
      (∀ j, (projRegs t).vlow j = if i = j then hi +++ 0#64 else (projRegs s).vlow j) ∧
      ∀ k, (loadStructureLane sz 0 i va a k).run s = k.run t := by
  obtain ⟨c,pa,cfg,map,ram,bound⟩ := page
  obtain ⟨d,sc⟩ := h.scope va
  cases sc.cfg.symm.trans cfg
  have mm : memOf s = memOf x := by unfold memOf; rw [e.mem]
  obtain ⟨u,run,ru,mu⟩ := readZero (e.scope sc) (e.memory h.ready h.memory) h.data
    (by rw [h.simd]; exact e.little h.ready h.back) addr
    (by rw [h.kind,mm]; exact map) (by rw [e.mem]; exact ram) bound
  obtain ⟨t,wr,mt,rt,v⟩ := writeLow i (hi +++ 0#64) u
  refine ⟨t,e.write ru mu mt rt,?_,?_⟩
  · intro j; rw [v]; simp only [projRegs,ru]
  intro k
  have put := clear i hi lo old
  have eq : (loadStructureLane sz 0 i va a k).run s =
      EStateM.bind (writeV i (fun _ => hi +++ 0#64)).run (fun _ => k.run) u := by
    simp only [loadStructureLane, Prog.run, Call.run, Mem.Call.run, sz,
      StructureLaneSize.bytes, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      run, IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts.thenProg_run, put]
    rfl
  rw [eq]
  simp only [EStateM.bind, wr]

end IsaWitness.Release.L6.Triple
