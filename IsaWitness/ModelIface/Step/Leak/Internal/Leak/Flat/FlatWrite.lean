/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatCore
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.LoadStore.Pair
public import IsaWitness.ModelIface.Arch.Interface.Defs.LoadStore.Pair.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadChunk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadSingleRaw
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemReadPair
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreCross
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadRead2
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MemReadCross
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MemReadPair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.ReadPlanCore
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreCross
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreOrd
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePairU
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.BigEndian.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Effects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.PairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Reads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Reads.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.WbDecode.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Writeback.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.RangeFold.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorHalves.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorLanes.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.RL
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.WKeep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.PlanLocality
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Std.Leak.FlatWrite
set_option autoImplicit false

/-- Entry `i` of a write plan is the write translation of `va + i`. -/
private theorem writeEntry {s : State} {va : BitVec 64} {n : Nat} {C : Cfg}
    {plan : List (Nat × Option LeafUpdate)} (hplan : Mem.Store.writePlan s va n = some plan)
    (hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some C) {i : Nat} (hi : i < n) :
    okResult (translate C (memOf s) { fetch := false, read := false, write := true, aligned := Mem.Store.isAligned va n }
      (va + BitVec.ofNat 64 i)) = some (plan.getD i (0, none)) := by
  unfold Mem.Store.writePlan at hplan
  have h := Mem.Store.mapM_some_getD _ (List.range n) plan (0, none) hplan i (by simpa using hi)
  simp only [List.getElem_range, Mem.Store.writeAt?, hcfg i hi, Option.bind_eq_bind,
             Option.bind_some] at h
  exact h

/-- The PA of entry `i` is the user view's PA of `va + i`. -/
private theorem entryPA {s : State} {va : BitVec 64} {n : Nat} {C : Cfg}
    {plan : List (Nat × Option LeafUpdate)} (hplan : Mem.Store.writePlan s va n = some plan)
    (hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some C) {i : Nat} (hi : i < n) :
    el0ReadPA? s (va + BitVec.ofNat 64 i) = some (plan.getD i (0, none)).1 := by
  obtain ⟨u', hu'⟩ := FlatCore.okResult_write_read C (memOf s) _ _ _ _ (writeEntry hplan hcfg hi)
  unfold el0ReadPA?
  rw [hcfg i hi]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [hu']
  rfl

/-- After the store fold, the key written by entry `k` alone (and no leaf update) holds its value.
    -/
private theorem storeFold_at (ee : Bool) (values : Nat → BitVec 8) :
    ∀ (plan : List (Nat × Option LeafUpdate)) (start : Nat) (m : Std.ExtHashMap Nat (BitVec 8))
        (key k : Nat),
      k < plan.length → plan[k]!.1 = key → (∀ j < plan.length, j ≠ k → plan[j]!.1 ≠ key) →
      (∀ p ∈ plan, ∀ U, p.2 = some U → ∀ i < 8, key ≠ U.addr + i) →
      ((plan.zipIdx start).foldl (fun base entry =>
        (applyUpdate ee base entry.1.2).insert entry.1.1
            (values entry.2)) m)[key]? = some (values (start + k))
  | [], _, _, _, _, hk, _, _, _ => by simp at hk
  | p :: ps, start, m, key, k, hk, hkey, hother, hupd => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    cases k with
    | zero =>
      simp only [List.getElem!_cons_zero] at hkey
      -- later entries neither write `key` nor update over it
      have hrest : ∀ (qs : List (Nat × Option LeafUpdate)) (st : Nat)
          (m' : Std.ExtHashMap Nat (BitVec 8)),
          (∀ q ∈ qs, q.1 ≠ key) → (∀ q ∈ qs, ∀ U, q.2 = some U → ∀ i < 8, key ≠ U.addr + i) →
          ((qs.zipIdx st).foldl (fun base entry =>
            (applyUpdate ee base entry.1.2).insert entry.1.1
                (values entry.2)) m')[key]? = m'[key]? := by
        intro qs
        induction qs with
        | nil => intro _ _ _ _; rfl
        | cons q qs ih =>
          intro st m' h1 h2
          simp only [List.zipIdx_cons, List.foldl_cons]
          rw [ih _ _ (fun r hr => h1 r (List.mem_cons_of_mem _ hr)) (fun r hr => h2 r (List.mem_cons_of_mem _ hr)),
            Std.ExtHashMap.getElem?_insert, if_neg (by simp [h1 q List.mem_cons_self])]
          cases hq : q.2 with
          | none => rfl
          | some U =>
            have := Mem.Store.fold_get?_out ee [U] m' key (fun U' hU' i hi => by
              simp only [List.mem_singleton] at hU'
              subst hU'
              exact h2 q List.mem_cons_self U' hq i hi)
            simpa using this
      rw [hrest ps (start + 1) _ (fun q hq => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
          have := hother (j + 1) (by simp; omega) (by omega)
          simpa [List.getElem!_cons_succ, hj] using this)
        (fun q hq => hupd q (List.mem_cons_of_mem _ hq)),
        Std.ExtHashMap.getElem?_insert, if_pos (by simp [hkey])]
      simp
    | succ k =>
      have := storeFold_at ee values ps (start + 1)
          ((applyUpdate ee m p.2).insert p.1 (values start)) key k
        (by simp at hk; omega) (by simpa using hkey)
        (fun j hj hjk => by simpa using hother (j + 1) (by simp; omega) (by omega))
        (fun q hq => hupd q (List.mem_cons_of_mem _ hq))
      rw [this]
      congr 2
      omega

theorem toNat_add_small (va : BitVec 64) (i : Nat) (h : va.toNat + i < 2 ^ 64) :
    (va + BitVec.ofNat 64 i).toNat = va.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt h]

public section

/-- **The write case.** A plan-ready store with unaliased bytes: the user view of `t` shows byte `i`
    of the stored
value at `va + i`, and every other lower-half user-view byte is unchanged. -/
theorem write_flat {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {pair hi : Bool}
    {w : BitVec (n * 8)} (hW : WriteReady s va acc n pair hi)
    (hinj : El0PAInjOn s (fun y => y.toNat ∈ (List.range n).map (va.toNat + ·)))
        (hdis : DescDisjoint s)
    (hrun : (Mem.Call.writePO va n acc pair hi w).run s = .ok () t ∨
      (hi = false ∧ (Mem.Call.writeP va n acc pair w).run s = .ok () t) ∨
      (pair = false ∧ hi = false ∧ (Mem.Call.write va n acc w).run s = .ok () t)) :
    (∀ i < n, el0ReadByte? t (va + BitVec.ofNat 64 i) =
      some ((w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8)) ∧
    (∀ y : BitVec 64, y.getLsbD 55 = false → (∀ x ∈ (List.range n).map (va.toNat + ·), y.toNat % 2
                                              ^ 56 ≠ x % 2 ^ 56) →
      el0ReadByte? t y = el0ReadByte? s y) := by
  obtain ⟨C, plan, I, A, M, size, pairSize, scope, planEq, planOk, little, ordered, hwrap, hlow⟩ :=
    hW
  obtain ⟨t', hPO, hP, hPl, -, -, config, mem, -⟩ :=
    Mem.Store.writeCallPlan_holds s va acc n pair hi w C plan I A M size pairSize scope planEq
        planOk little ordered
  have ht : t = t' := by
    rcases hrun with h | ⟨hh, h⟩ | ⟨hp, hh, h⟩
    · have := h.symm.trans hPO; cases this; rfl
    · have := h.symm.trans (hP hh); cases this; rfl
    · have := h.symm.trans (hPl hp hh); cases this; rfl
  subst ht
  have hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some C := fun i hi => (scope i hi).cfg
  have hlen : plan.length = n := by
    unfold Mem.Store.writePlan at planEq
    rw [Mem.Store.mapM_length _ _ _ planEq, List.length_range]
  have hget : ∀ j < n, plan.getD j (0, none) = plan[j]! := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hpa : ∀ j < n, el0ReadPA? s (va + BitVec.ofNat 64 j) = some plan[j]!.1 := fun j hj => by
    rw [← hget j hj]; exact entryPA planEq hcfg hj
  have hmemList : ∀ j < n, (va + BitVec.ofNat 64 j).toNat ∈ (List.range n).map (va.toNat + ·) :=
    fun j hj => by
    rw [toNat_add_small va j (by omega)]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  -- every plan entry is some entry `j`
  have hentry : ∀ p ∈ plan, ∃ j < n, p = plan[j]! := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    exact ⟨j, by omega, by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj,
                               Option.getD_some]⟩
  -- a leaf update of entry `j` is at a descriptor of `va + j`'s walk
  have hupdReads : ∀ j < n, ∀ U, plan[j]!.2 = some U →
      U.addr ∈ (translate C (memOf s) Mem.Store.readAccess (va + BitVec.ofNat 64 j)).reads := by
    intro j hj U hU
    have e := writeEntry planEq hcfg hj
    rw [hget j hj] at e
    have e' : okResult (translate C (memOf s)
        { fetch := false, read := false, write := true, aligned := Mem.Store.isAligned va n }
        (va + BitVec.ofNat 64 j)) = some (plan[j]!.1, some U) := by rw [e, ← hU]
    have hr := FlatCore.upd_addr_mem_reads _ _ _ _ e'
    rwa [Mem.Store.reads_acc_irrel C (memOf s)
      { fetch := false, read := false, write := true, aligned := Mem.Store.isAligned va n }
          Mem.Store.readAccess
      (va + BitVec.ofNat 64 j) rfl] at hr
  have hplanOk3 : ∀ j < n, ∀ a ∈
      (translate C (memOf s) Mem.Store.readAccess (va + BitVec.ofNat 64 j)).reads,
      ∀ k < 8, ∀ p ∈ plan, p.1 ≠ a + k := by
    intro j hj a ha k hk p hp
    have hf : (accessOf acc true).fetch = false := by
      unfold accessOf; rcases A.data with h | h <;> rw [h] <;> rfl
    rw [Mem.Store.reads_acc_irrel C (memOf s) Mem.Store.readAccess (accessOf acc true) _ hf.symm] at
        ha
    exact planOk.2.2 j hj C (hcfg j hj) a ha k hk p hp
  refine ⟨fun i hi => ?_, fun y hy hyn => ?_⟩
  · have hiC := hcfg i hi
    have hv := Mem.Store.writePlan_validUpdates planEq hcfg
    let us := plan.filterMap Prod.snd
    let values := fun i => (w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8
    have hkeyMem : plan[i]! ∈ plan := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem _
    -- (A) the stored byte
    have hA : t.mem[plan[i]!.1]? = some (values i) := by
      rw [mem]
      have := storeFold_at C.ee values plan 0 s.mem plan[i]!.1 i (by omega) rfl
        (fun j hj hji heq => hji (by
          have h1 := hinj (va + BitVec.ofNat 64 i) (hmemList i hi) (va + BitVec.ofNat 64 j) _
              (hpa i hi)
            (by rw [hpa j (by omega), heq])
          have h2 := h1
          rw [toNat_add_small va j (by omega), toNat_add_small va i (by omega)] at h2
          rcases size with rfl | rfl | rfl | rfl | rfl <;> omega))
        (fun p hp U hU k hk => by
          obtain ⟨j, hj, rfl⟩ := hentry p hp
          exact (hplanOk3 j hj U.addr (hupdReads j hj U hU) k hk _ hkeyMem))
      simpa using this
    -- (B) the translation at `t` is the one on the updated descriptors
    have hT : ∀ acc' : Access, acc'.fetch = false →
        translate C (memOf t) acc' (va + BitVec.ofNat 64 i) =
          translate C (Mem.Store.applyUs C.ee (memOf s) us) acc' (va + BitVec.ofNat 64 i) := by
      intro acc' hf
      apply readSetLocal
      intro a ha k hk
      rw [(Mem.Store.translate_after_updates C (memOf s) us hv acc' _).1,
        Mem.Store.reads_acc_irrel C _ acc' Mem.Store.readAccess _ hf] at ha
      have hmU : (fun a => (us.foldl (fun M u => applyUpdate C.ee M (some u)) s.mem).getD a 0) =
          Mem.Store.applyUs C.ee (memOf s) us := Mem.Store.memOf_fold C.ee us s.mem
      show Mem.Store.applyUs C.ee (memOf s) us (a + k) = t.mem.getD (a + k) 0
      rw [← hmU]
      show (us.foldl (fun M u => applyUpdate C.ee M (some u)) s.mem).getD (a + k) 0 = t.mem.getD
          (a + k) 0
      rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?]
      have := Mem.Store.storeFold_outside_data C.ee values plan (a + k) s.mem
        (fun p hp he => hplanOk3 i hi a ha k hk p hp he)
      simp only [Std.ExtHashMap.get?_eq_getElem?] at this
      rw [mem, this]
    have hRd := hT { fetch := false, read := true, write := false, aligned := true } rfl
    have hfst := (Mem.Store.translate_after_updates C (memOf s) us hv
      { fetch := false, read := true, write := false, aligned := true } (va + BitVec.ofNat 64 i)).2
    have hreadsT := (Mem.Store.translate_after_updates C (memOf s) us hv
      { fetch := false, read := true, write := false, aligned := true } (va + BitVec.ofNat 64 i)).1
    rw [← hRd] at hfst hreadsT
    have hpaS := hpa i hi
    unfold el0ReadPA? at hpaS
    rw [hiC] at hpaS
    simp only [Option.bind_eq_bind, Option.bind_some] at hpaS
    cases h1 : okResult
        (translate C (memOf s) { fetch := false, read := true, write := false, aligned := true }
        (va + BitVec.ofNat 64 i)) with
    | none => rw [h1] at hpaS; cases hpaS
    | some p1 =>
      obtain ⟨pa1, u1⟩ := p1
      rw [h1] at hpaS hfst
      simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hpaS
      subst hpaS
      cases h2 : okResult
          (translate C (memOf t) { fetch := false, read := true, write := false, aligned := true }
          (va + BitVec.ofNat 64 i)) with
      | none => rw [h2] at hfst; cases hfst
      | some p2 =>
        obtain ⟨pa2, u2⟩ := p2
        rw [h2] at hfst
        simp only [Option.map_some, Option.some.injEq] at hfst
        subst hfst
        unfold el0ReadByte?
        rw [config, hiC]
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [h2]
        simp only [Option.bind_some, planOk.1 _ hkeyMem, need, Bool.not_false, ↓reduceIte]
        -- the read's own leaf update avoids the stored byte
        have hU : (applyUpdate C.ee t.mem u2)[plan[i]!.1]? = t.mem[plan[i]!.1]? := by
          cases u2 with
          | none => rfl
          | some U =>
            have hr := FlatCore.upd_addr_mem_reads _ _ _ _ h2
            rw [hreadsT, Mem.Store.reads_acc_irrel C (memOf s)
              { fetch := false, read := true, write := false, aligned := true } Mem.Store.readAccess
                  _ rfl] at hr
            have := Mem.Store.fold_get?_out C.ee [U] t.mem plan[i]!.1 (fun U' hU' k hk => by
              simp only [List.mem_singleton] at hU'
              subst hU'
              exact hplanOk3 i hi U'.addr hr k hk _ hkeyMem)
            simpa using this
        simp only [Std.ExtHashMap.get?_eq_getElem?, hU, hA]
        rfl
  · have hyC : cfgAt s y = some C := by
      rw [UserView.cfgAt_sameVARange s y va (by rw [hy, hlow])]
      exact I.cfg
    refine (Mem.Store.storeFold_locality (fun i => (w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i)
                                          8) planEq hcfg
      (config y) hyC mem ?_ ?_).1
    · intro a ha k hk p hp hpe
      obtain ⟨j, hj, rfl⟩ := hentry p hp
      exact hdis (va + BitVec.ofNat 64 j) y C _ hyC (hpa j hj) a ha k hk hpe
    · intro pa hpaY
      refine ⟨fun p hp hpe => ?_, fun U hU k hk => ?_⟩
      · obtain ⟨j, hj, rfl⟩ := hentry p hp
        have := hinj (va + BitVec.ofNat 64 j) (hmemList j hj) y pa (by rw [hpa j hj, hpe]) hpaY
        exact hyn _ (hmemList j hj) this
      · obtain ⟨p, hp, hpU⟩ := List.mem_filterMap.mp hU
        obtain ⟨j, hj, rfl⟩ := hentry p hp
        exact hdis y (va + BitVec.ofNat 64 j) C pa (hcfg j hj) hpaY U.addr (hupdReads j hj U hpU) k
            hk

end

end IsaWitness.Std.Leak.FlatWrite
