/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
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
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.Ordered.Defs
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
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.Exclusive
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
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.ReadyBtiStep.Defs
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
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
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
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Std.Leak.FlatCore
set_option autoImplicit false

public section

/-- A data translation that succeeds unaligned gives the same single success aligned (the alignment
    flag only adds the
Device alignment fault). -/
theorem okResult_aligned (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64)
    (r : Nat × Option LeafUpdate)
    (hf : acc.fetch = false)
        (h : okResult (translate c m { acc with aligned := false } va) = some r) :
    okResult (translate c m { acc with aligned := true } va) = some r := by
  unfold translate at h ⊢
  have hv : ∀ b, c.vaOutOfRange { acc with aligned := b } va = c.vaOutOfRange acc va := fun _ => rfl
  have ha : ∀ b d, c.attrs { acc with aligned := b } d = c.attrs acc d := fun _ _ => rfl
  simp only [hv, ha] at h ⊢
  split at h
  · simp [okResult] at h
  · rename_i hne
    rw [if_neg hne]
    generalize c.walkFrom m va 4 c.startLevel c.tableBase0 {} = W at h ⊢
    obtain ⟨rd, w⟩ := W
    cases w with
    | error e => obtain ⟨k, l⟩ := e; simp [okResult] at h
    | ok x =>
      obtain ⟨level, a, d, t⟩ := x
      by_cases hal : (c.attrs acc d.toNat).device = true
      · exfalso
        revert h
        simp only [hf, hal]
        cases (c.ha && !d.toNat.testBit 10) <;> cases (c.dbmWritable d.toNat && acc.write) <;> simp
            [okResult]
      · simp only [hf, hal] at h ⊢
        simpa using h

private theorem perms_w_r (c : Cfg) (t : TablePerms) (d : Nat) (h : (c.el0Perms t d).w = true) :
    (c.el0Perms t d).r = true := by
  unfold Cfg.el0Perms at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  simp only [h.1, h.2, beq_iff_eq, Bool.true_or, Bool.and_true, Bool.or_self, Bool.not_false]
  decide

/-- A successful EL0 data write translation gives a successful aligned read translation to the same
    PA. -/
theorem okResult_write_read (c : Cfg) (m : PhysMem) (va : BitVec 64) (a : Bool) (pa : Nat)
    (u : Option LeafUpdate)
    (h : okResult (translate c m { fetch := false, read := false, write := true, aligned := a } va)
        = some (pa, u)) :
    ∃ u', okResult
        (translate c m { fetch := false, read := true, write := false, aligned := true } va) =
      some (pa, u') := by
  have hv : c.vaOutOfRange { fetch := false, read := false, write := true, aligned := a } va =
      c.vaOutOfRange { fetch := false, read := true, write := false, aligned := true } va := by
    unfold Cfg.vaOutOfRange Cfg.addrTop; rfl
  unfold translate at h ⊢
  rw [hv] at h
  split at h
  · simp [okResult] at h
  · rename_i hne
    rw [if_neg hne]
    generalize c.walkFrom m va 4 c.startLevel c.tableBase0 {} = W at h ⊢
    obtain ⟨rd, w⟩ := W
    cases w with
    | error e => obtain ⟨k, l⟩ := e; simp [okResult] at h
    | ok x =>
      obtain ⟨level, a', d, t⟩ := x
      have hattr : c.attrs { fetch := false, read := false, write := true, aligned := a } d.toNat =
          c.attrs { fetch := false, read := true, write := false, aligned := true } d.toNat := rfl
      dsimp only at h ⊢
      rw [hattr] at h
      by_cases hw : (c.el0Perms t d.toNat).w = true
      · have hr := perms_w_r c t d.toNat hw
        by_cases hal :
            ((c.attrs { fetch := false, read := true, write := false, aligned := true }
                d.toNat).device &&
            !a) = true
        · exfalso
          revert h
          simp only [Bool.not_false, Bool.true_and, hal, ↓reduceIte]
          cases (c.ha && !d.toNat.testBit 10) <;> cases (c.dbmWritable d.toNat && true) <;> simp
              [okResult]
        · simp [hal, hw, hr, okResult] at h ⊢
          exact h.1
      · exfalso
        have hw' : (c.el0Perms t d.toNat).w = false := by simpa using hw
        revert h
        by_cases hal :
            ((c.attrs { fetch := false, read := true, write := false, aligned := true }
                d.toNat).device &&
            !a) = true
        · simp only [Bool.not_false, Bool.true_and, hal, ↓reduceIte]
          cases (c.ha && !d.toNat.testBit 10) <;> cases (c.dbmWritable d.toNat && true) <;> simp
              [okResult]
        · simp only [Bool.not_false, Bool.true_and, Bool.false_and, hal, hw', Bool.not_true,
                     Bool.not_false,
            Bool.and_true, Bool.or_true, Bool.false_or, ↓reduceIte]
          cases (c.ha && !d.toNat.testBit 10) <;> simp [okResult]

/-- A translation's leaf update is at a descriptor its walk reads. -/
theorem upd_addr_mem_reads (c : Cfg) (m : PhysMem) (acc : Access)
    (va : BitVec 64) {pa : Nat} {U : LeafUpdate}
    (h : okResult (translate c m acc va) = some (pa, some U)) : U.addr ∈
        (translate c m acc va).reads :=
      by
  obtain ⟨r, lv, d, t, hw⟩ := Mem.Store.okResult_update_leaf c m acc va h
  have hw2 : (c.walkFrom m va 4 c.startLevel c.tableBase0 ({} : TablePerms)).2 = .ok
      (lv, U.addr, d, t) := by
    rw [hw]
  have hl : U.addr ∈ (c.walkFrom m va 4 c.startLevel c.tableBase0 ({} : TablePerms)).1 :=
    (walkFrom_leaf_read c m va 4 c.startLevel c.tableBase0 {} lv U.addr d t hw2).1
  by_cases hc : (c.epd || c.vaOutOfRange acc va || c.e0pd) = true
  · rw [translate_noleaf c m acc va hc] at h
    simp [okResult] at h
  · rw [translate_reads c m acc va hc]
    exact hl

/-- Verbatim from `Arch.Memory.Internal.StoreLocal` (`Mem.Store.applyUpdate_get?_congr'`; not in the
    Arch interface). -/
private theorem applyUpdate_get?_congr' (ee : Bool) (a b : Std.ExtHashMap Nat (BitVec 8))
    (update : Option LeafUpdate) (pa : Nat) (agree : a[pa]? = b[pa]?) :
    (applyUpdate ee a update)[pa]? = (applyUpdate ee b update)[pa]? := by
  cases update with
  | none => exact agree
  | some u =>
    unfold applyUpdate
    generalize List.range 8 = l
    induction l generalizing a b with
    | nil => exact agree
    | cons i l ih =>
      simp only [List.foldl_cons]
      apply ih
      simp only [Std.ExtHashMap.getElem?_insert]
      split
      · rfl
      · exact agree

/-- The read plan's byte `i` is the user view of `va + i`. -/
theorem planByte_el0Read {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {C : Cfg}
    {plan : List (Nat × Option LeafUpdate)} (hplan : Mem.Store.readPlan s va n = some plan)
    (hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some C)
        (hfetch : (accessOf acc true).fetch = false)
    (hok : ArchExport.Mem.Store.PlanOk s va acc n plan)
    (hback : ∀ i < n,
     ((Mem.Store.planUpd C.ee plan s.mem (i + 1)).get? (plan.getD i (0, none)).1).isSome)
    (i : Nat) (hi : i < n) :
    el0ReadByte? s (va + BitVec.ofNat 64 i) =
      some (ArchExport.Mem.Store.planByte C.ee plan s.mem i) := by
  have hlen := Mem.Store.readPlan_length hplan
  -- each entry's translation, aligned
  have hent : ∀ j < n, okResult
      (translate C (memOf s) { fetch := false, read := true, write := false, aligned := true }
      (va + BitVec.ofNat 64 j)) = some (plan.getD j (0, none)) := by
    intro j hj
    have e := Mem.Store.readPlan_entry hplan hj
    unfold Mem.Store.readAt? at e
    rw [hcfg j hj] at e
    simp only [Option.bind_eq_bind, Option.bind_some] at e
    cases hal : Mem.Store.isAligned va n
    · rw [hal] at e
      exact okResult_aligned C (memOf s)
          { fetch := false, read := true, write := false, aligned := true } _ _ rfl e
    · rw [hal] at e
      exact e
  generalize hpe : plan.getD i (0, none) = e
  obtain ⟨pa, u⟩ := e
  have hmem : (pa, u) ∈ plan := by
    rw [← hpe]
    exact Mem.Store.readPlan_entry_mem (by omega)
  have hmmio := hok.1 _ hmem
  -- earlier updates never touch `pa`
  have hout : ∀ U ∈ plan.filterMap Prod.snd, ∀ k < 8, pa ≠ U.addr + k := by
    intro U hU k hk
    obtain ⟨p, hp, hpU⟩ := List.mem_filterMap.mp hU
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hj' : j < n := by omega
    have e := hent j hj'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at e
    have e' : okResult
        (translate C (memOf s) { fetch := false, read := true, write := false, aligned := true }
        (va + BitVec.ofNat 64 j)) = some (plan[j].1, some U) := by rw [e, ← hpU]
    have hr := upd_addr_mem_reads _ _ _ _ e'
    rw [Mem.Store.reads_acc_irrel C (memOf s) _ (accessOf acc true) _ (by rw [hfetch])] at hr
    exact fun heq => hok.2.2 j hj' C (hcfg j hj') U.addr hr k hk (pa, u) hmem heq
  have hupd : Mem.Store.planUpd C.ee plan s.mem (i + 1) = applyUpdate C.ee
      (Mem.Store.planUpd C.ee plan s.mem i) u :=
    by
    unfold Mem.Store.planUpd
    rw [List.take_succ, List.foldl_append]
    rw [List.getElem?_eq_getElem (by omega)]
    have : plan[i] = (pa, u) := by
      rw [← hpe, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp [this]
  have hget : (Mem.Store.planUpd C.ee plan s.mem (i + 1)).get? pa = (applyUpdate C.ee s.mem u).get?
      pa :=
    by
    rw [hupd]
    simp only [Std.ExtHashMap.get?_eq_getElem?]
    apply applyUpdate_get?_congr'
    have := Mem.Store.planUpd_outside_leaves C.ee plan i pa s.mem hout
    simpa only [Std.ExtHashMap.get?_eq_getElem?] using this
  have hb := hback i hi
  rw [hpe] at hb
  simp only at hb
  unfold el0ReadByte?
  rw [hcfg i hi]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [hent i hi, hpe]
  simp only [Option.bind_some, hmmio, need, Bool.not_false, ↓reduceIte]
  unfold ArchExport.Mem.Store.planByte
  rw [hpe]
  rw [hget] at hb
  obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp hb
  simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, hget, hb']
  rfl

end

end IsaWitness.Std.Leak.FlatCore
