/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ExclusiveMonitorNoME
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSysCore
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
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
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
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
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreCross
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreCross
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatCore
public import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatDefs
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ExclusiveMonitorNoME
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.ExclusiveMonitor
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.ExclusiveMonitor
import IsaWitness.ModelIface.Step.Kit.Memory.Internal.AccDesc
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleSysCore
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem
    IsaWitness.Std.Regime
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor

namespace IsaWitness.Std.Leak.FlatMon
set_option autoImplicit false

private theorem bind_ok {α β : Type} {x : SailM α} {k : α → SailM β} {s t : State} {b : β}
    (h : (x >>= k) s = .ok b t) : ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | ok a u => rw [EStateM.bind, ox] at h; exact ⟨a, u, rfl, h⟩
  | error e u => rw [EStateM.bind, ox] at h; cases h

public section

/-- An ok run of the monitor address check: the translation's one memory effect, then the
    continuation. -/
theorem addressCheck_ok {s : State} {va : BitVec 64} {n : Nat} {op : MemOp} {C : Cfg} {α : Type}
    {next : AddressDescriptor → SailM α} {v : α} {t : State}
    (scope : InScope s va (monitorAccess op s) C) (memory : MemPremises s)
    (security : SecurityEncodingValid s.regs) (bound : n ≤ 16)
    (h : addressCheck op va n next s = .ok v t) :
    ∃ ad u, ∃ alt ∈
        (translate C (memOf s) (accessOf (monitorAccess op s) (IsAligned__1 va n)) va).alts,
      u.regs = s.regs ∧ u.mem = applyUpdate C.ee s.mem alt.update ∧ next ad u = .ok v t := by
  let acc := monitorAccess op s
  have gpr : acc.acctype = .AccessType_GPR := rfl
  have noLs64 : acc.ls64 = false := rfl
  unfold addressCheck at h
  have mk := createAccDescExLDST_run op false false s scope.execEL0 scope.noA32 scope.aa64el0
      security scope.aarch64
  rw [bind_okS mk] at h
  let prepared := skipState (accSites s.regs) (bumpState 769 s)
  have frame : Frame s prepared := (Store.frame_bump 769 s).trans (frame_skip _ _)
  obtain ⟨fb, cut, hg, -, effect⟩ :=
    exclusiveAtomicAlignment_run (va := va) (n := n) scope.execEL0 scope.noA32
    scope.aa64el0 memory gpr rfl noLs64 rfl bound frame
  have atCut := frame.trans effect
  obtain ⟨fb', cut', hg', h⟩ := bind_ok h
  have e : (EStateM.Result.ok fb' cut' : EStateM.Result _ State Bool) = .ok fb cut :=
    hg'.symm.trans hg
  injection e with e1 e2
  subst e1 e2
  cases fb'
  · simp only [Bool.false_eq_true, ite_false] at h
    have atTranslation := inScope_same_regs_mem scope atCut.1 atCut.2.1
    obtain ⟨ad, u, ht, hk⟩ := bind_ok h
    have heq := translateEquiv cut' va (accExLDST0 op false false (adDraw s) s.regs)
        (IsAligned__1 va n) n C
      atTranslation
    dsimp only at heq
    rw [ht] at heq
    obtain ⟨alt, hmem, -, hregs, hm, -⟩ := heq
    have hmo : memOf cut' = memOf s := by unfold memOf; rw [atCut.2.1]
    rw [hmo] at hmem hregs
    refine ⟨ad, u, alt, hmem, ?_, by rw [hm, atCut.2.1], hk⟩
    unfold RegsAfter at hregs
    have gpr' : (accExLDST0 op false false (adDraw s) s.regs).acctype = .AccessType_GPR := rfl
    have hf : (accessOf (accExLDST0 op false false (adDraw s) s.regs) true).fetch = false := by
      unfold accessOf; rw [gpr']; rfl
    rw [if_neg (by rw [hf]; decide)] at hregs
    exact hregs.trans atCut.1
  · obtain ⟨f, u1, -, h1⟩ := bind_ok h
    obtain ⟨_, u2, h3, -⟩ := bind_ok h1
    exact (Leak.abort_noOk va f _ _ _ h3).elim

/-- Setting the monitor flag leaves every translation configuration unchanged. -/
theorem cfgAt_monitorSet (s : State) (y : BitVec 64) : cfgAt (monitorSetState s) y = cfgAt s y := by
  let fp : Footprint := [Loc.bBool .__ExclusiveMonitorSet]
  let g : Regs → Regs := fun r => Register.__ExclusiveMonitorSet.set true r
  have hfr : Footprint.Frames fp g := by
    intro r
    change (Loc.bBool .__ExclusiveMonitorSet).copy r (Register.__ExclusiveMonitorSet.set true r) = r
    cases r with
    | mk =>
      simp [Loc.copy, Register.__ExclusiveMonitorSet, Regs.ref_Bool]
      ext k
      by_cases hk : k = .__ExclusiveMonitorSet
      · subst hk; simp [RegMap.set]
      · simp [RegMap.set, hk]
  have disTr : ∀ k ∈ ArchFacts.translationControlLocs,
      UserView.LocAlg.overlap k (.bBool .__ExclusiveMonitorSet) = false := by
    decide +kernel
  exact ArchFacts.cfgAtControlLocal s (monitorSetState s) y (fun k hk =>
    UserView.LocAlg.agreeAt_symm (UserView.LocAlg.frames_unchanged hfr (fun l hl => by
      simp only [fp, List.mem_singleton] at hl; subst hl; exact disTr k hk) s.regs))

/-- The user-view frame of a monitor address check whose translation succeeds: its one leaf update
    sits in the
access's own walk, which `DescDisjoint` keeps off every EL0 data byte. -/
theorem monitor_frame {s s0 t : State} {op : MemOp} {va : BitVec 64} {n : Nat} {C : Cfg} {pa : Nat}
    {upd : Option LeafUpdate} {alt : Alt}
    (hs0 : s0.mem = s.mem) (hcf0 : ∀ y, cfgAt s0 y = cfgAt s y)
    (scope : InScope s0 va (monitorAccess op s0) C)
    (hok : okResult
     (translate C (memOf s0) (accessOf (monitorAccess op s0) (IsAligned__1 va n)) va) = some
         (pa, upd))
    (hlow : va.getLsbD 55 = false) (hdis : DescDisjoint s)
    (halt : alt ∈
     (translate C (memOf s0) (accessOf (monitorAccess op s0) (IsAligned__1 va n)) va).alts)
    (hregs : t.regs = s0.regs) (hmem : t.mem = applyUpdate C.ee s0.mem alt.update) :
    ∀ y : BitVec 64, y.getLsbD 55 = false → el0ReadByte? t y = el0ReadByte? s y := by
  have hmo : memOf s0 = memOf s := by unfold memOf; rw [hs0]
  rw [hmo] at hok halt
  have hcs : cfgAt s va = some C := by rw [← hcf0]; exact scope.cfg
  have hupd : alt.update = upd := by
    obtain ⟨_, _, _, halts⟩ := UserView.okResult_singleton _ pa upd hok
    rw [halts, List.mem_singleton] at halt
    rw [halt]
  intro y hy
  have hyC : cfgAt s y = some C := by
    rw [UserView.cfgAt_sameVARange s y va (by rw [hy, hlow])]; exact hcs
  have config : cfgAt t y = cfgAt s y := by
    rw [← hcf0 y]; exact Proof.cfgAt_regs_only s0 t y hregs
  have gpr' : (monitorAccess op s0).acctype = .AccessType_GPR := rfl
  have hf : (accessOf (monitorAccess op s0) (IsAligned__1 va n)).fetch = readAccess.fetch := by
    unfold accessOf; rw [gpr']; rfl
  have hupList : upd.toList = pus (fun _ => (pa, upd)) 1 := by cases upd <;> rfl
  refine (storeLocality'_holds s t (fun _ => False) upd.toList y C config ?_ ?_ hyC ?_ ?_).1
  · rw [hupList]
    exact valid_pus C (memOf s) _ va 1 _ (fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using hok) 1 (Nat.le_refl _)
  · intro a _
    rw [hmem, hupd, hs0]
    cases upd <;> rfl
  · intro _ _ _ _ h; exact h
  · intro pa' hpa'
    refine ⟨id, fun U hU k hk => ?_⟩
    have hU' : upd = some U := Option.mem_toList.mp hU
    subst hU'
    have hr := FlatCore.upd_addr_mem_reads _ _ _ _ hok
    rw [reads_acc_irrel C (memOf s) _ readAccess va hf] at hr
    exact hdis y va C pa' hcs hpa' U.addr hr k hk

/-- **A27, `SetExclusiveMonitors`.** Every lower-half user-view byte is unchanged. -/
theorem setExclusive_flat {s t : State} {va : BitVec 64} {sz : Int}
    (hR : MonReady (monitorSetState s) .MemOp_LOAD va sz) (hdis : DescDisjoint s)
    (hrun : AArch64_SetExclusiveMonitors va sz s = .ok () t) :
    ∀ y : BitVec 64, y.getLsbD 55 = false → el0ReadByte? t y = el0ReadByte? s y := by
  obtain ⟨C, n, pa, upd, rfl, bound, scope, memory, security, hok, hlow⟩ := hR
  rw [setExclusiveMonitors_run, setMonitor] at hrun
  have wrote : writeReg Register.__ExclusiveMonitorSet true s = .ok () (monitorSetState s) := rfl
  rw [bind_okS wrote] at hrun
  obtain ⟨ad, u, alt, halt, hr, hm, hk⟩ := addressCheck_ok scope memory security bound hrun
  have htu : t = u := by cases hk; rfl
  subst htu
  exact monitor_frame (s0 := monitorSetState s) rfl (cfgAt_monitorSet s) scope hok hlow hdis halt hr
      hm

/-- **A27, `ExclusiveMonitorsPass`.** Every lower-half user-view byte is unchanged. -/
theorem exclusivePass_flat {s t : State} {va : BitVec 64} {sz : Int} {b : Bool}
    (hR : MonReady s .MemOp_STORE va sz) (hdis : DescDisjoint s)
    (hrun : AArch64_ExclusiveMonitorsPass va sz s = .ok b t) :
    ∀ y : BitVec 64, y.getLsbD 55 = false → el0ReadByte? t y = el0ReadByte? s y := by
  obtain ⟨C, n, pa, upd, rfl, bound, scope, memory, security, hok, hlow⟩ := hR
  rw [exclusiveMonitorsPass_run, passMonitor] at hrun
  obtain ⟨ad, u, alt, halt, hr, hm, hk⟩ := addressCheck_ok scope memory security bound hrun
  have htu : t.regs = u.regs ∧ t.mem = u.mem := by
    cases hF : IsFault ad
    · simp only [hF, Bool.false_eq_true, ite_false] at hk
      have hk' : passAt ad u = .ok b t := hk
      rw [passAt_run] at hk'
      dsimp only at hk'
      split at hk' <;> (cases hk'; exact ⟨rfl, rfl⟩)
    · simp only [hF, ite_true] at hk
      obtain ⟨_, u1, h1, -⟩ := bind_ok hk
      exact (Leak.abort_noOk _ _ _ _ _ h1).elim
  exact monitor_frame rfl (fun _ => rfl) scope hok hlow hdis halt (htu.1.trans hr) (htu.2.trans hm)

end

end IsaWitness.Std.Leak.FlatMon
