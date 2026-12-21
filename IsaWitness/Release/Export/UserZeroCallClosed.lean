/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.NoSveTraceEq
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.CacheQuietWalk
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroOperandPrefix
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroDispatch
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroPhysV3
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.CycleSysFrames.F03
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.WalkV3.Address
public import IsaWitness.Release.Export.UserDcZvaClosed
public import IsaWitness.Release.Export.UserDcScopeTransport
public import IsaWitness.Cycle.Export.S3Dc
public import IsaWitness.Cycle.Export.UserDcZvaGeneral
public import IsaWitness.ModelIface.Step.Export.UserDcZvaA
public import IsaWitness.ModelIface.Step.Export.UserDcZvaB

/-! # User D1197: Sail-closed `CacheQuietWalk`, `ZeroWalkTyped`, `ZeroMemTyped`, `ZeroCallTyped`
(Rows 155, 142, 162, 163) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Leak
open IsaWitness.Release.Export.UserDcZvaClosed
open IsaWitness.Release.Instruction.Cache
open IsaWitness.Cycle.Proof.S3V2.DcClosed

namespace IsaWitness.Release.Export.UserZeroCallClosed
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **D1197/D1200 `CacheQuietWalk` (Row 155)**: any DC or IC maintenance-by-VA translation
`AArch64_TranslateAddress va acc true size x = .ok ad u` under `DcScope` + `DataMemoryBacked`
and walk controls has `EventsPrefix x u`, `NoSveData x u`, and empty `dataVATraceV3`,
discharging logged-read inclusion directly from `cache_walk_regs_and_reads` (row 182). -/
theorem IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.CacheQuietWalk.cache_quiet_walk_closed
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    {x u : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {size : Int}
    {ad : AddressDescriptor}
    (hk : acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC)
    (scope : DcScope x va acc c)
    (ram : Cycle.DataMemoryBacked x)
    (htlb : Register.__tlb_enabled.get x.regs = false)
    (hrme : featureAt x.regs .FEAT_RME = false)
    (hreg : runVal (TranslationRegime EL0) x = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get x.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get x.regs) = 0#1)
    (tr : AArch64_TranslateAddress va acc true size x = .ok ad u) :
    EventsPrefix x u ∧ NoSveData x u ∧ dataVATraceV3 (eventDelta x u) = [] := by
  obtain ⟨_, hreads⟩ := cache_walk_regs_and_reads scope tr
  obtain ⟨pref, walk⟩ :=
    IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.WalkV3.Address.translateAddress_walkEventV3 va acc true size scope.el0 x u ad htlb hrme hreg hmde hhde tr
  exact IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.CacheQuietWalk.cache_quiet_walk hk ram scope.cfg pref walk hreads

/-- Non-GIC descriptor reads on any `DcScope` cache walk at an actual `ExecInvW` state. -/
theorem cache_no_gic
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    {W : Footprint} {sX s u m : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {size : Int} {ad : AddressDescriptor}
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (scope : DcScope s va acc c)
    (hr : u.regs = s.regs) (hm : u.mem = s.mem)
    (hrun : AArch64_TranslateAddress va acc true size u = .ok ad m) :
    ∀ e ∈ eventDelta u m, ∀ pa n v k tag, e = .memRead pa n v k tag →
      pa >>> 16 ≠ GIC_BASE.toNat := by
  have scU : DcScope u va acc c := dcScope_same_regs_mem scope hr hm
  obtain ⟨_, hreads⟩ := cache_walk_regs_and_reads scU hrun
  have hmo : memOf u = memOf s := by unfold memOf; rw [hm]
  have hLog : ∀ e ∈ eventDelta u m, ∀ pa n v k tag, e = .memRead pa n v k tag →
      pa ∈ (translate c (memOf s) (accessOf acc true) va).reads := by
    rintro _ he pa n v k tag rfl
    exact hmo ▸ hreads pa n v k tag he
  intro e he pa n v k tag hq
  exact (IsaWitness.Cycle.Proof.User.Cache.cache_walk_backed ram inv scope.cfg scope.kind hLog he hq
    0 (by decide)).2.1

/-- **D1174/D1197 `ZeroWalkTyped` (Row 142)**: actual `DcZeroDesc` + `GapCtx` + `ExecInvW`
discharge the entire `AArch64_DataMemZero` walk into V3-empty and SVE-free, with zero assumed
walk logs. -/
theorem zero_noDataV3_of_desc {canon : InventoryWitnesses}
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    [DcKit canon]
    {W : Footprint} {sX s t : State} {regval va : BitVec 64} {acc : AccessDescriptor} {size : Int}
    (gap : GapCtx canon W sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (desc : IsaWitness.Std.Cycle.Proof.DcVa.DcZeroDesc s.regs acc)
    (hrun : AArch64_DataMemZero regval va acc size s = .ok () t) :
    EventsPrefixZva s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t := by
  obtain ⟨c, scope, hk⟩ := dcZero_scope hF.reachExec_execInv gap inv va acc desc
  obtain ⟨tlb, rme, reg, mde, hde, mte, tme⟩ := zero_controls gap inv host
  have scB : DcScope (bumpState 1677 s) va acc c := dcScope_same_regs_mem scope rfl rfl
  obtain ⟨_, Fs⟩ := hTF.cfgAt_facts scope.cfg
  obtain ⟨_, FsB⟩ := hTF.cfgAt_facts scB.cfg
  have hcr : c.regime = .Regime_EL20 := Option.some.inj (Fs.regime.symm.trans reg)
  exact zeroLoop_noDataV3_closed hk scB mte tme tlb rme (hcr ▸ FsB.regime) mde hde hrun

private theorem bind_ok_zcc {α β : Type} {x : SailM α} {f : α → SailM β} {s t : State} {b : β}
    (h : (x >>= f) s = .ok b t) : ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  change EStateM.bind x f s = .ok b t at h
  cases ox : x s with
  | error _ _ => simp [EStateM.bind, ox] at h
  | ok a u => simp [EStateM.bind, ox] at h; exact ⟨a, u, rfl, h⟩

private theorem createAccDescDCZero_frame [IsaWitness.ModelIface.Step.StepFacts]
    {s s5 : State} {acc : AccessDescriptor}
    (htme : featureAt s.regs .FEAT_TME = false)
    (h : CreateAccDescDCZero false true s = .ok acc s5) :
    s5.regs = s.regs ∧ s5.mem = s.mem ∧ s5.events = s.events := by
  unfold CreateAccDescDCZero at h
  obtain ⟨a, u, hn, hrest⟩ := bind_ok_zcc h
  have hfr := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.CycleSysFrames.F03.sysFrame_newAccDesc .AccessType_DCZero s a u hn
  have hur : u.regs = s.regs := congrArg (fun p => p.1) hfr
  have hum : u.mem = s.mem := congrArg (fun p => p.2.1) hfr
  have hue : u.events = s.events := congrArg (fun p => p.2.2.1) hfr
  have hT : HaveTME () u = .ok false u := by
    unfold HaveTME
    rw [IsaWitness.Std.Exception.isFeatureImplemented_run, hur, htme]
  obtain ⟨b, u1, hT', hrest2⟩ := bind_ok_zcc hrest
  simp only [bind, EStateM.bind, hT, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure] at hT'
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj hT'
  simp only [Pure.pure, EStateM.pure] at hrest2
  obtain ⟨_, rfl⟩ := EStateM.Result.ok.inj hrest2
  exact ⟨hur, hum, hue⟩

/-- **D1174/D1197 `ZeroMemTyped` (Row 162)**: `AArch64_MemZero x .CacheType_Data` returning
`.ok () t` from any state `(regs, mem)`-equal to an actual `ExecInvW W sX s0` under `GapCtx`
has `EventsPrefixZva s t`, empty `dataVATraceV3`, and `NoSveDataZva s t`. -/
theorem memZero_typed {canon : InventoryWitnesses}
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    [DcKit canon]
    {W : Footprint} {sX s0 s t : State} {x : BitVec 64}
    (gap : GapCtx canon W sX) (inv : ExecInvW W sX s0)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (hr : s.regs = s0.regs) (hm : s.mem = s0.mem)
    (h : AArch64_MemZero x .CacheType_Data s = .ok () t) :
    EventsPrefixZva s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t := by
  obtain ⟨tlb, rme, reg, mde, hde, mte, tme⟩ := zero_controls gap inv host
  unfold AArch64_MemZero at h
  obtain ⟨dz, s1, o1, h1⟩ := bind_ok_zcc h
  simp only [readReg, PreSail.readReg] at o1
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj o1
  have hAssert : ∀ {b : Bool} {msg : String} {u0 u1 : State} {v : Unit},
      ArmFull.assert b msg u0 = .ok v u1 → u1 = u0 := by
    intro b msg u0 u1 v ha
    cases b with
    | false => cases ha
    | true => cases ha; rfl
  obtain ⟨_, s2, o2, h2⟩ := bind_ok_zcc h1
  rw [hAssert o2] at h2
  have hMte : HaveMTE2Ext () s = .ok false s := by
    rw [HaveMTE2Ext, IsaWitness.Std.Exception.isFeatureImplemented_run, hr, mte]
  obtain ⟨w1, s3, o3, h3⟩ := bind_ok_zcc h2
  rw [hMte] at o3
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj o3
  simp only [Bool.false_eq_true, ↓reduceIte] at h3
  obtain ⟨acc, s5, o5, h5⟩ := bind_ok_zcc h3
  have hnt : (BEq.beq CacheType.CacheType_Data CacheType.CacheType_Tag ||
      BEq.beq CacheType.CacheType_Data CacheType.CacheType_Data_Tag) = false := by decide
  have hd : (BEq.beq CacheType.CacheType_Data CacheType.CacheType_Data ||
      BEq.beq CacheType.CacheType_Data CacheType.CacheType_Data_Tag) = true := by decide
  simp only [hnt, hd, Bool.false_eq_true, ↓reduceIte] at h5
  obtain ⟨hr5, hm5, he5⟩ := createAccDescDCZero_frame (hr.symm ▸ tme) o5
  have desc : IsaWitness.Std.Cycle.Proof.DcVa.DcZeroDesc s0.regs acc := ⟨s, s5, hr, o5⟩
  let sz := Int.toNatChecked
    ((fun a b => a * b) 4 ((fun a b => a ^ b) 2
      (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get s.regs)).toNat))
  let va0 := Align_bits x (sz : Int)
  obtain ⟨c, scope0, hk⟩ := dcZero_scope hF.reachExec_execInv gap inv va0 acc desc
  have scB : DcScope (bumpState 1677 s5) va0 acc c :=
    dcScope_same_regs_mem scope0 (hr5.trans hr) (hm5.trans hm)
  obtain ⟨_, Fs0⟩ := hTF.cfgAt_facts scope0.cfg
  obtain ⟨_, FsB⟩ := hTF.cfgAt_facts scB.cfg
  have hcr : c.regime = .Regime_EL20 := Option.some.inj (Fs0.regime.symm.trans reg)
  have h5r := hr5.trans hr
  obtain ⟨hp, hdv, ns⟩ := zeroLoop_noDataV3_closed hk scB (h5r.symm ▸ mte) (h5r.symm ▸ tme)
    (h5r.symm ▸ tlb) (h5r.symm ▸ rme) (hcr ▸ FsB.regime) (h5r.symm ▸ mde) (h5r.symm ▸ hde) h5
  have hdel : eventDelta s t = eventDelta s5 t := by simp [eventDelta, he5]
  refine ⟨IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroPhysV3.eventsPrefixZva_trans (IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroPhysV3.eventsPrefixZva_of_eq he5) hp, hdel.symm ▸ hdv, ?_⟩
  intro e he; rw [hdel] at he; exact ns e he

/-- **D1174/D1197 `ZeroCallTyped` (Row 163)**: `(Call.userSys (.dcZva x)).run s = .ok () t`
under `GapCtx` + `ExecInvW` produces `EventsPrefixZva s t`, empty `dataVATraceV3`,
`NoSveDataZva s t`, and empty `runBytesV3` / `runBytes`. -/
theorem dcZva_typed {canon : InventoryWitnesses}
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    [DcKit canon]
    {W : Footprint} {sX s t : State} {x : BitVec 5}
    (gap : GapCtx canon W sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (h : (Call.userSys (.dcZva x)).run s = .ok () t) :
    EventsPrefixZva s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t ∧
      runBytesV3 s t = [] ∧ runBytes s t = [] := by
  obtain ⟨_, _, _, _, _, _, tme⟩ := zero_controls gap inv host
  have hc : AArch64_CheckSystemAccess 1#2 3#3 7#4 4#4 1#3 x 0#1 s = .ok () s :=
    IsaWitness.Std.SysTable.checkSystemAccess_off _ _ _ _ _ _ _ s tme
  change (AArch64_CheckSystemAccess 1#2 3#3 7#4 4#4 1#3 x 0#1 >>= fun _ =>
    execute_aarch64_instrs_system_sysops false 4 7 1 3 1 x.toNat) s = .ok () t at h
  obtain ⟨_, u0, hu0, hrest⟩ := bind_ok_zcc h
  rw [hc] at hu0
  obtain ⟨_, rfl⟩ := EStateM.Result.ok.inj hu0
  have hleaf : DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc s.regs.PSTATE.EL 1#2 3#3 7#4 1#3 4#4
      x.toNat s = .ok () t := by
    unfold execute_aarch64_instrs_system_sysops AArch64_SysInstr at hrest
    simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    obtain ⟨ps, s1, hps, h2⟩ := bind_ok_zcc hrest
    simp only [readReg, PreSail.readReg] at hps
    obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj hps
    change AArch64_AutoGen_SysOpsWrite s.regs.PSTATE.EL 1#2 3#3 7#4 1#3 4#4 x.toNat s =
      .ok () t at h2
    rw [IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroDispatch.zva_dispatch] at h2
    exact h2
  obtain ⟨u, v, hr, hm, he, _, hz⟩ :=
    IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroOperandPrefix.zeroOps_prefix _ _ _ _ _ _ x s t inv.1.1.1.1.user.el0 inv.1.1.1.1.user.noAArch32Above
      inv.1.1.1.1.user.aa64el0 hleaf
  obtain ⟨hp, hd, hn⟩ := memZero_typed gap inv host hr hm hz
  have hdel : eventDelta s t = eventDelta u t := by simp [eventDelta, he]
  have hv : dataVATraceV3 (eventDelta s t) = [] := hdel.symm ▸ hd
  have hns : NoSveDataZva s t := fun e he' => hn e (hdel ▸ he')
  have hns' : NoSveData s t := hns
  have hv2 : dataVATraceV2 (eventDelta s t) = [] := by
    have hlen := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.NoSveTraceEq.dataVATraceV3_length (eventDelta s t)
    rw [hv, List.length_nil] at hlen
    exact List.length_eq_zero_iff.mp (by omega)
  refine ⟨IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroPhysV3.eventsPrefixZva_trans (IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroPhysV3.eventsPrefixZva_of_eq he) hp, hv, hns, ?_, ?_⟩
  · unfold runBytesV3; rw [hv]; rfl
  · unfold runBytes; rw [hv2]; rfl

end IsaWitness.Release.Export.UserZeroCallClosed
