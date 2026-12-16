/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitStp
public import IsaWitness.Release.Export.KitStoreUMem

/-!
# `Release.Export.KitStpMem`: the store pair's memory effect (Doug D1999; kit L3)

`KitStp.stpOff_instr` / `stpPre_instr` with `KitMem.PlannedWritePost` of the one paired 16-byte
write (`KitStore.writePCall_post`: naturally aligned to 8, inside one 16-byte quantity, GPR,
non-ordered). No writeback overlap (`ovST = false`, reviewer-3 S5).
-/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.KitStp
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store
open IsaWitness.Forms.Impl IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.KitLdpPost
open IsaWitness.Release.Export.KitMem IsaWitness.Release.Export.KitStore
set_option autoImplicit false

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **L3 `stpOff_mem`**: `stpOff_instr` with the planned pair store's post (`writePCall_post`), from
a per-state `WriteReady` (pair), the write aligned to 8 inside one 16-byte quantity, the SP
check and `FEAT_LSE2` (reviewer-3 S4: the `.ok` obligation explicit at every reachable state). -/
theorem stpOff_mem
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Forms.LoadStore.StpOffset.form)
    (x : Forms.LoadStore.StpOffset.Fields) (hx : Forms.LoadStore.StpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpOffset.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs :=
        (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs →
        st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st
          (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpOffset.tc x) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
        isAligned (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true ∧
        inQuantity16 (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64))
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧
      PlannedWritePost st (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) (stpData x.Rt x.Rt2 st.regs) t1 ∧
      sMid.mem = t1.mem ∧
      sMid.regs = stpRegs x.Rn false (baseVal x.Rn
        (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex sExec.regs) +
          Forms.LoadStore.StpOffset.offset x) t1.regs ∧ EndOfInstructionPost sMid t ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  refine stpOff_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hov hpure _
    (fun s0 hr => ⟨(hready s0 hr).1, (hready s0 hr).2.1, (hready s0 hr).2.2.1,
      fun st D est mst => ?_⟩) endFp hend
  obtain ⟨hW, hal2, hq⟩ := (hready s0 hr).2.2.2 st D est mst
  obtain ⟨t', hrun, hpost⟩ := writePCall_post hW rfl rfl hal2 hq _
  refine ⟨t', ?_, hpost⟩
  rw [← est]
  exact hrun

/-- **L3 `stpPre_mem`**: `stpPre_instr` with the planned pair store's post (`writePCall_post`), from
a per-state `WriteReady` (pair), the write aligned to 8 inside one 16-byte quantity, the SP
check and `FEAT_LSE2` (reviewer-3 S4: the `.ok` obligation explicit at every reachable state). -/
theorem stpPre_mem
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Forms.LoadStore.StpPre.form)
    (x : Forms.LoadStore.StpPre.Fields) (hx : Forms.LoadStore.StpPre.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpPre.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs :=
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs →
        st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st
          (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpPre.tc x) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
        isAligned (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true ∧
        inQuantity16 (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64))
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧
      PlannedWritePost st (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) (stpData x.Rt x.Rt2 st.regs) t1 ∧
      sMid.mem = t1.mem ∧
      sMid.regs = stpRegs x.Rn true (baseVal x.Rn
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex sExec.regs) +
          Forms.LoadStore.StpPre.offset x) t1.regs ∧ EndOfInstructionPost sMid t ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  refine stpPre_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hov hpure _
    (fun s0 hr => ⟨(hready s0 hr).1, (hready s0 hr).2.1, (hready s0 hr).2.2.1,
      fun st D est mst => ?_⟩) endFp hend
  obtain ⟨hW, hal2, hq⟩ := (hready s0 hr).2.2.2 st D est mst
  obtain ⟨t', hrun, hpost⟩ := writePCall_post hW rfl rfl hal2 hq _
  refine ⟨t', ?_, hpost⟩
  rw [← est]
  exact hrun

end IsaWitness.Release.Export.KitStp
