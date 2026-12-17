/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.LdpReadOk
public import IsaWitness.Release.TwoRun.ViewKeep
public import IsaWitness.Release.TwoRun.LdpScope
public import IsaWitness.Release.TwoRun.FetchReadyFrame
public import IsaWitness.Release.Export.TwoRunLdpScope

/-!
# `Release.TwoRun.LdpHcallReady`: the `LDP` rule's `hcall` from the word's own state (D2122 E3)

`ldp_hcall_of_ready`: `LdpWord.ldpWord_spair`'s `hcall` from facts at the `LDP` word's start state
`s` (before the decode's `SEE` write) that a card invariant carries and frames: fetch readiness,
data-memory backing, load readiness (memory premises), the access registers (Non-secure, no
transaction), read/descriptor separation, and the 16 bytes EL0-readable on normal leaves, below
`2 ^ 55`. The `SEE` write is crossed here (`dataMemoryBacked_seeSet`, `SeeScope.memPremises_See`,
`fetchReady_seeSet`, `ViewKeep.viewKeep_seeSet`), the load's machine scope comes from fetch
readiness (`TwoRunLdpScope.machineScope_of_ready`), unaligned readability from the normal leaves
(`ReadReadyView.unalignedReadOk_of_normal`), then `LdpReadOk.ldp_hcall_of_view`.
Not a CT0 claim.
-/

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
namespace IsaWitness.Release.TwoRun.LdpHcallReady
set_option autoImplicit false

/-- `DataMemoryBacked` survives a `SEE` write: `cfgAt` and memory are kept, and the endianness
answer does not read `SEE`. -/
theorem dataMemoryBacked_seeSet {s : State} (v : Int) (h : DataMemoryBacked s) :
    DataMemoryBacked { s with regs := Register.SEE.set v s.regs } := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have hc := cfgAt_seeSet s v
  have hmo : memOf { s with regs := Register.SEE.set v s.regs } = memOf s := rfl
  refine ⟨fun va => by rw [hc]; exact h.cfg va, fun va c hcv a hf d hd i hi => ?_,
    fun va c hcv a hf alt halt pa at' nG gp ho => ?_,
    fun va c hcv a hf hw alt halt pa at' nG gp ho va' c' hc' a' d hd => ?_, fun k => ?_⟩
  · rw [hc] at hcv; rw [hmo] at hd
    exact h.walkBacked va c hcv a hf d hd i hi
  · rw [hc] at hcv; rw [hmo] at halt
    exact h.pageBacked va c hcv a hf alt halt pa at' nG gp ho
  · rw [hc] at hcv hc'; rw [hmo] at halt hd
    exact h.tablesProtected va c hcv a hf hw alt halt pa at' nG gp ho va' c' hc' a' d hd
  · exact (IsaWitness.Std.UserView.SeeScope.bigEndian_See s v k).trans (h.littleEndian k)

/-- **`hcall` from the word's own state.** -/
theorem ldp_hcall_of_ready
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {pubMem : Nat → Prop} (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields)
    (s : State) (hF : FetchReady pubMem s) (hb : DataMemoryBacked s) (hL : LoadReady pubMem s)
    (hacc : AccRegsOk s.regs) (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint s)
    (hrd : ∀ i < 16, (el0ReadByte? s (LdpReadOk.ldpVA x s.regs + BitVec.ofNat 64 i)).isSome)
    (hn : ∀ i < 16, NormalLeaf s (LdpReadOk.ldpVA x s.regs + BitVec.ofNat 64 i))
    (hlow : (LdpReadOk.ldpVA x s.regs).toNat + 16 ≤ 2 ^ 55) :
    ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set LdpReadOk.seeI s.regs →
      st.mem = s.mem →
      ∃ v t, (Call.mem (IsaWitness.Std.Mem.Call.readP (LdpReadOk.ldpVA x s.regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (LdpReadOk.ldpAcc D (Register.SEE.set LdpReadOk.seeI s.regs)) true)).run st =
        .ok v t := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  have V := ViewKeep.viewKeep_seeSet s LdpReadOk.seeI
  have hacc' : AccRegsOk (LdpReadOk.postSee s).regs := hacc
  refine LdpReadOk.ldp_hcall_of_view x s (dataMemoryBacked_seeSet _ hb)
    (IsaWitness.Std.UserView.SeeScope.memPremises_See _ hL.memPrem) (V.sep sep)
    (fun D => IsaWitness.Release.Export.TwoRunLdpScope.machineScope_of_ready
      (fetchReady_seeSet _ hF) true D _ hacc') hacc'.1 hacc'.2
    (fun i hi => by rw [V.readByte]; exact hrd i hi)
    (fun i hi => IsaWitness.Release.Export.ReadReadyView.unalignedReadOk_of_normal
      (by rw [V.readByte]; exact hrd i hi) (V.leaf _ (hn i hi))) hlow

end IsaWitness.Release.TwoRun.LdpHcallReady
