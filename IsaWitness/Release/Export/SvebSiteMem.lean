module
public import IsaWitness.Release.Export.SvebSiteFrame
public import IsaWitness.Release.Export.SveV1.V.Fetch
public import IsaWitness.ModelIface.Arch.Export.ArchFacts
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.MemArgs
public import IsaWitness.Cycle.Export.UserReadMap
public import IsaWitness.ModelIface.Step.Interface.S3DcKit
public import IsaWitness.Cycle.Interface.SeeReset
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Step.Export.InterruptView
@[expose] public section
open IsaWitness.Memory.Translation
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Release.Export.ReadReadyView
open IsaWitness.Release.Export.ReadReadyView.AccScope
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate

namespace IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false

/-- **A/D.** At the SEE-set executing state: data memory backed, the memory premises, the
read-state invariant, EL0 data little-endian (`bigEnd = false`, from `DataMemoryBacked`'s
`littleEndian` through the model's `BigEndian`), and FEAT_LSE2 (`MemPremises.lse2`). -/
theorem site_mem [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    {canon inv : InventoryWitnesses} {s sF s0 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32} (see : Int)
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w) :
    DataMemoryBacked { s0 with regs := Register.SEE.set see s0.regs } ∧
      Mem.Store.MemPremises { s0 with regs := Register.SEE.set see s0.regs } ∧
      ExecInvW [] { s0 with regs := Register.SEE.set see s0.regs }
        { s0 with regs := Register.SEE.set see s0.regs } ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set see s0.regs) = false ∧
      featureAt s0.regs .FEAT_LSE2 = true := by
  obtain ⟨phase, back, mem, ei⟩ :=
    IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) reach H.memCfg
  have phaseU := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready (s := s0) see phase
  obtain ⟨bu, mu, eu⟩ := IsaWitness.Std.SveV1.sveWalkFrame (see := see)
    (u := { s0 with regs := Register.SEE.set see s0.regs }) back mem ei rfl rfl phaseU
  refine ⟨bu, mu, eu, ?_, mem.lse2⟩
  have uc := phaseU.1.user
  have run :=
    IsaWitness.ModelIface.Arch.ArchFacts.LoadStore.Pair.Facts.bigEndian_run (hMF := inferInstance)
    { s0 with regs := Register.SEE.set see s0.regs } uc.el0 uc.aarch64 uc.noAArch32Above uc.aa64el0
  have le := bu.littleEndian .AccessType_GPR
  simp only [runVal, run, Option.some.injEq] at le
  exact le

end IsaWitness.Release.Export.SvebM1b
