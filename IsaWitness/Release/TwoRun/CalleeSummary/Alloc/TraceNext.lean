/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.TraceMem
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.TraceNext
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.FrameHop
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.KitMem IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.CycleKeepsUser
open IsaWitness.Release.Export.CycleKeepsUserSplitPL IsaWitness.Release.Export.CycleKeepsUserSplitPT
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
set_option autoImplicit false

section Next
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]

omit [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts] in
theorem Inv.hops {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    {sF : State} (B : Start real inv s c acc w sF)
    (raw : Agree rebuildLocs (seeReset s).regs t.regs)
    (hcyc : UserCycle real inv s t) :
    ∃ sX, Step.Hop (seeReset s) sX ∧ Step.Hop sX (seeReset t) ∧
      ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
  obtain ⟨-, sX, h1, h2⟩ := Step.hops_of_frame B raw hcyc
  refine ⟨sX, h1, h2, fun q => ?_⟩
  rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
  exact (h2.2 q).trans (h1.2 q)

theorem Inv.next {e : Ent} {s0 s t : State} {k : Nat} (hok : e.Ok) (hI : Inv e s0 k s)
    {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
    (B : Start real inv s c acc w sF)
    (raw : Agree rebuildLocs (seeReset s).regs t.regs)
    (hcyc : UserCycle real inv s t)
    (hg : t.regs.gpr = e.gAt (k + 1)) (hsp : t.regs.SP_EL0 = e.spAt (k + 1))
    (ht : t.regs.bank_BitVec_64 .TPIDR_EL0 = s.regs.bank_BitVec_64 .TPIDR_EL0)
    (hr : t.regs.bank_BitVec_64 .TPIDRRO_EL0 = s.regs.bank_BitVec_64 .TPIDRRO_EL0)
    (hv : ∀ q : BitVec 64, KitMem.Untagged q → el0ReadByte? t q = e.viewAt (k + 1) q)
    (hkeep : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
      el0ReadByte? t q = el0ReadByte? s q) :
    Inv e s0 (k + 1) t := by
  obtain ⟨sX, h1, h2, -⟩ := Inv.hops B raw hcyc
  have hv' : ∀ q : BitVec 64, KitMem.Untagged q →
      el0ReadByte? (seeReset t) q = e.viewAt (k + 1) q := fun q hq => by
    rw [Step.el0ReadByte_seeReset]; exact hv q hq
  have hfr : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
      el0ReadByte? (seeReset t) q = el0ReadByte? (seeReset s0) q := fun q hq hn => by
    rw [Step.el0ReadByte_seeReset, hkeep q hq hn, ← Step.el0ReadByte_seeReset]
    exact hI.fr q hq hn
  obtain ⟨hc, hd, hn, hw, hl, hf⟩ := Inv.memNext hok hI h1 h2 hv'
  have hA := agree_comp raw (agree_seeReset see_rebuildLocs t)
  refine ⟨hg, hsp, agree_comp hI.sys (Push.agree_sys hA ht hr), hv', hc, hd, hn, hw, hl, hf,
    Step.fgt_congr ?_ ?_ ?_ hI.fgt, ht.trans hI.tls, hfr⟩
  · have := congrArg (fun r : Regs => r.FeatureImpl) (hA (.field .FeatureImpl) (by decide))
    simpa [Loc.copy] using this
  · have := congrArg (fun r : Regs => r.bank_BitVec_64 .SCR_EL3)
      (hA (.bBitVec_64 .SCR_EL3) (by decide))
    simpa [Loc.copy] using this
  · have := congrArg (fun r : Regs => r.bank_BitVec_64 .HCR_EL2)
      (hA (.bBitVec_64 .HCR_EL2) (by decide))
    simpa [Loc.copy, ArmFull.Register.HCR_EL2, Regs.ref_BitVec_64] using this

end Next

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
