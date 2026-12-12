/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Embedding.RegisterV1
public import IsaWitness.Std.UserView.Fetch.Internal.CycleAddress
public import IsaWitness.Std.Arch.Memory.Defs.StoreStmt
public import IsaWitness.Std.Arch.Fetch.FetchTransport

/-! The model queries used by the release premises ignore the three instruction setup writes.
Generate the write lemmas once, then transport the debug answers and the translation queries. -/
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace IsaWitness.Std.Release.Embedding
write_keep EmbKeep : embedReg
#prop_gen ArmFull.Functions.StatisticalProfilingEnabled EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.EDSCR_read EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.EDECCR_read EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.TranslationRegime EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.EL2Enabled EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.HaveRME EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.AArch64_GetS1TTWParams EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.AArch64_HaveS1TG EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.AArch64_S1E0POEnabled EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.AArch64_S1MinTxSZ EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.AArch64_MaxTxSZ EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.S1ConstrainUnpredictableRESMAIR EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.AArch64_S1EPD EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.AArch64_S1TTBR EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.Have52BitPAExt EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.AArch64_PAMax EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.AArch64_PhysicalAddressSize EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.AArch64_S1DCacheEnabled EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.AArch64_S1ICacheEnabled EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.__IMPDEF_boolean EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.AArch64_BlocknTFaults EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.AlignmentEnforced EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto
#prop_gen ArmFull.Functions.BigEndian EmbKeep EmbAuto by write_keep_tac EmbKeep EmbAuto

private theorem cfgAt_Emb (s : State) (w : BitVec 32) (va : BitVec 64) :
    cfgAt (W embedReg w s) va = cfgAt s va := by
  unfold cfgAt
  simp only [FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.TranslationRegime _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.AArch64_S1Enabled _ _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.EL2Enabled _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.HaveRME _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.AArch64_HaveS1TG _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.AArch64_MaxTxSZ _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.AArch64_S1EPD _ _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.AArch64_S1TTBR _ _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.Have52BitPAExt _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.AArch64_PAMax _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.__IMPDEF_boolean _)),
    FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _)),
    show Register.__tlb_enabled.get (W embedReg w s).regs = Register.__tlb_enabled.get s.regs from rfl,
    show Register.TCR_EL1.get (W embedReg w s).regs = Register.TCR_EL1.get s.regs from rfl,
    show Register.TCR_EL2.get (W embedReg w s).regs = Register.TCR_EL2.get s.regs from rfl]

private theorem off_Emb {s : State} (w : BitVec 32) (h : Debug.Off s) : Debug.Off (W embedReg w s) := by
  obtain ⟨word, edscr, hde, tda, status⟩ := h.noHalt.edscr
  exact ⟨h.mdscr, ⟨⟨word, CycleAddress.answers_write
      ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.EDSCR_read _)) s w edscr, hde, tda, status⟩,
    CycleAddress.answers_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.EDECCR_read _)) s w h.noHalt.edeccr,
    h.noHalt.edecr⟩,
    CycleAddress.answers_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.StatisticalProfilingEnabled _))
      s w h.speOff,
    h.speIdle,
    CycleAddress.answers_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.BranchRecordAllowed _))
      s w h.brbeOff⟩

private theorem memPremises_Emb {s : State} (w : BitVec 32) (h : Mem.Store.MemPremises s) :
    Mem.Store.MemPremises (W embedReg w s) :=
  ⟨h.lse2, h.noMTE2, by
    simpa only [FetchCongr.runVal_write
      ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.AlignmentEnforced _))] using h.noAlignCheck⟩

private theorem bigEndian_Emb (s : State) (w : BitVec 32) (kind : AccessType) :
    runVal (BigEndian kind) (W embedReg w s) = runVal (BigEndian kind) s :=
  FetchCongr.runVal_write ((EmbKeep.iff _).1 (EmbAuto.ArmFull.Functions.BigEndian _)) w s

/-- Query results used by the memory and debug premises are unchanged. -/
theorem setupEffects (s : State) (w : BitVec 32) (hd : Debug.Off s) (hm : Mem.Store.MemPremises s) :
    let t := { s with regs := embedReg.set w s.regs }
    Debug.Off t ∧ Mem.Store.MemPremises t ∧ (∀ va, cfgAt t va = cfgAt s va) ∧
      ∀ k, runVal (BigEndian k) t = runVal (BigEndian k) s :=
  ⟨off_Emb w hd, memPremises_Emb w hm, cfgAt_Emb s w, bigEndian_Emb s w⟩
end IsaWitness.Std.Release.Embedding
end
