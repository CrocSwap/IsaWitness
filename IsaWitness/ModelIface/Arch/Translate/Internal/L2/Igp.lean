/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.InstTactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Translate.Internal.IgpCongr
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Translation in scope after S1Translate's `InGuardedPage` write

For an instruction fetch, `AArch64_S1Translate` writes `InGuardedPage` (the leaf descriptor's GP
bit) as soon as
the walk reaches a leaf; everything after (permissions, flag update, tail, the rest of
`TranslateAddress`) runs
on the written registers. Every scope fact the proof uses is unchanged by the write (burn-5's
`IgpCongr`), so the
hypotheses `CfgFacts`, `InScope`, `L4Hyp` and the result relation `Agrees` move to the written
state. `regsAt acc d`
is the state the remaining steps start from: the write for a fetch, nothing for a data access.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep

set_option Elab.async false

namespace IsaWitness.Std.Translate.IgpCongr

#prop_gen ArmFull.Functions.S1DecodeMemAttrs IgpKeep IgpKeepAuto by
    write_keep_inst_tac IgpKeep IgpKeepAuto

end IsaWitness.Std.Translate.IgpCongr

namespace IsaWitness.Std.Translate.Proof
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
open IsaWitness.Std.Translate IsaWitness.Std.Translate.IgpCongr

theorem runVal_igp' {α : Type} {p : SailM α} (h : IgpKeep p) (g : Bool) (s : State) :
    runVal p (igp g s) = runVal p s := runVal_igp h g s

theorem cfgAt_igp (g : Bool) (s : State) (va : BitVec 64) : cfgAt (igp g s) va = cfgAt s va := by
  unfold cfgAt
  simp only [runVal_igp' (IgpKeepAuto.ArmFull.Functions.TranslationRegime _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1Enabled _ _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.EL2Enabled _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.HaveRME _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_HaveS1TG _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_MaxTxSZ _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1EPD _ _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1TTBR _ _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.Have52BitPAExt _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_PAMax _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.__IMPDEF_boolean _),
    runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _)]
  rfl

theorem CfgFacts.igp {s : State} {va : BitVec 64} {c : Cfg} {wp : S1TTWParams} (F : CfgFacts s va c
    wp)
    (g : Bool) : CfgFacts (igp g s) va c wp where
  regime := (runVal_igp' (IgpKeepAuto.ArmFull.Functions.TranslationRegime _) g s).trans F.regime
  v1 := F.v1
  s1 := (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1Enabled _ _) g s).trans F.s1
  el2 := let ⟨e, h1, h2⟩ := F.el2; ⟨e, (runVal_igp' (IgpKeepAuto.ArmFull.Functions.EL2Enabled _) g
      s).trans h1, h2⟩
  tlb := F.tlb
  rme := (runVal_igp' (IgpKeepAuto.ArmFull.Functions.HaveRME _) g s).trans F.rme
  wpRun := (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _) g s).trans
      F.wpRun
  zero := F.zero
  tg := let ⟨tg, h1, h2⟩ := F.tg
    ⟨tg, h1, (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_HaveS1TG _) g s).trans h2⟩
  poe := ⟨(runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _) g s).trans F.poe.1,
    (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _) g s).trans F.poe.2⟩
  txsz := let ⟨mn, mx, h1, h2, h3, h4⟩ := F.txsz
    ⟨mn, mx, (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _) g s).trans h1,
      (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_MaxTxSZ _) g s).trans h2, h3, h4⟩
  mair := by
    simpa only [runVal_igp' (IgpKeepAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)]
        using F.mair
  epd := let ⟨e, h1, h2⟩ := F.epd
    ⟨e, (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1EPD _ _) g s).trans h1, h2⟩
  ttbr := let ⟨e, h1, h2⟩ := F.ttbr
    ⟨e, (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1TTBR _ _) g s).trans h1, h2⟩
  lpa := (runVal_igp' (IgpKeepAuto.ArmFull.Functions.Have52BitPAExt _) g s).trans F.lpa
  pamax := let ⟨e, h1, h2⟩ := F.pamax
    ⟨e, (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_PAMax _) g s).trans h1, h2⟩
  oa := let ⟨e, h1, h2⟩ := F.oa
    ⟨e, (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _) g s).trans
        h1, h2⟩
  dc := (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _) g s).trans F.dc
  ic := (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _) g s).trans F.ic
  contig := (runVal_igp' (IgpKeepAuto.ArmFull.Functions.__IMPDEF_boolean _) g s).trans F.contig
  nT := (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _) g s).trans F.nT
  tgx := F.tgx
  txszEq := F.txszEq
  tbi := F.tbi
  tbid := F.tbid
  e0pd := F.e0pd
  hpd := F.hpd
  ha := F.ha
  hd := F.hd
  wxn := F.wxn
  ee := F.ee
  ps52 := F.ps52
  mairEq := F.mairEq

theorem _root_.IsaWitness.Std.Translate.InScope.igp {s : State} {va : BitVec 64} {acc :
    AccessDescriptor} {c : Cfg} (I : InScope s va acc c)
    (g : Bool) : InScope (igp g s) va acc c where
  cfg := (Proof.cfgAt_igp g s va).trans I.cfg
  el0 := I.el0
  nonsecure := I.nonsecure
  kind := I.kind
  plain := I.plain
  s1on := (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1Enabled _ _) g s).trans I.s1on
  execEL0 := I.execEL0
  aarch64 := I.aarch64
  aa64el0 := I.aa64el0
  noA32 := I.noA32
  curSS := (runVal_igp' (IgpKeepAuto.ArmFull.Functions.CurrentSecurityState _) g s).trans I.curSS
  noSPE := I.noSPE
  debugQuiet := let ⟨⟨g', h1, h2⟩, h3⟩ := I.debugQuiet
    ⟨⟨g', (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _) g s).trans
        h1, h2⟩,
      (runVal_igp' (IgpKeepAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _) g s).trans h3⟩
  descMem := I.descMem

theorem L4Hyp.igp {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams} (H : L4Hyp s s0 va
    c wp0 w)
    (g : Bool) : L4Hyp (igp g s) (igp g s0) va c wp0 w :=
  ⟨H.facts.igp g, by simp only [Proof.igp, H.regs], H.proj, H.disch, H.exec⟩

theorem FrameEv.igp {t u : State} {e : List Event} (h : FrameEv t u e) (g : Bool) :
    FrameEv (igp g t) (igp g u) e :=
  ⟨by simp only [Proof.igp, h.1], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2⟩

theorem AttrsAgree_igp (g : Bool) (s : State) (va : BitVec 64) (c : Cfg) (a : Attrs) (m :
    MemoryAttributes) :
    AttrsAgree (igp g s) va c a m ↔ AttrsAgree s va c a m := by
  unfold AttrsAgree
  simp only [Proof.runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _),
    Proof.runVal_igp' (IgpKeepAuto.ArmFull.Functions.S1DecodeMemAttrs _ _ _ _)]

theorem Agrees_igp (g : Bool) (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) (o :
    Outcome)
    (ad : AddressDescriptor) : Agrees (igp g s) va acc c o ad ↔ Agrees s va acc c o ad := by
  unfold Agrees
  cases o
  · simp only [AttrsAgree_igp]
  · exact Iff.rfl

/-! ## The state the steps after the leaf start from -/

theorem regsAt_data {acc : AccessDescriptor} (h : (acc.acctype == AccessType.AccessType_IFETCH) =
    false)
    (d : BitVec 64) (t : State) : regsAt acc d t = t := by
  simp only [regsAt, h, Bool.false_eq_true, ite_false]

theorem regsAt_fetch {acc : AccessDescriptor} (h : (acc.acctype == AccessType.AccessType_IFETCH) =
    true)
    (d : BitVec 64) (t : State) : regsAt acc d t = igp (d.getLsbD 50) t := by
  simp only [regsAt, h, ite_true]

theorem regsAt_mem (acc : AccessDescriptor) (d : BitVec 64) (t : State) : (regsAt acc d t).mem =
    t.mem := by
  unfold regsAt; split <;> rfl

theorem memOf_regsAt (acc : AccessDescriptor) (d : BitVec 64) (t : State) : memOf (regsAt acc d t) =
    memOf t := by
  unfold memOf; rw [regsAt_mem]

theorem regsAt_regs {acc : AccessDescriptor} {d : BitVec 64} {t s0 : State} (h : t.regs = s0.regs) :
    (regsAt acc d t).regs = (regsAt acc d s0).regs := by
  unfold regsAt; split <;> simp only [igp, h]

theorem L4Hyp.regsAt {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams} (H : L4Hyp s s0
    va c wp0 w)
    (acc : AccessDescriptor) (d : BitVec 64) :
    L4Hyp (regsAt acc d s) (regsAt acc d s0) va c wp0 w := by
  unfold Proof.regsAt; split
  · exact H.igp _
  · exact H

theorem _root_.IsaWitness.Std.Translate.InScope.regsAt {s : State} {va : BitVec 64} {acc :
    AccessDescriptor} {c : Cfg} (I : InScope s va acc c)
    (d : BitVec 64) : InScope (regsAt acc d s) va acc c := by
  unfold Proof.regsAt; split
  · exact I.igp _
  · exact I

theorem FrameEv.regsAt {t u : State} {e : List Event} (h : FrameEv t u e) (acc : AccessDescriptor)
    (d : BitVec 64) : FrameEv (regsAt acc d t) (regsAt acc d u) e := by
  unfold Proof.regsAt; split
  · exact h.igp _
  · exact h

theorem Agrees_regsAt (acc : AccessDescriptor) (d : BitVec 64) (s : State) (va : BitVec 64) (c :
    Cfg)
    (o : Outcome) (ad : AddressDescriptor) : Agrees (regsAt acc d s) va acc c o ad ↔ Agrees s va acc
        c o ad := by
  unfold regsAt; split
  · exact Agrees_igp _ _ _ _ _ _ _
  · exact Iff.rfl

end IsaWitness.Std.Translate.Proof
