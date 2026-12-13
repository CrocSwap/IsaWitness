/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Translate.Defs.Facts` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate
/-- The granule decode `cfgAt` checks: the selected TCR granule field, decoded. -/
def tgDecode (s : State) (va : BitVec 64) (regime : Regime) : Option TGx :=
  if va.getLsbD 55 = true then
    decodeTG1 (if isEL10 regime = true then
        _get_TCR_EL1_Type_TG1 (if isEL10 regime = true then Register.TCR_EL1.get s.regs else
            Register.TCR_EL2.get s.regs)
      else _get_TCR_EL2_Type_TG1 (if isEL10 regime = true then Register.TCR_EL1.get s.regs
        else Register.TCR_EL2.get s.regs))
  else
    decodeTG0 (if isEL10 regime = true then
        _get_TCR_EL1_Type_TG0 (if isEL10 regime = true then Register.TCR_EL1.get s.regs else
            Register.TCR_EL2.get s.regs)
      else _get_TCR_EL2_Type_TG0 (if isEL10 regime = true then Register.TCR_EL1.get s.regs
        else Register.TCR_EL2.get s.regs))

/-- What `cfgAt s va = some c` says, one model query at a time; `wp` is the walk parameters it read.
  -/
structure CfgFacts (s : State) (va : BitVec 64) (c : Cfg) (wp : S1TTWParams) : Prop where
  regime : runVal (TranslationRegime EL0) s = some c.regime
  v1 : isV1Regime c.regime = true
  s1 : runVal (AArch64_S1Enabled c.regime AccessType.AccessType_GPR) s = some true
  el2 : ∃ e, runVal (EL2Enabled ()) s = some e ∧ (!(isEL10 c.regime && e)) = true
  tlb : Register.__tlb_enabled.get s.regs = false
  rme : runVal (HaveRME ()) s = some false
  wpRun : runVal (AArch64_GetS1TTWParams c.regime SecurityState.SS_NonSecure va) s = some wp
  zero : (wp.d128 == 0#1 && wp.ds == 0#1 && wp.pie == 0#1 && wp.aie == 0#1 && wp.mtx == 0#1 &&
      wp.haft == 0#1 &&
    wp.pnch == 0#1) = true
  tg : ∃ tg, tgDecode s va c.regime = some tg ∧ runVal (AArch64_HaveS1TG tg) s = some true
  poe : runVal (AArch64_S1E0POEnabled c.regime 0#1) s = some false ∧
    runVal (AArch64_S1E0POEnabled c.regime 1#1) s = some false
  txsz : ∃ mn mx, runVal (AArch64_S1MinTxSZ c.regime wp.d128 wp.ds wp.tgx) s = some mn ∧
    runVal (AArch64_MaxTxSZ wp.tgx) s = some mx ∧ mn ≤ (wp.txsz.toNat : Int) ∧ (wp.txsz.toNat : Int)
        ≤ mx
  mair : ((List.range 8).all fun i =>
    runVal (S1ConstrainUnpredictableRESMAIR (mairByte wp.mair i) true) s == some false) = true
  epd : ∃ e, runVal (AArch64_S1EPD c.regime va) s = some e ∧ c.epd = (e == 1#1)
  ttbr : ∃ t, runVal (AArch64_S1TTBR c.regime va) s = some t ∧ c.ttbr = BitVec.setWidth 64 t
  lpa : runVal (Have52BitPAExt ()) s = some c.lpa
  pamax : ∃ m, runVal (AArch64_PAMax ()) s = some m ∧ c.paMax52 = decide (m ≥ 52)
  oa : ∃ o, runVal (AArch64_PhysicalAddressSize wp.d128 wp.ps wp.tgx) s = some o ∧ c.oaBits =
      o.toNat
  dc : runVal (AArch64_S1DCacheEnabled c.regime) s = some c.dcache
  ic : runVal (AArch64_S1ICacheEnabled c.regime) s = some c.icache
  contig : runVal (__IMPDEF_boolean "Translation fault on misprogrammed contiguous bit") s = some
      c.contigFault
  nT : runVal (AArch64_BlocknTFaults 0#1 (BitVec.ofNat 64 (1 <<< 16))) s = some c.nTFault
  tgx : c.tgx = wp.tgx
  txszEq : c.txsz = wp.txsz.toNat
  tbi : c.tbi = (wp.tbi == 1#1)
  tbid : c.tbid = (wp.tbid == 1#1)
  e0pd : c.e0pd = (wp.e0pd == 1#1)
  hpd : c.hpd = (wp.hpd == 1#1)
  ha : c.ha = (wp.ha == 1#1)
  hd : c.hd = (wp.hd == 1#1)
  wxn : c.wxn = (wp.wxn == 1#1)
  ee : c.ee = (wp.ee == 1#1)
  ps52 : c.ps52 = (wp.ps == 6#3)
  mairEq : c.mair = wp.mair

end IsaWitness.Std.Translate.Proof
