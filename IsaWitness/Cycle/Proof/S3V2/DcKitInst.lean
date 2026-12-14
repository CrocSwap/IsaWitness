/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.DcClosed
public import IsaWitness.Cycle.Proof.S3V2.ZvaLeaf
public import IsaWitness.Cycle.Proof.S3V2.MemState
public import IsaWitness.Cycle.Proof.S3V2.MemArgs
public import IsaWitness.Cycle.Proof.S3V2.TakenInv
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.ModelIface.Arch.Interface.S3ReachEsb

/-! # S3V2 `DcKit canon` instance (D1009)

Discharges `DcClosed.DcKit canon` from `S3DcVa.Facts`, `S3ReachEsb.Facts`, `S3V2Top.Facts canon`,
and the landed `MemState` / `MemArgs` / `TakenInv` transport lemmas. Zero `ArmFull` unfolding (C9).
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Cycle.Proof.S3V2.DcClosed
open IsaWitness.Cycle.Proof.S3V2.ZvaLeaf

namespace IsaWitness.Cycle.Proof.S3V2.DcKitInst
set_option autoImplicit false

theorem dcKit_proved {canon : InventoryWitnesses}
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hDC : IsaWitness.ModelIface.Step.S3DcVa.Facts]
    [hRA : IsaWitness.ModelIface.Arch.S3ReachEsb.Facts]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon] :
    DcKit canon where
  execInvW_same := fun hr hm ht h =>
    hDC.execInvW_same_regs hr (takenInv_congr' hm ht h.1.1.2.2.2.2.2) h
  execInvW_walkUpdate := fun hs hcfg halt hupd hr hm ht =>
    hDC.execInvW_same_regs hr
      (takenInv_update_at' hs.1.1.2.2.2.2.2 ((hs.1.1.2.2.2.2.1 _).symm.trans hcfg) halt hupd ht hm)
      hs
  inScope_of_execInvW := fun hB hI va g hel hss hty hpl => by
    obtain ⟨c, hSc⟩ := inScope_of_execInvW' hB hI va g hel hss (Or.inl hty) hpl
    obtain ⟨_, hFacts⟩ := hTF.cfgAt_facts hSc.cfg
    exact ⟨c, hSc, hFacts.v1⟩
  takenInv_translate := fun a hTI hcfg alt halt pa attrs ng gp hok =>
    (takenInv_translate' hTI hcfg a).2 alt halt pa attrs ng gp hok
  zeroBlock_of_gapCtx := fun hC hu =>
    zeroBlock_of_gapCtx hF.reachExec_execInv hC hu

end IsaWitness.Cycle.Proof.S3V2.DcKitInst
