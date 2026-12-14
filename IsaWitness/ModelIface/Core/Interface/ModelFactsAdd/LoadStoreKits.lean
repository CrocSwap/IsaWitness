/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.UserView.ReadOk
@[expose] public section

/-!
# IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.LoadStoreKits

[F], additive per D785/D850: restates already-proved `Core.P` LoadStore kit theorems
(`Ordered`, `AccDescAtomicEL0`, `Atomic`, `Exclusive`) verbatim so `Decode.FormsStep` can
mechanically port the Ordered, Exclusive, and Atomic form families without touching frozen `[F]`
files. The instance is in `Core.Export.ModelFactsAdd`.
-/

namespace IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep IsaWitness.Std.Mem
set_option autoImplicit false in
set_option linter.unusedVariables false in
class _root_.IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts : Prop where
  createAccDescAcqRel_run : ∀ (memop : MemOp) (tagchecked : Bool) (s : State)
      (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
      (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
      (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1),
      CreateAccDescAcqRel memop tagchecked s =
        .ok (accAcqRel0 memop tagchecked (adDraw s) s.regs)
          (skipState (accSites s.regs) (bumpState 769 s))
  createAccDescLOR_run : ∀ (memop : MemOp) (tagchecked : Bool) (s : State)
      (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
      (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
      (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1),
      CreateAccDescLOR memop tagchecked s =
        .ok (accLOR0 memop tagchecked (adDraw s) s.regs)
          (skipState (accSites s.regs) (bumpState 769 s))
  createAccDescLDAcqPC_run : ∀ (tagchecked : Bool) (s : State)
      (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
      (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
      (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1),
      CreateAccDescLDAcqPC tagchecked s =
        .ok (accLDAcqPC0 tagchecked (adDraw s) s.regs)
          (skipState (accSites s.regs) (bumpState 769 s))
  speExtendedTail_run : ∀ (ar excl at' : BitVec 1) (isLoad : Bool) (s : State),
      (do
        let w ← readReg Register.SPESampleInFlight
        if w then SPESampleExtendedLoadStore ar excl at' isLoad else pure () : SailM Unit) s =
        (speExtendedTail ar excl at' isLoad).run s
  orderedLoad_run : ∀ (dsz regsize : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
      (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤ regsize)
      (limitedordered : Bool) (Rn Rt : BitVec 5) (offset : Int) (s : State) (hm : MemReady s),
      execute_aarch64_instrs_memory_ordered dsz limitedordered .MemOp_LOAD Rn.toNat offset
        regsize false Rt.toNat (Rn.toNat != 31) false s =
        (orderedLoadProg dsz regsize limitedordered Rn Rt).run s
  orderedStore_run : ∀ (dsz : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
      (limitedordered : Bool) (Rn Rt : BitVec 5) (offset : Int) (regsize : Nat)
      (s : State) (hm : MemReady s),
      execute_aarch64_instrs_memory_ordered dsz limitedordered .MemOp_STORE Rn.toNat offset
        regsize false Rt.toNat (Rn.toNat != 31) false s =
        (orderedStoreProg dsz limitedordered Rn Rt offset).run s
  rcpcLoad_run : ∀ (dsz regsize : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64)
      (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤ regsize)
      (Rn Rt : BitVec 5) (offset : Nat) (s : State) (hm : MemReady s),
      execute_aarch64_instrs_memory_ordered_rcpc dsz Rn.toNat offset regsize Rt.toNat
        (Rn.toNat != 31) false false s =
        (rcpcLoadProg dsz regsize Rn Rt).run s
  casSingle_run : ∀ (acquire release : Bool) (dsz regsize : Nat)
      (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (hr : regsize = 32 ∨ regsize = 64)
      (hfit : dsz ≤ regsize) (Rn Rs Rt : BitVec 5) (s : State) (hm : MemReady s),
      execute_aarch64_instrs_memory_atomicops_cas_single acquire dsz Rn.toNat regsize release
        Rs.toNat Rt.toNat (Rn.toNat != 31) s =
        (casSingleProg acquire release dsz regsize Rn Rs Rt).run s
  swpSingle_run : ∀ (acquire release : Bool) (dsz regsize : Nat)
      (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (hr : regsize = 32 ∨ regsize = 64)
      (hfit : dsz ≤ regsize) (Rn Rs Rt : BitVec 5) (s : State) (hm : MemReady s),
      execute_aarch64_instrs_memory_atomicops_swp acquire dsz Rn.toNat regsize release
        Rs.toNat Rt.toNat (Rn.toNat != 31) s =
        (swpSingleProg acquire release dsz regsize Rn Rs Rt).run s
  speSetDataVATail_run : ∀ (addr : BitVec 64) (m : SailM Unit) (k : Prog) (s : State)
      (hk : ∀ t, m t = k.run t),
      ((do
        let w ← readReg Register.SPESampleInFlight
        if w then SPESetDataVirtualAddress addr else pure ()
        m) : SailM Unit) s = (speSetDataVATail addr k).run s
  exclLoadSingle_run : ∀ (acqrel : Bool) (dsz elsize regsize : Nat)
      (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (hr : regsize = 32 ∨ regsize = 64)
      (hfit : dsz ≤ regsize) (Rn Rs Rt Rt2 : BitVec 5) (s : State) (hm : MemReady s),
      execute_aarch64_instrs_memory_exclusive_single acqrel dsz elsize .MemOp_LOAD Rn.toNat
        false regsize false false Rs.toNat Rt.toNat Rt2.toNat (Rn.toNat != 31) s =
        (exclLoadSingleProg acqrel dsz regsize Rn Rt).run s
  exclBaseProg_run : ∀ (Rn : BitVec 5) (rn_unknown : Bool) (m : BitVec 64 → SailM Unit)
      (k : BitVec 64 → Prog) (s : State) (hm : MemReady s)
      (htail : ∀ (addr : BitVec 64) (t : State), m addr t = (k addr).run t),
      (((if (Rn.toNat == 31 : Bool) then do CheckSPAlignment (); SP_read ()
         else if (rn_unknown : Bool) then __UNKNOWN_bits 64
         else X_read Rn.toNat 64) >>= m) : SailM Unit) s = (exclBaseProg Rn rn_unknown k).run s

  authDA_ok_readCfg : ∀ (x y : BitVec 64) (c : Bool),
      IsaWitness.Std.Kit.Core.SuccessFrame.Preserves IsaWitness.Std.UserView.readCfg
        (AuthDA x y c)
  authDB_ok_readCfg : ∀ (x y : BitVec 64) (c : Bool),
      IsaWitness.Std.Kit.Core.SuccessFrame.Preserves IsaWitness.Std.UserView.readCfg
        (AuthDB x y c)

end IsaWitness.Std.LdstKit
