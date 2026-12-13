/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Normal.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Normal.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Writeback

public noncomputable section

/-! # LOAD/STORE kit: unscaled immediate (LDUR*, STUR*)

`execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal` is the shared
single-register body
`ldstBody` at draws 4614/4615 (`normal_eq`). The decodes fix `wback` and `postindex` false and
tag-check when
`n != 31`.

* `loadN_run` / `storeN_run`: the execute as `loadProg 4614 4615` / `storeProg 4614 4615`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.MemStep
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

theorem normal_eq (datasize : Nat) (memop : MemOp) (n : Nat) (nontemporal : Bool) (offset : BitVec
    64)
    (postindex : Bool) (regsize : Nat) (rt_unknown is_signed : Bool) (t : Nat) (tagchecked
        wb_unknown wback : Bool) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal datasize memop n
        nontemporal offset
      postindex regsize rt_unknown is_signed t tagchecked wb_unknown wback =
    ldstBody 4614 4615 normMsgS normMsgZ datasize memop n nontemporal offset postindex regsize
        rt_unknown is_signed t
      tagchecked wb_unknown wback := by rfl

theorem loadN_run (dsz regsize : Nat) (signed : Bool) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz =
    64)
    (hr : regsize = 32 ∨ regsize = 64) (hfit : dsz ≤ regsize) (Rn Rt : BitVec 5) (offset : BitVec
        64)
    (post wb wbU tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal dsz .MemOp_LOAD
        Rn.toNat false offset
      post regsize false signed Rt.toNat tc wbU wb s =
      (loadProg 4614 4615 dsz regsize signed Rn Rt offset post wb wbU tc).run s := by
  rw [normal_eq]
  exact loadB_run _ _ _ _ dsz regsize signed hd hr hfit Rn Rt offset post wb wbU tc s hm

theorem storeN_run (dsz : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (regsize : Nat) (Rn
    Rt : BitVec 5)
    (offset : BitVec 64) (post wb wbU rtU tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal dsz .MemOp_STORE
        Rn.toNat false offset
      post regsize rtU false Rt.toNat tc wbU wb s =
      (storeProg 4614 4615 dsz Rn Rt offset post wb wbU rtU tc).run s := by
  rw [normal_eq]
  exact storeB_run _ _ _ _ dsz hd regsize Rn Rt offset post wb wbU rtU tc s hm

end IsaWitness.Std.LdstKit
