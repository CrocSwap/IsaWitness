/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.CacheWalkFrameDefs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame

/-! Step port, subset: only `walkReg`/`walkReg_eq` (verbatim from v10
    DecodeEL0.CacheWalkReadiness), the
    only names Step uses; the rest of that module is Cycle-lane. -/
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

namespace IsaWitness.Std.UserView.Decode.CacheWalk

def walkReg : RegisterRef Regs Regs where
  get := id
  set := fun src dst => {dst with
    bank_BitVec_32 := dst.bank_BitVec_32.set .GICC_CTLR (src.bank_BitVec_32 .GICC_CTLR)
    bank_Bool := dst.bank_Bool.set .InGuardedPage (src.bank_Bool .InGuardedPage)
    bank_Int := dst.bank_Int
      |>.set .NUM_BREAKPOINTS (src.bank_Int .NUM_BREAKPOINTS)
      |>.set .NUM_WATCHPOINTS (src.bank_Int .NUM_WATCHPOINTS)
      |>.set .__num_ctx_breakpoints (src.bank_Int .__num_ctx_breakpoints)
    bank_Option_InterruptID := dst.bank_Option_InterruptID
      |>.set .__GIC_Active (src.bank_Option_InterruptID .__GIC_Active)
      |>.set .__GIC_Pending (src.bank_Option_InterruptID .__GIC_Pending) }
theorem walkReg_eq (s r : Regs) : walkReg.set r s = Footprint.restore walkWrites r s := by
  simp only [walkReg, walkWrites, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy]

end IsaWitness.Std.UserView.Decode.CacheWalk
end
