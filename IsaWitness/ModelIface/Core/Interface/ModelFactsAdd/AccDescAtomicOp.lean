/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
@[expose] public section

/-!
# IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.AccDescAtomicOp

[F], additive per D785/D850: restates `createAccDescAtomicOp_run` verbatim from
`Core.P.Kit.Memory.Internal.AccDescAtomicEL0` (the generated `AccDescAtomicEL0.Facts` is frozen).
The instance is in `Core.Export.ModelFactsAdd`.
-/

namespace IsaWitness.Std.Mem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

class _root_.IsaWitness.ModelIface.ModelFacts.Add.AccDescAtomicOp.Facts : Prop where
  createAccDescAtomicOp_run : ∀ (modop : MemAtomicOp) (acquire release tagchecked : Bool)
      (s : State) (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
      (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
      (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1),
      CreateAccDescAtomicOp modop acquire release tagchecked s =
        .ok (accAtomicOp0 modop acquire release tagchecked (adDraw s) s.regs)
          (skipState (accSites s.regs) (bumpState 769 s))

end IsaWitness.Std.Mem
