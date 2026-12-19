/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Exception
namespace IsaWitness.ModelIface.Arch.UserEntryVlow

class Facts : Prop where
  low : ∀ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State),
    Iesb.EntryCtx el s → CatchQuiet s → ∀ (e : exception) (t : State),
    AArch64_TakeException el rec ret off s = .error (.User e) t → ∀ i : Fin 32,
    (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128

end IsaWitness.ModelIface.Arch.UserEntryVlow
