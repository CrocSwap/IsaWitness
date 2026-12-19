/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.S3Interrupt
public import IsaWitness.Arch.Interface.Exception.Entry

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Arch.UserIrqEvents
set_option autoImplicit false

public class Facts : Prop where
  takePending_events : ∀ {s t : IsaWitness.Std.State} {req : InterruptReq}
    {ex : exception}
    (logEntry : ∀ el rec ret off u v, Iesb.EntryCtx el u → CatchQuiet u → ∀ e,
      AArch64_TakeException el rec ret off u = .error (.User e) v → v.events = u.events)
    (user0 : Debug.UserCtx s) (off0 : Debug.Off s)
    (entryConfig : EntryLivenessConfig s.regs)
    (noNmi : featureAt s.regs .FEAT_NMI = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (ras : featureAt s.regs .FEAT_RAS = true)
    (hr : TakePendingInterrupts req s = .error (.User ex) t), t.events = s.events

end IsaWitness.ModelIface.Arch.UserIrqEvents
