/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.Internal.Receipt.Transport
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32
import IsaWitness.ModelIface.Arch.Exception.Internal.TakeExceptionEdscr
import IsaWitness.ModelIface.Arch.Exception.Internal.TakeExceptionTransport

public section
/-! [X] (D903): closed ArchFacts instance for `Receipt.Transport` and EDSCR preservation. -/
set_option autoImplicit false

namespace IsaWitness.Export.ReceiptTransport
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
variable [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]

instance :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts where
  receipt_transport_nil :=
    IsaWitness.Std.Exception.TakeExceptionEdscr.receipt_transport_nil_pf
  receipt_transport_see_mem :=
    IsaWitness.Std.Exception.TakeExceptionEdscr.receipt_transport_see_mem_pf
  takeException_preserves_edscr :=
    IsaWitness.Std.Exception.TakeExceptionEdscr.takeException_preserves_edscr

end IsaWitness.Export.ReceiptTransport
