/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.S3TakeExcSveSme
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
import IsaWitness.ModelIface.Arch.Exception.Internal.S3EntryLivenessSveSme

/-! [X] (D1029): closed export of `Arch.S3TakeExcSveSme.Facts`. Imported only by Release (C8). -/

namespace IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
set_option autoImplicit false

public noncomputable instance [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
    IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts where
  takeException_el0_taken_sveSme :=
    IsaWitness.ModelIface.Arch.S3El3Traps.takeException_el0_taken_sveSme

end IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
