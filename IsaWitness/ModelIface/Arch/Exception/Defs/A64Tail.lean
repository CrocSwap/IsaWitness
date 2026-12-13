module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.Head5

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.A64Tail` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.A64Tail`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception

set_option maxHeartbeats 8000000

noncomputable def spsrAt1 (v : BitVec 64) : SailM Unit := do
  let _ ← UsingAArch32 ()
  writeReg Register.SPSR_EL1 v

noncomputable def tail5At1 (ret spsr : BitVec 64) : SailM Unit := do
  let w__65 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__65 with EL := 1#2 }
  let w__66 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__66 with nRW := 0#1 }
  let w__67 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__67 with SP := 1#1 }
  spsrAt1 spsr
  writeReg Register.ELR_EL1 ret

noncomputable def pst5At1 : SailM Unit := do
  let w__65 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__65 with EL := 1#2 }
  let w__66 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__66 with nRW := 0#1 }
  let w__67 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__67 with SP := 1#1 }

noncomputable def wr5At1 (ret spsr : BitVec 64) : SailM Unit := do
  writeReg Register.SPSR_EL1 spsr
  writeReg Register.ELR_EL1 ret

noncomputable def spsrAt2 (v : BitVec 64) : SailM Unit := do
  let _ ← UsingAArch32 ()
  writeReg Register.SPSR_EL2 v

noncomputable def tail5At2 (ret spsr : BitVec 64) : SailM Unit := do
  let w__65 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__65 with EL := 2#2 }
  let w__66 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__66 with nRW := 0#1 }
  let w__67 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__67 with SP := 1#1 }
  spsrAt2 spsr
  writeReg Register.ELR_EL2 ret

noncomputable def pst5At2 : SailM Unit := do
  let w__65 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__65 with EL := 2#2 }
  let w__66 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__66 with nRW := 0#1 }
  let w__67 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__67 with SP := 1#1 }

noncomputable def wr5At2 (ret spsr : BitVec 64) : SailM Unit := do
  writeReg Register.SPSR_EL2 spsr
  writeReg Register.ELR_EL2 ret

noncomputable def spsrAt3 (v : BitVec 64) : SailM Unit := do
  let _ ← UsingAArch32 ()
  writeReg Register.SPSR_EL3 v

noncomputable def tail5At3 (ret spsr : BitVec 64) : SailM Unit := do
  let w__65 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__65 with EL := 3#2 }
  let w__66 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__66 with nRW := 0#1 }
  let w__67 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__67 with SP := 1#1 }
  spsrAt3 spsr
  writeReg Register.ELR_EL3 ret

noncomputable def pst5At3 : SailM Unit := do
  let w__65 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__65 with EL := 3#2 }
  let w__66 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__66 with nRW := 0#1 }
  let w__67 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__67 with SP := 1#1 }

noncomputable def wr5At3 (ret spsr : BitVec 64) : SailM Unit := do
  writeReg Register.SPSR_EL3 spsr
  writeReg Register.ELR_EL3 ret

end IsaWitness.Std.Exception
