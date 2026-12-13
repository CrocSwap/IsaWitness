/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreCompose
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryFps
import all IsaWitness.ModelIface.Arch.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Exception.Internal.RdFrames
public import IsaWitness.ModelIface.Arch.Exception.Internal.PostValuesEarly
public import IsaWitness.ModelIface.Arch.Exception.Internal.BranchAddrCongr
public import IsaWitness.ModelIface.Arch.Exception.Internal.PcFrames
public import IsaWitness.ModelIface.Arch.Exception.Internal.ReadsExist
public import IsaWitness.ModelIface.Arch.Exception.Internal.EsrTrace
public import IsaWitness.ModelIface.Arch.Exception.Internal.EcCongr
import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
import all IsaWitness.ModelIface.Arch.Exception.Internal.SpsrValues
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames
public import IsaWitness.Cycle.Interface.S3.Calls

/-! Definitions of v10 `IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport` (H6 split), ported
verbatim (D853). `entryInertLocs` and `entryReadLocs` are the landed ones
(`Arch.Fetch.Internal.S4ExcFrames`, `Cycle.Interface.S3.Calls`, same names). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
@[expose] public section

/-- Every register field an entry query reads (as far as the transport needs it). -/
def readProj (r : Regs) :=
  (r.PSTATE, r.FeatureImpl, r.bank_BitVec_64 .SCR_EL3, r.bank_BitVec_32 .SCR, r.bank_BitVec_64
      .HCR_EL2,
   r.bank_BitVec_64 .SCTLR_EL1, r.bank_BitVec_64 .SCTLR_EL2, r.bank_BitVec_64 .SCTLR_EL3,
   r.bank_BitVec_64 .GCSCR_EL1, r.bank_BitVec_64 .GCSCR_EL2, r.bank_BitVec_64 .GCSCR_EL3,
   r.bank_BitVec_64 .VBAR_EL1, r.bank_BitVec_64 .VBAR_EL2, r.bank_BitVec_64 .VBAR_EL3,
   r.bank_BitVec_64 .TCR_EL1, r.bank_BitVec_64 .TCR_EL2, r.bank_BitVec_64 .TCR_EL3,
       r.__ThisInstrEnc)

end

end IsaWitness.Std.Exception.Iesb
