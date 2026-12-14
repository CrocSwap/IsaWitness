/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S3ReachEsbTr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
import IsaWitness.ModelIface.Core.Tools.NoReturn
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.ModelIface.Arch.S3ReachEsb
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

open IsaWitness.Std.Kit.Tools.NoReturn in
source_no_return takeExc_noRet : fun (el : BitVec 2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) => AArch64_TakeException el rec ret off

open IsaWitness.Std.Kit.Tools.NoReturn in
set_option isawitness.sourceFrame.noReturnFacts
  "IsaWitness.ModelIface.Arch.S3ReachEsb.takeExc_noRet" in
source_no_return abort_noRet :
  fun (va : BitVec 64) (fault : FaultRecord) => AArch64_Abort va fault

open IsaWitness.Std.Kit.Tools.NoReturn in
set_option isawitness.sourceFrame.noReturnFacts
  "IsaWitness.ModelIface.Arch.S3ReachEsb.takeExc_noRet" in
source_no_return a32Abort_noRet :
  fun (va : BitVec 32) (fault : FaultRecord) => AArch32_Abort va fault

theorem abort_esb (va : BitVec 64) (fault : FaultRecord) :
    IsaWitness.Std.Kit.Core.SuccessFrame.Preserves esbProj2 (AArch64_Abort va fault) :=
  fun s v t h => (abort_noRet va fault s v t h).elim

theorem a32Abort_esb (va : BitVec 32) (fault : FaultRecord) :
    IsaWitness.Std.Kit.Core.SuccessFrame.Preserves esbProj2 (AArch32_Abort va fault) :=
  fun s v t h => (a32Abort_noRet va fault s v t h).elim

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.ModelIface.Arch.S3ReachEsb.translate_esb,\
    IsaWitness.ModelIface.Arch.S3ReachEsb.abort_esb,\
    IsaWitness.ModelIface.Arch.S3ReachEsb.a32Abort_esb" in
source_success_projection_frame memSingleRead_esb :
  fun (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (a : Bool) =>
    AArch64_MemSingle_read va size acc a using esbProj2

end IsaWitness.ModelIface.Arch.S3ReachEsb
