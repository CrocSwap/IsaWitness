/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.TagsChoice.S4
import IsaWitness.ModelIface.Core.Tools.NoReturn
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
set_option linter.unusedSectionVars false

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView.S4Proofs
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 40000

open IsaWitness.Std.Kit.Tools.NoReturn in
source_no_return takeExc_noRet : fun (el : BitVec 2) (rec : ExceptionRecord)
    (ret : BitVec 64) (off : Int) => AArch64_TakeException el rec ret off

open IsaWitness.Std.Kit.Tools.NoReturn in
set_option isawitness.sourceFrame.noReturnFacts
    "IsaWitness.Std.UserView.S4Proofs.takeExc_noRet" in
source_no_return abort_noRet : fun (va : BitVec 64) (fault : FaultRecord) =>
  AArch64_Abort va fault

theorem trTc (va : BitVec 64) (acc : AccessDescriptor) (al : Bool) (sz : Int) :
    IsaWitness.Std.Kit.Core.SuccessFrame.Preserves
      (fun s : State => (s.tags, s.choiceState))
      (AArch64_TranslateAddress va acc al sz) := by
  intro s ad t h
  have hk := TcAuto.ArmFull.Functions.AArch64_TranslateAddress va acc al sz s
  rw [h] at hk
  exact Prod.ext hk.1 hk.2

theorem pmTc (desc : AddressDescriptor) (sz : Nat) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) :
    IsaWitness.Std.Kit.Core.SuccessFrame.Preserves
      (fun s : State => (s.tags, s.choiceState))
      (PhysMemRead desc sz acc ti) := by
  intro s v t h
  have hk := TcAuto.ArmFull.Functions.PhysMemRead desc sz acc ti s
  rw [h] at hk
  exact Prod.ext hk.1 hk.2

set_option isawitness.sourceFrame.noReturnFacts
    "IsaWitness.Std.UserView.S4Proofs.takeExc_noRet,\
      IsaWitness.Std.UserView.S4Proofs.abort_noRet" in
set_option isawitness.sourceFrame.projectionFacts
    "IsaWitness.Std.UserView.S4Proofs.trTc,IsaWitness.Std.UserView.S4Proofs.pmTc" in
source_success_projection_frame checkIllegalState_tc_sf :
  fun (_ : Unit) => AArch64_CheckIllegalState ()
  using (fun s : State => (s.tags, s.choiceState))

set_option isawitness.sourceFrame.noReturnFacts
    "IsaWitness.Std.UserView.S4Proofs.takeExc_noRet,\
      IsaWitness.Std.UserView.S4Proofs.abort_noRet" in
set_option isawitness.sourceFrame.projectionFacts
    "IsaWitness.Std.UserView.S4Proofs.trTc,IsaWitness.Std.UserView.S4Proofs.pmTc" in
source_success_projection_frame memSingleRead_tc_sf :
  fun (va : BitVec 64) (sz : Nat) (acc : AccessDescriptor) (al : Bool) =>
    AArch64_MemSingle_read va sz acc al
  using (fun s : State => (s.tags, s.choiceState))

end IsaWitness.Std.UserView.S4Proofs
