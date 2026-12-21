/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.UserView.ReadOk

@[expose] public noncomputable section

/-! Vector writes preserve the control state needed for the next transfer. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.UserView
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

set_option maxRecDepth 8192 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.UserView.readCfg_occ" in
source_success_projection_frame vectorSet_readCfg :
  (fun (rt : Int) (width : Nat) (value : BitVec width) => V_set rt width value) using readCfg

theorem vectorSet_ok_execConfig (rt : Int) (width : Nat) (value : BitVec width) (s t : State)
    (done : V_set rt width value s = .ok () t) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    ReadyBtiStep.ExecutionConfig t.regs :=
  execConfig_of_readCfg (vectorSet_readCfg rt width value s () t done) cfg


end IsaWitness.Std.LdstKit
