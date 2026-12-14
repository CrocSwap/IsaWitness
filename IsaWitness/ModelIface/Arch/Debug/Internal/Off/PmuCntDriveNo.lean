/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

-- Feature 232 is disabled.
set_option maxHeartbeats 4000000 in
drive_interface cnt232No_native, cnt232No_eq, cnt232No_spec :
    fun (s : State) (hel : s.regs.PSTATE.EL = 0#2)
    (h1 : s.regs.FeatureImpl[1] = false) (h2 : s.regs.FeatureImpl[2] = false)
    (h3 : s.regs.FeatureImpl[3] = false) (h4 : s.regs.FeatureImpl[4] = true)
    (h202 : s.regs.FeatureImpl[202] = true)
    (h232 : s.regs.FeatureImpl[232] = false) =>
  CountPMUEvents 32 s

end IsaWitness.Std.Debug.Off
