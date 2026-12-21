/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots

@[expose] public noncomputable section
namespace IsaWitness.Std.Exception

/-- Routing of a physical IRQ, as the model computes it from SCR_EL3.IRQ, EL2Enabled, HCR_EL2.{TGE,
  IMO}. -/
def irqTarget (haveEL3 scrIrq el2En tge imo : Bool) (cur : BitVec 2) : BitVec 2 :=
  if haveEL3 && scrIrq then 3#2
  else if cur == 2#2 || ((cur == 0#2 || cur == 1#2) && el2En && (tge || imo)) then 2#2
  else if cur == 0#2 then 1#2 else cur

end IsaWitness.Std.Exception
