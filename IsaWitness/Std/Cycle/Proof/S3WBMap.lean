module
public import IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
public import IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Std.UserView.Leak.Internal.Leak.WBMapDefs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Leak
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- Walk flag updates preserve the WB condition. Only successful alternatives
need to transport back to the reference state. -/
public theorem wbMap_of_takenInv {s u : State} (hw : WBMap s) (hi : TakenInv s u)
    (hc : ∀ va, Translate.cfgAt u va = Translate.cfgAt s va) : WBMap u := by
  intro va c hu ac hf hd alt ha pa a ng gp ho
  have hs := (hc va).symm.trans hu
  obtain ⟨alt₀, hm, he⟩ := (takenInv_translate hi hs ac).2 alt ha pa a ng gp ho
  exact hw va c hs ac hf hd alt₀ hm pa a ng gp he

/-- Instantiate at an intermediate instruction state, including a second access. -/
public theorem wbMap_of_execInvW {W : Footprint} {sX u : State} (hw : WBMap sX)
    (hi : ExecInvW W sX u) : WBMap u :=
  wbMap_of_takenInv hw hi.1.1.2.2.2.2.2 hi.1.1.2.2.2.2.1

end IsaWitness.Std.Cycle.Proof
