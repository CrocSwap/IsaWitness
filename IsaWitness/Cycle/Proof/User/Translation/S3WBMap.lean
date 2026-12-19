/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.TakenInv
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.Cycle.Interface.Kit

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3V2Surge
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

/-- Walk flag updates preserve `WBMap`: only successful alternatives transport back. -/
theorem wbMap_of_takenInv [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s u : State} (hw : WBMap s) (hi : TakenInv s u)
    (hc : ∀ va, Translate.cfgAt u va = Translate.cfgAt s va) : WBMap u := by
  intro va c hu ac hf hd alt ha pa a ng gp ho
  have hs := (hc va).symm.trans hu
  obtain ⟨alt0, hm, he⟩ := (takenInv_translate' hi hs ac).2 alt ha pa a ng gp ho
  exact hw va c hs ac hf hd alt0 hm pa a ng gp he

/-- `WBMap` is preserved at every intermediate `ExecInvW` state. -/
theorem wbMap_of_execInvW [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {W : Footprint} {sX u : State} (hw : WBMap sX) (hi : ExecInvW W sX u) : WBMap u :=
  wbMap_of_takenInv hw hi.1.1.2.2.2.2.2 hi.1.1.2.2.2.2.1

end IsaWitness.Cycle.Proof.User.Translation
