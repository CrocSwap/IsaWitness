/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.L6Zero
public import IsaWitness.Release.L6.L3A.AsyncRun

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate IsaWitness.Std.Mem IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.L6.L3A IsaWitness.ModelIface.Arch.L3A

namespace IsaWitness.Std.Release
set_option autoImplicit false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
variable {s t : State} {acc : AccessDescriptor} {c : Cfg}

open IsaWitness.Cycle.Proof.L6 in
theorem RunPremises.of_zero_image {base : BitVec 56} {n : Nat}
    (h : RunPremises s c acc) (z : L2.ZeroImage base n s t)
    (desc : ∀ a ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).reads,
      ∀ i < 8, ∀ j < n, a + i ≠ (base + BitVec.ofNat 56 j).toNat)
    (code : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ∀ i < 4, ∀ j < n, pa + i ≠ (base + BitVec.ofNat 56 j).toNat) :
    ∃ a, accessOf a true = accessOf acc true ∧ RunPremises t c a :=
  h.of_local_change z.2.2.1 (L2.WalkBytesKept.of_zero z desc) (L2.CodeBytesKept.of_zero z code)

end IsaWitness.Std.Release
