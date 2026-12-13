/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Retry.Tools.Census
public import IsaWitness.Cycle.Retry.Bind.InvDefs
public import IsaWitness.Cycle.Proof.S3CensusEncFinalV2

/-! # RegistryV2: the V2 census binding (D368)

Opts the LAND-CLOSE V2 census into `RegistryV2.Census` with no residual:
- over `Inv.snapshot inv` (`Bind.InvDefs`): an inventory as a registry snapshot.
- `censusV2_full`, `censusEncV2_full`, `drawsV2_full`: certificates over `snapshot fullInventory`.
- `censusV2_of_hyp` and the like: transport to the inventory of any `S3Hyp` (`S3HypBase.invCanon`)
    by `Census.restrict`.
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
    IsaWitness.Std.RegistryV2.Inv

namespace IsaWitness.Std.RegistryV2.Bind
set_option autoImplicit false

/-- The V2 census condition (lane-a2 / burn-5): no defect implies the revised write clause. -/
local notation "CensusQV2" =>
  (fun {α : Type} (u : State) (c : Call
      α) => NoDefectQ u c → WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c)

public section

theorem lookup_snapshot (inv : InventoryWitnesses) (f : Form) : lookup (snapshot
    inv) f = inv f := by
  unfold lookup Inv.snapshot
  cases inv f <;> rfl

/-- An `S3Hyp` inventory keeps `fullInventory`'s exact payload at every present form. -/
theorem snapshot_sub {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor}
    (H : S3Hyp inv s c acc) :
    ∀ f w, lookup (snapshot inv) f = some w → lookup (snapshot
        fullInventory) f = some w := fun f w h => by
  rw [lookup_snapshot] at h ⊢; exact H.invCanon f w h

/-- **V2 census over the full inventory**, no residual. -/
theorem censusV2_full : Census (snapshot fullInventory) (fun _ w => PartTakenCensusOK2 CensusQV2
    w) :=
  fun f w h => S3PartTakenCensusV2.inventory_census2_v2 S3CensusSlowV2.censusSlowV2_proved f w
    (by rw [lookup_snapshot] at h; exact h)

/-- **Draw safety over the full inventory**, no residual. -/
theorem drawsV2_full : Census (snapshot fullInventory) (fun _ w =>
    ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case
        w.spec.Fields), cs ∈ w.spec.cases →
      ∀ fields, (cs.prog real fields).DrawsSafe) :=
  fun f w h => S3PartTakenCensusV2.drawsSafe_fullInventory_free f w (by rw [lookup_snapshot] at h;
      exact h)

/-- The V2 census for the inventory of any `S3Hyp`. -/
theorem censusV2_of_hyp {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3Hyp inv s c acc) :
    Census (snapshot inv) (fun _ w => PartTakenCensusOK2 CensusQV2 w) :=
  censusV2_full.restrict (snapshot_sub H)

/-- **V2 census with field ranges** (`CensusEncQV2`) for the inventory of any `S3Hyp`, no
residual. -/
theorem censusEncV2_of_hyp {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3Hyp inv s c acc) :
    Census (snapshot inv) (fun _ w => PartTakenCensusOK2
      (fun {α : Type} (u : State) (c : Call α) =>
        (NoDefectQ u c → WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u c) ∧ EncQ u c) w) :=
  fun f w h => S3PartTakenCensusV2.census_enc_v2 inv s c acc H f w (by rw [lookup_snapshot] at h;
      exact h)

/-- Draw safety for the inventory of any `S3Hyp`. -/
theorem drawsV2_of_hyp {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3Hyp inv s c acc) :
    Census (snapshot inv) (fun _ w =>
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case
          w.spec.Fields), cs ∈ w.spec.cases →
        ∀ fields, (cs.prog real fields).DrawsSafe) :=
  drawsV2_full.restrict (snapshot_sub H)

end

#print axioms censusV2_full
#print axioms drawsV2_full
#print axioms censusEncV2_of_hyp

end IsaWitness.Std.RegistryV2.Bind
