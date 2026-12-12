/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Cycle.RegistryV2.Entry
public import IsaWitness.Std.Cycle.Proof.Sve.DropFinal
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteLandQ
public import IsaWitness.Std.Cycle.Proof.S3EsbInventoryBase
public import IsaWitness.Std.Cycle.Proof.S3CensusEncQ
public import IsaWitness.Std.Cycle.Proof.S3SeeClean

open Sail ArmFull IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
@[expose] public section

/-- Only the exception footprint uses the program with terminal writes erased.
The registry's Step and Effects and all remaining facts use the full program. -/
def census (_k : Key model) (e : Entry _k) : Prop :=
  ∀ c ∈ e.program.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).dropFinal.Writes s3DataLocs ∧
    (c.prog real x).ViewQuiet Exception.Iesb.entryReadLocs ∧
    (c.prog real x).Raises seeFreeKinds ∧
    (c.prog real x).CallArgs @CensusEncQSve (fun _ => True) ∧
    (c.prog real x).CallArgs @NotEsbCall (fun _ => True)

def draws (_k : Key model) (e : Entry _k) : Prop :=
  ∀ c ∈ e.program.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe

def encProgs (_k : Key model) (e : Entry _k) : Prop :=
  ∀ c ∈ e.program.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).CallArgs @SysEncQ (fun _ => True)

end
end IsaWitness.Std.RegistryV2.Sve
