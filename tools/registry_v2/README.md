# Registry V2 local inventory pilot

The pilot builds one inventory census from local witness proofs. Only Lean
acceptance of the generated module establishes its statement. The generator
does not prove decoder correspondence, justify exclusions or certify retries.

## Reproduce from the repository root

The decoder producer lives at the pinned generator revision below. It has
the same model/ArmFull tree as the pilot. Extract it into a new scratch path.
Run on GB10 in the usual bounded fleet scope.

    work=$(mktemp -d)
    rev=c7ccafc1625e5a3a8350d692c2783725daa844ea
    git archive "$rev" model/ArmFull tools/{gen_inventory.py,gen_noninventory.py,module_header.py,ledger.py,instruction-inventory.json,inventory-additions.tsv} IsaWitness/Std/Base/Inventory/Defs.lean IsaWitness/Std/Cycle/NonInventory.lean | tar -C "$work" -xf -
    (cd "$work" && python3 tools/gen_inventory.py --decoder-index > index.json)
    base=tools/registry_v2
    python3 -B "$base/check.py" "$work/index.json"
    python3 -B "$base/generate.py" "$work/index.json" "$base/pilot.tsv" "$work/out"
    cmp "$work/out/Generated.lean" IsaWitness/Std/Cycle/RegistryV2/Pilot/Generated.lean
    lake build IsaWitness.Std.Cycle.RegistryV2.Pilot.Generated

The manifest names group and root, witness namespace, module under
IsaWitness.Std.Cycle.RegistryV2 and theorem under IsaWitness.Std.RegistryV2.
The model and policy (PartTakenQ) are fixed for this pilot. The assembler
emits explicit Form constructors from the pinned root names. Swapping two
payloads of different forms is a Lean type error. A new snapshot uses its
own output module and theorem name. Keep published snapshots immutable.

The two report files have different meanings.

* slots.tsv contains 2,812 named sites, ten group ends including two empty
  groups and a decoder end. All partition obligations remain OPEN.
  Submitted means only that the manifest names a proof. FSQRT is the V1
  unsupported singleton. Outside V1 never implies a permitted exclusion.
* pairs.tsv contains 151 within-group raw mask intersections before
  priority, SEE, features or guard reasoning. This diagnostic cannot stand
  in for the actual retry relation or a proof of edge completeness.

## Measurements

On GB10 with two Lean threads and a warm dependency cache, adding SBCS to
the four tested payloads built its leaf in 1.2 s and the generated card in
1.1 s (7.16 s Lake wall). The SHA-256 checksums of all 22 prior RegistryV2
trace files stayed unchanged. For a proof-body edit, a scratch copy of the
SBCS leaf used a local have followed by exact. Replacing it with direct
exact rebuilt only that leaf (968 ms, 2.94 s Lake wall), with all 24
published trace files unchanged. These are single observations. The proof
edit preserves the elaborated result up to trivial local binding. Changes
to exposed data, an interface, or a theorem statement need separate tests.

The V1 bridge still depends on Form, uses classical equality for registry
updates, and imports existing proof modules at assembly. It is not the
executable decoder. The stable generic tools accept arbitrary key types.
