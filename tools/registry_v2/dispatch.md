# Reproducing the ordered Sail dispatcher

Use the indexed model revision and index extraction in README.md. Run from
the IsaWitness root on GB10, in a bounded fleet scope with warm dependencies.
Use a fresh scratch directory for each output.

    python3 tools/registry_v2/dispatch.py "$work/index.json" "$work/dispatch"
    lake build IsaWitness.Std.Cycle.RegistryV2.Model.Partition
    python3 tools/registry_v2/dispatch_controls.py "$work/controls"

The generator checks the model tree and index hash, compares the ranks and
roots in group call order, and asks Lean which definitions take a real carrier.
It regenerates 74 site lists and their source and first-site proofs plus the
four group chains and their proofs. It compares all 230 files byte for byte.
The remaining modules are handwritten, including the small Reserved group,
the two empty groups, the first-site law and the final assembly. Rank 661 has
a second word test. Its generated proof factors the two tests with a Boolean
lemma before applying definitional equality.

The second script reuses the built Partition setup in packages/Cycle. Two
original equations must pass. Four mutated equations must fail precisely at
their reflexivity proof. See controls.log for each failure. These tests detect
regressions in the proof method. The kernel-checked partition theorem is the
evidence for equality of actions. The scripts supply no proof of membership
in a particular registry or coverage by a particular policy.
