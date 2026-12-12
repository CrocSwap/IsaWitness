# Checking the source rank bridge

Start at the IsaWitness root with the index extracted as in README.md, warm
dependencies, a fresh scratch directory and the bounded GB10 fleet scope.

    python3 tools/registry_v2/bridge.py "$work/index.json" "$work/bridge"
    python3 tools/registry_v2/bridge_audit.py "$work/index.json" "$work/regions.json"
    lake build IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.SelectedRun
    lake build IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.MvniBoundary

The first script reifies the checked sites into Route lists. Each view lemma
proves the same tests in the same order on every word. The certificate proofs
subdivide descriptors along reserved bits and keep the lower bound on SEE.
LegacyAligned uses the exhaustive Form eliminator. SveAligned checks the eight
extra patterns. The script compares 219 files byte for byte. The remaining
modules contain definitions, shared proofs, the stateful link, the UDF and
immediate pilots and the MVNI boundary. See dispatch.md for source generation.

The audit computes word regions using exact bit-mask intersection and
subtraction, at every floor where the enabled sets can change. A floor of -1
represents all values below every positive source rank. For descriptors with
no minimum, -1 is also a representative lower endpoint. A forward witness
means the classifier selected this key and Sail selected a different rank or
missed. A reverse witness means Sail selected this rank and the classifier
did not return this key. Both directions are checked independently. Empty
regions and unreachable states are different questions.

For the pinned index there is one forward difference without the floor check,
MVNI at SEE 82. Requiring the lower bound eliminates it. There are 27 keys
with reverse differences. The audit also checks the stronger containment of
each unreserved descriptor region in the corresponding source region at its
minimum SEE, before classifier priority. Raising SEE can only remove earlier
competitors until the selected rank itself is suppressed.

The Lean theorem Bridge.selected_run_with_rank links a classified, allowed,
ready hit to its actual selected rank, handler, program result and effects.
It uses the entering state for SEE. The Python audit supplies no premise.
No implication from an arbitrary source hit back to classifier coverage is
claimed. FSQRT remains excluded.
