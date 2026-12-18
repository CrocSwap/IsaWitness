# C1 Push witness coverage

| Id | Obligation | Status | Owner |
|---|---|---|---|
| W-Cover | Branch coverage (D2157). `Push.summary` requires `PreAt FastX`. The target has reference count 1 and size strictly below capacity. `Push.StateWitT.taggedWitness` covers this in-place append only. Growth and shared-array copying are outside the claim. | Covered for the fast path | linecert-fam |

The D2477 witness combines the PIE base `0xaaaad5a40000` and TBI0 enabled in one
model state. It uses generated tables and RAM, untagged heap pointers, and zero
TLS and return address. This is a T3 candidate pending Doug's ruling. A caller
must still establish the summary hypotheses for its own state.
