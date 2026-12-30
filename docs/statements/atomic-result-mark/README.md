# The mark of an atomic instruction that throws its result away

Four frozen modules. The descriptor of an access has the new field `noret`. It is false for ordinary loads and
stores and at the start of an atomic instruction. An atomic instruction sets it before its memory call: true if
the register for its result is 31 (`Rs` for `CAS`, `Rt` for `SWP` and `LDADD` and the like). The model does this
since its patch 019. `atomic-result-mark.diff` is the signed difference.
