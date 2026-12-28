# Amendment D4764: a read of FPCR in model v11

Three frozen modules change. `d4764-model-v11.diff` holds the exact changes.

* `ModelIface/Core/Interface/ModelFacts/Kit/SysTableFpGate.lean`, the fact `fpcrRead_gate`: a program that reads
  FPCR gets the stored value, without the bits that always read as 0, or the same value with the fields LEN and
  STRIDE 0. The old fact said that it always gets the stored value. Approved by name (D4817).
* `Chip/Interface/GB10.lean`: one comment, on what the kernel does for erratum 4193781. No statement changes.
* `Chip/Interface/Profile.lean`: one comment, on what `CoreMatches` does not ask. No statement changes.

Reason for the first: the two core types of a GB10 differ in these two fields, and Linux can move a program
between them.
