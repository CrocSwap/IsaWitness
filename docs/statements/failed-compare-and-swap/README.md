# A compare-and-swap that fails

Two frozen modules, and the new definitions beside them. As we read Arm's manual (DDI 0487, issue M.c), a
compare-and-swap that fails may write the value that it has read back to the memory. Our model does not record that
write. So the assumptions about the chip now speak of executions with such writes.

* In the two frozen modules four assumptions get names that begin with `Logged`. Their text stays: they speak of the
  recorded events only.
* `ConformsRunMT`, `ConformsRunMTA`, `ConformsRunMTB` and `ConformsRunV2B` now stand in
  `IsaWitness/Release/Export/MemModelConformance.lean` and allow the write.

`failed-compare-and-swap.diff` is the signed difference of the two modules. `failed-compare-and-swap.lean.txt` is the
signed text of the new definitions. The static check compares it with the library, comments aside. It is meant to find
a change made by mistake. It is weaker than the freeze of the two modules: it accepts each definition wherever it
stands in the released modules.
