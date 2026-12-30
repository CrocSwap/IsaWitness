# The write of an atomic instruction carries no acquire mark

One line in two frozen modules, the same in both: in the fact about an atomic instruction after its read,
the write gets the access descriptor with `acqsc := false`. The model does this since the change "the read of
an atomic carries only acquire, its write only release". `atomic-write-mark.diff` is the signed difference.
