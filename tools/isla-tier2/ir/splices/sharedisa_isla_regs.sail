// SharedISA Isla input registers for the 7d05816 splice (Doug C21, C18).
// Sail -splice files may only contain specs and functions, so the one new
// input register lives in this extra source file, inserted right after
// src/prelude.sail by ir/gen.sh. No 7d05816 source file is edited.
// See sharedisa_isla_splice.sail for semantics.

register __sharedisa_exclusive_local_pass : bool
register __sharedisa_exclusive_global_pass : bool
register __sharedisa_exclusive_status : bits(1)
