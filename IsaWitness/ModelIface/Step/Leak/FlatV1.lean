/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatMain

/-!
# MemCallFlatV1: the public interface (lane A census A27)

The single import for the flat-memory refinement of the `MemV1` memory calls. The proofs live in
`Leak/Internal/Leak/Flat/*`; this module re-exports their statements and the definitions they
    mention, all in
namespace `IsaWitness.Std.Leak`.

* `MemCallFlatV1` / `memCallFlatV1`: a `MemV1` call (`read`, `readP`, `write`, `writeP`, `writePO`,
  `setExclusive`, `exclusivePass`) that returns `v` from `s` to `t`, under `MemCallReady c s`,
  `El0PAInjOn s` (the written VAs) and `DescDisjoint s`. Its read bytes are visible (`RealByte s`).
      For every flat
  memory `f` that agrees with the user view on the read bytes, some `f'` is the flat step's result
      (`FlatStep`:
  the little-endian value `leVal` for reads, `leStore` for writes, `f` itself for the
      monitors). The user view of
  `t` shows `f'` on the written bytes, and every other lower-half (bit 55 clear) user-view byte is
      unchanged,
  except tagged aliases of a written byte (equal bits 0..55).
* `MemCallReady`: the plan side conditions per call. These are `ReadReady` / `WriteReady`
    (translation scope of
  every byte, a successful plan avoiding MMIO and the walked descriptors, little-endian, no address
      wrap, lower
  half), and `MonReady` for the exclusive monitors (scope of the monitor access, successful
      translation, lower
  half).
* `El0PAInjOn s S` (A48): no EL0 data translation of a VA that differs from one in `S` below bit 56
    reaches its PA.
* `DescDisjoint s`: no EL0 data PA overlaps a descriptor that a data walk reads.

Not covered: atomics (`MemCallFlatV1R`, queued), error paths, SVE (A27-S).
-/
