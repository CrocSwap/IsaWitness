/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Release.Export.D2049.SvebKit6
public import IsaWitness.Release.TwoRun.TablesPres

/-!
# `Release.Export.D2049.SvebKit29`: D2049 witnesses for the code-leaf step (D2376 3c-1)

`SvebFetchLeaf.fetch_leaf_step` and `fetchLeaf_of_taken` at the sealed state
`IscSealWitness.stS` (`SvebKit6`'s configuration `c0`), at VA `0`, whose EL0 fetch translation
really succeeds (`SvebKit29a.clr_ok`), with no residual (kernel evaluation).
`fetch_leaf_step`'s descriptor step is a real one (reviewer-2): the hardware AF update of the fetch
leaf, from `mClr` (the leaf's AF cleared) to `stS`'s memory. This file holds the definitions and
the leaf facts; the `fetch_leaf_step` witness is in `SvebKit29w`, the facts that the step is real
(`clr_ok`, `clr_af`) in `SvebKit29a`, and `fetchLeaf_of_taken`'s non-reflexive run `sC → stS` in
`SvebKit29b` (split for rwcheck C4: each kernel evaluation of the walk costs seconds).
-/

@[expose] public section
set_option autoImplicit false

namespace IsaWitness.Release.Export.D2049.SvebKit29
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Release.Export.IscSealWitness (stS)
open IsaWitness.Release.Export.D2049.SvebKit6 (fa c0 c0_eq descStep_refl)

/-! ### A real AF step on the fetch leaf (reviewer-2: a non-identity `DescStep`)

`stS` has hardware AF on (`c0.ha`) and its code leaf's AF set. `mClr` is `stS`'s memory with
that leaf's AF bit (descriptor bit 10: byte 1, bit 2, little-endian) cleared; the step
`mClr → byteC` is exactly the hardware AF update of the leaf, and every other descriptor the walk
reads is unchanged. -/

/-- The fetch leaf's descriptor address at `stS`, VA `0`. -/
noncomputable def leafA : Nat :=
  ((translate c0 IsaWitness.Release.Export.IscSealWitness.byteC fa 0#64).leaf.map
    (fun x => x.2.1)).getD 0

/-- `stS`'s memory with the fetch leaf's AF bit cleared. -/
noncomputable def mClr (x : Nat) : BitVec 8 :=
  if x = 0x3001 then IsaWitness.Release.Export.IscSealWitness.byteC x &&& ~~~(4#8)
  else IsaWitness.Release.Export.IscSealWitness.byteC x

theorem ha0 : c0.ha = true := by decide +kernel

theorem clr_res : (translate c0 mClr fa 0#64).residuals = [] := by decide +kernel

theorem clr_leaf : readDesc IsaWitness.Release.Export.IscSealWitness.byteC c0.ee leafA =
    readDesc mClr c0.ee leafA ||| (1#64 <<< 10) := by decide +kernel

end IsaWitness.Release.Export.D2049.SvebKit29
