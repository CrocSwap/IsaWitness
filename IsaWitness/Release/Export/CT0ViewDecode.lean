/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.ViewKeep
public import IsaWitness.Release.TwoRun.LdpDecodeOk
public import IsaWitness.ModelIface.Step.Export.TwoRunHaltedOff

/-!
# [X] `Release.Export.CT0ViewDecode`: card view frames and the `LDP` decode side (D2122 E1, E3)

* E1 (`Release.TwoRun.ViewKeep`): `ViewKeep s t` (`cfgAt`, EL0 read PAs and bytes kept; code
  images, normal leaves, fetchable PAs and `ReadDescDisjoint` carried forward) from each write
  kind: unchanged `cfgAt` and memory, unchanged registers and memory, a `SEE` write, an `X[d]`
  write, and a leaf access-flag update under `ReadDescDisjoint`; with `refl` and `trans`.
* E3: `ldp_decode_ok` (`Release.TwoRun.LdpDecodeOk`) and `haltedAt_false_of_debugOff`.
Not a CT0 claim.
-/

public section
export IsaWitness.Release.TwoRun.ViewKeep (ViewKeep ViewKeep.refl ViewKeep.trans
  viewKeep_of_cfg_mem viewKeep_sameRegs viewKeep_seeSet viewKeep_writeX64 viewKeep_leafUpdate)
export IsaWitness.Release.TwoRun.LdpDecodeOk (ldp_decode_ok)
export IsaWitness.ModelIface.Step.Export.TwoRunHaltedOff (haltedAt_false_of_debugOff)
