# The `hexc` premise of the LDP decode rules is vacuous at EL0 labels (btypenext, 2026-12-17)

Endorsed by reviewer-2 as HIGH.

**What is wrong.** The LDP decode rules take `hexc : SPairM er S S S Eq (Call.exc
spAlignmentFault).run (…)`. These are `MemReadDecodeP.spairE_pairLoadProg_at_ns_P`,
`sldpOffset_decode_pair_at_ns_P`, `CycleDecLdpR.ldp_decodeExecute_spairR/Y` and
`CycleDecLdpW.ldp_decodeExecute_spairW`. The error case of `SResRel` asks for `SLow S` at the
error state. `AArch64_SPAlignmentFault` is an exception entry: `AArch64_TakeException` leaves EL0,
then throws `Error_ExceptionTaken`. So if `S.sinv` pins EL0 (CT0's `LtbCoreM`, through
`Debug.UserCtx`), no pair satisfies `hexc`, and the rules are vacuous at that `S`.

**Possibly affected.** The launch-1 exports that take the same `hexc` at `LoadTableInv r₀`:
`TwoRunLdpDischarged` and `TwoRunLoadDischarged(Ns/Ext)`. reviewer-2 asked launch-1 to check
whether `SysBaseline r₀` can hold at the post-exception state.

**Fix for a non-SP base (CT0 LDP words, `Rn ∈ {0, 1}`).** `hexc` is used only on the
`Rn = 31` branch. `Release/Export/TwoRunCycleLdpX.lean` (`ldp_decodeExecute_spairWX/RX`,
`sldpOffset_decode_pair_at_ns_PX`) takes `hRn31 : Rn.toNat ≠ 31` in its place. It also drops
`hundef`, the full `SUndefPair`: the program draws only `.model .AccessDescriptor`, `.bits`
and `.range 0 2`, and these pair at every label (`spair_draw`).

**Ledger.** L1 (`spairW`) and L2 (`spairR/Y`) stay OPEN, marked "hexc vacuous at EL0
labels". CT0 uses `spairWX`.

**Not fixed: an SP base.** A prefix with `Rn = 31` needs a real treatment of the SP-alignment
fault.
