/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Run
/-! The 46-cycle Local fast path of lean_dec_ref_cold + mi_free: the run, exact prefixes, and
return to the caller (D2309 C3). -/
