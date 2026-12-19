/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecLdpX

/-! Paired decode of a signed-offset load with a non-SP base. -/

public section
export IsaWitness.Release.TwoRun (ldp_decodeExecute_spairWX ldp_decodeExecute_spairRX)
export IsaWitness.Release.TwoRun.DecodePX (sldpOffset_decode_pair_at_ns_PX
  spairE_pairLoadProg_at_ns_PX spair_draw draw_bits draw_range02 draw_accDesc)
