/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneReach
public import IsaWitness.Chip.GB10.SveWordWitness

namespace IsaWitness.Chip.GB10
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

public theorem sve_stage_one_sat (w : BitVec 32) (k : Key model) (q : Query)
    (eq : q.word = w) (sel : (decoder Empty).select q = some k)
    (h : w ∈ [0x0420e3e6#32,0x25221fe0,0x25221cc1,0xa400a020,0xa401a421,0xe400e000,0xe401e401]) :
    SveStageOneSat w k := by
  obtain ⟨_,_,_,_,_,_,H,mem,matched,_,reach⟩ := sve_word_witness w h
  exact sve_stage_one_of_reach w k q eq sel H mem matched reach

end IsaWitness.Chip.GB10
