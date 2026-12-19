/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Reads.Defs

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.ArchFacts
set_option autoImplicit false

/-- The registers a load at a public address needs public (see the module doc). -/
@[expose] noncomputable def memReadLocs : List Loc :=
  translationControlLocs ++ IsaWitness.Std.LdstKit.sysReads ++ [.bBitVec_64 .MDSCR_EL1]

/-- Every byte of every EL0 translation-table walk in `s` is public. -/
@[expose] noncomputable def TablesPublic (pubMem : Nat → Prop) (s : State) : Prop :=
  ∀ (va : BitVec 64) (c : Cfg) (acc : Access), cfgAt s va = some c →
    ∀ a ∈ (translate c (memOf s) acc va).reads, ∀ i < 8, pubMem (a + i)

end IsaWitness.Release.TwoRun
