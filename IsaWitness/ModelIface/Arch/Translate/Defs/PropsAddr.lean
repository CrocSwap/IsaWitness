module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.PropsWalk

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.PropsAddr` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.PropsAddr`). -/

@[expose] public noncomputable section

namespace IsaWitness.Std.Translate
open ArmFull
set_option autoImplicit false
set_option maxHeartbeats 200000

/-- A configuration with every flag off, 4KB granule, `TxSZ = txsz`. -/
def cfgX (txsz : Nat) (tbi : Bool) : Cfg :=
  { regime := .Regime_EL20, tgx := .TGx_4KB, txsz := txsz, tbi := tbi, tbid := false, epd := false,
      e0pd := false,
    hpd := false, ha := false, hd := false, wxn := false, ee := false, oaBits := 48, lpa := false,
        ps52 := false,
    paMax52 := false, mair := 0, ttbr := 0, dcache := true, icache := true, contigFault := false,
        nTFault := false }

def accR : Access := { fetch := false, read := true, write := false, aligned := true }

end IsaWitness.Std.Translate
