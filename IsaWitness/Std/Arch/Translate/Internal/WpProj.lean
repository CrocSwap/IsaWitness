module
public import IsaWitness.Std.Arch.Translate.Internal.Det

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof

/-- The stage 1 walk parameters that the walk and `cfgAt` read: the fields `AArch64_GetS1TTWParams` assigns from
registers (the others keep their oracle draw). -/
abbrev wpProj (w : S1TTWParams) :=
  (w.tgx, w.txsz, w.tbi, w.tbid, w.e0pd, w.hpd, w.ha, w.hd, w.wxn, w.ee, w.mair, w.ps, w.d128, w.ds, w.pie, w.aie,
    w.mtx, w.haft, w.pnch)

end IsaWitness.Std.Translate.Proof
