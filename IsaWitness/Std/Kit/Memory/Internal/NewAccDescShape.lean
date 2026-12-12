/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Mem
set_option autoImplicit false

/-- State-independent factorization for descriptor builders. Retain the seed's
unspecified fields and leave all security and MPAM calls in source order. -/
public theorem newAccDesc_shape (kind : AccessType) :
    NewAccDesc kind = (do
      let seed ← undefined_AccessDescriptor (← occLabel 769) ()
      let p ← readReg Register.PSTATE
      let q ← readReg Register.PSTATE
      let sec ← SecurityStateAtEL q.EL
      let label ← GenMPAMcurEL kind
      pure { seed with
        acctype := kind, el := p.EL, ss := sec, mpam := label,
        acqsc := false, acqpc := false, relsc := false, limitedordered := false,
        exclusive := false, rcw := false, rcws := false, atomicop := false,
        nontemporal := false, read := false, write := false, pan := false,
        nonfault := false, firstfault := false, first := false, contiguous := false,
        streamingsve := false, ls64 := false, mops := false, a32lsmd := false,
        tagchecked := false, tagaccess := false, transactional := false }) := by
  rfl

end IsaWitness.Std.Mem
