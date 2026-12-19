/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.Tlb

@[expose] public section
namespace IsaWitness.Std.Tlb
set_option autoImplicit false

/-- A64 `TLBI` (SYS with L = 0, op0 = 01, CRn = 8). -/
def isTlbiWord (w : BitVec 32) : Bool := (w &&& 0xfff8f000#32) == 0xd5088000#32

/-- `DSB ISH` or `DSB SY` (the full barriers that complete a broadcast TLBI). -/
def isFullDsbWord (w : BitVec 32) : Bool := w == 0xd5033b9f#32 || w == 0xd5033f9f#32

/-- The barriers that complete `ev` on its issuer: `DSB ISH` / `DSB SY` for an inner-shareable op;
additionally
`DSB NSH` (0xd503379f) for a local (non-shareable) op, e.g. ASID rollover's `tlbi vmalle1; dsb nsh`.
-/
def dsbCompletes (ev : TlbiEvent) (w : BitVec 32) : Bool :=
  isFullDsbWord w || (!ev.innerShareable && w == 0xd503379f#32)

end IsaWitness.Std.Tlb
