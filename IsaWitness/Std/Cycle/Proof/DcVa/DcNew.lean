/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Defs.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
import all IsaWitness.Std.Kit.Memory.Internal.MpamEL0
import all IsaWitness.Std.Model.Regime

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
namespace IsaWitness.Std.Mem
set_option autoImplicit false

/-- One EL0 summary of NewAccDesc, parametric in the MPAM result and its
choice sites. In particular IC uses instruction labels even though its
translation is not a fetch. The seed draw at 769 precedes both queries. -/
public theorem dcNew_run (s : State) (k : AccessType) (label : MPAMinfo) (sites : List Nat)
    (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (hv : SecurityEncodingValid s.regs)
    (hmp : ∀ t : State, t.regs = s.regs →
      GenMPAMcurEL k t = .ok label (skipState sites t)) :
    NewAccDesc k s =
      .ok { newAccDescGPR0 (adDraw s) s.regs with acctype := k, mpam := label }
        (skipState sites (skipState (security0Sites s.regs) (bumpState 769 s))) := by
  let s1 := bumpState 769 s
  let t1 := skipState (security0Sites s.regs) s1
  have ht1 : t1.regs = s.regs := by simp [t1, s1, skipState_regs, bump_regs]
  unfold NewAccDesc
  simp only [bind_assoc]
  refine (bind_okS (occLabel_run 769 s)).trans ?_
  refine (bind_okS (adDraw_eq s)).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
  refine (bind_okS (securityStateAtEL_run' _ h0 s1 h32 hv)).trans ?_
  refine (bind_okS (hmp t1 ht1)).trans ?_
  rfl

end IsaWitness.Std.Mem
