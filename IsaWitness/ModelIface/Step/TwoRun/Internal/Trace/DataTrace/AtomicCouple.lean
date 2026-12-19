/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.AtomicCasCut

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
namespace TypedMem

theorem coupleCAS {H : Handler} {s f t g : State} {va : BitVec 64}
    {n : Nat} {acc : AccessDescriptor} {cmp op old : BitVec (8 * n)}
    {k : BitVec (8 * n) → Prog} (cas : acc.modop = .MemAtomicOp_CAS)
    (hr : (Mem.Call.atomic va cmp op acc).run s = .ok old t)
    (flat : H (.mem (.atomic va cmp op acc)) f = .ok old g)
    (cut : if cmp = old then
      let L := [(false, va, n), (true, va, n)]
      MemFaultCutV3 s t L (accBytes L).length (byteWrites va op n)
    else
      let L := [(false, va, n)]
      MemFaultCutV3 s t L (accBytes L).length [])
    (next : CutCoupled H plainAccsR atomicWritesR (k old) t g) :
    CutCoupled H plainAccsR atomicWritesR
      (.call (fun _ => .mem (.atomic va cmp op acc)) k) s f := by
  refine CutCoupled.call_ok (v := old) (t := t) flat hr ?_ next
  have h := cas_log f.regs va acc cmp op old cas
  dsimp only at h
  rw [show plainAccsR _ _ _ = _ from congrArg Prod.fst h,
      show atomicWritesR _ _ _ = _ from congrArg Prod.snd h]
  split at cut <;> rename_i he <;> simp only [he, ↓reduceIte] <;> exact cut.1

end TypedMem
end IsaWitness.Std.Leak
