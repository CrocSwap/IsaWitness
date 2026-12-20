/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.OrigS
public import IsaWitness.Std.MemModel.Bridge.EL0.Top

@[expose] public noncomputable section
/-!
# D2758: the spine rules of `OrigS` at the top of the cycle

`__DecodeExecute` catches an SEE error and retries `__TryDecodeExecute` from the state it was
raised in; `OSee` puts that state in the entry predicate `E`, so the retry is proved from `E`
(`origS_decodeExecute`). From an `OEL0` state (AArch64) `__FetchInstr` returns the A64 encoding
(`EL0.fetch_a64`, through `el0_of_oel0`), so only the A64 decode is reached (`origS_fetch_bind`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

/-- An `OEL0` state satisfies the `EL0` bridge predicate. -/
theorem el0_of_oel0 {s u : State} {m : Mem} (h : OEL0 s m u) : EL0.EL0 u :=
  ⟨oel0_el h, oel0_nrw h, oel0_idle h, oel0_speOff h⟩

/-- `__FetchInstr pc >>= k` from `E` (implying `OEL0`): `k` is needed only at the A64 encoding. -/
theorem origS_fetch_bind {E B C : OPred} {β : Type} (hEO : OImp E OEL0) (pc : BitVec 64)
    (k : __InstrEnc × BitVec 32 → M β)
    (hf : OrigS E E B (__FetchInstr pc : M (__InstrEnc × BitVec 32)))
    (hmrk : ∀ r, MemReify (k r)) (hk : ∀ i, OrigS E B C (k (.__A64, i))) :
    OrigS E E C ((__FetchInstr pc : M _) >>= k) :=
  origS_bind_post B _ k (fun r => r.1 = .__A64)
    (fun s m u r t hu _ h => EL0.fetch_a64 pc u (el0_of_oel0 (hEO s m u hu)) r t h) hf hmrk
    (fun r hr => by
      obtain ⟨e, i⟩ := r
      simp only at hr
      subst hr
      exact hk i)

/-- `__DecodeExecute` at the A64 encoding from `E`: the SEE retry runs from `E`. -/
theorem origS_decodeExecute {E : OPred} {real : Type} [SailReal real] (hET : OImp E OTT)
    (instr : BitVec 32)
    (hX : OrigS E E OTT (ExecuteA64 (real := real) instr : M Unit)) :
    OrigS E E OTT (__DecodeExecute (real := real) .__A64 instr : M Unit) := by
  unfold __DecodeExecute
  refine origS_sailTryCatch hET _ _ ?_ (fun u hu => ?_) (fun u hu => ?_)
  · unfold __TryDecodeExecute
    exact hX
  · dsimp only
    rw [hu]
    exact origS_throw (Sail.Error.User u) (othrowOK_N _ _ _ hu)
  · dsimp only
    rw [hu]
    unfold __TryDecodeExecute
    exact hX

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
