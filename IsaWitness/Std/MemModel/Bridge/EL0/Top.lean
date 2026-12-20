/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.EL0.Cone.C019
public import IsaWitness.Std.MemModel.Bridge.EL0.Spe
public noncomputable section
/-!
# The top of the cycle from `EL0` (D2743): `__DecodeExecute`, `__InstructionExecute`, `__TopLevel`

`__DecodeExecute` catches an SEE error and retries `__TryDecodeExecute` from the state it was
raised in; `ZPS` records that such a state is at `EL0`, so the retry is proved from `EL0`. From
`EL0` (AArch64, `PSTATE.nRW = 0`) `__FetchInstr` returns the A64 encoding, so only the A64 decode
is reached: `GenX.__DecodeExecute` takes `enc = __A64`, and `zp_fetch_bind` is the rule the
generator uses at `__FetchInstr pc >>= k`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)

set_option Elab.async false
set_option maxRecDepth 100000

namespace IsaWitness.Std.MemModel.Bridge.EL0

set_option maxHeartbeats 4000000 in
/-- From `EL0`, `__FetchInstr` returns the A64 encoding. -/
theorem fetch_a64 (pc : BitVec 64) (s : St) (hs : EL0 s) (r : __InstrEnc × BitVec 32) (t : St)
    (h : (__FetchInstr pc : M _) s = .ok r t) : r.1 = .__A64 := by
  unfold __FetchInstr at h
  zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep
  obtain ⟨w, u, h1, h⟩ := ok_bind h
  have hw : w.nRW = 0#1 := by cases h1; exact hs.2.1
  have hc : (w.nRW == 0#1) = true := by rw [hw]; rfl
  simp only [hc, ite_true] at h
  repeat (obtain ⟨_, _, _, h⟩ := ok_bind h; try dsimp only at h)
  cases h; rfl

/-- The fetch rule: from `EL0`, `__FetchInstr pc >>= k` continues at an A64 encoding. -/
theorem zp_fetch_bind {C : St → Prop} {β : Type} (pc : BitVec 64)
    (k : __InstrEnc × BitVec 32 → M β) (hk : ∀ i, ZPS EL0 C (k (.__A64, i))) :
    ZPS EL0 C ((__FetchInstr pc : M _) >>= k) :=
  zp_bind_dep EL0 _ k (fun r => r.1 = .__A64) (Gen.ArmFull.Functions.__FetchInstr pc)
    (fun s hs r t h => fetch_a64 pc s hs r t h)
    (fun r hr => by
      obtain ⟨e, i⟩ := r
      simp only at hr
      subst hr
      exact hk i)

/-- `__DecodeExecute` at the A64 encoding, from `EL0`: the SEE retry runs from `EL0`. -/
theorem GenX.ArmFull.Functions.__DecodeExecute {real : Type} [SailReal real]
    (enc : __InstrEnc) (instr : BitVec 32) (h : enc = .__A64) :
    ZPS EL0 TT (_root_.ArmFull.Functions.__DecodeExecute (real := real) enc instr : M Unit) := by
  subst h
  unfold _root_.ArmFull.Functions.__DecodeExecute
  refine zp_sailTryCatch imp_ET _ _ ?_ (fun u hu => ?_) (fun u hu => ?_)
  · unfold _root_.ArmFull.Functions.__TryDecodeExecute
    exact GenX.ArmFull.Functions.ExecuteA64 instr
  · dsimp only
    rw [hu]
    exact zp_throw (Sail.Error.User u) (throwOK_N _ _ hu)
  · dsimp only
    rw [hu]
    unfold _root_.ArmFull.Functions.__TryDecodeExecute
    exact GenX.ArmFull.Functions.ExecuteA64 instr

#z_soft
#z_direct_fn ArmFull.Functions.__InstructionExecute
#z_direct_fn ArmFull.Functions.__TopLevel

end IsaWitness.Std.MemModel.Bridge.EL0
