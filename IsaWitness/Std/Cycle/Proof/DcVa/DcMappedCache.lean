/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.DcConstruct
public import IsaWitness.Std.Arch.Translate.Internal.L2.DcMappedAddr
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Model.Regime

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false

/-- A mapped DC or IC operation actually reaches its mapped address. This
uses the concrete constructor and carries the walk through its oracle draws. -/
public theorem dcMapped_cache {W : Footprint} {sX s : State} {c : Translate.Cfg} {va : BitVec 64} {pa : Nat}
    (hC : GapCtx W sX) (hs : ExecInvW W sX s) (hc : cfgAt s va = some c)
    (mapped : DcMapped c (memOf s) ⟨false, false, false, true⟩ va pa)
    (cr : CacheRecord) (size : Int) (k : AccessType) (hk : k = .AccessType_DC ∨ k = .AccessType_IC) :
    ∃ ad u, ((NewAccDesc k >>= fun a => pure { a with
      cacheop := cr.cacheop, cachetype := cr.cachetype, opscope := cr.opscope }) >>=
      fun acc => AArch64_TranslateAddress va acc true size) s = .ok ad u ∧
      IsFault ad = false ∧ ad.paddress.address.toNat = pa := by
  obtain ⟨acc,t,c',hrun,hr,hm,_,I,ha,hw⟩ := dcConstruct hC hs va cr k hk
  have ec : c' = c := Option.some.inj (I.cfg.symm.trans ((cfgAt_regs_only s t va hr).trans hc))
  subst c'
  have me : memOf t = memOf s := by unfold memOf; rw [hm]
  have ae : accessOf acc true = ⟨false, false, false, true⟩ := by
    unfold accessOf
    rw [I.kind.1, hw, ha]
    rcases hk with rfl | rfl <;> rfl
  rw [Regime.bind_okS hrun]
  exact dcMapped_run I (by rw [me, ae]; exact mapped) size

end IsaWitness.Std.Cycle.Proof.DcVa
