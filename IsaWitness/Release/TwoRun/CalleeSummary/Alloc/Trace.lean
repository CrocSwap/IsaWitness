/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.View
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.MrsCycle
public import IsaWitness.Release.Export.CalleeSummary.Defs
public import IsaWitness.Release.Export.ReadReadyView
/-! Warm entry data conditions and per-cycle invariant. All load checks below use the
entry byte view after the preceding explicit writes. -/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
set_option autoImplicit false

open Push.Ent (le)
namespace Ent

def Reads {n : Nat} (e : Ent) (k : Nat) (a : BitVec 64) (val : BitVec n) : Prop :=
  ∀ j < n / 8, e.viewAt k (a + BitVec.ofNat 64 j) = some (le val j)

structure Ok (e : Ent) : Prop where
  warm : e.base ≠ 0#64
  spAl : e.sp.toNat % 16 = 0
  spLo : 32 ≤ e.sp.toNat ∧ e.sp.toNat ≤ 2 ^ 55
  tlsAl : (e.tls + 32#64).toNat % 16 = 0
  tlsLo : (e.tls + 32#64).toNat + 16 ≤ 2 ^ 55
  slotAl : e.slot.toNat % 8 = 0
  slotLo : e.slot.toNat + 8 ≤ 2 ^ 55
  pgAl : e.pg.toNat % 8 = 0
  pgLo : e.pg.toNat + 20 ≤ 2 ^ 55
  baseAl : e.base.toNat % 8 = 0
  baseLo : e.base.toNat + 8 ≤ 2 ^ 55
  code : ∀ i < codeLen, ¬ e.foot (entry + BitVec.ofNat 64 i)
  pairLo : e.Reads 10 (e.tls + 32#64) e.counter
  pairHi : e.Reads 10 (e.tls + 32#64 + 8#64) e.heap
  page : e.Reads 13 e.slot e.pg
  head : e.Reads 15 (e.pg + 8#64) e.base
  link : e.Reads 17 e.base e.next
  count : e.Reads 18 (e.pg + 16#64) e.used
  saved : e.Reads 24 (e.sp - 16#64) e.g0[19]
  fp : e.Reads 25 (e.sp - 32#64) e.g0[29]
  lr : e.Reads 25 (e.sp - 32#64 + 8#64) e.g0[30]

end Ent

structure Inv (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop where
  gpr : s.regs.gpr = e.gAt k
  sp : s.regs.SP_EL0 = e.spAt k
  sys : Agree sysLocs (seeReset s0).regs (seeReset s).regs
  view : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? (seeReset s) q = e.viewAt k q
  code : Step.CodeImg (seeReset s) entry codeLen img
  rdd : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)
  wna : ∀ r ∈ e.stores, WriteNoAlias (seeReset s) r.1 r.2
  wr : ∀ r ∈ e.stores, ∀ i < r.2,
    (el0Write? (seeReset s) (r.1 + BitVec.ofNat 64 i)).isSome
  nl : ∀ r ∈ e.loads, ∀ i < r.2,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (r.1 + BitVec.ofNat 64 i)
  cfg : ∀ q, cfgAt (seeReset s) q = cfgAt (seeReset s0) q
  fgt : Step.FgtTpidrOff (seeReset s).regs
  tls : ArmFull.Register.TPIDR_EL0.get (seeReset s).regs = e.tls

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
