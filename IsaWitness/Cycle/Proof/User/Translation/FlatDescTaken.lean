/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.FlatInjRead
public import IsaWitness.Cycle.Proof.User.Translation.RawWalkFrame
public import IsaWitness.Cycle.Interface.Kit

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Leak IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]

/-- Transport writable-domain `El0PAInjOn` across `TakenInv` when the domain predicate
evaluates `(el0WritePA? _ x).isSome` at the new state. -/
theorem writable_inj_of_taken {s t : State} {S : BitVec 64 → Prop}
    (h : El0PAInjOn s (fun x => S x ∧ (el0WritePA? s x).isSome))
    (inv : TakenInv s t) (same : ∀ q, cfgAt t q = cfgAt s q) :
    El0PAInjOn t (fun x => S x ∧ (el0WritePA? t x).isSome) := by
  intro x y pa hx hy ex ey
  have exs := el0WritePA_before inv (same x) ex
  have eys := el0WritePA_before inv (same y) ey
  exact h x y pa ⟨hx.1, by simp [exs]⟩ ⟨hy.1, by simp [eys]⟩ exs eys

/-- Transport writable-domain `El0PAInjOn` to any `ExecInvW` state. -/
theorem writable_inj_of_execInvW {W : Footprint} {sX u : State} {S : BitVec 64 → Prop}
    (h : El0PAInjOn sX (fun x => S x ∧ (el0WritePA? sX x).isSome))
    (hi : ExecInvW W sX u) :
    El0PAInjOn u (fun x => S x ∧ (el0WritePA? u x).isSome) :=
  writable_inj_of_taken h hi.1.1.2.2.2.2.2 hi.1.1.2.2.2.2.1

/-- Transport `DescDisjoint` across `TakenInv` whenever walk descriptors change only in AF/DB. -/
theorem descDisjoint_of_taken_flags [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    {s t : State} (h : DescDisjoint s) (inv : TakenInv s t)
    (same : ∀ q, cfgAt t q = cfgAt s q)
    (baseAlign : ∀ va c, cfgAt s va = some c → c.tableBase0 % 8 = 0)
    (flags : ∀ va c, cfgAt s va = some c →
      ∀ d, d % 8 = 0 → FlagsOnly (readDesc (memOf s) c.ee d) (readDesc (memOf t) c.ee d)) :
    DescDisjoint t := by
  intro va1 va2 c2 pa1 hp1 hc2 reads res hw r hr
  rw [same] at hc2
  have hp1s := el0WritePA_before inv (same va1) hp1
  have hreads := rawWalk_reads c2 (memOf s) (memOf t) va2 (flags va2 c2 hc2)
    4 c2.startLevel c2.tableBase0 {} {} (baseAlign va2 c2 hc2)
  rw [hw] at hreads
  generalize heq : c2.walkFrom (memOf s) va2 4 c2.startLevel c2.tableBase0 {} = w at hreads
  obtain ⟨reads0, res0⟩ := w
  change reads = reads0 at hreads
  subst reads
  exact h va1 va2 c2 pa1 hp1s hc2 reads0 res0 heq r hr

end IsaWitness.Cycle.Proof.User.Translation
