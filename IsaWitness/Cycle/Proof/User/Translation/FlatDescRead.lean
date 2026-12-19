/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.FlatInjRead
public import IsaWitness.Cycle.Proof.User.Translation.RawWalkFrame
public import IsaWitness.Cycle.Proof.S3V2.MemState
public import IsaWitness.Cycle.Interface.UserMemFetch

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Leak IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]

variable [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

theorem desc_of_update {s t : State} {x : BitVec 64} {c : Cfg} {ac : Access} {alt : Alt}
    (cx : cfgAt s x = some c) (ha : alt ∈ (translate c (memOf s) ac x).alts)
    (mem : t.mem = applyUpdate c.ee s.mem alt.update)
    (inv : TakenInv s t) (same : ∀ v, cfgAt t v = cfgAt s v) (h : DescDisjoint s) :
    DescDisjoint t := by
  intro y va k pa hp cv r res hw d hd
  rw [same] at cv
  have he := rawWalk_update cx cv ha mem
  rw [hw] at he
  have old := el0WritePA_before inv (same y) hp
  generalize eq : k.walkFrom (memOf s) va 4 k.startLevel k.tableBase0 {} = w at he
  obtain ⟨reads, result⟩ := w
  change r = reads at he
  subst r
  exact h y va k pa old cv reads result eq d hd

theorem readPost_frame
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    {s t : State} {x : BitVec 64} {c : Cfg} {ac : Access} {n : Nat} {v : BitVec (n * 8)}
    (cx : cfgAt s x = some c)
    (post : Mem.Store.ReadPost s (translate c (memOf s) ac x) c.ee n v t) :
    (DescDisjoint s → DescDisjoint t) ∧
    ∀ P, El0PAInjOn s P → El0PAInjOn t P := by
  have base : TakenInv s s :=
    ⟨rfl, fun _ h => (h rfl).elim, fun _ _ _ _ _ _ =>
      ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩, fun _ h => h⟩
  have ti := takenInv_readPost' base cx post
  obtain ⟨alt, ha, _, _, _, _, _, hr, hm, _⟩ := post
  have cfg := fun y => hFT.cfgAt_regs_only s t y hr
  exact ⟨desc_of_update cx ha hm ti cfg, fun _ h => inj_of_taken h ti cfg⟩

end IsaWitness.Cycle.Proof.User.Translation
