/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.ReadMap
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadRead2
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

open ArmFull.Functions IsaWitness.Std.Mem.Store IsaWitness.Std.Translate.Proof

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]

variable [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

theorem readPost_readMap
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    {s t : State} {x : BitVec 64} {c : Cfg} {ac : Access} {n : Nat} {v : BitVec (n * 8)}
    (cx : cfgAt s x = some c)
    (post : Mem.Store.ReadPost s (translate c (memOf s) ac x) c.ee n v t) :
    (ReadDescDisjoint s → ReadDescDisjoint t) ∧
    ∀ P, ReadPAInjOn s P → ReadPAInjOn t P := by
  have base : TakenInv s s :=
    ⟨rfl, fun _ h => (h rfl).elim, fun _ _ _ _ _ _ =>
      ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩, fun _ h => h⟩
  have ti := takenInv_readPost' base cx post
  obtain ⟨alt, ha, _, _, _, _, _, hr, hm, _⟩ := post
  have cfg := fun y => hFT.cfgAt_regs_only s t y hr
  exact read_map_taken ti cfg

theorem memRead_readMap
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [h : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadRead2.Facts]
    {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
      {n : Nat} (hi : Bool) (I : InScope s va acc c) (A : DataLoadAcc acc) (M : MemPremises s)
      (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (q : inQuantity16 va n) (noHalves :
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (little : runVal
      (BigEndian acc.acctype) s = some false) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) =
      true → IsAligned__1 va (n : Int) = true) (chunk : ∀ alt ∈ (translate c (memOf s) (accessOf
      acc (IsAligned__1 va (n : Int))) va).alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n,
      isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧ ∀ i < n, ((applyUpdate c.ee s.mem
      alt.update).get? (pa + i)).isSome) :
    Runs (Mem_read__2 va n acc false hi) s (fun value t =>
      ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va (n : Int))) va)
        c.ee n value t ∧ (ReadDescDisjoint s → ReadDescDisjoint t) ∧
      ∀ P, ReadPAInjOn s P → ReadPAInjOn t P) := by
  obtain ⟨v, t, run, post⟩ :=
    h.memRead2_quantitySingle_run hi I A M size q noHalves little ordered chunk
  exact ⟨v, t, run, post, readPost_readMap I.cfg post⟩

end IsaWitness.Cycle.Proof.User.Translation
