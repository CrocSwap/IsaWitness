module
public import IsaWitness.Std.Cycle.Proof.DcWalkBacked
public import IsaWitness.Std.Release.Premises.AsyncDescWrites
import IsaWitness.Std.Arch.Translate.ArchFactsProof.C3
import all IsaWitness.Std.Arch.Translate.Internal.ArchFacts
import all IsaWitness.Std.Arch.Translate.Defs.L2.Loop
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Leak
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

variable {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {sz : Int} {ad : AddressDescriptor} (scope : DcScope s va acc c)
    (tr : AArch64_TranslateAddress va acc true sz s = .ok ad t)
include scope tr

theorem cache_walk_update :
    t.regs = s.regs ∧ t.tags = s.tags ∧ ∃ up, t.mem = applyUpdate c.ee s.mem up ∧
      memAccesses (eventDelta s t) = accessesOf (translate c (memOf s) (accessOf acc true) va) up ∧
      ∀ u, up = some u → u.addr ∈ (translate c (memOf s) Mem.Store.readAccess va).reads ∧
        (true, u.addr, 8) ∈ memAccesses (eventDelta s t) ∧
        ∃ a alt, alt ∈ (translate c (memOf s) a va).alts ∧ alt.update = some u := by
  obtain ⟨_, _, eqn, _, up, _, _, frame, evidence, log, _⟩ :=
    translateAddress_cache_log scope sz
  rw [tr] at eqn
  cases eqn
  rw [eventDelta_of_append frame.2.2.1]
  refine ⟨frame.1, frame.2.2.2.2.2.2, up, frame.2.1, log.1, fun u hu => ⟨?_, ?_, evidence.1 u hu⟩⟩
  · have h := log.2 u hu
    have same : (accessOf acc true).fetch = Mem.Store.readAccess.fetch := by
      unfold accessOf
      rw [scope.kind.nonfetch]
      rfl
    rwa [Mem.Store.reads_acc_irrel _ _ _ _ _ same] at h
  · rw [log.1, hu, accessesOf.eq_def]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem cache_update_projection (sep : DescDisjoint s) (x : BitVec 64) :
    el0ReadPA? t x = el0ReadPA? s x ∧ el0ReadByte? t x = el0ReadByte? s x := by
  obtain ⟨regs, _, up, mem, _, updInfo⟩ := cache_walk_update scope tr
  cases up with
  | none =>
    have m : t.mem = s.mem := mem
    have walk : ∀ v cfg, cfgAt s v = some cfg →
        ∀ a ∈ (translate cfg (memOf s) Mem.Store.readAccess v).reads,
          ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i) := by intros; rw [m]
    exact ⟨(async_pa walk regs x).1, async_read_local x (cfgAt_regs_only s t x regs)
      (walk x) (fun _ _ => by rw [m])⟩
  | some u =>
    obtain ⟨read, _, a, alt, ha, hu⟩ := updInfo u rfl
    exact ArchFacts.walkUpdatePreservesEl0Read s t va x a c alt u scope.cfg ha hu regs mem
      (fun pa hp => sep x va c pa scope.cfg hp u.addr read)

end
end IsaWitness.Std.Release
