/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.ReadVisible
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Cycle.Export.UserReadMap
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccMemory
public import IsaWitness.ModelIface.Arch.Export.UserFetchDraw
public import IsaWitness.Release.Export.Memory.Translation.AsyncMaintained
public import IsaWitness.Release.Export.Memory.Translation.AsyncRun
public import IsaWitness.Release.Export.Proof.Translation.AsyncVisible
public import IsaWitness.Cycle.Export.UserCallBacking
public import IsaWitness.Cycle.Export.UserTranslationFacts
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.Release.Export.Proof.Entry.ResetRunFacts

open IsaWitness.Memory.Translation (read_frame)
open IsaWitness.Release.Export.Proof.Translation (CodeBytesKept)
@[expose] public noncomputable section
open IsaWitness.Release.Export.Assumptions
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate IsaWitness.Std.Mem IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Translation IsaWitness.Release.Export.Proof.Translation IsaWitness.Std.Release IsaWitness.Std.Leak
open IsaWitness.Cycle.Proof.User.Entry IsaWitness.Release.Export.Proof.Entry

namespace IsaWitness.Release.Export.Memory.Translation
set_option autoImplicit false
variable {s t : State}

theorem reset_read_address [u : IsaWitness.ModelIface.Step.S3Undef.Facts] (s : State) :
    (ReadDescDisjoint s → ReadDescDisjoint (resetSeeState s)) ∧
    ∀ P, ReadPAInjOn s P → ReadPAInjOn (resetSeeState s) P :=
  read_frame (u.see_cfgAt s seeResetValue) rfl

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  {ws : List (Nat × BitVec 8)}

theorem visible_read_walk (dis : ReadDescDisjoint s)
    (visible : ∀ w ∈ ws, ∃ x, Translate.el0ReadPA? s x = some w.1)
    (mem : t.mem = ws.foldl (fun m w => m.insert w.1 w.2) s.mem)
    (va : BitVec 64) (c : Cfg) (cfg : cfgAt s va = some c) (ac : Access)
    (d : Nat) (hd : d ∈ (translate c (memOf s) ac va).reads) :
    ∀ i < 8, t.mem.get? (d + i) = s.mem.get? (d + i) := by
  apply async_walk_outside mem _ va c cfg d (reads_subset_data c _ ac va hd)
  intro w hw y k hy
  obtain ⟨x, hx⟩ := visible w hw
  exact dis x y k w.1 hy hx

section
variable [ft : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]

theorem async_read_desc (regs : t.regs = s.regs)
    (keep : ∀ va c, cfgAt s va = some c →
      ∀ a ∈ (translate c (memOf s) readAccess va).reads,
        ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i))
    (dis : ReadDescDisjoint s) : (∀ x, cfgAt t x = cfgAt s x) ∧ ReadDescDisjoint t := by
  have cfg := fun x => ft.cfgAt_regs_only s t x regs
  refine ⟨cfg, ?_⟩
  intro x y c p hc hp a ha
  have eq : Translate.el0ReadPA? t x = Translate.el0ReadPA? s x := by
    unfold Translate.el0ReadPA?
    cases he : cfgAt s x with
    | none => simp [cfg, he]
    | some k => simp [cfg, he, async_translate keep he ⟨false, true, false, true⟩]
  rw [eq] at hp
  rw [cfg] at hc
  rw [async_translate keep hc] at ha
  exact dis x y c p hc hp a ha

theorem read_descriptor_frame (regs : t.regs = s.regs)
    (mem : t.mem = ws.foldl (fun m w => m.insert w.1 w.2) s.mem)
    (away : ∀ w ∈ ws, ∀ va c, cfgAt s va = some c →
      ∀ a ∈ (translate c (memOf s) readAccess va).reads, ∀ i < 8, w.1 ≠ a + i)
    (dis : ReadDescDisjoint s) : ReadDescDisjoint t :=
  (async_read_desc regs (async_walk_outside mem away) dis).2

end

variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  {acc : AccessDescriptor} {c : Cfg} {canon inv : InventoryWitnesses}

end IsaWitness.Release.Export.Memory.Translation
