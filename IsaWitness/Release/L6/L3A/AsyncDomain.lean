/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.L6.L3A.AsyncRun

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate IsaWitness.Std.Mem IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.L6.L3A IsaWitness.ModelIface.Arch.L3A

namespace IsaWitness.Std.Release
set_option autoImplicit false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
variable {s t : State} {acc : AccessDescriptor} {c : Cfg}
variable {canon inv : InventoryWitnesses}

theorem RunPremises.of_domain (h : RunPremises s c acc) (regs : t.regs = s.regs)
    (kept : WalkBytesKept s t s.regs._PC acc c)
    (dom : ∀ p, (s.mem.get? p).isSome → (t.mem.get? p).isSome) :
    ∃ a, accessOf a true = accessOf acc true ∧ RunPremises t c a := by
  apply h.exists_of_walk_kept regs kept
  intro alt ha pa a g p ok i hi
  apply update_dom_mono _ _ _ _ _ (dom _)
  cases h.tr with
  | mapped _ _ allOk =>
    obtain ⟨_, _, _, _, out, _, _, bytes⟩ := allOk alt ha
    rw [ok] at out
    cases out
    exact bytes i hi
  | fault _ _ _ _ allFault => rw [allFault alt ha] at ok; cases ok

theorem RunPremises.of_code_replacement (h : RunPremises s c acc) (regs : t.regs = s.regs)
    {ws : List (Nat × BitVec 8)} (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (desc : ∀ w ∈ ws, ∀ a ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).reads,
      ∀ i < 8, w.1 ≠ a + i) :
    ∃ a, accessOf a true = accessOf acc true ∧ RunPremises t c a := by
  apply h.of_domain regs (.of_fold mem desc)
  rw [mem]
  exact fun _ => fold_bytes_dom_mono ws s.mem

end IsaWitness.Std.Release
