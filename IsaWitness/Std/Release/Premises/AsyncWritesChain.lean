module
public import IsaWitness.Std.Release.Premises.AsyncWrites
import all IsaWitness.Std.Release.Premises.AsyncCode
import all IsaWitness.Std.Release.Premises.AsyncRun
import all IsaWitness.Std.Release.Premises.DefsV2357S
import all IsaWitness.Std.Release.Premises.Defs
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section


theorem L1CycleStartPremises357S.of_disjoint_chain {inv : InventoryWitnesses}
    {c : Cfg} {acc : AccessDescriptor} (f : Nat → State) (n : Nat)
    (h : L1CycleStartPremises357S inv (f 0) c acc)
    (step : ∀ j < n, (f (j+1)).regs = (f j).regs ∧
      ∃ ws : List (Nat × BitVec 8),
        (f (j+1)).mem = ws.foldl (fun a w => a.insert w.1 w.2) (f j).mem ∧
        (∀ w ∈ ws, ∀ a ∈ (translate c (memOf (f j)) (accessOf acc true) (f j).regs._PC).reads,
          ∀ i < 8, w.1 ≠ a + i) ∧
        (∀ w ∈ ws, ∀ alt ∈ (translate c (memOf (f j)) (accessOf acc true) (f j).regs._PC).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4, w.1 ≠ pa + i))
    (dbg : Debug.Off (f n)) (ram : DataMemoryBacked (f n)) :
    ∃ a, accessOf a true = accessOf acc true ∧ L1CycleStartPremises357S inv (f n) c a := by
  have preserved : ∀ k ≤ n, (f k).regs = (f 0).regs ∧
      WalkBytesKept (f 0) (f k) (f 0).regs._PC acc c ∧ CodeBytesKept (f 0) (f k) c acc := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨r, d, b⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨r', ws, m, away, code⟩ := step k hk
      rw [r, d.walk] at away code
      refine ⟨r'.trans r, ?_, ?_⟩
      · intro a ha i hi
        rw [m, fold_bytes_outside _ _ _ (fun w hw => away w hw a ha i hi)]
        exact d a ha i hi
      · intro alt ha pa a g p ok i hi
        rw [m, fold_bytes_outside _ _ _ (fun w hw => code w hw alt ha pa a g p ok i hi)]
        exact b alt ha pa a g p ok i hi
  obtain ⟨r, d, b⟩ := preserved n (Nat.le_refl n)
  exact h.of_local_memory r d b dbg ram

end
end IsaWitness.Std.Release
