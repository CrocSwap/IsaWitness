module
public import IsaWitness.Std.Release.Premises.AsyncWrites
public import IsaWitness.Std.Release.Premises.FetchAccMemory
public import IsaWitness.Std.Release.Premises.WalkDisjoint
import all IsaWitness.Std.Release.Premises.DefsV2357S
import all IsaWitness.Std.Release.Premises.Defs
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

variable {inv : InventoryWitnesses} {s t : State} {acc : AccessDescriptor} {c : Cfg}
    (h : L1CycleStartPremises357S inv s c acc) (regs : t.regs = s.regs)
    {ws : List (Nat × BitVec 8)} (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (dbg : Debug.Off t) (ram : DataMemoryBacked t)
include h regs dbg ram

theorem L1CycleStartPremises357S.of_same_draw
    (oracle : t.choiceState = s.choiceState) (label : t.choiceOcc.getD 769 0 = s.choiceOcc.getD 769 0)
    (walk : WalkBytesKept s t s.regs._PC acc c) (code : CodeBytesKept s t c acc) :
    L1CycleStartPremises357S inv t c acc := by
  obtain ⟨a, _, next⟩ := h.of_local_memory regs walk code dbg ram
  have scope : InScope s s.regs._PC acc c := by cases h.runState.tr <;> assumption
  have eq := (ifetchAcc_of_same_draw scope regs oracle label).trans h.runState.hacc
  obtain rfl := Option.some.inj (next.runState.hacc.symm.trans eq)
  exact next

include mem

theorem L1CycleStartPremises357S.of_same_draw_writes
    (oracle : t.choiceState = s.choiceState) (label : t.choiceOcc.getD 769 0 = s.choiceOcc.getD 769 0)
    (desc : ∀ w ∈ ws, ∀ a ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).reads,
      ∀ i < 8, w.1 ≠ a + i)
    (code : ∀ w ∈ ws, ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 4, w.1 ≠ pa + i) :
    L1CycleStartPremises357S inv t c acc :=
  h.of_same_draw regs dbg ram oracle label (.of_fold mem desc) (.of_fold mem code)

theorem L1CycleStartPremises357S.of_visible_writes
    (dis : DescDisjoint s) (visible : ∀ w ∈ ws, ∃ x, el0ReadPA? s x = some w.1)
    (code : CodeBytesKept s t c acc) :
    ∃ a, accessOf a true = accessOf acc true ∧ L1CycleStartPremises357S inv t c a := by
  have scope : InScope s s.regs._PC acc c := by cases h.runState.tr <;> assumption
  exact h.of_local_memory regs (.of_visible_writes acc scope.cfg dis visible mem) code dbg ram

end
end IsaWitness.Std.Release
