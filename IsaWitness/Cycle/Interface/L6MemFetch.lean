/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.L6Premises
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports

/-!
# L6 AsyncFetch / FlatMemMap / DcZvaV3 thin interface (D1040 Phase 0 [F], Lane L3)

Covers Lane L3 (`M8 + M5 + M7`): `el0WritePA?`, `El0PAInjOn`, `DescDisjoint`, `WBMap`,
and the `L6MemFetchFacts` contract (`fetchWord_of_reachExec`, `flatMapFrame`, `dcZvaV3`).
-/

@[expose] public noncomputable section

namespace IsaWitness.Std.Leak
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate
set_option autoImplicit false

/-- Physical address an aligned EL0 data write of `va` reaches. -/
def el0WritePA? (s : State) (va : BitVec 64) : Option Nat :=
  (el0Write? s va).map Prod.fst

/-- Injectivity of EL0 write physical addresses on a set `P` of virtual addresses. -/
def El0PAInjOn (s : State) (P : BitVec 64 → Prop) : Prop :=
  ∀ va1 va2 pa, P va1 → P va2 →
    el0WritePA? s va1 = some pa → el0WritePA? s va2 = some pa → va1 = va2

/-- Disjointness of EL0 writable data physical addresses from page-table descriptors. -/
def DescDisjoint (s : State) : Prop :=
  ∀ va1 va2 c2 pa1, el0WritePA? s va1 = some pa1 → cfgAt s va2 = some c2 →
    ∀ reads res, c2.walkFrom (memOf s) va2 4 c2.startLevel c2.tableBase0 {} = (reads, res) →
      ∀ r ∈ reads, ¬ (r ≤ pa1 ∧ pa1 < r + 8)

/-- Write-back normal memory attribute condition on successful data accesses (v10 `WBMap`). -/
def WBMap (s : State) : Prop :=
  ∀ (va : BitVec 64) (c : Translate.Cfg), cfgAt s va = some c →
    ∀ ac : Translate.Access, ac.fetch = false → (ac.read = true ∨ ac.write = true) →
    ∀ alt ∈ (Translate.translate c (memOf s) ac va).alts,
    ∀ pa a ng gp, alt.outcome = .ok pa a ng gp →
      a.forceNC = false ∧ (a.mairByte = 0xf0#8 ∨
        ((a.mairByte.extractLsb' 4 4 != 4#4 && (a.mairByte.extractLsb' 4 4).getLsbD 2) = true ∧
         (a.mairByte.extractLsb' 0 4 != 4#4 && (a.mairByte.extractLsb' 0 4).getLsbD 2) = true))

/-- [F] Lane L3 (`M8 + M5 + M7`) contract. -/
class L6MemFetchFacts (canon : InventoryWitnesses) : Prop where
  fetchWord_of_reachExec : ∀ {inv : InventoryWitnesses} {s sF sX : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32},
    S3HypG canon inv s c acc → ReachExec s sF sX drawn w →
    ∃ alt ∈ (Translate.translate c (memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        w = readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa
  flatMapFrame_desc : ∀ {s t : State},
    t.mem = s.mem → (∀ va, cfgAt t va = cfgAt s va) → DescDisjoint s → DescDisjoint t
  flatMapFrame_inj : ∀ {s t : State} {P : BitVec 64 → Prop},
    t.mem = s.mem → (∀ va, cfgAt t va = cfgAt s va) → El0PAInjOn s P → El0PAInjOn t P

end IsaWitness.Std.Leak
