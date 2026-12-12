module
public import IsaWitness.Std.Kit.Translate.Internal.Equiv
public import IsaWitness.Std.Arch.Translate.Defs.L4.MA

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std.Translate.Proof (ldfAttrs)
namespace IsaWitness.Std.Leak
set_option autoImplicit false

/-- Page-table condition on successful data accesses, including both directions of
an RMW. Fetches and probes without a data direction are outside the condition. -/
@[expose] public def WBMap (s : State) : Prop :=
  ∀ (va : BitVec 64) (c : Translate.Cfg), Translate.cfgAt s va = some c →
    ∀ ac : Translate.Access, ac.fetch = false → (ac.read = true ∨ ac.write = true) →
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) ac va).alts,
    ∀ pa a ng gp, alt.outcome = .ok pa a ng gp →
      a.forceNC = false ∧ (a.mairByte = 0xf0#8 ∨
        (ldfAttrs (a.mairByte.extractLsb' 4 4) = MemAttr_WB ∧
         ldfAttrs (a.mairByte.extractLsb' 0 4) = MemAttr_WB))

end IsaWitness.Std.Leak
