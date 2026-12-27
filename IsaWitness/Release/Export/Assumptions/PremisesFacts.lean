/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Chip.Interface.CycleData

open IsaWitness.Release.Export.Assumptions (ChipPremises RunPremises)
@[expose] public noncomputable section

namespace IsaWitness.Release.Export.Assumptions
open IsaWitness.Std.Release
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate
set_option autoImplicit false

/-- Premises about the fetched instruction word and inventory (parameterized by `canon`). -/
structure WordPremises (canon inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor) : Prop where
  witnessed :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ∀ f, classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = some f →
          (inv f).isSome
  classified :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) ≠ none
  noLdxpDefect :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        LdxpOverlap128Word (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = false
  noImpDefSys :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ImpDefSysWord (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = false
  esbCfg :
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        EsbWord (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = true →
          s.regs.PSTATE.A = 0#1 ∧ VEsbActive s.regs = false ∧
            _get_EDSCR_Type_INTdis (Register._EDSCR.get s.regs) = 0b00#2
  ls64Out : featureAt s.regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none
  invCanon : ∀ (f : Form) (w : FormWitness f), inv f = some w → canon f = some w

/-- Word premises extended with `WordFetch357S`. -/
structure WordPremises357S (canon inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor) : Prop extends WordPremises canon inv s c acc where
  word357 : WordFetch357S s c acc

end IsaWitness.Release.Export.Assumptions
