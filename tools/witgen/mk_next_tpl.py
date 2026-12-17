"""Adds the `nextAt` family to ldstu.tpl.json: the joint witness of `LineCert.nextWordFacts_at`
transported from the registered `LineCertS3.w_nextWordFacts_of` instance (no generated state)."""
import json, sys
P = sys.argv[1]
t = json.load(open(P))
t["nextAt"] = r'''
open IsaWitness.Release.Export.CycleKeepsUserSplitPL IsaWitness.Release.Export.CycleKeepsUserSplitPT
  IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.SvebM1b in
/-- **D2189 joint witness of `LineCert.nextWordFacts_at`**: the instance of the registered
`LineCertS3.w_nextWordFacts_of` (word 1 after the LDP cycle at `stK true`), its next PC's
alignment from `t.PC = s.PC + 4` and `Ready`'s PC alignment. -/
theorem w_nextWordFacts_at : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
      (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
      (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
      (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    WithS3Facts I hI (∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32)
      (Site : Nat → State → Prop),
      (∀ f, f ∉ ls64Forms →
        (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome → (inv f).isSome) ∧
      ∃ (k : Nat) (s t : State),
        Ready I hI (real := real) inv words Site k (seeReset s) ∧
        FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k) ∧
        UserCycle real inv s t ∧ t.regs._PC.toNat % 4 = 0 ∧
        IsaWitness.Release.Export.LineCert.WordStatic (words (k + 1)) ∧
        ∃ (e0 e1 e2 e3 : BitVec 8), CodeFetchView.codeWord e0 e1 e2 e3 = words (k + 1) ∧
          (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 ∧
          CodeFetchView.CodeAtPC (seeReset t) (seeReset t).regs._PC e0 e1 e2 e3 ∧
          (∀ c, Translate.cfgAt (seeReset s) (seeReset s).regs._PC = some c →
            ∀ a ∈ (Translate.translate c (Translate.memOf (seeReset t))
              IsaWitness.Std.UserView.fetchAccess (seeReset t).regs._PC).reads, ∀ i < 8,
              ((seeReset t).mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false)) :=
  fun {real} _ _ => by
    obtain ⟨Q, V, I, hI, hm, hf, hw⟩ :=
      IsaWitness.Release.Export.D2049.LineCertS3.w_nextWordFacts_of (real := real)
    refine ⟨Q, V, I, hI, hm, hf, ?_⟩
    iterate 30 (refine ⟨hw.1, ?_⟩; replace hw := hw.2)
    obtain ⟨inv, words, Site, hinv, k, s, t, hR, hav, hc, hp, hst, e0, e1, e2, e3, hw', hrg,
      hcode, hdesc⟩ := hw
    refine ⟨inv, words, Site, hinv, k, s, t, hR, hav, hc, ?_, hst, e0, e1, e2, e3, hw', hrg,
      hcode, hdesc⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hal0, -, -, -⟩ := hR
    have e : (seeReset s).regs._PC = s.regs._PC := rfl
    rw [e] at hal0
    rw [hp, BitVec.toNat_add]
    have h4 : (4#64).toNat = 4 := rfl
    rw [h4]
    omega
'''
json.dump(t, open(P, "w"), indent=0)
print("nextAt ok")
