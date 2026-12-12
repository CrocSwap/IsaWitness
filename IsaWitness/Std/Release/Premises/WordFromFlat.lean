/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.FetchFlat
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

/-- Bootstrap the release word premises before assuming a cycle start.
The extra predicate transports the caller's versioned scope along the same equality. -/
theorem WordPremises.of_flat {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {inv : InventoryWitnesses} (hrun : RunPremises s c acc) (f : BitVec 64 → BitVec 8)
    (hal : s.regs._PC.toNat % 4 = 0)
    (hr : ∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val))
    (hm : ∀ i : Fin 4, ∀ b, el0ReadByte? s (s.regs._PC + BitVec.ofNat 64 i.val) = some b →
      f (s.regs._PC + BitVec.ofNat 64 i.val) = b)
    (hc : ∃ k, classifyForm (flatWordAt f s.regs._PC) = some k ∧ (inv k).isSome)
    (hd : LdxpOverlap128Word (flatWordAt f s.regs._PC) = false)
    (hi : ImpDefSysWord (flatWordAt f s.regs._PC) = false)
    (hesb : EsbWord (flatWordAt f s.regs._PC) = true →
      s.regs.PSTATE.A = 0#1 ∧ VEsbActive s.regs = false ∧
      _get_EDSCR_Type_INTdis (Register._EDSCR.get s.regs) = 0b00#2)
    (hls : featureAt s.regs .FEAT_LS64 = true → ∀ k ∈ ls64Forms, inv k = none)
    (hcanon : ∀ k w, inv k = some w → fullInventory k = some w)
    {P : BitVec 32 → Prop} (hp : P (flatWordAt f s.regs._PC)) :
    WordPremises inv s c acc ∧
    ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        P (readWordLE (applyUpdate c.ee s.mem alt.update) pa) := by
  obtain ⟨k, hk, hw⟩ := hc
  have he := hrun.altWord_eq_flat f hal hr hm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hls, hcanon⟩, ?_⟩
  all_goals
    intro alt ha pa a g p hok
    rw [he alt ha pa a g p hok]
  · intro j hj
    cases hk.symm.trans hj
    exact hw
  · rw [hk]; exact nofun
  · exact hd
  · exact hi
  · exact hesb
  · exact hp

end
end IsaWitness.Std.Release
