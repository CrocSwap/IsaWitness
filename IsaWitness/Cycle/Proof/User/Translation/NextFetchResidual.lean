/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView

namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false


/-- A selected successful, normal instruction fetch excludes both a device
residual and the fault-only access-flag and dirty-bit residuals. -/
theorem next_fetch_residual [IsaWitness.ModelIface.ModelFacts.ForArch]
    [pw : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {c : Cfg} {s : State} {ac : Access} {alt : Alt} {p : Nat} {a : Attrs} {g b : Bool}
    (fetch : ac.fetch = true)
    (ha : alt ∈ (translate c (memOf s) ac s.regs._PC).alts)
    (ok : alt.outcome = .ok p a g b) (normal : a.device = false) :
    (translate c (memOf s) ac s.regs._PC).residuals = [] := by
  let x := s.regs._PC
  let m := memOf s
  obtain off | ⟨on, r, k, l, err⟩ | ⟨on, r, l, ptr, d, perms, leaf⟩ :=
    pw.translate_cases c m ac x
  · rw [pw.translate_noleaf c m ac x off]
  · rw [pw.translate_walkErr c m ac x on err]
  obtain ⟨al, pf, dev, af, db, align, _, device, _, _, shape⟩ :=
    pw.translate_ok_shape c m ac x on leaf
  have noFault (k : FaultKind) : alt ∉ fAlts l ptr d af db k := by
    intro h
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    cases ok
  have good : alt = okAltOf c ac x l ptr d db := by
    rw [shape] at ha
    simp only [align, fetch, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false] at ha
    split at ha
    · exact List.mem_singleton.mp ((List.mem_append.mp ha).resolve_left (noFault _))
    split at ha
    · exact (noFault _ ha).elim
    exact List.mem_singleton.mp ha
  have nd : (c.attrs ac d.toNat).device = false := by
    rw [good] at ok
    cases ok
    exact normal
  have dn : dev = false := by simp [device, nd]
  have pn : pf = false := by
    rw [shape] at ha
    cases h : pf
    · rfl
    simp only [align, fetch, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false,
      dn, h, ite_true] at ha
    exact (noFault _ ha).elim
  rw [shape]
  simp [align, fetch, dn, pn]

end IsaWitness.Cycle.Proof.User.Translation
