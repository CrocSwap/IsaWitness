/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Base.Interface.Enum

/-! # Form enumeration: every form is in `Form.all` (linear, by constructor index). -/

public noncomputable section

namespace IsaWitness.Std

set_option maxRecDepth 100000 in
theorem Form.ctorIdx_lt (f : Form) : f.ctorIdx < Form.count := by
  show f.ctorIdx < 786
  cases f <;> decide

theorem Form.mem_all (f : Form) : f ∈ Form.all := by
  rw [← Form.ofNat_ctorIdx f]
  exact List.mem_map.2 ⟨_, List.mem_range.2 (Form.ctorIdx_lt f), rfl⟩

end IsaWitness.Std
