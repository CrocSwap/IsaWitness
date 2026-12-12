/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.Regime

/-! (V2) Memory and tags are unchanged by the functional regime queries (companions of `Regime.*_regs`). -/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.Std.Regime
set_option autoImplicit false

theorem bump_mem_v2 (n : Nat) (s : State) : (bumpState n s).mem = s.mem := rfl
theorem bump_tags_v2 (n : Nat) (s : State) : (bumpState n s).tags = s.tags := rfl

theorem elK_mem (el : BitVec 2) (sec : Bool) (s : State) : (elK el sec s).2.mem = s.mem := by
  unfold elK; dsimp only; repeat' split <;> try rfl

theorem elK_tags (el : BitVec 2) (sec : Bool) (s : State) : (elK el sec s).2.tags = s.tags := by
  unfold elK; dsimp only; repeat' split <;> try rfl

theorem isSecureBelowEL3_mem (s : State) : (isSecureBelowEL3 s).2.mem = s.mem := by
  unfold isSecureBelowEL3; repeat' split <;> try rfl

theorem isSecureBelowEL3_tags (s : State) : (isSecureBelowEL3 s).2.tags = s.tags := by
  unfold isSecureBelowEL3; repeat' split <;> try rfl

theorem elUsing_mem (el : BitVec 2) (s : State) : (elUsing el s).2.mem = s.mem := by
  simp only [elUsing, elK_mem, bump_mem_v2, isSecureBelowEL3_mem]

theorem elUsing_tags (el : BitVec 2) (s : State) : (elUsing el s).2.tags = s.tags := by
  simp only [elUsing, elK_tags, bump_tags_v2, isSecureBelowEL3_tags]

theorem isSecureEL2Enabled_mem (s : State) : (isSecureEL2Enabled s).2.mem = s.mem := by
  unfold isSecureEL2Enabled; repeat' split <;> simp [elUsing_mem]

theorem isSecureEL2Enabled_tags (s : State) : (isSecureEL2Enabled s).2.tags = s.tags := by
  unfold isSecureEL2Enabled; repeat' split <;> simp [elUsing_tags]

theorem el2Enabled_mem (s : State) : (el2Enabled s).2.mem = s.mem := by
  unfold el2Enabled
  by_cases h2 : haveEL s.regs EL2 <;> by_cases h3 : haveEL s.regs EL3 <;>
    by_cases hn : _get_SCRType_NS (scrGen s.regs) = 1#1 <;> simp [h2, h3, hn, isSecureEL2Enabled_mem, bump_mem_v2]

theorem el2Enabled_tags (s : State) : (el2Enabled s).2.tags = s.tags := by
  unfold el2Enabled
  by_cases h2 : haveEL s.regs EL2 <;> by_cases h3 : haveEL s.regs EL3 <;>
    by_cases hn : _get_SCRType_NS (scrGen s.regs) = 1#1 <;> simp [h2, h3, hn, isSecureEL2Enabled_tags, bump_tags_v2]

end IsaWitness.Std.Regime
