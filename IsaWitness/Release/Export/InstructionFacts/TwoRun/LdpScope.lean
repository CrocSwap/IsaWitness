/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.PipePair

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun.LdpScope
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Release.TwoRun.LdpScope
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config loadAcc)
open IsaWitness.Release.Export.InstructionFacts.TwoRun.Load
set_option autoImplicit false

export _root_.IsaWitness.Release.TwoRun.LdpScope
  (ldpScope_see ldpScope_writeX64 ldpScope_regs_mem ldpScope_applyUpdate)

theorem see : ∃ (pub : Nat → Prop) (va : BitVec 64) (s : State) (_ : Int),
    LdpScope pub va s :=
  ⟨_, _, piped, 0, scope⟩

theorem write : ∃ (pub : Nat → Prop) (va : BitVec 64) (s : State)
    (_ : BitVec 5) (_ : BitVec 64), LdpScope pub va s :=
  ⟨_, _, piped, 1, 42, scope⟩

theorem same : ∃ (pub : Nat → Prop) (va : BitVec 64) (s t : State),
    t.regs = s.regs ∧ t.mem = s.mem ∧ LdpScope pub va s :=
  ⟨_, _, piped, piped, rfl, rfl, scope⟩

theorem walk : ∃ (pub : Nat → Prop) (va : BitVec 64) (s : State)
    (x : BitVec 64) (c : Cfg) (acc : Access) (alt : Alt),
    cfgAt s x = some c ∧ acc.write = false ∧ alt ∈ (translate c (memOf s) acc x).alts ∧
      LdpScope pub va s := by
  obtain ⟨alt, ha, _⟩ := readExists
  have hh : cfgAt piped 0#64 = some config := cfgPiped
  exact ⟨_, _, piped, 0, config, accessOf loadAcc true, alt, hh, rfl, ha, scope⟩

open ArmFull ArmFull.Functions IsaWitness.ModelIface.Model IsaWitness.Release.TwoRun
export _root_.IsaWitness.Release.TwoRun.LdpScope (el20_transfer pairAligned_transfer)

theorem regime : ∃ (s t : State) (x : BitVec 64) (c : Cfg),
    cfgAt s x = some c ∧ cfgAt t x = cfgAt s x ∧
    runVal (TranslationRegime EL0) s = some .Regime_EL20 :=
  ⟨piped, piped, 0, config, cfgPiped, rfl, readyPiped.el20⟩

theorem transfer : ∃ (s t : State) (va : BitVec 64) (n : Nat) (tag : Bool),
    t.mem = s.mem ∧
    (∀ x acc c, InScope s x acc c → InScope t x acc c) ∧
    (∀ (m : Std.ExtHashMap Nat (BitVec 8)) x acc c,
      InScope { s with mem := m } x acc c → InScope { t with mem := m } x acc c) ∧
    PairAlignedInScopeAtP va n tag s :=
  ⟨piped, piped, 0, 16, true, rfl, fun _ _ _ h => h, fun _ _ _ _ h => h, scope.2.2⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun.LdpScope
