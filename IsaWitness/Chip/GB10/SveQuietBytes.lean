/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveRegisterCycleEvents
public import IsaWitness.Chip.GB10.SvePatternPhysical
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate
set_option maxRecDepth 14000
open IsaWitness.Std.Leak
theorem gb10_sve_quiet_bytes {real : Type} [SailReal real]
    {w : BitVec 32} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0)
    {pa : Nat} {u : Option LeafUpdate} {b0 b1 b2 b3 : BitVec 8}
    (translated : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u))
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (h0 : (applyUpdate c.ee s.mem u).get? pa = some b0)
    (h1 : (applyUpdate c.ee s.mem u).get? (pa + 1) = some b1)
    (h2 : (applyUpdate c.ee s.mem u).get? (pa + 2) = some b2)
    (h3 : (applyUpdate c.ee s.mem u).get? (pa + 3) = some b3)
    (word : w = BitVec.append (BitVec.append (BitVec.append b3 b2) b1) b0)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (reg : p.key = whileloKey ∨ p.key = cntbKey ∨ p.key = dupKey ∨ p.key = ptrueKey) :
    ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      EventsPrefix s final ∧ dataVATraceV3 (eventDelta s final) = [] ∧
      ((dataVATraceV3 (eventDelta s final)).map fun row => row.2.1).sum = 0 ∧
      ((cycleA64Word s = none ∧ final.mem = s.mem) ∨
       (cycleA64Word s = some w ∧ final.mem = applyUpdate c.ee s.mem u)) := by
  have view := (sve_pattern_physical H aligned w).mpr ⟨pa,u,b0,b1,b2,b3,translated,h0,h1,h2,h3,word⟩
  obtain ⟨final,ok,_,pre,empty,paths⟩ :=
    gb10_sve_register_cycle_events (real := real) H matched host aligned view p hp hit reg
  refine ⟨final,ok,pre,empty,by rw [empty]; rfl,?_⟩
  rcases paths with skip | ⟨obs,pa',u',tr,mem⟩
  · exact .inl skip
  rw [translated] at tr
  cases tr
  exact .inr ⟨obs,mem⟩

end IsaWitness.Chip.GB10
end
