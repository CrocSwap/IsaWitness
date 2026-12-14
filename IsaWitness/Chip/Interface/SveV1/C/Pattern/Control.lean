/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.SveV1.C

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1.Pattern
open IsaWitness.ModelIface.Model

open IsaWitness.Std.Cycle IsaWitness.Std.UserView Exception.SvcDecode
open IsaWitness.Std.Translate Exception

def Control (real : Type) [SailReal real] (s : State) (c : Translate.Cfg)
    (k : DeltaKey) (w : BitVec 32) : Prop :=
  ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
    BttNotReset final.regs ∧ ((final.regs.PSTATE.EL = EL0 ∧
      cycleA64Word s = some w ∧ final.regs._PC = s.regs._PC + 4#64 ∧
      (k = .whilelo ∨
        (final.regs.PSTATE.N = s.regs.PSTATE.N ∧ final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
        final.regs.PSTATE.C = s.regs.PSTATE.C ∧ final.regs.PSTATE.V = s.regs.PSTATE.V)) ∧
      (∀ i : Fin 31, final.regs.gpr[i.val] ≠ s.regs.gpr[i.val] →
        k = .cntb ∧ i.val = (w.extractLsb' 0 5).toNat) ∧
      (∀ i : Fin 16, final.regs._P[i] ≠ s.regs._P[i] →
        (k = .whilelo ∨ k = .ptrue) ∧ i.val = (w.extractLsb' 0 4).toNat) ∧
      (∀ i : Fin 32, final.regs._Z[i] ≠ s.regs._Z[i] →
        (k = .dup ∨ k = .ld1bBr ∨ k = .ld1bBi) ∧ i.val = (w.extractLsb' 0 5).toNat) ∧
      ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u) ∧
        (final.mem ≠ applyUpdate c.ee s.mem u →
          k = .ld1bBr ∨ k = .ld1bBi ∨ k = .st1bBr ∨ k = .st1bBi)) ∨
    (final.regs.PSTATE.EL ≠ EL0 ∧ final.regs.gpr = s.regs.gpr ∧
    final.regs.bank_BitVec_64 (elrOf final.regs.PSTATE.EL) = s.regs._PC ∧
    final.regs.PSTATE.N = s.regs.PSTATE.N ∧ final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    final.regs.PSTATE.C = s.regs.PSTATE.C ∧ final.regs.PSTATE.V = s.regs.PSTATE.V))

end IsaWitness.Std.SveV1.Pattern
