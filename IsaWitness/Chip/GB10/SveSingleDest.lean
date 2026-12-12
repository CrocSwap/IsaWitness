/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneWrites
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

/-- No two distinct GPR, predicate or Z registers change on the same user return. -/
theorem gb10_sve_single_dest {real : Type} [SailReal real]
    {base : Nat} {k : Key model} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (h : (s.regs._PC.toNat - base,w,k) ∈
      [(0xa1b8c,0x0420e3e6#32,cntbKey),
       (0xa1b98,0x25221fe0#32,whileloKey),
       (0xa1b9c,0x25221cc1#32,whileloKey),
       (0xa1ba0,0xa400a020#32,ld1bBiKey),
       (0xa1ba4,0xa401a421#32,ld1bBiKey),
       (0xa1ba8,0xe400e000#32,st1bBiKey),
       (0xa1bac,0xe401e401#32,st1bBiKey),
       (0xa1c8c,0x0420e3e6#32,cntbKey),
       (0xa1c98,0x25221fe0#32,whileloKey),
       (0xa1c9c,0x25221cc1#32,whileloKey),
       (0xa1ca0,0xa400a020#32,ld1bBiKey),
       (0xa1ca4,0xa401a421#32,ld1bBiKey),
       (0xa1ca8,0xe400e000#32,st1bBiKey),
       (0xa1cac,0xe401e401#32,st1bBiKey)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    (∀ (i : Fin 31) (j : Fin 31), i ≠ j →
      final.regs.gpr[i.val] ≠ s.regs.gpr[i.val] →
      final.regs.gpr[j.val] = s.regs.gpr[j.val]) ∧
    (∀ (i : Fin 31) (j : Fin 16),
      final.regs.gpr[i.val] ≠ s.regs.gpr[i.val] →
      final.regs._P[j] = s.regs._P[j]) ∧
    (∀ (i : Fin 31) (j : Fin 32),
      final.regs.gpr[i.val] ≠ s.regs.gpr[i.val] →
      final.regs._Z[j] = s.regs._Z[j]) ∧
    (∀ (i : Fin 16) (j : Fin 16), i ≠ j →
      final.regs._P[i] ≠ s.regs._P[i] →
      final.regs._P[j] = s.regs._P[j]) ∧
    (∀ (i : Fin 16) (j : Fin 32),
      final.regs._P[i] ≠ s.regs._P[i] →
      final.regs._Z[j] = s.regs._Z[j]) ∧
    (∀ (i : Fin 32) (j : Fin 32), i ≠ j →
      final.regs._Z[i] ≠ s.regs._Z[i] →
      final.regs._Z[j] = s.regs._Z[j]) := by
  obtain ⟨h0,h1,h2⟩ := gb10_sve_stage_one_writes H matched aligned view h ok user
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i j ne hi
    apply Classical.byContradiction
    intro hj
    exact ne (Fin.ext ((h0 i hi).2.trans (h0 j hj).2.symm))
  · intro i j hi
    apply Classical.byContradiction
    intro hj
    have different : cntbKey ≠ whileloKey := by decide +kernel
    exact different ((h0 i hi).1.symm.trans (h1 j hj).1)
  · intro i j hi
    apply Classical.byContradiction
    intro hj
    have different : cntbKey ≠ ld1bBiKey := by decide +kernel
    exact different ((h0 i hi).1.symm.trans (h2 j hj).1)
  · intro i j ne hi
    apply Classical.byContradiction
    intro hj
    exact ne (Fin.ext ((h1 i hi).2.trans (h1 j hj).2.symm))
  · intro i j hi
    apply Classical.byContradiction
    intro hj
    have different : whileloKey ≠ ld1bBiKey := by decide +kernel
    exact different ((h1 i hi).1.symm.trans (h2 j hj).1)
  · intro i j ne hi
    apply Classical.byContradiction
    intro hj
    exact ne (Fin.ext ((h2 i hi).2.trans (h2 j hj).2.symm))

end IsaWitness.Chip.GB10
end
