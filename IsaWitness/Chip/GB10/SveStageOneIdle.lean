/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiIdleCycle
public import IsaWitness.Chip.GB10.St1bBiStageOneCycle
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Fields
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

/-- With the encoded predicate empty over VL, the eight byte memory sites
have exactly the memory effect of instruction fetch. -/
theorem gb10_sve_stage_one_idle {real : Type} [SailReal real]
    {base : Nat} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base,w) ∈
      [(0xa1ba0,0xa400a020#32),(0xa1ba4,0xa401a421#32),
       (0xa1ba8,0xe400e000#32),(0xa1bac,0xe401e401#32),
       (0xa1ca0,0xa400a020#32),(0xa1ca4,0xa401a421#32),
       (0xa1ca8,0xe400e000#32),(0xa1cac,0xe401e401#32)])
    (mask : Forms.Sve.Bytes.pValue ⟨(w.extractLsb' 10 3).toNat, by
        have := (w.extractLsb' 10 3).isLt; omega⟩
      (Ld1bRegistry.predicateSize (SimdLength.lengthAt s.regs).toNat) s.regs = 0)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
      final.mem = applyUpdate c.ee s.mem u := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at site
  rcases site with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩
  · exact (gb10_ld1bBi_idle_cycle (base := base) H matched aligned view (by rw [a]; simp)
      ⟨0,0,1,0⟩ (by decide +kernel) mask ok user).2
  · exact (gb10_ld1bBi_idle_cycle (base := base) H matched aligned view (by rw [a]; simp)
      ⟨1,1,1,1⟩ (by decide +kernel) mask ok user).2
  · exact (gb10_st1bBi_stage_one_cycle (base := base) H matched aligned view
      (by rw [a]; simp) ok user).2.2.2 ⟨0,0,0,0,0⟩ (by decide +kernel) mask
  · exact (gb10_st1bBi_stage_one_cycle (base := base) H matched aligned view
      (by rw [a]; simp) ok user).2.2.2 ⟨0,1,1,0,1⟩ (by decide +kernel) mask
  · exact (gb10_ld1bBi_idle_cycle (base := base) H matched aligned view (by rw [a]; simp)
      ⟨0,0,1,0⟩ (by decide +kernel) mask ok user).2
  · exact (gb10_ld1bBi_idle_cycle (base := base) H matched aligned view (by rw [a]; simp)
      ⟨1,1,1,1⟩ (by decide +kernel) mask ok user).2
  · exact (gb10_st1bBi_stage_one_cycle (base := base) H matched aligned view
      (by rw [a]; simp) ok user).2.2.2 ⟨0,0,0,0,0⟩ (by decide +kernel) mask
  · exact (gb10_st1bBi_stage_one_cycle (base := base) H matched aligned view
      (by rw [a]; simp) ok user).2.2.2 ⟨0,1,1,0,1⟩ (by decide +kernel) mask

end IsaWitness.Chip.GB10
end
