/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Programs
public import IsaWitness.Std.Cycle.RegistryV2.Entry
public import IsaWitness.Std.Cycle.RegistryV2.Delta

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

namespace Sve

def install {R : Type} (base : Snapshot (fun k : Key model => Entry k) R) (p : Programs) :
    Snapshot (fun k : Key model => Entry k) R :=
  let s1 := put base cntbKey (.enabled (⟨cntb, p.cntb⟩ : Entry cntbKey))
  let s2 := put s1 dupKey (.enabled (⟨dup, p.dup⟩ : Entry dupKey))
  let s3 := put s2 ptrueKey (.enabled (⟨ptrue, p.ptrue⟩ : Entry ptrueKey))
  let s4 := put s3 whileloKey (.enabled (⟨whilelo, p.whilelo⟩ : Entry whileloKey))
  let s5 := put s4 ld1bBiKey (.enabled (⟨ld1bBi, p.ld1bBi⟩ : Entry ld1bBiKey))
  let s6 := put s5 ld1bBrKey (.enabled (⟨ld1bBr, p.ld1bBr⟩ : Entry ld1bBrKey))
  let s7 := put s6 st1bBiKey (.enabled (⟨st1bBi, p.st1bBi⟩ : Entry st1bBiKey))
  let s8 := put s7 st1bBrKey (.enabled (⟨st1bBr, p.st1bBr⟩ : Entry st1bBrKey))
  s8

end Sve

end
end IsaWitness.Std.RegistryV2
