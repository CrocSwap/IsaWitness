/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Install
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Census

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

namespace Sve

variable {R : Type} {base : Snapshot (fun k : Key model => Entry k) R}

theorem install_census {A : (k : Key model) → Entry k → Prop}
    (baseCert : Census base A) (p : Programs)
    (hCntb : A cntbKey (⟨cntb, p.cntb⟩ : Entry cntbKey))
    (hDup : A dupKey (⟨dup, p.dup⟩ : Entry dupKey))
    (hPtrue : A ptrueKey (⟨ptrue, p.ptrue⟩ : Entry ptrueKey))
    (hWhilelo : A whileloKey (⟨whilelo, p.whilelo⟩ : Entry whileloKey))
    (hLd1bBi : A ld1bBiKey (⟨ld1bBi, p.ld1bBi⟩ : Entry ld1bBiKey))
    (hLd1bBr : A ld1bBrKey (⟨ld1bBr, p.ld1bBr⟩ : Entry ld1bBrKey))
    (hSt1bBi : A st1bBiKey (⟨st1bBi, p.st1bBi⟩ : Entry st1bBiKey))
    (hSt1bBr : A st1bBrKey (⟨st1bBr, p.st1bBr⟩ : Entry st1bBrKey))
    : Census (install base p) A := by
  have h1 := baseCert.register cntbKey _ hCntb
  have h2 := h1.register dupKey _ hDup
  have h3 := h2.register ptrueKey _ hPtrue
  have h4 := h3.register whileloKey _ hWhilelo
  have h5 := h4.register ld1bBiKey _ hLd1bBi
  have h6 := h5.register ld1bBrKey _ hLd1bBr
  have h7 := h6.register st1bBiKey _ hSt1bBi
  have h8 := h7.register st1bBrKey _ hSt1bBr
  exact h8

end Sve

end
end IsaWitness.Std.RegistryV2
