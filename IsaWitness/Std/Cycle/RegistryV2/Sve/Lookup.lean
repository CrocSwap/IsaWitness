/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Install
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Keys
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Lookup

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

namespace Sve

variable {R : Type} {base : Snapshot (fun k : Key model => Entry k) R}

theorem outside (p : Programs) {k : Key model} (h : k ∉ keys) :
    install base p k = base k := by
  simp only [keys, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold install
  rw [put_elsewhere (Ne.symm h.2.2.2.2.2.2.2)]
  rw [put_elsewhere (Ne.symm h.2.2.2.2.2.2.1)]
  rw [put_elsewhere (Ne.symm h.2.2.2.2.2.1)]
  rw [put_elsewhere (Ne.symm h.2.2.2.2.1)]
  rw [put_elsewhere (Ne.symm h.2.2.2.1)]
  rw [put_elsewhere (Ne.symm h.2.2.1)]
  rw [put_elsewhere (Ne.symm h.2.1)]
  rw [put_elsewhere (Ne.symm h.1)]

theorem lookup_outside (p : Programs) {k : Key model} (h : k ∉ keys) :
    lookup (install base p) k = lookup base k := by
  unfold lookup
  rw [outside p h]

theorem lookup_cntb (p : Programs) :
    lookup (install base p) cntbKey = some (⟨cntb, p.cntb⟩ : Entry cntbKey) := by
  unfold install
  rw [lookup_elsewhere (show st1bBrKey ≠ cntbKey by decide)]
  rw [lookup_elsewhere (show st1bBiKey ≠ cntbKey by decide)]
  rw [lookup_elsewhere (show ld1bBrKey ≠ cntbKey by decide)]
  rw [lookup_elsewhere (show ld1bBiKey ≠ cntbKey by decide)]
  rw [lookup_elsewhere (show whileloKey ≠ cntbKey by decide)]
  rw [lookup_elsewhere (show ptrueKey ≠ cntbKey by decide)]
  rw [lookup_elsewhere (show dupKey ≠ cntbKey by decide)]
  exact lookup_iff.mpr (put_here _ _ _)

theorem lookup_dup (p : Programs) :
    lookup (install base p) dupKey = some (⟨dup, p.dup⟩ : Entry dupKey) := by
  unfold install
  rw [lookup_elsewhere (show st1bBrKey ≠ dupKey by decide)]
  rw [lookup_elsewhere (show st1bBiKey ≠ dupKey by decide)]
  rw [lookup_elsewhere (show ld1bBrKey ≠ dupKey by decide)]
  rw [lookup_elsewhere (show ld1bBiKey ≠ dupKey by decide)]
  rw [lookup_elsewhere (show whileloKey ≠ dupKey by decide)]
  rw [lookup_elsewhere (show ptrueKey ≠ dupKey by decide)]
  exact lookup_iff.mpr (put_here _ _ _)

theorem lookup_ptrue (p : Programs) :
    lookup (install base p) ptrueKey = some (⟨ptrue, p.ptrue⟩ : Entry ptrueKey) := by
  unfold install
  rw [lookup_elsewhere (show st1bBrKey ≠ ptrueKey by decide)]
  rw [lookup_elsewhere (show st1bBiKey ≠ ptrueKey by decide)]
  rw [lookup_elsewhere (show ld1bBrKey ≠ ptrueKey by decide)]
  rw [lookup_elsewhere (show ld1bBiKey ≠ ptrueKey by decide)]
  rw [lookup_elsewhere (show whileloKey ≠ ptrueKey by decide)]
  exact lookup_iff.mpr (put_here _ _ _)

theorem lookup_whilelo (p : Programs) :
    lookup (install base p) whileloKey = some (⟨whilelo, p.whilelo⟩ : Entry whileloKey) := by
  unfold install
  rw [lookup_elsewhere (show st1bBrKey ≠ whileloKey by decide)]
  rw [lookup_elsewhere (show st1bBiKey ≠ whileloKey by decide)]
  rw [lookup_elsewhere (show ld1bBrKey ≠ whileloKey by decide)]
  rw [lookup_elsewhere (show ld1bBiKey ≠ whileloKey by decide)]
  exact lookup_iff.mpr (put_here _ _ _)

theorem lookup_ld1bBi (p : Programs) :
    lookup (install base p) ld1bBiKey = some (⟨ld1bBi, p.ld1bBi⟩ : Entry ld1bBiKey) := by
  unfold install
  rw [lookup_elsewhere (show st1bBrKey ≠ ld1bBiKey by decide)]
  rw [lookup_elsewhere (show st1bBiKey ≠ ld1bBiKey by decide)]
  rw [lookup_elsewhere (show ld1bBrKey ≠ ld1bBiKey by decide)]
  exact lookup_iff.mpr (put_here _ _ _)

theorem lookup_ld1bBr (p : Programs) :
    lookup (install base p) ld1bBrKey = some (⟨ld1bBr, p.ld1bBr⟩ : Entry ld1bBrKey) := by
  unfold install
  rw [lookup_elsewhere (show st1bBrKey ≠ ld1bBrKey by decide)]
  rw [lookup_elsewhere (show st1bBiKey ≠ ld1bBrKey by decide)]
  exact lookup_iff.mpr (put_here _ _ _)

theorem lookup_st1bBi (p : Programs) :
    lookup (install base p) st1bBiKey = some (⟨st1bBi, p.st1bBi⟩ : Entry st1bBiKey) := by
  unfold install
  rw [lookup_elsewhere (show st1bBrKey ≠ st1bBiKey by decide)]
  exact lookup_iff.mpr (put_here _ _ _)

theorem lookup_st1bBr (p : Programs) :
    lookup (install base p) st1bBrKey = some (⟨st1bBr, p.st1bBr⟩ : Entry st1bBrKey) := by
  unfold install
  exact lookup_iff.mpr (put_here _ _ _)

end Sve

end
end IsaWitness.Std.RegistryV2
