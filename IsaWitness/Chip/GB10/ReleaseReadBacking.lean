/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MemoryExceptionEntry
public import IsaWitness.Chip.ReleaseRamReadBacking
public import IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME

import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData

public section

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Kit.Closure.UserOnly IsaWitness.Std.Exception

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private def readSpanFits : PhysicalMapEntry → Bool
  | .ram span => decide (span.start + span.bytes < 2 ^ 56)
  | _ => true

private theorem ramFits (pa : Nat) (mapped : InRam gb10 pa) : pa + 1 < 2 ^ 56 := by
  obtain ⟨span, present, inside⟩ := mapped
  have allFit : gb10.memoryMap.all readSpanFits = true := by decide +kernel
  have bound := List.all_eq_true.mp allFit (.ram span) present
  simp only [readSpanFits, decide_eq_true_eq] at bound
  unfold ByteSpan.contains at inside
  omega

/-- The mapped GB10 RAM span avoids the model's MMIO windows and address wrap. -/
theorem ordinaryRamSpan {pa n : Nat} (positive : 0 < n)
    (mapped : ∀ i < n, InRam gb10 (pa + i)) :
    (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have windows := (outsideModelWindows_iff (pa + i)).2 (ramAvoidsModelWindows _ (mapped i hi))
    unfold OutsideModelWindows at windows
    have gic : ((pa + i) / 65536 == GIC_BASE.toNat) = false := beq_eq_false_iff_ne.mpr windows.1
    have uart : ((pa + i) / 65536 == UART_BASE.toNat) = false := beq_eq_false_iff_ne.mpr windows.2
    simp only [isMMIO, Nat.shiftRight_eq_div_pow, Nat.reducePow, gic, uart, Bool.false_or]
  · have last := ramFits (pa + (n - 1)) (mapped (n - 1) (by omega))
    omega

private theorem releaseRead_backedConditions {s : State} {n pa : Nat} (positive : 0 < n)
    (backed : ReleaseRamReadBacking gb10 s n pa) :
    (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧ ReadBacked n pa s := by
  obtain ⟨located, bytes⟩ := (releaseRamReadBacking_iff _ _ _ _).1 backed
  obtain ⟨ordinary, bound⟩ := ordinaryRamSpan positive located
  exact ⟨ordinary, bound, bytes⟩

/-- Use the approved release backing at each actual ordinary physical chunk of a plain GPR read. -/
theorem plainGprReadReady_of_releaseBacking {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (positive : 0 < n)
    (scope : InScope s va acc c)
    (lanes : ¬ inQuantity16 va n → ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (memory : MemPremises s) (little : runVal (BigEndian acc.acctype) s = some false)
    (gpr : acc.acctype = .AccessType_GPR) (user : Debug.UserCtx s)
    (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (wholeBacking : inQuantity16 va n →
      ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          ReleaseRamReadBacking gb10 {s with mem := applyUpdate c.ee s.mem alt.update} n pa)
    (byteBacking : ¬ inQuantity16 va n →
      ∀ i < n, ∀ aligned (t : State), t.regs = s.regs →
        CrossingReadMemory s c acc va n t.mem →
          ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
            ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
              ReleaseRamReadBacking gb10 {t with mem := applyUpdate c.ee t.mem alt.update} 1 pa)
    : PlainGprReadReady s va n acc c := by
  refine ⟨scope, lanes, memory, little, ?_, ?_, ?_⟩
  · intro quantity alt member pa attrs ng gp result
    exact releaseRead_backedConditions positive (wholeBacking quantity alt member pa attrs ng gp result)
  · intro crosses i hi aligned t regs stable alt member pa attrs ng gp result
    obtain ⟨noMMIO, bounded, bytes⟩ := releaseRead_backedConditions (by decide)
      (byteBacking crosses i hi aligned t regs stable alt member pa attrs ng gp result)
    exact ⟨by simpa only [Nat.add_zero] using noMMIO 0 (by decide), bounded, bytes⟩

  · intro t regs va fault before shape access beforeRegs
    have same := beforeRegs.trans regs
    exact dataAbort_taken_of_matches va fault before (userCtx_congr user same) shape
      (by rw [access, gpr]; rfl) (same.symm ▸ halted)
      (by unfold CatchQuiet at *; rwa [same]) (same.symm ▸ encoding) (same.symm ▸ matched)


end IsaWitness.Chip.GB10

end
