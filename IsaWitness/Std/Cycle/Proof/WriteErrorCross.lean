/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreByteCross
import all IsaWitness.Std.Cycle.Proof.S3StoreByteCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
import IsaWitness.Std.Model.Run
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

public import IsaWitness.Std.Cycle.Proof.S3StoreByteCrossValue
public import IsaWitness.Std.Cycle.Proof.ReadAlignProjection
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

public section

theorem writeCrossWith {terminal : State → Prop} {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Cfg} (scope : InScope s va acc c) (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (value : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ i < n, ∀ aligned (t : State), t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      StoreWalked c acc va n s.mem t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
            ∀ k < 8, pa ≠ a + k)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    (∃ final, Mem_set__2 va n acc pair false value s = .ok () final ∧ final.regs = s.regs) ∨
      ∃ final, Mem_set__2 va n acc pair false value s = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final := by
  have raw := memSet2_byteCross_of_guard_with_terminal (terminal := terminal) scope store.be memory
    (fun t frame => unalignedFaults_run scope store memory frame.1) noHalves value width
    pair misaligned crosses little
    (fun m => CrossingReadMemory s c acc va n m ∧ StoreWalked c acc va n s.mem m)
    ⟨⟨fun _ _ => rfl, fun _ => id⟩, .refl⟩ ?_
  case refine_1 =>
    intro i hi flag byte t regs ⟨stable, walked⟩
    have here := inScope_transport (scopes i hi) regs (stable.1 i hi) stable.2
    have result := storeChunk_normal_or_fault_with_terminal here store flag byte
      (by rw [regs]; exact memory.lse2) (by rw [regs]; exact memory.noMTE2)
      (fun alt member pa attrs ng gp outcome => by
        obtain ⟨ordinary, bound, _⟩ := ram i hi flag t regs stable walked alt member pa attrs ng gp outcome
        exact ⟨ordinary, bound⟩) (entry t regs)
    rcases result with ⟨_, final, completed, post⟩ | fault
    · have future j (hj : j < n) := storeDataPost_scopeFrame store.gpr flag (Sail.BitVec.castWidth byte) post
        (va + BitVec.ofNat 64 j) (accessOf acc true) (by
          intro alt member pa attrs ng gp outcome a found byte index k hk
          have zero : byte = 0 := by omega
          simpa only [zero, Nat.add_zero] using
            (ram i hi flag t regs stable walked alt member pa attrs ng gp outcome).2.2 j hj a
              (by rw [← stable.1 j hj]; exact found) k hk)
      have ⟨sameRegs, _, present⟩ := future i hi
      refine Or.inl ⟨_, final, completed, sameRegs.trans regs, ⟨?_, ?_⟩, ?_⟩
      · intro j hj
        exact ((future j hj).2.1).trans (stable.1 j hj)
      · exact fun a initial => present a (stable.2 a initial)
      · obtain ⟨alt, member, pa, a, g, p, outcome, _, eq, _⟩ := post
        rw [eq]
        exact .step flag i hi member outcome _ walked
    · exact Or.inr fault
  rcases raw with ⟨_, final, completed, regs, _⟩ | fault
  · exact Or.inl ⟨final, completed, regs⟩
  · exact Or.inr fault

end
end IsaWitness.Std.Translate.Proof
