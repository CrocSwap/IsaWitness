/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadTagFree
public import IsaWitness.Std.Cycle.Proof.S3ReadCross
public import IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
import all IsaWitness.Std.Cycle.Proof.S3ReadCross
import all IsaWitness.Std.Cycle.Proof.S3ReadOrderedMis
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedChunk
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedMemory
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryAlignmentFault
import all IsaWitness.Std.Arch.Memory.Internal.LoadSingle
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
import IsaWitness.Std.Model.Run

/-!
# Crossing reads with walk-value agreement

The crossing byte-by-byte read obligations (`S3ReadCross.memRead(P)_byteCross_runOK2`) assume each byte's backing at every state `t` with the call registers
whose memory satisfies `CrossingReadMemory`. That relation fixes only the walks' read addresses and the presence of
bytes, not the values read: once a lane's walk reaches a leaf, a memory with the same reads can point the leaf at an
MMIO or unbacked page, so no completed crossing read meets the premise (only walks that fault before a leaf do).

Here the lane backing is assumed only at memories reached from the call state's by the lanes' own walk updates
(`WalkUpdated`: the access-flag / dirty-state descriptor updates of the walks themselves), so every value a walk reads
agrees with the call state's up to those updates. The proofs are the tag-free ones (`S3ReadTagFree`, decision 12)
with that closure added to the byte loop's invariant: each lane's `ReadPost` records its memory as the call memory
after the lane's own walk update, one `WalkUpdated` step. Suffix `V`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

public section

/-- One lane step of the crossing read: an alternative of some lane's walk (`va + j`, `j < n`) at `m`, and its
descriptor update applied to `m`. -/
def WalkStep (c : Cfg) (acc : AccessDescriptor) (va : BitVec 64) (n : Nat)
    (m m' : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  ∃ (aligned : Bool) (j : Nat), j < n ∧
    ∃ alt ∈ (translate c (fun a => m.getD a 0) (accessOf acc aligned) (va + BitVec.ofNat 64 j)).alts,
      m' = applyUpdate c.ee m alt.update

/-- `m` is `base` after a sequence of the lanes' own walk updates (`WalkStep`): the reflexive-transitive closure,
stated as the least set containing `base` and closed under `WalkStep`. -/
def WalkUpdated (c : Cfg) (acc : AccessDescriptor) (va : BitVec 64) (n : Nat)
    (base m : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  ∀ P : Std.ExtHashMap Nat (BitVec 8) → Prop, P base → (∀ x y, P x → WalkStep c acc va n x y → P y) → P m

theorem WalkUpdated.refl {c : Cfg} {acc : AccessDescriptor} {va : BitVec 64} {n : Nat}
    {base : Std.ExtHashMap Nat (BitVec 8)} : WalkUpdated c acc va n base base :=
  fun _ h0 _ => h0

theorem WalkUpdated.step {c : Cfg} {acc : AccessDescriptor} {va : BitVec 64} {n : Nat}
    {base m : Std.ExtHashMap Nat (BitVec 8)} (aligned : Bool) (j : Nat) (hj : j < n) {alt : Alt}
    (member : alt ∈ (translate c (fun a => m.getD a 0) (accessOf acc aligned) (va + BitVec.ofNat 64 j)).alts)
    (h : WalkUpdated c acc va n base m) : WalkUpdated c acc va n base (applyUpdate c.ee m alt.update) :=
  fun P h0 hs => hs _ _ (h P h0 hs) ⟨aligned, j, hj, alt, member, rfl⟩
end

/-- **The crossing byte-by-byte load, as `NormalOrTakenWith`.** -/
private theorem memRead2DataByteCross_memV {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (scopes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (data : DataLoadAcc acc)
    (memory : MemPremises s) (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ inQuantity16 va n)
    (backing : ∀ i < n, ∀ aligned (t : State), t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      WalkUpdated c acc va n s.mem t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ k < 1, isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update}) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_read__2 va n acc pair false) s
      (fun _ t => t.regs = s.regs ∧ Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem ∧
        WalkUpdated c acc va n s.mem t.mem) := by
  have raw := memRead2_byteCross_of_guard_state (terminal := Cycle.Proof.ReadAbortDone W sX) scope data memory
    (fun t frame => unalignedFaultsL_run scope data notOrdered memory frame.1) width pair misaligned crosses noHalves
    (fun t => Cycle.Proof.ExecInvW W sX t ∧ CrossingReadMemory s c acc va n t.mem ∧
      WalkUpdated c acc va n s.mem t.mem) ⟨h, ⟨fun _ _ => rfl, fun _ => id⟩, .refl⟩
    (fun a b fr st => ⟨Cycle.Proof.execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 st.1, by rw [fr.2.1]; exact st.2.1,
      by rw [fr.2.1]; exact st.2.2⟩)
    (fun k a st => ⟨Cycle.Proof.execInvW_same (s := a) (t := bumpState k a) rfl rfl rfl st.1, st.2⟩) ?_
  case refine_1 =>
    intro i hi flag t regs ⟨hT, stable, walked⟩
    have current := inScope_transport (scopes i hi) regs (stable.1 i hi) stable.2
    have currentMem : MemPremises t :=
      ⟨by rw [regs]; exact memory.lse2, by rw [regs]; exact memory.noMTE2,
        (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
    rcases readChunk_mem hW ha64 current data flag currentMem (fun on => by rw [notOrdered] at on; cases on)
      (backing i hi flag t regs stable walked) hT with ⟨value, after, completed, post⟩ | fault
    · have hF : Cycle.Proof.ExecInvW W sX after :=
        Cycle.Proof.execInvW_readPostNT hT current.cfg post
      obtain ⟨sameRegs, sameReads, preserves⟩ := readDataPost_scopeFrame data.data post
      refine Or.inl ⟨value, after, completed, sameRegs.trans regs, hF, ⟨?_, ?_⟩, ?_⟩
      · intro j hj
        exact (sameReads _ _).trans (stable.1 j hj)
      · intro address present
        exact preserves address (stable.2 address present)
      · obtain ⟨alt, member, _, _, _, _, _, _, memEq, -⟩ := post
        rw [memEq]
        exact .step flag i hi member walked
    · exact Or.inr fault
  exact raw

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView.Decode
set_option autoImplicit false

public section

/-- **The crossing byte-by-byte read call obligation (`readP`).** At a call state `u` (`ExecInvW W sX u`), a
misaligned plain data load `Mem_read__1 va n acc pair` crossing a 16-byte quantity either completes keeping
`ExecInvW W sX` or takes a data abort into `ReadAbortDone W sX`. Tags come from `ReadPost` (decision 12); the lane backing is assumed only at memories reached from `u.mem` by the lanes' own walk updates (`WalkUpdated`). -/
theorem memReadP_byteCross_runOK2V {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (scopes : ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (data : Mem.Store.DataLoadAcc acc) (memory : Mem.Store.MemPremises u)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ Mem.Store.inQuantity16 va n)
    (backing : ∀ i < n, ∀ aligned (t : State), t.regs = u.regs →
      Translate.Proof.CrossingReadMemory u c acc va n t.mem →
      Translate.Proof.WalkUpdated c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ k < 1, Translate.isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          Kit.Closure.UserOnly.ReadBacked 1 pa {t with mem := Translate.applyUpdate c.ee t.mem alt.update}) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read__1 va n acc pair u) := by
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl <;> rfl
  rcases Translate.Proof.memRead2DataByteCross_memV hW ha64 h scope scopes noHalves data memory notOrdered width pair
    misaligned crosses backing with ⟨value, final, completed, _, hfin, _⟩ | ⟨tE, taken, hdone⟩
  · have hrun : Mem_read__1 va n acc pair u = .ok (Sail.BitVec.castWidth value) final := by
      unfold Mem_read__1
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, Functor.map, EStateM.map, completed, bind,
        EStateM.bind, pure, EStateM.pure]
    rw [hrun]
    exact (runOK2_ok _ _).2 hfin
  · have hrun : Mem_read__1 va n acc pair u = .error (.User (.Error_ExceptionTaken ())) tE := by
      unfold Mem_read__1
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, Functor.map, EStateM.map, taken, bind,
        EStateM.bind, pure, EStateM.pure]
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide, by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

/-- **The crossing byte-by-byte read call obligation (`read`, single).** At a call state `u` (`ExecInvW W sX u`), a
misaligned plain data load `Mem_read va n acc` crossing a 16-byte quantity either completes keeping
`ExecInvW W sX` or takes a data abort into `ReadAbortDone W sX`. Tags come from `ReadPost` (decision 12); the lane backing is assumed only at memories reached from `u.mem` by the lanes' own walk updates (`WalkUpdated`). -/
theorem memRead_byteCross_runOK2V {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope u va acc c)
    (scopes : ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (data : Mem.Store.DataLoadAcc acc) (memory : Mem.Store.MemPremises u)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (misaligned : IsAligned__1 va (n : Int) = false)
    (crosses : ¬ Mem.Store.inQuantity16 va n)
    (backing : ∀ i < n, ∀ aligned (t : State), t.regs = u.regs →
      Translate.Proof.CrossingReadMemory u c acc va n t.mem →
      Translate.Proof.WalkUpdated c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ k < 1, Translate.isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
          Kit.Closure.UserOnly.ReadBacked 1 pa {t with mem := Translate.applyUpdate c.ee t.mem alt.update}) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_read va n acc u) := by
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl <;> rfl
  rcases Translate.Proof.memRead2DataByteCross_memV hW ha64 h scope scopes noHalves data memory notOrdered width false
    (by simpa only [Bool.false_eq_true, ite_false] using misaligned) crosses backing with ⟨value, final, completed, _, hfin, _⟩ | ⟨tE, taken, hdone⟩
  · have hrun : Mem_read va n acc u = .ok (Sail.BitVec.castWidth value) final := by
      unfold Mem_read
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, Functor.map, EStateM.map, completed, bind,
        EStateM.bind, pure, EStateM.pure]
    rw [hrun]
    exact (runOK2_ok _ _).2 hfin
  · have hrun : Mem_read va n acc u = .error (.User (.Error_ExceptionTaken ())) tE := by
      unfold Mem_read
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, Functor.map, EStateM.map, taken, bind,
        EStateM.bind, pure, EStateM.pure]
    rw [hrun]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide, by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

end


end IsaWitness.Std.Cycle.Proof
