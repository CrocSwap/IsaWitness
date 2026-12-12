/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SingleAbortV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutPair
public import IsaWitness.Std.Cycle.Proof.TypedSingleNoSve
import all IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.StoreLoop
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.TerminalConfig
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.StoreLoop
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.ByteProgress
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.ByteStep
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.ByteScope
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Arch.Translate.Defs.Run
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import IsaWitness.Std.Arch.Fetch.FetchTransport
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Leak
open TypedMem
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- A misaligned store crossing a 16-byte quantity. The same number k counts
the completed data bytes and the visible low bytes of the input. -/
public theorem memBytes_store_abortCutV3 {sX s z : State} {W : Footprint} {c : Cfg} {va : BitVec 64}
    {acc : AccessDescriptor} {n : Nat} (back : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (v : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (sep : DescDisjoint s) (low : va.toNat + n ≤ 2^55)
    (inj : El0PAInjOn s (fun y => va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + n))
    (entry : MemPremises sX) (wb : WBMap sX)
    (regime : runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (ab : Mem_set__2 va n acc pair false v s = .error (.User (.Error_ExceptionTaken ())) z) :
    NoSveData s z ∧ ∃ k < n, MemFaultCutV3 s z [(true, va, n)] k (byteWrites va v k) := by
  let stop := fun z => NoSveData s z ∧ ∃ k < n, MemFaultCutV3 s z [(true, va, n)] k (byteWrites va v k)
  have cat {t u : State} (p : EventsPrefix s t) (q : EventsPrefix t u)
      (a : NoSveData s t) (b : NoSveData t u) : NoSveData s u := by
    intro e he
    rw [EventsPrefix.eventDelta_append p q] at he
    exact (List.mem_append.mp he).elim (a e) (b e)
  have res := memSet2_byteCross_indexed (terminal := stop) scope store.be memory
    (fun _ fr => unalignedFaults_run scope store memory fr.1) noHalves v width pair misaligned crosses little
    (fun i t => ExecInvW W sX t ∧ NoSveData s t ∧ progress s va true v i t)
    ⟨inv, (by simp [NoSveData, eventDelta]), start _ _ _ _⟩
    (fun t u _ fr h => ⟨execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 h.1,
      by simpa only [NoSveData, eventDelta, fr.2.2.1] using h.2.1, carry h.2.2 fr.2.1 fr.2.2.2.2.2.2 fr.2.2.1⟩)
    (fun k t _ h => ⟨execInvW_same (s := t) (t := bumpState k t) rfl rfl rfl h.1,
      h.2.1, carry h.2.2 rfl rfl rfl⟩) ?_
  case refine_1 =>
    intro i hi flag val t regs h byte
    obtain ⟨hT, release, prior⟩ := h
    let x := va + BitVec.ofNat 64 i
    obtain ⟨d, here, hd, cfg, mt⟩ := at_byte scope host store.gpr back hT regs memory x
    have nf : (accessOf acc flag).fetch = false := by
      rcases store.gpr with e | e <;> unfold accessOf <;> rw [e] <;> rfl
    have quantity : inQuantity16 x 1 := inQuantity16_of (by omega) (by omega)
    unfold AArch64_MemSingle_set
    simp only [Sail.BitVec.castWidth_eq]
    rcases dataTranslation_cases d (memOf t) _ x nf with ⟨a, pa, attrs, ng, gp, singleton, ok⟩ | bad
    · obtain ⟨⟨⟩, u, step, post⟩ := storeSingle_run (n := 1) flag val here store mt.lse2 mt.noMTE2
        (.inl rfl) quantity (by
          intro b hb
          rw [singleton, List.mem_singleton] at hb
          subst b
          obtain ⟨ram, bound, _⟩ := ram_byte (backed_at_call hT back) here.cfg nf a
            (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp ok
          exact ⟨pa, attrs, ng, gp, ok, ram, bound⟩)
      have ax : TypedMem.Access x 1 acc true :=
        ⟨scope.el0, ⟨store.gpr, scope.nonsecure, scope.plain⟩, store.write, .inl rfl, by omega⟩
      obtain ⟨pref, ns, _⟩ := ax.write_noSve back entry regime wb hT step
      obtain ⟨_, log⟩ := single_write_trace x 1 acc flag false val t u ax
        mt.noMTE2 (noTme hT) hT.1.1.1.1.off.speIdle (ax.walk_trace back hT wb (controls back hT regime) flag) step
      have ru := cat prior.2.1 pref release ns
      have reg : u.regs = t.regs := by obtain ⟨_, _, _, _, _, _, _, r, _⟩ := post; exact r
      have hU := execInvW_storePost back hT here.cfg nf (show (accessOf acc flag).write = true from store.write)
        (storePage_of_quantity (.inl rfl) quantity) post
        (by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, tags⟩ := post; exact tags)
      exact .inl ⟨(), u, step, reg.trans regs, hU, ru,
        write_step prior (backed_at_call inv back) sep low inj hi cfg store byte post pref log⟩
    · obtain ⟨u, err, config, pref, log, a, ha, mem⟩ := memSingleSet_fault_taken_with_terminal
        (fun u => (∀ q, cfgAt u q = cfgAt t q) ∧ EventsPrefix t u ∧ dataVATraceV3 (eventDelta t u) = [] ∧
          ∃ a ∈ (translate d (memOf t) (accessOf acc flag) x).alts, u.mem = applyUpdate d.ee t.mem a.update)
        t x 1 acc flag false val (.inl rfl) quantity mt.lse2 mt.noMTE2
        (abort_terminal_cfgV3 (n := 1) hT here hd store.gpr flag bad)
      have ns := noSveData_of_traceNilV3 log
      have old := (noSveData_iff_traceEq.mp ns).symm.trans log
      obtain ⟨p, trace, frame⟩ := finish prior sep cfg nf
        (fun q => (config q).trans (cfgAt_regs_only s t q regs)) pref old ha mem
      have clean := cat prior.2.1 pref release ns
      have cut := abortCut_of_bytePrefix (v := v) low hi p trace (by simpa only [true_and] using frame)
      exact .inr ⟨u, err, clean, i, hi, (cut.toV3 clean).1⟩
  rcases res with ⟨_, _, ok, _⟩ | ⟨_, err, done⟩
  · rw [ab] at ok
    cases ok
  · rw [ab] at err
    cases err
    exact done
end IsaWitness.Std.Leak
