/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.ReadLoop
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.TerminalConfig
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.ReadLoop
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.ByteProgress
public import IsaWitness.Std.Cycle.Proof.S3ReadTagFree
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.ByteScope
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Arch.Translate.Defs.Run
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import IsaWitness.Std.Arch.Fetch.FetchTransport
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- A crossing load exposes only the bytes completed before the fault. -/
public theorem byte_read_frame {sX s z : State} {W : Footprint} {c : Cfg} {va : BitVec 64}
    {acc : AccessDescriptor} {n : Nat} (back : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (data : DataLoadAcc acc) (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ inQuantity16 va n)
    (sep : DescDisjoint s)
    (R : State → Prop) (init : R s)
    (same : ∀ t u : State, u.regs = t.regs → u.mem = t.mem → u.events = t.events → R t → R u)
    (one : ∀ (x : BitVec 64) (flag : Bool) (val : BitVec 8) (t u : State), R t →
      AArch64_MemSingle_read__1 x 1 acc flag false t = .ok val u →
      R u ∧ EventsPrefix t u ∧ dataVATraceV2 (eventDelta t u) = [(some x.toNat, 1, false)])
    (ab : Mem_read__2 va n acc pair false s = .error (.User (.Error_ExceptionTaken ())) z) :
    EventsPrefix s z ∧ ∃ k < n, (∀ b, b ∈ runBytes s z ↔ b ∈ accBytes [(false, va, k)]) ∧
      ∀ q : BitVec 64, q.toNat < 2^55 → ∀ b, el0ReadByte? z q = some b →
        el0ReadByte? s q = some b := by
  let stop := fun z => EventsPrefix s z ∧ ∃ k < n, (∀ b, b ∈ runBytes s z ↔ b ∈ accBytes [(false, va, k)]) ∧
      ∀ q : BitVec 64, q.toNat < 2^55 → ∀ b, el0ReadByte? z q = some b →
        el0ReadByte? s q = some b
  have res := memRead2_byteCross_indexed (terminal := stop) scope data memory
    (fun _ fr => unalignedFaultsL_run scope data notOrdered memory fr.1) width pair misaligned crosses noHalves
    (fun i t => ExecInvW W sX t ∧ R t ∧ progress s va false (0 : BitVec (n*8)) i t)
    ⟨inv, init, start _ _ _ _⟩
    (fun t u _ fr h => ⟨execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 h.1,
      same t u fr.1 fr.2.1 fr.2.2.1 h.2.1, carry h.2.2 fr.2.1 fr.2.2.2.2.2.2 fr.2.2.1⟩)
    (fun k t _ h => ⟨execInvW_same (s := t) (t := bumpState k t) rfl rfl rfl h.1,
      same t _ rfl rfl rfl h.2.1, carry h.2.2 rfl rfl rfl⟩) ?_
  case refine_1 =>
    intro i hi flag t regs h
    obtain ⟨hT, release, prior⟩ := h
    let x := va + BitVec.ofNat 64 i
    obtain ⟨d, here, hd, cfg, mt⟩ := at_byte scope host data.data back hT regs memory x
    have nf : (accessOf acc flag).fetch = false := by
      rcases data.data with e | e <;> unfold accessOf <;> rw [e] <;> rfl
    have quantity : inQuantity16 x 1 := inQuantity16_of (by omega) (by omega)
    rcases dataTranslation_cases d (memOf t) _ x nf with ⟨a, pa, attrs, ng, gp, singleton, ok⟩ | bad
    · obtain ⟨val, u, step, post⟩ := readSingleChunk_run (n := 1) flag false here data mt (.inl rfl)
        (fun impossible => False.elim (Bool.false_ne_true impossible)) quantity (by
          intro b hb
          rw [singleton, List.mem_singleton] at hb
          subst b
          obtain ⟨ram, bound, dom⟩ := ram_byte (backed_at_call hT back) here.cfg nf a
            (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp ok
          exact ⟨pa, attrs, ng, gp, ok, ram, bound, dom⟩)
        (fun on => by rw [notOrdered] at on; cases on)
      obtain ⟨ru, pref, log⟩ := one x flag val t u release step
      have reg : u.regs = t.regs := by obtain ⟨_, _, _, _, _, _, _, r, _⟩ := post; exact r
      obtain ⟨ti, sm⟩ := read_post_frame prior.1 cfg nf sep post
      refine .inl ⟨val, u, ?_, reg.trans regs, execInvW_readPostNT hT here.cfg post, ru,
        ti, prior.2.1.trans pref, log_step prior pref log, ?_⟩
      · unfold AArch64_MemSingle_read
        dsimp only [x] at step
        simp only [Functor.map, EStateM.map, step, Sail.BitVec.castWidth_eq]
      · intro q ql pa addr
        rw [sm q pa addr, prior.2.2.2 q ql pa addr]
        simp
    · obtain ⟨u, err, config, pref, log, a, ha, mem⟩ := memSingleRead_fault_taken_with_terminal
        (fun u => (∀ q, cfgAt u q = cfgAt t q) ∧ EventsPrefix t u ∧ dataVATraceV2 (eventDelta t u) = [] ∧
          ∃ a ∈ (translate d (memOf t) (accessOf acc flag) x).alts, u.mem = applyUpdate d.ee t.mem a.update)
        t x 1 acc flag false (.inl rfl) quantity mt.lse2 mt.noMTE2
        (abort_terminal_cfg (n := 1) hT here hd data.data flag bad)
      obtain ⟨p, trace, frame⟩ := finish prior sep cfg nf
        (fun q => (config q).trans (cfgAt_regs_only s t q regs)) pref log ha mem
      refine .inr ⟨u, ?_, p, i, hi, trace, by simpa using frame⟩
      unfold AArch64_MemSingle_read
      dsimp only [x] at err
      simp only [Functor.map, EStateM.map, err]
  rcases res with ⟨_, _, ok, _⟩ | ⟨_, err, done⟩
  · rw [ab] at ok
    cases ok
  · rw [ab] at err
    cases err
    exact done
end IsaWitness.Std.Leak
