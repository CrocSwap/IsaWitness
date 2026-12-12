/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutCall
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutSingle

/-! # D369/A46: `CutCoupled` for faulting single-copy loads and stores

A real single-copy store (plain or pair, within one 16-byte quantity) or load that faults has written or read no
byte (`FaultCutSingle`). Against a successful flat call, that is the empty prefix of the flat write list, so the
call step is coupled with no continuation premise (`CutCoupled.call_abort` / `store_abort`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

theorem byteWrites_zero (va : BitVec 64) {m : Nat} (v : BitVec m) : byteWrites va v 0 = [] := rfl

theorem width_beq {n : Nat} (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    (((((n == 1) || (n == 2)) || (n == 4)) || (n == 8)) || (n == 16)) = true := by
  rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem mem_read_error {va : BitVec 64} {n : Nat} {a : AccessDescriptor} {s z : State} {e : Sail.Error exception}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (h : Mem_read__2 va n a false false s = .error e z) :
    Mem_read va n a s = .error e z := by
  unfold Mem_read
  simp [ArmFull.assert, PreSail.assert, width_beq width, bind, EStateM.bind, Functor.map, EStateM.map, h,
    pure, EStateM.pure]

theorem mem_read1_error {va : BitVec 64} {n : Nat} {a : AccessDescriptor} {s z : State} {e : Sail.Error exception}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (h : Mem_read__2 va n a false false s = .error e z) :
    Mem_read__1 va n a false s = .error e z := by
  unfold Mem_read__1
  simp [ArmFull.assert, PreSail.assert, width_beq width, bind, EStateM.bind, Functor.map, EStateM.map, h,
    pure, EStateM.pure]

variable {H : Handler} {s f t g : State}

/-- **Faulting single-copy store** (`writePO va n a false false w`, the plain store's model call). -/
theorem CutCoupled.single_store_abort {va : BitVec 64} {n : Nat} {a : AccessDescriptor} {w : BitVec (n * 8)}
    {op : State → Call Unit} {cont : Unit → Prog} {W : Footprint} {sX : State} {c : Cfg}
    (hs : op s = .mem (.writePO va n a false false w)) (hf : op f = .mem (.writePO va n a false false w))
    (flat : H (op f) f = .ok () g)
    (scope : InScope s va a c) (store : StoreAcc a) (memory : MemPremises s)
    (noHalves : (a.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (little : runVal (BigEndian a.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf a (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : DescDisjoint s)
    (ab : Mem_set__2 va n a false false w s = .error (.User (.Error_ExceptionTaken ())) t) :
    CutCoupled H plainAccsR plainWritesR (.call op cont) s f := by
  have cut := memSingle_store_abortCut scope store memory noHalves w width quantity little ram inv host sep ab
  refine CutCoupled.store_abort (i := 0) (.inr (.inr ⟨false, false, hf⟩)) flat (by rw [hs]; exact ab) ?_
    (Nat.zero_le _)
  rw [byteWrites_zero]; exact cut

/-- **Faulting pair store** within one quantity (`writePO va n a true false w`). -/
theorem CutCoupled.pair_store_abort {va : BitVec 64} {n : Nat} {a : AccessDescriptor} {w : BitVec (n * 8)}
    {op : State → Call Unit} {cont : Unit → Prog} {W : Footprint} {sX : State} {c : Cfg}
    (hs : op s = .mem (.writePO va n a true false w)) (hf : op f = .mem (.writePO va n a true false w))
    (flat : H (op f) f = .ok () g)
    (scope : InScope s va a c) (store : StoreAcc a) (gpr : a.acctype = .AccessType_GPR) (memory : MemPremises s)
    (width : n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian a.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf a (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : DescDisjoint s)
    (ab : Mem_set__2 va n a true false w s = .error (.User (.Error_ExceptionTaken ())) t) :
    CutCoupled H plainAccsR plainWritesR (.call op cont) s f := by
  have cut := memPair_store_abortCut scope store gpr memory w width quantity little ram inv host sep ab
  refine CutCoupled.store_abort (i := 0) (.inr (.inr ⟨true, false, hf⟩)) flat (by rw [hs]; exact ab) ?_
    (Nat.zero_le _)
  rw [byteWrites_zero]; exact cut

/-- **Faulting single-copy load** (`read va n a`): no byte read, so the empty prefix of any flat write list. -/
theorem CutCoupled.single_load_abort {va : BitVec 64} {n : Nat} {a : AccessDescriptor}
    {op : State → Call (BitVec (n * 8))} {cont : BitVec (n * 8) → Prog} {Wf : WriteFnR} {v : BitVec (n * 8)}
    {W : Footprint} {sX : State} {c : Cfg}
    (hs : op s = .mem (.read va n a)) (hf : op f = .mem (.read va n a))
    (flat : H (op f) f = .ok v g)
    (scope : InScope s va a c)
    (noHalves : (a.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (dataAcc : DataLoadAcc a)
    (notOrdered : (a.acqsc || a.acqpc || a.relsc) = false)
    (quantity : inQuantity16 va n) (memory : MemPremises s)
    (little : runVal (BigEndian a.acctype) s = some false)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf a (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : DescDisjoint s)
    (ab : Mem_read__2 va n a false false s = .error (.User (.Error_ExceptionTaken ())) t) :
    CutCoupled H plainAccsR Wf (.call op cont) s f := by
  have cut := memSingle_load_abortCut scope noHalves width dataAcc notOrdered quantity memory little backed inv
    host sep ab
  refine CutCoupled.call_abort (t := t) (i := 0) (wr := []) flat ?_ ?_ (List.nil_prefix)
  · rw [hs]; exact mem_read_error width ab
  · rw [hf]; exact cut

end

end IsaWitness.Std.Leak
