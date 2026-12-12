/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3CallArgsLoopKit
public import IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Cycle.Proof.S3CallArgsLoopKit
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Defs.AccDesc
public import IsaWitness.Std.Forms.Sve.Bytes.Load
public import IsaWitness.Std.Forms.Sve.Bytes.Store
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Bytes.Store
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Kit.SimdReg
import IsaWitness.Std.Kit.SimdControlFacts
import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
public import IsaWitness.Std.Kit.SveAccess.Program
public import IsaWitness.Std.Cycle.Proof.S3CensusQ
import all IsaWitness.Std.Cycle.Proof.S3El3Traps
import all IsaWitness.Std.Kit.SveAccess.Trap.Defs
import all IsaWitness.Std.Kit.SveAccess.Program
import all IsaWitness.Std.Model.SimdAccess.Defs
public import IsaWitness.Std.Forms.Sve.Length.Gate
public import IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Kit.EodCases.Defs
import all IsaWitness.Std.Cycle.Proof.S3CensusQ

/- Adapted from lane-a3 D266 (732cb04ca) for the additive registry. -/
@[expose] public section
namespace IsaWitness.Std.Cycle.Proof.SveBytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Forms.Sve S3CallArgsLoop
set_option autoImplicit false

/-- The descriptor's EL, security state and transaction flag still match
the inputs at the descriptor peek, including after earlier byte accesses. -/
def matchesOp (op : MemOp) (d : AccessDescriptor) (r : Regs) : Prop :=
  ∃ seed tag r₀, d = Mem.accSVEV2 op false true tag seed r₀ ∧ inR r₀ = inR r

end IsaWitness.Std.Cycle.Proof.SveBytes
end

public section
namespace IsaWitness.Std.Cycle.Proof.SveBytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Forms.Sve S3CallArgsLoop
set_option autoImplicit false

variable {op : MemOp} {d : AccessDescriptor}

theorem matchesOp.after {α : Type} {m : Mem.Call α} {v : α} {s t : State}
    (guard : matchesOp op d s.regs) (kind : S3CallsQ.OkFramed m)
    (ok : (Call.mem m).run s = .ok v t) : matchesOp op d t.regs := by
  obtain ⟨seed,tag,r₀,eq,h⟩ := guard
  exact ⟨seed,tag,r₀,eq,h.trans (S3CallsQ.memCall_ok_accInputs kind ok).symm⟩

theorem read_ok (a : BitVec 64) (s : State) (h : matchesOp .MemOp_LOAD d s.regs) :
    CensusQV3 s (.mem (.read a 1 d)) := by
  obtain ⟨seed,tag,r₀,rfl,eq⟩ := h
  simp only [inR, Prod.mk.injEq] at eq
  intro _
  apply Or.inr
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,.inl eq.1,.inl eq.2.1,.inl eq.2.2,
    rfl,rfl,rfl,rfl,rfl⟩

theorem write_ok (a : BitVec 64) (v : BitVec 8) (s : State) (h : matchesOp .MemOp_STORE d s.regs) :
    CensusQV3 s (.mem (.write a 1 d v)) := by
  obtain ⟨seed,tag,r₀,rfl,eq⟩ := h
  simp only [inR, Prod.mk.injEq] at eq
  intro _
  apply Or.inr
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,.inl eq.1,.inl eq.2.1,.inl eq.2.2,
    rfl,rfl,rfl,rfl,rfl⟩

end IsaWitness.Std.Cycle.Proof.SveBytes
end

public section
namespace IsaWitness.Std.Cycle.Proof.SveBytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Forms.Sve
set_option autoImplicit false

open SimdControlFacts
theorem setup {p : Prog} {G : Regs → Prop} (h : p.CallArgs @CensusQV3 G) :
    (SimdAccess.testRegs SimdAccess.streaming (SimdLength.lengthSetup true p)
      (SimdLength.lengthSetup false p)).CallArgs @CensusQV3 G := by
  have closed : ControlClosed (Prog.CallArgs @CensusQV3 G) :=
    ⟨fun a b => .test (a.mono fun _ h => h.1) (b.mono fun _ h => h.1), fun a => .bump a⟩
  exact closed.test (SimdControlFacts.lengthSetup closed true h)
    (SimdControlFacts.lengthSetup closed false h)

private theorem writeZ {vl : Nat} (zt : Fin 32) (v : BitVec vl) (G : Regs → Prop) :
    (Write.writeZ zt v).CallArgs @CensusQV3 G := by
  unfold Write.writeZ
  exact setup (.choose fun _ => .setRegs .done)

theorem load {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (n : Nat)
    (addr : Int → BitVec 64) (d : AccessDescriptor) (data : BitVec 8) (init : BitVec vl) :
    (Bytes.load mask zt n addr d data init).CallArgs @CensusQV3 (matchesOp .MemOp_LOAD d) := by
  unfold Bytes.load
  generalize (0 : Nat) = i
  generalize (data, init) = b
  induction n generalizing i b with
  | zero => exact writeZ _ _ _
  | succ n ih =>
    rw [Bytes.walk, Bytes.loadStep]
    split
    · refine .call (read_ok _) fun v => Prog.CallArgs.mono ?_ (ih (i+1) _)
      rintro _ ⟨s,t,h,ok,rfl⟩
      exact h.after (m := .read (addr i) 1 d) trivial ok
    · exact ih (i+1) _

theorem store {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w n : Nat)
    (addr : Int → BitVec 64) (d : AccessDescriptor) :
    (Bytes.store mask src w n addr d).CallArgs @CensusQV3 (matchesOp .MemOp_STORE d) := by
  unfold Bytes.store
  generalize (0 : Nat) = i
  induction n generalizing i with
  | zero => exact .done
  | succ n ih =>
    rw [Bytes.walk, Bytes.storeStep]
    split
    · refine .call (write_ok _ _) fun v => Prog.CallArgs.mono ?_ (ih (i+1))
      rintro _ ⟨s,t,h,ok,rfl⟩
      exact h.after (m := .write (addr i) 1 d (Bytes.lowByte src w i)) trivial ok
    · exact ih (i+1)

end IsaWitness.Std.Cycle.Proof.SveBytes
end

public section
namespace IsaWitness.Std.Cycle.Proof.SveBytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Forms.Sve
set_option autoImplicit false

open LdstKit Bytes
variable {G : Regs → Prop}

theorem peek {α : Type} {f : Regs → α} {k : α → Prog}
    (h : ∀ v, (k v).CallArgs @CensusQV3 G) : (Prog.peek f k).CallArgs @CensusQV3 G :=
  .peek fun v => (h v).mono fun _ h => h.1

theorem sized {α : Type} {f : Regs → α} {k : α → Prog}
    (h : ∀ v, (k v).CallArgs @CensusQV3 G) : (readSized f k).CallArgs @CensusQV3 G :=
  setup (peek h)

theorem descriptor (op : MemOp) (tag : Bool) {k : AccessDescriptor → Prog}
    (h : ∀ d, (k d).CallArgs @CensusQV3 (matchesOp op d)) :
    (Mem.accSVEProgV2 op false true tag k).CallArgs @CensusQV3 G := by
  unfold Mem.accSVEProgV2
  exact .choose fun seed => .skip (.peek fun d =>
    (h d).mono fun r he => ⟨seed,tag,r,he.2.symm,rfl⟩)

private theorem aligned {p : Prog} (h : p.CallArgs @CensusQV3 G) :
    (spCheckProg p).CallArgs @CensusQV3 G := by
  unfold spCheckProg
  refine .bump (.skip (.test (.call (fun _ _ _ => .inl trivial) (fun _ => h.mono ?_))
    (h.mono fun _ h => h.1)))
  rintro _ ⟨_,_,_,hr,_⟩
  exact (S3CallArgsAuto.dead_sp hr).elim

theorem select (rn : BitVec 5) (active : Bool) {idle fetch : Prog}
    (a : idle.CallArgs @CensusQV3 G) (b : fetch.CallArgs @CensusQV3 G) :
    (selectBase rn active idle fetch).CallArgs @CensusQV3 G := by
  unfold selectBase
  split
  · split
    · exact .choose fun check => by split; exact aligned a; exact a
    · exact a
  · split
    · exact aligned b
    · exact b

end IsaWitness.Std.Cycle.Proof.SveBytes
end

public section
namespace IsaWitness.Std.Cycle.Proof.SveBytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Forms.Sve
set_option autoImplicit false

open S3CallArgsAuto SveAccess SimdAccess
variable {G : Regs → Prop}

private theorem promote {p : Prog} (h : p.CallArgs ExcArgsOK G) : p.CallArgs @CensusQV3 G :=
  callArgs_mapQ (Q := @ExcArgsOK) (Q' := @CensusQV3) (fun _ _ hq _ => partTakenQ_toV3 (excArgsOK_partTakenQ hq)) h

theorem fp {el : BitVec 2}
    (h : ∀ r, G r → TargetOK r el ∨ (el = EL3 ∧ (hasEL3 r && el3TrapEnabled r) = true)) :
    (fpTrap el).CallArgs @CensusQV3 G := by
  apply promote
  unfold fpTrap
  exact .call (fun s hs => h s.regs hs) fun _ => .done

theorem enter (kind : Exception) (code : BitVec 25) (target : BitVec 2)
    (k : kind = .Exception_SMEAccessTrap ∨ kind = .Exception_SVEAccessTrap)
    (h : ∀ r, G r → TargetOK r target ∨ (target = EL3 ∧ EL3VecTrap r)) :
    (enterTrap kind code target).CallArgs @CensusQV3 G := by
  apply promote
  unfold enterTrap
  refine .choose fun _ => .choose fun _ => .choose fun _ => .call ?_ (fun _ => .done)
  intro s hs
  have ok := h s.regs hs
  refine ⟨ok.imp_right Or.inl,?_,rfl,?_,?_⟩
  all_goals rcases k with rfl | rfl
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inl rfl)
  all_goals rfl

end IsaWitness.Std.Cycle.Proof.SveBytes
end

public section
namespace IsaWitness.Std.Cycle.Proof.SveBytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Forms.Sve
set_option autoImplicit false

open S3CallArgsAuto SveAccess SimdAccess
variable {G : Regs → Prop}

theorem route (kind : Exception) (code : BitVec 25) (target : BitVec 2)
    (k : kind = .Exception_SMEAccessTrap ∨ kind = .Exception_SVEAccessTrap)
    (h : ∀ r, G r → TargetOK r target ∨ (target = EL3 ∧ EL3VecTrap r)) :
    (routeTrap kind code target).CallArgs @CensusQV3 G := by
  unfold routeTrap
  split
  · apply ca_askEL2
    intro enabled
    cases enabled
    · exact enter _ _ _ k fun _ _ => .inl (.inl rfl)
    · exact ca_testRegs _ (enter _ _ _ k fun _ g => .inl (.inr ⟨rfl,g.1.2⟩))
        (enter _ _ _ k fun _ _ => .inl (.inl rfl))
  · exact enter _ _ _ k h

theorem vector (stream : Bool) (target : BitVec 2) (nz : target ≠ EL0)
    (h : ∀ r, G r → TargetOK r target ∨ (target = EL3 ∧ EL3VecTrap r)) :
    (vectorTrap stream target).CallArgs @CensusQV3 G := by
  unfold vectorTrap
  split
  · unfold smeTrap
    rw [ite_eq_right nz]
    exact route _ _ _ (.inl rfl) h
  · exact route _ _ _ (.inr rfl) h

theorem el3 (stream : Bool) {p : Prog} (h : ∀ G, p.CallArgs @CensusQV3 G) :
    (checkVectorEL3 stream p).CallArgs @CensusQV3 G := by
  unfold checkVectorEL3
  apply ca_testRegs
  · split
    · exact vector _ _ (by decide) fun _ g => .inr ⟨rfl,el3VecTrap_of _ g.2⟩
    · exact ca_testRegs _ .raise (vector _ _ (by decide) fun _ g =>
        .inr ⟨rfl,el3VecTrap_of _ g.1.2⟩)
  · split
    · exact ca_testRegs _ (fp fun _ g => .inr ⟨rfl,g.2⟩) (h _)
    · unfold checkEL3
      exact ca_testRegs _ (ca_testRegs _ .raise (fp fun _ g => .inr ⟨rfl,g.1.2⟩)) (h _)

end IsaWitness.Std.Cycle.Proof.SveBytes
end

public section
namespace IsaWitness.Std.Cycle.Proof.SveBytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Forms.Sve
set_option autoImplicit false

open S3CallArgsAuto
open SveAccess SimdAccess
variable {G : Regs → Prop}

theorem el2 (stream : Bool) {p : Prog} (h : ∀ G, p.CallArgs @CensusQV3 G) :
    (checkVectorEL2 stream p).CallArgs @CensusQV3 G := by
  unfold checkVectorEL2
  apply ca_askEL2
  intro enabled
  cases enabled
  · exact el3 stream h
  · exact ca_testRegs _ (vector _ _ (by decide) fun _ g => .inl (.inr ⟨rfl,g.1.2⟩))
      (ca_testRegs _
        (ca_testRegs _ (fp fun _ g => .inl (.inr ⟨rfl,g.1.1.1.2⟩)) (el3 _ h))
        (ca_testRegs _ (fp fun _ g => .inl (.inr ⟨rfl,g.1.1.1.2⟩)) (el3 _ h)))

theorem mode (stream : Bool) {p : Prog} (h : ∀ G, p.CallArgs @CensusQV3 G) :
    (checkVectorMode stream p).CallArgs @CensusQV3 G := by
  unfold checkVectorMode
  apply Prog.CallArgs.bump
  apply ca_askHost
  intro host
  cases host
  · exact ca_testRegs _ (vector _ _ (by decide) fun _ _ => .inl (.inl rfl))
      (ca_testRegs _ (fp fun _ _ => .inl (.inl rfl)) (el2 _ h))
  · exact el2 stream h

private theorem check {p : Prog} (h : ∀ G, p.CallArgs @CensusQV3 G) :
    ∀ G, (SveAccess.checkSVE p).CallArgs @CensusQV3 G := by
  intro G
  unfold checkSVE
  exact ca_testRegs _ (mode true h) (ca_testRegs _ (mode true fun _ => by
    unfold smeTrap
    exact route _ _ EL1 (.inl rfl) fun _ _ => .inl (.inl rfl)) (mode false h))

theorem eod (bti : Bool) {p : Prog} (h : ∀ G, p.CallArgs @CensusQV3 G) :
    ∀ G, (EodCases.eodW bti p).CallArgs @CensusQV3 G := by
  intro G
  cases bti
  · exact h _
  · exact .test (.call (fun _ _ _ => .inl trivial) fun _ => h _) (h _)

theorem guarded (bti : Bool) {p : Prog} (h : ∀ G, p.CallArgs @CensusQV3 G) (G : Regs → Prop) :
    (gate bti (EodCases.eodW bti (SveAccess.checkSVE p))).CallArgs @CensusQV3 G :=
  .test (eod bti (check h) _) (eod bti (fun _ => .raise) _)

end IsaWitness.Std.Cycle.Proof.SveBytes
end
