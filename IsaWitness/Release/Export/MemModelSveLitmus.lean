/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Export.Core
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.Sve

@[expose] public section
namespace IsaWitness.Std.MemModel.Sve
open Bridge.Thread
set_option autoImplicit false

abbrev Kind := Sail.ConcurrencyInterfaceV1.Access_kind ArmFull.arm_acc_type
def plain : Kind := .AK_explicit ⟨.AV_plain, .AS_normal⟩
def ldar : Kind := .AK_explicit ⟨.AV_plain, .AS_rel_or_acq⟩
def sve : Kind := .AK_arch (.SAcc_SVE false)
def asimd : Kind := .AK_arch (.SAcc_ASIMD false)

/-- Use the real log classifier and byte flags, with the observed byte supplied by rf. -/
def load (k : Kind) (n : Nat) (v : BitVec 64) : Event :=
  match bytesOfLog armCls [.memRead 0 1 none k false] ∅ 0 n with
  | [b] => { kind := .read, dropsReadHazard := b.dropsReadHazard,
             isScalableRead := b.isScalableRead, isNTRead := b.ntRead, isAcquire := b.acq,
             isAcquirePC := b.acqPC, tid := some 0, loc := some b.addr, size := 1,
             val := v, instId := b.inst }
  | _ => { kind := .fault }

def iw : Event := { kind := .write, isInit := true, loc := some 0, size := 1 }
def put (t : Nat) : Event :=
  { kind := .write, tid := some t, loc := some 0, size := 1, val := 1 }

def pairs {n : Nat} (ps : List (Nat × Nat)) : BRel n :=
  BRel.ofFn (fun i j => ps.any (fun p => p.1 == i.val && p.2 == j.val))

def byteExec {n : Nat} (ev : Fin n → Event) (po rf : List (Nat × Nat)) : FinExec n :=
  { ev, po := pairs po, rf := pairs rf, co := pairs [(0,1)],
    rmw := brEmpty, amo := brEmpty, lxsx := brEmpty,
    sm := BRel.ofFn (fun i j => i == j && (ev i).isM),
    iicoData := brEmpty, iicoCtrl := brEmpty, iicoOrder := brEmpty }

def rr (a b : Kind) : FinExec 4 :=
  byteExec (fun i => match i.val with
    | 0 => iw
    | 1 => put 1
    | 2 => load a 0 1
    | _ => load b 1 0) [(2,3)] [(1,2),(0,3)]

def fenced : FinExec 5 :=
  byteExec (fun i => match i.val with
    | 0 => iw
    | 1 => put 1
    | 2 => load sve 0 1
    | 3 => { kind := .barrier .dmbFull, tid := some 0, instId := 1 }
    | _ => load plain 2 0) [(2,3),(3,4),(2,4)] [(1,2),(0,4)]

def wr : FinExec 3 :=
  byteExec (fun i => match i.val with
    | 0 => iw
    | 1 => put 0
    | _ => load sve 1 0) [(1,2)] [(0,2)]

def allowed {n : Nat} (x : FinExec n) := Check.checkConsistent Variant.el0Default x

/-- Two plain reads cannot go backwards. -/
theorem plain_plain : allowed (rr plain plain) = false := by decide

/-- A first SVE read permits the older second value. -/
theorem sve_plain : allowed (rr sve plain) = true := by decide

/-- A second SVE read permits the older second value. -/
theorem plain_sve : allowed (rr plain sve) = true := by decide

/-- Two SVE reads can go backwards. -/
theorem sve_sve : allowed (rr sve sve) = true := by decide

/-- A non-streaming ASIMD read keeps the hazard. -/
theorem asimd_plain : allowed (rr asimd plain) = false := by decide

/-- DMB ISH still orders the reads. -/
theorem sve_dmb_plain : allowed fenced = false := by decide

/-- An earlier acquire still orders the reads. -/
theorem ldar_sve : allowed (rr ldar sve) = false := by decide

/-- A later acquire lets the earlier SVE read see the newer value. -/
theorem sve_ldar : allowed (rr sve ldar) = true := by decide

/-- An SVE read cannot miss the thread's own preceding store. -/
theorem store_sve : allowed wr = false := by decide

end IsaWitness.Std.MemModel.Sve
