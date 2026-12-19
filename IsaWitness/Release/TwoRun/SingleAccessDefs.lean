/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StorePairDefs

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.SingleAccess
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Form State UserReady btiFault Loc)
open IsaWitness.Release.TwoRun.Store LdstKit Forms.LoadStore
set_option autoImplicit false

/-- Scalar single-register addressing with no base writeback. -/
structure Transfer where
  form : Form
  sites : List Nat
  rn : BitVec 5
  rt : BitVec 5
  off : BitVec 64
  width : Nat

def Transfer.start (a : Transfer) (s : State) := advance a.sites (seen a.form s)

def Transfer.before (a : Transfer) (s : State) := front a.rn (a.start s)

/-- The descriptor draw uses its own occurrence on each side. SP operands require a
passing alignment check. Both address and descriptor are tied to the actual operands. -/
structure Prepared (a : Transfer) (op : MemOp) (s : State) (d : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor) : Prop where
  ready : UserReady a.form s
  bti : btiFault (seen a.form s) = false
  sp : a.rn.toNat = 31 → spBad (a.start s).regs = false
  drawn : draw (a.start s) d
  address : base a.rn (a.start s) + a.off = va
  access : Mem.accGPR0 op false false (a.rn.toNat != 31) d (a.start s).regs = acc

def Transfer.read (a : Transfer) (va : BitVec 64) (acc : AccessDescriptor) :=
  (IsaWitness.Std.Mem.Call.read va (dbytes a.width) acc).run

def Transfer.write (a : Transfer) (va : BitVec 64) (acc : AccessDescriptor) (s : State) :=
  (IsaWitness.Std.Mem.Call.write va (dbytes a.width) acc
    (BitVec.castWidth (storeData a.width a.rt (a.before s).regs))).run

def policy (pub : List Loc) (mem : Nat → Prop) : Lab := ⟨pub, mem, fun _ => True⟩

def ldrimmu (x : LdrImmU.Fields) : Transfer :=
  ⟨LdrImmU.form, [4471, 4472, 4473, 4463, 4464], x.Rn, x.Rt,
    LdrImmU.offset x, LdrImmU.dsz x⟩

def ldrhimmu (x : LdrhImmU.Fields) : Transfer :=
  ⟨LdrhImmU.form, [4489, 4490, 4491, 4463, 4464], x.Rn, x.Rt,
    LdrhImmU.offset x, LdrhImmU.dsz x⟩

def ldur (x : Ldur.Fields) : Transfer :=
  ⟨Ldur.form, [4616, 4617, 4618, 4614, 4615], x.Rn, x.Rt,
    Ldur.offset x, Ldur.dsz x⟩

def strimmu (x : StrImmU.Fields) : Transfer :=
  ⟨StrImmU.form, [4525, 4526, 4527, 4463, 4464], x.Rn, x.Rt,
    StrImmU.offset x, StrImmU.dsz x⟩

end IsaWitness.Release.TwoRun.SingleAccess
