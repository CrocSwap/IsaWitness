/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.Forms.Export.TwoRun

@[expose] public section
namespace IsaWitness.Release.TwoRun.Store
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Form State Undef UserReady btiFault featureAt)
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface LdstKit
set_option autoImplicit false
noncomputable section

def seen (f : Form) (s : State) : State :=
  { s with regs := Register.SEE.set f.seeIndex s.regs }

def advance : List Nat → State → State
  | [], s => s
  | k :: ks, s => advance ks { s with choiceOcc := s.choiceOcc.insert k (s.choiceOcc.getD k 0 + 1) }

def draw (s : State) (D : AccessDescriptor) : Prop :=
  (Undef.model .AccessDescriptor).run (.occ 769 (s.choiceOcc.getD 769 0))
    (advance [769] s) = .ok D (advance [769] s)

def front (rn : BitVec 5) (s : State) : State :=
  let t := advance (Mem.accSites s.regs) (advance [769] s)
  if rn.toNat = 31 then advance (regime0Sites s.regs ++ [667]) (advance [1352] t) else t

def base (rn : BitVec 5) (s : State) : BitVec 64 :=
  if rn.toNat = 31 then s.regs.SP_EL0 else Forms.AddSubShift.rd64 rn s.regs

def descriptor (tc : Bool) (D : AccessDescriptor) (s : State) : AccessDescriptor :=
  Mem.accGPR0 .MemOp_STORE false false tc D s.regs

def pairStart (s : State) : State := advance [4456, 4457, 4458] s

def pairState (rn : BitVec 5) (s : State) : State :=
  advance [667] (advance (regime0Sites s.regs) (advance [4459, 739] (front rn (pairStart s))))

/-- Both source registers are read before any writeback. The lower address holds Rt. -/
def pairCall (n : Nat) (rt rt2 : BitVec 5) (va : BitVec 64) (acc : AccessDescriptor)
    (be : Bool) (s : State) : SailM Unit :=
  (Std.Mem.Call.writeP va (pbytes2 n) acc true
    (Model.BitVec.castWidth (pairFull n be (storeData n rt s.regs)
      (storeData n rt2 s.regs)))).run

structure PairInput (f : Form) (rn : BitVec 5) (off : BitVec 64) (tc : Bool)
    (s : State) (D : AccessDescriptor) (va : BitVec 64) (acc : AccessDescriptor)
    (be : Bool) : Prop where
  ready : UserReady f s
  bti : btiFault (seen f s) = false
  sp : rn.toNat = 31 → spBad (seen f s).regs = false
  lse : featureAt (seen f s).regs .FEAT_LSE2 = true
  drawn : draw (pairStart (seen f s)) D
  address : base rn (seen f s) + off = va
  access : descriptor tc D (seen f s) = acc
  endian : bigEnd (seen f s).regs = be

open Forms.LoadStore.StpOffset in
def OffsetInput (x : Fields) := PairInput form x.Rn (offset x) (tc x)

open Forms.LoadStore.StpOffset in
def offsetState (x : Fields) (s : State) := pairState x.Rn (seen form s)

open Forms.LoadStore.StpOffset in
def offsetCall (x : Fields) (va : BitVec 64) (acc : AccessDescriptor)
    (be : Bool) (s : State) := pairCall (dsz x) x.Rt x.Rt2 va acc be (seen form s)

end
end IsaWitness.Release.TwoRun.Store
