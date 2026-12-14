/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Interface.SveV1.P

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
set_option autoImplicit false

structure ByteFacts (inv : Inventory) : Prop where
  ldBr : ProgramFacts (inv .ld1bBr)
  ldBi : ProgramFacts (inv .ld1bBi)
  stBr : ProgramFacts (inv .st1bBr)
  stBi : ProgramFacts (inv .st1bBi)

/-- Input at loop entry, after address formation and any SP check. -/
structure BytePlan where
  base : BitVec 64
  vlBits : Nat
  size : Fin 4
  pred : BitVec 256

def BytePlan.stride (p : BytePlan) : Nat := 2 ^ p.size.val

def BytePlan.lanes (p : BytePlan) : List Nat :=
  (List.range (p.vlBits / (8 * p.stride))).filter fun i => p.pred.getLsbD (p.stride * i)

def BytePlan.va (p : BytePlan) (i : Nat) : BitVec 64 := p.base + BitVec.ofNat 64 i

/-- Only successful calls advance the cut. The faulting lane has its own post-state. -/
inductive ByteFold (pass : Nat → State → State → Prop) (fault : Nat → State → State → Prop) :
    List Nat → State → State → List Nat → Option Nat → Prop where
  | done (s : State) : ByteFold pass fault [] s s [] none
  | stop {s t i is} : fault i s t → ByteFold pass fault (i :: is) s t [] (some i)
  | next {s t u i is completed pending} : pass i s t →
      ByteFold pass fault is t u completed pending →
      ByteFold pass fault (i :: is) s u (i :: completed) pending

structure FoldFacts : Prop where
  complete : ∀ {pass fault s t completed p},
    ByteFold pass fault (BytePlan.lanes p) s t completed none → completed = p.lanes
  strictCut : ∀ {pass fault s t completed p i},
    ByteFold pass fault (BytePlan.lanes p) s t completed (some i) →
      ∃ rest, p.lanes = completed ++ i :: rest

end IsaWitness.Std.SveV1
