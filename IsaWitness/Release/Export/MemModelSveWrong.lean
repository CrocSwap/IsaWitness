/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemModelSveLitmus

@[expose] public section
namespace IsaWitness.Std.MemModel.Sve
open Check
set_option autoImplicit false
variable {n : Nat} (v : Variant) (ex : FinExec n)

-- Keep only one of the two exclusions in the checker.
def oneHaz (earlier : Bool) : BRel n :=
  let expR := bsInter ex.bExp ex.bR
  let ordinary := bsDiff expR (ex.bSetOf Event.dropsReadHazard)
  let expW := bsInter ex.bExp ex.bW
  let scaOpt := brOpt ex.bScaClass
  brComp
    (brComp
      (brComp
        (brComp
          (brComp
            (brComp
              (brComp
                (brDomRestrict (if earlier then ordinary else expR) (brInter ex.po (bSameLoc v ex)))
                (brIdOn (if earlier then expR else ordinary)))
              scaOpt)
            (brIdOn expR))
          (brInter ex.bCa ex.bExtRel))
        (brIdOn expW))
      scaOpt)
    (brIdOn expW)

def oneSide (earlier : Bool) : Bool :=
  brIrrefl (brPlus (brUnion (brUnion (bLocalHwReqs v ex)
    (oneHaz v ex earlier)) (bObs ex))) &&
  brIrrefl (brComp (bPoRW v ex) ex.rf) &&
  brIrrefl (brComp (bPoWM v ex) ex.bCa) &&
  brEmptyRel (bAtomicViolations ex)

def overmark (k : Kind) (e : Event) : Event :=
  match k with
  | .AK_arch (.SAcc_ASIMD _) => { e with dropsReadHazard := true }
  | _ => e

def alsoAsimd (a b : Kind) : FinExec 4 :=
  let x := rr a b
  { x with ev := fun i =>
    match i.val with
    | 2 => overmark a (x.ev i)
    | 3 => overmark b (x.ev i)
    | _ => x.ev i }

/-- Testing only the earlier read wrongly forbids plain then SVE. -/
theorem earlier_wrong : oneSide Variant.el0Default (rr plain sve) true = false ∧
    allowed (rr plain sve) = true := ⟨by decide, plain_sve⟩

/-- Testing only the later read wrongly forbids SVE then plain. -/
theorem later_wrong : oneSide Variant.el0Default (rr sve plain) false = false ∧
    allowed (rr sve plain) = true := ⟨by decide, sve_plain⟩

/-- Marking ASIMD as well wrongly allows ASIMD then plain. -/
theorem asimd_wrong : allowed (alsoAsimd asimd plain) = true ∧
    allowed (rr asimd plain) = false := ⟨by decide, asimd_plain⟩

end IsaWitness.Std.MemModel.Sve
