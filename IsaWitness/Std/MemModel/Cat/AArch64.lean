/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Cat.HwReqs

/-!
# Armv8/v9 EL0 Axiomatic Memory Model (`aarch64.cat`) (M2)

Hand-ported, line-referenced from `herdtools7` 7.59 (`6a13e0317dd86e475fbda7ace20e49509e2060c3`),
file `herd/libdir/aarch64.cat` (lines 60-177), EL0 core (non-VMSA, non-ifetch).

Defines `Consistent : Variant -> CandidateExec E -> Prop` as the conjunction of
the four EL0 architectural axioms:
1. `external`: `irreflexive ob` (`aarch64.cat:161`)
2. `coRW`: `irreflexive poRW; rf` (`aarch64.cat:168`)
3. `coWM`: `irreflexive poWM; ca` (`aarch64.cat:174`)
4. `atomic`: `empty (rmw & (fr; co)) \ (([Exp]; rmw; [Exp]) & (fri; [Exp & W]; coi))`
    (`aarch64.cat:177`)
-/
namespace IsaWitness.Std.MemModel.Cat

set_option autoImplicit false
@[expose] public section

variable {E : Type} (v : Variant) (ex : CandidateExec E)

/-! ## Hazard-ordered-before (`aarch64.cat:60-96`, EL0) -/

/-- `aarch64.cat:60-61` (EL0):
`[Exp & R]; (po & same-loc); [Exp & R]; sca-class?; [Exp & R]; (ca & ext); [Exp & W]; sca-class?;
    [Exp & W]` -/
def expHazOb : Rel E :=
  let expR := sInter ex.Exp ex.R
  -- Deliberate departure from herd, which lacks Arm B2.4.6 YMBMZ.
  -- Neither read in the po pair may carry the hazard exception (including HBBTV).
  let ordinary := sDiff expR (ex.setOf Event.dropsReadHazard)
  let expW := sInter ex.Exp ex.W
  let scaOpt := rOpt ex.scaClass
  rComp
    (rComp
      (rComp
        (rComp
          (rComp
            (rComp
              (rComp
                (rComp (rIdOn ordinary) (rInter ex.po (sameLoc v ex)))
                (rIdOn ordinary))
              scaOpt)
            (rIdOn expR))
          (rInter ex.ca ex.extRel))
        (rIdOn expW))
      scaOpt)
    -- We take the weak reading of the B2.3.7 note for the final write E2.
    -- The numbered SVE hazard rule names only reads.
    (rIdOn (sDiff expW (ex.setOf Event.dropsWriteHazard)))

/-- `aarch64.cat:92-93` (EL0): `haz-ob = Exp-haz-ob`. -/
def hazOb : Rel E := expHazOb v ex

/-- `aarch64.cat:96`: `let hw-reqs = local-hw-reqs | haz-ob` -/
def hwReqs : Rel E := rUnion (localHwReqs v ex) (hazOb v ex)

/-! ## Observed-by (`aarch64.cat:101-152`, EL0) -/

/-- `aarch64.cat:101-103`: `Exp-obs = [Exp & M]; rf & ext; [Exp & M] | [Exp & M]; ca & ext; [Exp &
    M]` -/
def expObs : Rel E :=
  let expM := sInter ex.Exp ex.M
  rUnion
    (rComp (rComp (rIdOn expM) (rInter ex.rf ex.extRel)) (rIdOn expM))
    (rComp (rComp (rIdOn expM) (rInter ex.ca ex.extRel)) (rIdOn expM))

/-- `aarch64.cat:106-108`: `Tag-obs = [Exp & W]; rf & ext; [Imp & Tag & R] | [Imp & Tag & R]; ca &
    ext; [Exp & W]` -/
def tagObs : Rel E :=
  let expW := sInter ex.Exp ex.W
  let impTagR := sInter (sInter ex.Imp ex.Tag) ex.R
  rUnion
    (rComp (rComp (rIdOn expW) (rInter ex.rf ex.extRel)) (rIdOn impTagR))
    (rComp (rComp (rIdOn impTagR) (rInter ex.ca ex.extRel)) (rIdOn expW))

/-- `aarch64.cat:148-150` (EL0): `obs = Exp-obs; sca-class? | Tag-obs; sca-class?`. -/
def obs : Rel E :=
  let scaOpt := rOpt ex.scaClass
  rUnion (rComp (expObs ex) scaOpt) (rComp (tagObs ex) scaOpt)

/-! ## Ordered-before (`aarch64.cat:155-158`) -/

/-- `aarch64.cat:155-158`: `let rec ob = hw-reqs | obs | ob; ob` -/
def ob : Rel E := rPlus (rUnion (hwReqs v ex) (obs ex))

/-! ## External and internal visibility axioms (`aarch64.cat:161-177`) -/

/-- `aarch64.cat:161`: `irreflexive ob as external` -/
def externalAxiom : Prop := Irreflexive (ob v ex)

/-- `aarch64.cat:164-167`: `poRW` -/
def poRW : Rel E :=
  let poLoc := rInter ex.po (sameLoc v ex)
  rUnion
    (rUnion
      (rComp (rComp (rIdOn (sInter ex.Exp ex.R)) poLoc) (rIdOn (sInter ex.Exp ex.W)))
      (rComp (rComp (rIdOn (sInter ex.Exp ex.R)) ex.rmw) (rIdOn (sInter ex.Exp ex.W))))
    (rComp (rComp (rIdOn (sInter (sInter ex.Imp ex.Tag) ex.R)) poLoc) (rIdOn (sInter (sInter ex.Exp
        ex.Tag) ex.W)))

/-- `aarch64.cat:168`: `irreflexive poRW; rf as coRW` -/
def coRWAxiom : Prop := Irreflexive (rComp (poRW v ex) ex.rf)

/-- `aarch64.cat:170-173`: `poWM` -/
def poWM : Rel E :=
  let poLoc := rInter ex.po (sameLoc v ex)
  rUnion
    (rUnion
      (rComp (rComp (rIdOn (sInter ex.Exp ex.W)) poLoc) (rIdOn (sInter ex.Exp ex.R)))
      (rComp (rComp (rIdOn (sInter (sInter ex.Exp ex.Tag) ex.W)) poLoc) (rIdOn (sInter (sInter
          ex.Imp ex.Tag) ex.R))))
    (rComp (rComp (rIdOn (sInter ex.Exp ex.W)) poLoc) (rIdOn (sInter ex.Exp ex.W)))

/-- `aarch64.cat:174`: `irreflexive poWM; ca as coWM` -/
def coWMAxiom : Prop := Irreflexive (rComp (poWM v ex) ex.ca)

/-- `aarch64.cat:177`: `empty (rmw & (fr; co)) \ (([Exp]; rmw; [Exp]) & (fri; [Exp & W]; coi)) as
    atomic` -/
def atomicViolations : Rel E :=
  let lhs := rInter ex.rmw (rComp ex.fr ex.co)
  let expRmw := rComp (rComp (rIdOn ex.Exp) ex.rmw) (rIdOn ex.Exp)
  let intBypass := rComp (rComp ex.fri (rIdOn (sInter ex.Exp ex.W))) ex.coi
  rDiff lhs (rInter expRmw intBypass)

/-- `aarch64.cat:177`: `atomic` axiom. -/
def atomicAxiom : Prop := EmptyRel (atomicViolations ex)

/--
Armv8/v9 EL0 axiomatic consistency predicate (`aarch64.cat`, herdtools7 7.59 `6a13e0317d`).
-/
structure Consistent : Prop where
  external : externalAxiom v ex
  coRW : coRWAxiom v ex
  coWM : coWMAxiom v ex
  atomic : atomicAxiom ex

end
end IsaWitness.Std.MemModel.Cat
