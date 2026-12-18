/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Post
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Example`: a concrete Local-path entry (D2049 data)

The D2049 joint witness's data, in the style of `Alloc.Example`. A synthetic load base
`B = 0xaaaad5a40000` (PIE-like, as C2). Page `PG` is owned by `TLS` and has two allocated
blocks. The target `B2` is held only by X0, with RC 1. The other block `B1` is owned by a
stack slot `SLOT` below the frame.
The page map is `[B + mapSlot] = L1`, `[L1] = L2` and `[L2 + 0x80] = PG`: `B2 >>> 26 = 0` and
page index `0x10`. The callee-saved registers are pairwise distinct, so the frame's
store/reload order is actually tested.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Release.TwoRun.CalleeSummary.Rep
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Example
set_option autoImplicit false

def B : BitVec 64 := 0xaaaad5a40000#64
def B1 : BitVec 64 := 0x100000#64
def B2 : BitVec 64 := 0x100040#64
def PG : BitVec 64 := 0x0F0000#64
def SP : BitVec 64 := 0x200080#64
def SLOT : BitVec 64 := 0x200000#64
def TLS : BitVec 64 := 0x400000#64
def L1 : BitVec 64 := 0x600000#64
def L2 : BitVec 64 := 0x700000#64
def LR : BitVec 64 := 0x800000#64

def layout : Layout := ⟨32, 8, by decide, by decide⟩
def request : AllocRequest := ⟨layout, 64, 0, by decide, by decide⟩
def spec : ScalarCtor Unit := ⟨request, 0#8, by decide, fun _ _ => True,
  fun _ _ _ _ _ => Subsingleton.elim _ _⟩
def target : Cell Unit := ⟨0, some 0, B2, spec, .live ()⟩
def other : Cell Unit := ⟨1, some 0, B1, spec, .live ()⟩
def owner : Root := ⟨0, .register 0, .object 0, .owned⟩
def otherRoot : Root := ⟨1, .slot SLOT, .object 1, .owned⟩

def page : Page :=
  { id := 0, base := PG, metadataBytes := 32, usableBytes := 64, alignment := 16, sizeClass := 0,
    blocks := [B1, B2], active := [], localFree := [] }
def metaR : PrivateRegion := ⟨0, .allocator 0, ⟨PG, 32⟩⟩
def stackR : PrivateRegion := ⟨1, .stack, ⟨0x200000#64, 0x80⟩⟩
def mapR : PrivateRegion := ⟨2, .other, ⟨B + mapSlot, 8⟩⟩
def l1R : PrivateRegion := ⟨3, .other, ⟨L1, 8⟩⟩
def l2R : PrivateRegion := ⟨4, .other, ⟨L2 + 0x80#64, 8⟩⟩

def geom : Rep.Heap Unit :=
  { permissions := ⟨fun _ => True, fun _ => True⟩,
    cells := [target, other], roots := [owner, otherRoot], pages := [page],
    privateRegions := [metaR, stackR, mapR, l1R, l2R], nextObject := 2, nextRoot := 2,
    nextPage := 1, nextPrivate := 5 }

/-- Owner `TLS`, no free block, used 2, capacity 2. Both headers have RC 1 and size 32. `SLOT`
holds `B1`, and the map chain leads to `PG`. -/
def mem : ByteMap := fun x =>
  if x = PG + 2#64 then 0x40#8 else if x = PG + 16#64 then 2#8
  else if x = PG + 20#64 then 2#8
  else if x = B1 then 1#8 else if x = B1 + 4#64 then 32#8
  else if x = B2 then 1#8 else if x = B2 + 4#64 then 32#8
  else if x = SLOT + 2#64 then 0x10#8
  else if x = B + mapSlot + 2#64 then 0x60#8
  else if x = L1 + 2#64 then 0x70#8
  else if x = L2 + 0x82#64 then 0x0f#8
  else 0#8

/-- X0 is the target; X19-X24, FP and LR are pairwise distinct. -/
def gpr : Vector (BitVec 64) 31 :=
  ((((((((((Vector.replicate 31 0#64).set 0 B2).set 19 0x1919#64).set 20 0x2020#64).set 21
    0x2121#64).set 22 0x2222#64).set 23 0x2323#64).set 24 0x2424#64).set 29 0x200100#64).set 30
    LR)

def M : Mach := ⟨mem, gpr⟩

def e : Ent := reading B M SP TLS (fun x => some (mem x))

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Example
