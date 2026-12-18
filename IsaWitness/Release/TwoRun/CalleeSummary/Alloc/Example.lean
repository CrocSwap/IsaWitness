/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Reading
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Example
open IsaWitness.Release.TwoRun.CalleeSummary.Rep
open IsaWitness.Release.Export.CalleeSummary.Alloc (Entry Warm)
open IsaWitness.Release.Export.CalleeSummary.Push (bytesOf')
set_option autoImplicit false

def B1 : BitVec 64 := 0x100000#64
def B2 : BitVec 64 := 0x100040#64
def PG : BitVec 64 := 0x0F0000#64
def SP : BitVec 64 := 0x200040#64

def layout : Layout := ⟨32, 8, by decide, by decide⟩
def request : AllocRequest := ⟨layout, 64, 0, by decide, by decide⟩
def TLS : BitVec 64 := 0x400000#64
def SLOT : BitVec 64 := 0x500138#64
def SAVED : BitVec 64 := 0x200000#64
def spec : ScalarCtor Unit := ⟨request, 0#8, by decide, fun _ _ => True,
  fun _ _ _ _ _ => Subsingleton.elim _ _⟩
def live : Cell Unit := ⟨0, some 0, B2, spec, .live ()⟩
def owner : Root := ⟨0, .register 19, .object 0, .owned⟩
def aliasSlot : Root := ⟨1, .slot SAVED, .object 0, .borrowed⟩

def page : Page :=
  { id := 0, base := PG, metadataBytes := 32, usableBytes := 64, alignment := 16, sizeClass := 0,
    blocks := [B1, B2], active := [B1], localFree := [] }
def metaR : PrivateRegion := ⟨0, .allocator 0, ⟨PG, 32⟩⟩
def stackR : PrivateRegion := ⟨1, .stack, ⟨0x200000#64, 64⟩⟩

def thread : PrivateRegion := ⟨2, .tls, ⟨TLS + 32#64, 16⟩⟩
def cache : PrivateRegion := ⟨3, .other, ⟨SLOT, 8⟩⟩

def geom : Rep.Heap Unit :=
  { permissions := ⟨fun _ => True, fun _ => True⟩,
    cells := [live], roots := [owner, aliasSlot], pages := [page],
    privateRegions := [metaR, stackR, thread, cache], nextObject := 1, nextRoot := 2,
    nextPage := 1, nextPrivate := 4 }

/-- Owner = TLS, active head = B1, used = 1, capacity = 2. X19 and the caller
slot hold B2. The thread pair points at a heap with the cache slot at +312. -/
def mem : ByteMap := fun x =>
  if x = PG + 2#64 then 0x40#8 else if x = PG + 10#64 then 0x10#8
  else if x = PG + 16#64 then 1#8 else if x = PG + 20#64 then 2#8
  else if x = B2 then 1#8 else if x = B2 + 4#64 then 32#8
  else if x = SAVED then 0x40#8 else if x = SAVED + 2#64 then 0x10#8
  else if x = TLS + 42#64 then 0x50#8 else if x = SLOT + 2#64 then 0x0f#8
  else 0#8

def gpr : Vector (BitVec 64) 31 :=
  ((Vector.replicate 31 0#64).set 0 32#64).set 19 B2 |>.set 30 0x600000#64

def M : Mach := ⟨mem, gpr⟩

def e : Ent := reading M SP TLS (fun x => some (mem x)) 0xaaaad5a40000#64

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Example
