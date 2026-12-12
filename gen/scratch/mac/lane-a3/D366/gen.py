"""Emit field-general SVE dispatch proofs from ordered decoder tests."""
from pathlib import Path
import re,sys,collections
S=Path('IsaWitness/Std/Forms/Sve')
seg={}
for f in Path('model/ArmFull/Fn').glob('M1*.lean'):
 s=f.read_text()
 for k,body in re.findall(r'^def __DecodeA64_SVE__seg(\d+) .*? := do(.*?)(?=\n(?:def |end ArmFull|/--)|\Z)',s,re.M|re.S):
  seg[int(k)]=' '.join(body.split())
assert set(seg)==set(range(29))
def guards(txt):
 return [(int(lo),int(hi)-int(lo)+1,int(c,0)) for hi,lo,c in re.findall(r'extractLsb __opcode (\d+) (\d+)\)\) == \((\w+)#',txt)]
def tactics(txt,mask,value,op):
 tests=sorted(set(guards(txt)))
 for lo,n in re.findall(r'BitVec.slice __opcode (\d+) (\d+)',txt.split('writeReg SEE')[-1]):
  tests.append((int(lo),int(n),value>>int(lo)&((1<<int(n))-1)))
 fixed=set()
 rejects=[]
 lines=[]
 refs=[]
 for lo,n,c in tests:
  allbits=(1<<n)-1
  m=(mask>>lo)&allbits
  v=(value>>lo)&allbits
  if m==allbits:fixed.add((lo,n,v))
  elif (v^c)&m:rejects.append((lo,n,c,lo+(((v^c)&m)&-((v^c)&m)).bit_length()-1))
 for c in sorted(set(int(w,0) for w in re.findall(r'__opcode == (\w+)#32',txt))):
  assert c&mask!=value
  refs.append(f'rejectWord_{c}')
  lines.append(f"""  have rejectWord_{c} : (encode x == {c}#32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro e
    have h := encode_mask x
    rw [e] at h
    contradiction""")
 for lo,n,v in sorted(fixed):
  nm=f'slice_{lo}_{n}'
  refs.append(nm)
  lines.append(f"""  have {nm} : ({op}).extractLsb' {lo} {n} = {v}#{n} := by
    exact sliceOfMask (lo := {lo}) (len := {n}) (encode_mask x) (by decide)""")
 for lo,n,c,b in rejects:
  nm=f'reject_{lo}_{n}_{c}'
  refs.append(nm)
  lines.append(f"""  have {nm} : (({op}).extractLsb' {lo} {n} == {c}#{n}) = false := by
    exact rejectMaskedSlice (lo := {lo}) (hi := {lo+n-1}) (bit := {b}) ({c}#{n})
      (by decide) (by decide) (encode_mask x) (by decide) (by decide)""")
 return '\n'.join(lines),refs
def gen(name):
 d=S/name
 fields=(d/'Fields.lean').read_text()
 body=' '.join(re.search(r'def decodeBody .*?:=\s*(decode_\w+[^\n]*)',fields)[1].split())
 root=body.split()[0]
 mask,value=[int(x,0) for x in re.search(r'theorem encode_mask .*?&&& (\w+)#32 = (\w+)#32',(d/'Encode.lean').read_text()).groups()]
 assert value&0x1e000000==0x04000000
 k,= [i for i in seg if '('+root+' ' in seg[i]]
 last=seg[k].split('('+root+' ')[0]
 see=int(re.findall(r'writeReg SEE (\d+)',last)[-1])
 print(name,root,see,k,flush=True)
 src=f"""-- SPDX-License-Identifier: Apache-2.0
-- Generated from ArmFull decoder guards by lane-a3 D366/gen.py.
module
public import IsaWitness.Std.Forms.Sve.{name}.Encode
import all IsaWitness.Std.Forms.Sve.{name}.Encode
import all IsaWitness.Std.Forms.Sve.{name}.Fields
public import IsaWitness.Std.Forms.Sve.Route

namespace IsaWitness.Std.Forms.Sve.{name}
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Decode
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

"""
 def simp(refs,last=False):
  terms=refs+['Sail.BitVec.castWidth_eq','Sail.BitVec.extractLsb','BitVec.extractLsb','Nat.reduceSub','Nat.reduceAdd','Sail.BitVec.slice','BitVec.ofBool','BitVec.reduceBEq','Bool.and_true','Bool.and_false','Bool.true_and','Bool.false_and','Bool.or_true','Bool.or_false','Bool.true_or','Bool.false_or','Bool.not_true','Bool.not_false','Bool.false_eq_true','↓reduceIte','↓reduceDIte','pure_bind']
  terms+=['pure','EStateM.pure','EStateM.bind','bind','PreSail.readReg_apply','PreSail.writeReg_apply','ready'] if last else ['and_self','eq_self']
  return '  simp (config := {decide := true}) only [\n    '+',\n    '.join(', '.join(terms[i:i+4]) for i in range(0,len(terms),4))+']\n'
 chunks=[]
 for start in range(0,k,5):
  ids=list(range(start,min(k,start+5)))
  syms=['ArmFull.Functions.__DecodeA64_SVE__seg'+str(i) for i in ids]
  facts,refs=tactics(' '.join(seg[i] for i in ids),mask,value,'encode x')
  src+=f'private theorem pass{start} (real : Type) [SailReal real] (x : Fields) (pc : Int) :\n    '+' ∧\n    '.join(f'{sym} pc (encode x) = pure true' for sym in syms)+' := by\n'+facts+'\n'+simp(syms+refs)+'\n'
  chunks.append(f'pass{start} real x pc')
 facts,refs=tactics(last,mask,value,'encode x')
 refs+=re.findall(r'private theorem (field_\w+)',(d/'Encode.lean').read_text())
 src+=f"""public theorem binding (x : Fields) :
    Binding (encode x) {see} (decodeBody x) := by
  constructor
  intro real _ pc s ready
  rw [route real pc (encode x) (sliceOfMask (lo := 25) (len := 4) (encode_mask x) (by decide))]
{facts}
  rw [ArmFull.Functions.__DecodeA64_SVE]
"""+simp(chunks+[f'ArmFull.Functions.__DecodeA64_SVE__seg{k}','decodeBody']+refs,True)+f"""  all_goals first | rfl | cases {body} _ <;> rfl

end IsaWitness.Std.Forms.Sve.{name}
"""
 (d/'Binding.lean').write_text(src)
for name in sys.argv[1:]:gen(name)
