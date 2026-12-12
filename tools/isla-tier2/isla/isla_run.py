#!/usr/bin/env python3
"""Run one A64 word through Isla on the consolidated IR and summarise every path.

Transport (ported from SharedISA isla_control_program/isla_simd, generic parts only): the IR is copied
and a control program appended: feature registers (derived from the IR, not a pinned count), InitFeatureImpl,
optional vector seeding into _Z, opcode marker register, isla_footprint_common(opcode) + NextInstrAddr.
Quarantine: if the word matches a quarantine-registry clause, the run is labelled QUARANTINED and its
result can never count as match or mismatch (it is still executed when --run-quarantined, for evidence).
Exit codes: 0 ok, 2 isla failed (nonzero), 3 quarantined (not run), 4 harness error.
"""
import argparse,json,os,re,shutil,subprocess,sys,time,hashlib
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from seeds import seeds as default_seeds
try:
    import isla_trace  # G5: historical module, committed nowhere; only the single-word path (not the batch transport) uses it
except ImportError:
    isla_trace = None
PKG=Path.home()/'boss-scratch/isla-consolidated'
BASE_FEATURES={f'zFEAT_{p}{i}_IMPLEMENTED' for p in ('AA64EL','EL') for i in range(4)}|{'zFEAT_FP_IMPLEMENTED','zFEAT_AdvSIMD_IMPLEMENTED'}
BOOKKEEPING={'_PC','__BranchTaken','sharedisa_case','SEE','DBGEN','__ThisInstr','__ThisInstrEnc','__currentCond','__ExclusiveMonitorSet','ShouldAdvanceIT','ShouldAdvanceSS','BTypeNext','__ESR_Cached'}

def feature_registers(ir):
    names=[]
    with open(ir) as f:
        for line in f:
            m=re.match(r'^register (zFEAT_[A-Za-z0-9_]+_IMPLEMENTED) : %bool',line)
            if m:names.append(m[1])
    return names

def footprint_with_seed(ir):
    """Copy of the IR's isla_footprint_common with a vector-seeding call inserted right after
    isla_reset_registers (Isla re-applies -R seeds at reset, so seeding must follow it).
    Ported from SharedISA isla_simd.vector_program (generic part)."""
    sel=[];active=False
    with open(ir) as f:
        for line in f:
            if line.startswith('val zisla_footprint_common :'):active=True
            if active:
                sel.append(line)
                if line.strip()=='}':break
    common=''.join(sel);start=common.index('{\n')+2
    body=common[start:common.rindex('}')].splitlines()
    reset=[i for i,l in enumerate(body) if '= zisla_reset_registers(())' in l]
    if len(reset)!=1:raise SystemExit('isla_footprint_common reset sequence differs')
    ins=reset[0]+1
    body=[re.sub(r'goto ([0-9]+)',lambda m:'goto '+str(int(m[1])+2 if int(m[1])>=ins else int(m[1])),l) for l in body]
    body[ins:ins]=['  zsharedisa_seed_result : %unit;','  zsharedisa_seed_result = zsharedisa_seed_vectors(());']
    return (common[:start]+'\n'.join(body)+'\n}\n').replace('zisla_footprint_common','zsharedisa_vector_footprint')

def program(word,features,vectors,ir=None):
    step='''val zsharedisa_control_step : (%bv32) -> %bool
fn zsharedisa_control_step(zopcode) {
  z__BranchTaken = false;
  zsharedisa_ok : %bool;
  zsharedisa_ok = zisla_footprint_common(zopcode);
  jump @not(zsharedisa_ok) goto 12;
  jump z__BranchTaken goto 10;
  zsharedisa_width : %i;
  zsharedisa_width = zz5i64zDzKz5i(64);
  zsharedisa_next : %bv;
  zsharedisa_next = zNextInstrAddr(zsharedisa_width);
  z_PC = zsharedisa_next;
  return = zsharedisa_ok;
  goto 13;
  return = false;
  end;
}
'''
    st=[n+' = '+('true' if on else 'false') for n,on in features]
    st+=['zfeatures : %unit','zfeatures = zInitFeatureImpl(())']
    st+=['zok : %bool',f'zsharedisa_case = 0x{word:08x}',f'zok = zsharedisa_control_step(0x{word:08x})','jump @not(zok) goto FAIL','return = true','goto END']
    fail=len(st);st+=['return = false'];end=len(st);st+=['end']
    st=[s.replace('FAIL',str(fail)).replace('END',str(end)) for s in st]
    pre=''
    if vectors:
        seed=['val zsharedisa_seed_vectors : (%unit) -> %unit','fn zsharedisa_seed_vectors(zunused) {','  zwidth : %i;','  zwidth = zz5i64zDzKz5i(2048);','  zindex : %i;','  zvalue : %bv128;','  zwide : %bv2048;','  zbank : %vec(%bv2048);','  zbank = z_Z;']
        for i,v in sorted(vectors.items()):
            seed+=[f'  zvalue = zbitvector_concat(0x{v>>64:016x}, 0x{v%(1<<64):016x});','  zwide = zZeroExtend0(zvalue, zwidth);',f'  zindex = zz5i64zDzKz5i({i});','  zbank = zplain_vector_updatezIB2048zK(zbank, zindex, zwide);']
        seed+=['  z_Z = zbank;','  return = ();','  end;','}']
        pre='\n'.join(seed)+'\n'+footprint_with_seed(ir)+'\n'
        step=step.replace('zisla_footprint_common(zopcode)','zsharedisa_vector_footprint(zopcode)')
    return pre+step+'\nregister zsharedisa_case : %bv32\nval zsharedisa_batch : (%bv32) -> %bool\nfn zsharedisa_batch(zunused) {\n  '+';\n  '.join(st)+';\n}\n'

SVEZU_CALL='zConstrainUnpredictableBool(zUnpredictable_SVEZEROUPPER)'
def copy_ir_resolved(src,dst,resolve_v_set_zero_upper=True):
    """C24: copy the IR; optionally resolve the CONSTRAINED UNPREDICTABLE choice in V_set only
    (v8_base.sail 7423: 'if ConstrainUnpredictableBool(Unpredictable_SVEZEROUPPER) then _Z[n] = ZeroExtend(v, MAX_VL)
    else _Z[n][vlen-1..0] = ZeroExtend(v, vlen)') to the zeroing branch. Unresolved, every AdvSIMD/FP register write
    forks the path in two, so k element writes give 2^k paths (LD1-4/ST1-4 16B: 2^16..2^64 -> the ~30 GB blow-up).
    With SVE disabled at EL0 (CPACR_EL1.ZEN=0 -> vlen=128) and Z upper bits seeded 0 by this harness, both branches
    leave identical _Z state, so the resolution drops no behaviour. FFR_set/P_set/Z_set/MaybeZeroSVEUppers untouched."""
    if not resolve_v_set_zero_upper:shutil.copyfile(src,dst);return 0
    n=0;inside=False
    with open(src) as f,open(dst,'w') as o:
        for line in f:
            if line.startswith('fn zV_set('):inside=True
            elif inside and line.startswith('}'):inside=False
            if inside and SVEZU_CALL in line:line=line.replace(SVEZU_CALL,'true');n+=1
            o.write(line)
    if n!=1:raise SystemExit(f'V_set SVEZEROUPPER site count {n} != 1 (IR changed?)')
    return n

def quarantined(word,registry):
    hits=[]
    for e in registry['entries']:
        for c in e['clauses']:
            if word & int(c['mask'],16)==int(c['value'],16):hits.append({'function':e['function'],'classes':e['classes'],'root':c['root']});break
    return hits

def sha(p):
    h=hashlib.sha256()
    with open(p,'rb') as f:
        for b in iter(lambda:f.read(1<<20),b''):h.update(b)
    return h.hexdigest()

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('word',type=lambda s:int(s,16));ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--ir',type=Path,default=PKG/'ir/armv9-7d05816-sharedisa.ir')
    ap.add_argument('--config',type=Path,default=PKG/'config/armv9p4-7d05816.toml')
    ap.add_argument('--binary',type=Path,default=PKG/'bin/isla-footprint-e6acee0b')
    ap.add_argument('--quarantine',type=Path,default=PKG/'quarantine/quarantine.json')
    ap.add_argument('--run-quarantined',action='store_true')
    ap.add_argument('--feature',action='append',default=[]);ap.add_argument('--reg',action='append',default=[],help='i=hex for X<i>')
    ap.add_argument('--vec',action='append',default=[],help='i=hex for V<i> (128-bit)');ap.add_argument('-R',dest='raw',action='append',default=[],help='extra raw seed name=value')
    ap.add_argument('--pc',type=lambda s:int(s,16),default=None);ap.add_argument('--sp',type=lambda s:int(s,16),default=0x8000)
    ap.add_argument('--nzcv',type=int,default=0);ap.add_argument('--append-ir',type=Path,default=None,help='extra IR text appended (tests)')
    ap.add_argument('--keep-sve-zero-upper-choice',action='store_true',help='C24: do not resolve V_set SVEZEROUPPER (old 2^k path behaviour)');ap.add_argument('--function',default='sharedisa_batch');ap.add_argument('--timeout',type=int,default=300)
    a=ap.parse_args()
    for k in ("out","ir","config","binary","quarantine","append_ir"):
        if getattr(a,k) is not None:setattr(a,k,getattr(a,k).resolve())
    a.out.mkdir(parents=True,exist_ok=False)
    reg=json.loads(a.quarantine.read_text()) if a.quarantine.exists() else {'entries':[]}
    q=quarantined(a.word,reg)
    report={'word':f'0x{a.word:08x}','quarantine':q,'ir':str(a.ir),'config':str(a.config),'binary':str(a.binary),'binary_sha256':sha(a.binary),'config_sha256':sha(a.config)}
    if q and not a.run_quarantined:
        report['status']='QUARANTINED-not-run';(a.out/'report.json').write_text(json.dumps(report,indent=1));print(json.dumps(report));sys.exit(3)
    feats=feature_registers(a.ir);want=BASE_FEATURES|{f if f.startswith('zFEAT_') else f'zFEAT_{f}_IMPLEMENTED' for f in a.feature}
    if not want<=set(feats):raise SystemExit('unknown feature '+str(want-set(feats)))
    # C24: always seed all 32 Z registers in-IR as 2048-bit values (default 0). The -R _Z seed is only a 64-bit
    # placeholder (Isla -R literals are B64, max 64 bits), so any unseeded slot would otherwise stay 64 bits wide
    # and the first scalar V write (2048-bit) on it aborts Z3 with a sort mismatch.
    vectors={i:0 for i in range(32)};vectors.update({int(k):int(v,16) for k,v in (x.split('=') for x in a.vec)})
    code=program(a.word,[(n,n in want) for n in feats],vectors,a.ir)
    model=a.out/'active.ir';report['v_set_zero_upper_resolved']=bool(copy_ir_resolved(a.ir,model,not a.keep_sve_zero_upper_choice))
    with model.open('a') as f:
        f.write('\n'+code)
        if a.append_ir:f.write('\n'+a.append_ir.read_text())
    s=default_seeds(registers={int(k):int(v,16) for k,v in (x.split('=') for x in a.reg)},sp=a.sp,pc=a.pc if a.pc is not None else 0x4000,nzcv=a.nzcv,
                    extra=dict(x.split('=',1) for x in a.raw))
    cmd=[str(a.binary),'-A',str(model),'-C',str(a.config),'-T','1','-x','-i','00000000','-e','little','--pessimistic','--require-success','--timeout',str(a.timeout),'-f',a.function]
    for k,v in s.items():cmd+=['-R',f'{k}={v}']
    env=dict(os.environ,LD_LIBRARY_PATH=os.environ["Z3_DIR"])
    t=time.monotonic()
    with (a.out/'trace.log').open('w') as o:r=subprocess.run(cmd,cwd=a.out,stdout=o,stderr=subprocess.STDOUT,env=env,timeout=a.timeout+60)
    report.update(command=cmd,returncode=r.returncode,elapsed_s=round(time.monotonic()-t,2),features=sorted(want))
    model.unlink()
    raw=(a.out/'trace.log').read_text()
    if r.returncode==0:
        paths=isla_trace.traces(raw);report['paths']=[]
        for p in paths:
            sm=isla_trace.summarize(p)
            arch=[w for w in sm['reg_writes'] if w[0] not in BOOKKEEPING]
            report['paths'].append({'arch_reg_writes':arch,'reg_reads':[x for x in sm['reg_reads'] if x[0] not in BOOKKEEPING][:60],'mem':sm['mem'],'other':sm['other'],
                                    'empty_footprint':not arch and not sm['mem'],'pc_writes':[w for w in sm['reg_writes'] if w[0]=='_PC']})
        report['status']='QUARANTINED-ran' if q else 'ok'
    else:
        report['status']='isla-failed';report['tail']=raw[-1500:]
    (a.out/'report.json').write_text(json.dumps(report,indent=1,default=str))
    print(json.dumps({k:report[k] for k in ('word','status','returncode','elapsed_s') if k in report}))
    sys.exit(0 if r.returncode==0 else 2)
if __name__=='__main__':main()
