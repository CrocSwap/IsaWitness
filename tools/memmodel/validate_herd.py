#!/usr/bin/env python3
"""
V1/V2 Differential Validation Harness: herd7 7.59 vs Lean Check.checkConsistent.

For each .litmus test:
  1. Runs normal `herd7` to obtain the official set of allowed final states.
  2. Runs `herd7 -through all -show all -showevents all -doshow ...` to dump all
     candidate executions (both allowed and forbidden).
  3. Parses each candidate execution into Lean's Runner format (transitively
     closing `po` and `co` from herd7's Hasse diagram) and feeds them to the
     compiled Lean binary `.axout/memmodel-runner` (which calls the proven
     `Check.checkConsistent`).
  4. Compares the set of Lean-allowed final states against herd7's allowed final
     states.
"""
import argparse, concurrent.futures as cf, os, re, subprocess, sys, tempfile, time
from pathlib import Path

HERD7 = os.path.expanduser("~/fleet/tools/herdtools7-7.59/bin/herd7")
RUNNER = os.path.expanduser("~/fleet/rw/ax-model/.axout/memmodel-runner")

STATE_LINE_RE = re.compile(r'^(?:\[[A-Za-z0-9_]+\]|[0-9]+:[A-Za-z0-9_]+)=-?[0-9A-Za-zx]+;')
NODE_RE = re.compile(r'^(eiid\d+)\s+\[label="([^"]*)"')
EDGE_RE = re.compile(r'^(eiid\d+)\s*->\s*(eiid\d+)\s+\[label="([^"]*)"')
PROC_POI_RE = re.compile(r'proc:P(\d+)\s+poi:(\d+)')

def parse_herd_states(stdout: str):
    """Parse `States N` block from normal herd7 output into a set of normalized state strings."""
    lines = stdout.splitlines()
    states = set()
    in_states = False
    for line in lines:
        s = line.strip()
        if s.startswith("States "):
            in_states = True
            continue
        if in_states:
            if s in ("Ok", "No", "Witnesses") or s.startswith("Condition ") or s.startswith("Observation "):
                in_states = False
                continue
            if s:
                # Normalize spacing/order of key=val pairs
                items = [x.strip() for x in s.rstrip(";").split(";") if x.strip()]
                states.add("; ".join(sorted(items)))
    return states

def extract_observed_keys(states):
    """Return sorted list of observed keys like '[x]', '1:X0' from herd7 state strings."""
    keys = set()
    for st in states:
        for item in st.split("; "):
            if "=" in item:
                k, _ = item.split("=", 1)
                keys.add(k.strip())
    return sorted(keys)

def trans_closure(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= (1 << v)
    changed = True
    while changed:
        changed = False
        for u in range(n):
            m = adj[u]
            new_m = m
            # iterate set bits
            tmp = m
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                new_m |= adj[v]
                tmp ^= lsb
            if new_m != m:
                adj[u] = new_m
                changed = True
    out = []
    for u in range(n):
        tmp = adj[u]
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            out.append((u, v))
            tmp ^= lsb
    return out

def norm_reg_name(r: str) -> str:
    # Herd prints X0q, X1q, W0, X0 etc. Normalize X0q -> X0, W0 -> X0
    r = r.strip()
    if r.endswith("q"):
        r = r[:-1]
    if len(r) >= 2 and r[0] == "W" and r[1:].isdigit():
        r = "X" + r[1:]
    return r

def parse_int_val(s: str):
    s = s.strip()
    if s.startswith("0x") or s.startswith("0X"):
        return int(s, 16)
    try:
        return int(s)
    except ValueError:
        return None

def sign_extend_if_needed(val_s: str, ref_vals):
    # If herd7 prints signed int8 (-1) in States and unsigned (255) in .dot, normalize using bit width
    if val_s in ref_vals:
        return val_s
    pv = parse_int_val(val_s)
    if pv is None:
        return val_s
    for bits in (8, 16, 32):
        mask = (1 << bits) - 1
        sign = 1 << (bits - 1)
        if 0 <= pv <= mask and (pv & sign):
            sv = str(pv - (1 << bits))
            if sv in ref_vals:
                return sv
    return val_s

def parse_dot_candidates(dot_text: str, obs_keys, ref_vals_by_key=None, mixed_mode=False):
    """Parse all `digraph G { ... }` blocks in a herd7 .dot file."""
    blocks = dot_text.split("digraph G {")[1:]
    candidates = []
    for blk in blocks:
        nodes = {}  # eiid -> dict
        raw_edges = []  # (u_eiid, v_eiid, label)
        for raw_line in blk.splitlines():
            line = raw_line.strip()
            m = NODE_RE.match(line)
            if m:
                eiid, lbl = m.group(1), m.group(2)
                nodes[eiid] = lbl
                continue
            m = EDGE_RE.match(line)
            if m:
                raw_edges.append((m.group(1), m.group(2), m.group(3)))
        if not nodes:
            continue

        eiids = sorted(nodes.keys(), key=lambda s: int(s[4:]))
        idx_of = {e: i for i, e in enumerate(eiids)}
        n = len(eiids)

        loc_ids = {}
        reg_ids = {}
        def get_loc_id(name):
            if name not in loc_ids:
                loc_ids[name] = (len(loc_ids) + 1) * 0x1000
            return loc_ids[name]
        def get_reg_id(name):
            if name not in reg_ids:
                reg_ids[name] = len(reg_ids)
            return reg_ids[name]

        evs = []
        mem_writes_by_loc = {}   # loc_name -> list of (idx, val_str)
        reg_writes_by_key = {}   # "tid:X0" -> list of (idx, val_str)

        for i, eiid in enumerate(eiids):
            lbl = nodes[eiid]
            parts = lbl.split("\\l")
            head = parts[0]
            # strip leading "a: " or "ev26: "
            if ": " in head:
                head = head.split(": ", 1)[1]
            meta = parts[1] if len(parts) > 1 else ""
            asm = parts[2] if len(parts) > 2 else ""

            is_init = (meta == "Init")
            tid = None
            inst = 0
            pm = PROC_POI_RE.search(meta)
            if pm:
                tid = int(pm.group(1))
                inst = int(pm.group(2))

            kind = "B"
            exp = 1
            acq = 0; acqpc = 0; rel = 0; excl = 0; amo = 0; noret = 0
            tag = 0; svc = 0; bcc = 0; addr_src = 0; data_src = 0
            loc = None; sz = 4; reg = None; val = 0

            if head.startswith("DMB"):
                if "LD" in head:
                    kind = "DMBLd"
                elif "ST" in head:
                    kind = "DMBSt"
                else:
                    kind = "DMBFull"
            elif head.startswith("DSB"):
                if "LD" in head:
                    kind = "DSBLd"
                elif "ST" in head:
                    kind = "DSBSt"
                else:
                    kind = "DSBFull"
            elif head.startswith("ISB"):
                kind = "ISB"
            elif head.startswith("DC.CVAU") or head.startswith("DC CVAU"):
                kind = "DcCvau"
            elif head.startswith("Branching"):
                kind = "B"
                if "(bcc)" in head:
                    bcc = 1
            elif head.startswith("Empty") or head.startswith("Fence"):
                kind = "B"
                exp = 0
            elif re.match(r'^[RW]\[', head):
                # Memory read or write: e.g. R[x]Acq=1, W[y]Rel=2, R[x]AcqPc=0, W[x]X=1
                kind = "R" if head[0] == "R" else "W"
                m_mem = re.match(r'^[RW]\[([^\]]+)\]([^=]*)=([^\s]+)', head)
                if m_mem:
                    raw_loc = m_mem.group(1)
                    ann = m_mem.group(2)
                    val_s = m_mem.group(3)
                    # Handle mixed-size offset like x+1, x+4
                    if "+" in raw_loc:
                        base_loc, off_s = raw_loc.split("+", 1)
                        off = int(off_s)
                    else:
                        base_loc, off = raw_loc, 0
                    loc_name = base_loc
                    loc = get_loc_id(base_loc) + off
                    # Parse mixed-size suffix at start/end of ann: b=1, h=2, w=4, q=8
                    if ann.startswith("b") or ann.endswith("b"):
                        sz = 1
                    elif ann.startswith("h") or ann.endswith("h"):
                        sz = 2
                    elif ann.startswith("w") or ann.endswith("w"):
                        sz = 4
                    elif ann.startswith("q") or ann.endswith("q"):
                        sz = 8
                    pv = parse_int_val(val_s)
                    if pv is not None:
                        val = pv & ((1 << 64) - 1)
                    # Parse annotations carefully (order matters: AcqPc before Acq!)
                    if "AcqPc" in ann or "Q" in ann:
                        acqpc = 1
                        ann_rem = ann.replace("AcqPc", "")
                    else:
                        ann_rem = ann
                    if "Acq" in ann_rem or "A" in ann_rem:
                        acq = 1
                    if "Rel" in ann or "L" in ann:
                        rel = 1
                    if "X" in ann or "Excl" in ann:
                        excl = 1
                    if "NoRet" in ann:
                        noret = 1
                    if "NExp" in ann or "Imp" in ann:
                        exp = 0
                    if "Tag" in ann:
                        tag = 1
                    if kind == "W":
                        mem_writes_by_loc.setdefault(loc_name, []).append((i, off, sz, val_s))
            elif re.match(r'^[RW]\d+:', head):
                # Register read or write: e.g. R1:X5q=z (addr), W0:X2q=1
                kind = "Rreg" if head[0] == "R" else "Wreg"
                if "(addr)" in head:
                    addr_src = 1
                if "(data)" in head:
                    data_src = 1
                m_reg = re.match(r'^[RW](\d+):([^=\s]+)=([^\s]+)', head)
                if m_reg:
                    r_tid = int(m_reg.group(1))
                    r_name = norm_reg_name(m_reg.group(2))
                    r_val = m_reg.group(3)
                    reg = get_reg_id(r_name)
                    if kind == "Wreg":
                        reg_writes_by_key.setdefault(f"{r_tid}:{r_name}", []).append((i, r_val))
                        # Also store under W-alias if obs_keys uses W0 etc.
                        if r_name.startswith("X") and r_name[1:].isdigit():
                            reg_writes_by_key.setdefault(f"{r_tid}:W{r_name[1:]}", []).append((i, r_val))
            else:
                kind = "B"
                exp = 0

            evs.append((
                i, kind, exp, acq, acqpc, rel, excl, amo, noret, tag,
                1 if is_init else 0, svc, bcc, addr_src, data_src,
                "-" if tid is None else str(tid),
                "-" if loc is None else str(loc),
                sz,
                "-" if reg is None else str(reg),
                val, inst
            ))

        rels = {k: [] for k in ("po", "rf", "co", "rmw", "amo", "lxsx", "sm", "iico_data", "iico_ctrl", "iico_order")}
        for u_e, v_e, elbl in raw_edges:
            if u_e not in idx_of or v_e not in idx_of:
                continue
            u, v = idx_of[u_e], idx_of[v_e]
            # herd7 may concatenate multiple labels or add spaces
            for tok in re.split(r'[\s,;]+', elbl.strip()):
                if tok in rels:
                    rels[tok].append((u, v))
                elif tok == "iico_control":
                    rels["iico_ctrl"].append((u, v))

        # Transitively close po and co (herd7 dumps Hasse / transitive reduction)
        rels["po"] = trans_closure(n, rels["po"])
        rels["co"] = trans_closure(n, rels["co"])
        po_set = set(rels["po"])
        co_out = {u for u, _ in rels["co"]}

        # Reconstruct final state string for observed keys
        st_items = []
        for k in obs_keys:
            if k.startswith("[") and k.endswith("]"):
                lname = k[1:-1]
                ws = mem_writes_by_loc.get(lname, [])
                max_ws = [(idx, off, wsz, vs) for idx, off, wsz, vs in ws if idx not in co_out]
                if mixed_mode and max_ws:
                    # Combine little-endian sub-location co-maximal writes
                    acc = 0
                    by_off = {}
                    for idx, off, wsz, vs in max_ws:
                        pv = parse_int_val(vs)
                        if pv is not None:
                            by_off[off] = (wsz, pv)
                    for off, (wsz, pv) in by_off.items():
                        mask = (1 << (8 * wsz)) - 1
                        acc |= ((pv & mask) << (8 * off))
                    val_s = str(acc)
                else:
                    val_s = max_ws[-1][3] if max_ws else "0"
                if ref_vals_by_key and k in ref_vals_by_key:
                    val_s = sign_extend_if_needed(val_s, ref_vals_by_key[k])
                st_items.append(f"{k}={val_s}")
            else:
                # Register key like 1:X0 or 0:W2
                ws = reg_writes_by_key.get(k, [])
                if not ws:
                    val_s = "0"
                else:
                    # po-maximal write to this register
                    w_idxs = {idx for idx, _ in ws}
                    max_ws = [(idx, vs) for idx, vs in ws if not any((idx, j) in po_set for j in w_idxs if j != idx)]
                    val_s = max_ws[-1][1] if max_ws else ws[-1][1]
                    if ref_vals_by_key and k in ref_vals_by_key:
                        val_s = sign_extend_if_needed(val_s, ref_vals_by_key[k])
                st_items.append(f"{k}={val_s}")
        state_str = "; ".join(sorted(st_items))
        candidates.append((n, evs, rels, state_str))
    return candidates

def cand_sig(evs, rels, st):
    # Canonical signature of a candidate execution (events + rf + co + state)
    e_tuples = [tuple(e) for e in evs]
    rf_s = tuple(sorted((e_tuples[u], e_tuples[v]) for u, v in rels.get("rf", [])))
    co_s = tuple(sorted((e_tuples[u], e_tuples[v]) for u, v in rels.get("co", [])))
    return (tuple(sorted(e_tuples)), rf_s, co_s, st)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("tests_dir")
    ap.add_argument("--start", type=int, default=0)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--filter", type=str, default="")
    ap.add_argument("--mixed", action="store_true")
    ap.add_argument("--no-per-candidate", action="store_true")
    args = ap.parse_args()

    tests = sorted(Path(args.tests_dir).glob("*.litmus"))
    if args.filter:
        tests = [t for t in tests if args.filter in t.name]
    if args.start > 0:
        tests = tests[args.start:]
    if args.limit > 0:
        tests = tests[:args.limit]

    t0 = time.monotonic()
    passed = 0
    mismatches = []
    skipped = []

    with tempfile.TemporaryDirectory(prefix="herd_val_") as tmpdir:
        for test in tests:
            # 1. Official herd7 allowed final states
            extra_v = ["-variant", "mixed"] if args.mixed else []
            r_ref = subprocess.run([HERD7] + extra_v + [str(test)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=30)
            if r_ref.returncode != 0:
                skipped.append((test.name, f"herd7 rc={r_ref.returncode}"))
                continue
            ref_states = parse_herd_states(r_ref.stdout)

            # 2. Dump all candidates (allowed + forbidden)
            for f in Path(tmpdir).glob("*.dot"):
                f.unlink()
            r_all = subprocess.run([
                HERD7, *extra_v, "-through", "all", "-show", "all", "-showevents", "all",
                "-doshow", "po,rf,co,rmw,amo,lxsx,sm,iico_data,iico_ctrl,iico_order",
                "-o", tmpdir, str(test)
            ], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=30)
            all_states = parse_herd_states(r_all.stdout)
            obs_keys = extract_observed_keys(ref_states | all_states)
            dots = list(Path(tmpdir).glob("*.dot"))
            if not dots:
                skipped.append((test.name, "no .dot emitted"))
                continue
            dot_text = dots[0].read_text()
            ref_vals_by_key = {}
            for st in ref_states | all_states:
                for item in st.split("; "):
                    if "=" in item:
                        rk, rv = item.split("=", 1)
                        ref_vals_by_key.setdefault(rk.strip(), set()).add(rv.strip())
            cands = parse_dot_candidates(dot_text, obs_keys, ref_vals_by_key, mixed_mode=args.mixed)
            if not cands:
                skipped.append((test.name, "0 candidates parsed"))
                continue

            # 3. Feed candidates to compiled Lean Runner (4-way shard for large tests)
            def run_chunk(chunk):
                buf = []
                for ci, (n, evs, rels, _st) in chunk:
                    buf.append(f"EXEC c{ci} {n} {1 if args.mixed else 0}")
                    for e in evs:
                        buf.append("EV " + " ".join(str(x) for x in e))
                    for rname, elist in rels.items():
                        for u, v in elist:
                            buf.append(f"REL {rname} {u} {v}")
                    buf.append("END")
                r_l = subprocess.run([RUNNER], input="\n".join(buf) + "\n",
                                     stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=120)
                return r_l.returncode, r_l.stdout, r_l.stderr

            indexed = list(enumerate(cands))
            if len(indexed) > 40:
                shards = [indexed[i::4] for i in range(4) if indexed[i::4]]
                with cf.ThreadPoolExecutor(max_workers=4) as pool:
                    results = list(pool.map(run_chunk, shards))
            else:
                results = [run_chunk(indexed)]

            err = next((e for rc, _, e in results if rc != 0), None)
            if err is not None:
                mismatches.append((test.name, f"runner err: {err[:200]}", set(), set()))
                continue

            lean_states = set()
            lean_sigs = set()
            lean_ok = 0
            for _, out_s, _ in results:
                for line in out_s.splitlines():
                    ps = line.strip().split()
                    if len(ps) == 3 and ps[0] == "RES" and ps[2] == "true":
                        ci = int(ps[1][1:])
                        lean_ok += 1
                        n_i, evs_i, rels_i, st_i = cands[ci]
                        lean_states.add(st_i)
                        lean_sigs.add(cand_sig(evs_i, rels_i, st_i))

            cand_ok = True
            herd_ok = -1
            if not args.no_per_candidate:
                for f in Path(tmpdir).glob("*.dot"):
                    f.unlink()
                subprocess.run([
                    HERD7, *extra_v, "-show", "all", "-showevents", "all",
                    "-doshow", "po,rf,co,rmw,amo,lxsx,sm,iico_data,iico_ctrl,iico_order",
                    "-o", tmpdir, str(test)
                ], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=30)
                ok_dots = list(Path(tmpdir).glob("*.dot"))
                if ok_dots:
                    ok_cands = parse_dot_candidates(ok_dots[0].read_text(), obs_keys, ref_vals_by_key, mixed_mode=args.mixed)
                    herd_ok = len(ok_cands)
                    herd_sigs = {cand_sig(e, r, st) for _, e, r, st in ok_cands}
                    cand_ok = (lean_ok == herd_ok and lean_sigs == herd_sigs)
                else:
                    herd_ok = 0
                    cand_ok = (lean_ok == 0)

            if lean_states == ref_states and cand_ok:
                passed += 1
                pc_s = f", allowed={lean_ok}/{len(cands)}" if herd_ok >= 0 else ""
                print(f"  PASS {test.name} (cands={len(cands)}, states={len(ref_states)}{pc_s})", flush=True)
            else:
                extra = lean_states - ref_states
                missing = ref_states - lean_states
                pc_s = f" cand_ok={cand_ok} lean_ok={lean_ok} herd_ok={herd_ok}" if herd_ok >= 0 else ""
                print(f"  MISMATCH {test.name} (cands={len(cands)}, ref={len(ref_states)}, lean={len(lean_states)}{pc_s})", flush=True)
                mismatches.append((test.name, f"cands={len(cands)} ref={len(ref_states)} lean={len(lean_states)}{pc_s}", extra, missing))

    dt = time.monotonic() - t0
    print(f"SUMMARY: total={len(tests)} passed={passed} mismatches={len(mismatches)} skipped={len(skipped)} wall={dt:.1f}s")
    for name, info, extra, missing in mismatches[:25]:
        print(f"  MISMATCH {name}: {info}")
        if extra:
            print(f"    EXTRA (lean allowed, herd forbade): {sorted(extra)[:3]}")
        if missing:
            print(f"    MISSING (herd allowed, lean forbade): {sorted(missing)[:3]}")
    for name, reason in skipped[:15]:
        print(f"  SKIP {name}: {reason}")
    sys.exit(0 if not mismatches and not skipped else 1)

if __name__ == "__main__":
    main()
