#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Import graph of Lean source trees (buildtools). Module names map to <root>/<A>/<B>.lean for each root."""
import os, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import costmodel as cm


class Graph:
    def __init__(self):
        self.deps, self.text, self.path = {}, {}, {}

    @classmethod
    def scan(cls, roots, modules=None, skip=(".lake", ".git")):
        """Every .lean under roots (or only `modules`, resolved against roots)."""
        g = cls()
        if modules is not None:
            for m in modules:
                rel = m.replace(".", "/") + ".lean"
                for r in roots:
                    p = os.path.join(r, rel)
                    if os.path.exists(p):
                        g.add(m, open(p, errors="replace").read(), p)
                        break
        else:
            for r in roots:
                for dp, dns, fns in os.walk(r):
                    dns[:] = [d for d in dns if d not in skip]
                    for fn in fns:
                        if fn.endswith(".lean"):
                            p = os.path.join(dp, fn)
                            m = os.path.relpath(p, r)[:-5].replace(os.sep, ".")
                            if m not in g.text:
                                g.add(m, open(p, errors="replace").read(), p)
        g.close()
        return g

    def add(self, m, text, path=None, deps=None):
        self.text[m], self.path[m] = text, path
        self.deps[m] = list(deps) if deps is not None else [d for d, _ in cm.imports(cm.strip(text))]

    def close(self):
        """Restrict edges to known modules (external roots such as Init/Lean/Std are not modules of the graph)."""
        for m in self.deps:
            self.deps[m] = [d for d in dict.fromkeys(self.deps[m]) if d in self.deps]

    def order(self):
        """Topological order (dependencies first); raises on a cycle."""
        seen, out, state = set(), [], {}
        for root in self.deps:
            stack = [(root, iter(self.deps[root]))]
            while stack:
                m, it = stack[-1]
                if m in seen:
                    stack.pop(); continue
                state[m] = 1
                for d in it:
                    if d not in seen:
                        if state.get(d) == 1:
                            raise SystemExit(f"import cycle at {d}")
                        stack.append((d, iter(self.deps[d]))); break
                else:
                    seen.add(m); out.append(m); stack.pop()
        return out

    def closure_bits(self):
        idx = {m: i for i, m in enumerate(self.deps)}
        bits = {}
        for m in self.order():
            b = 0
            for d in self.deps[m]:
                b |= bits[d] | (1 << idx[d])
            bits[m] = b
        return bits, idx

    def closure_sizes(self):
        bits, _ = self.closure_bits()
        return {m: bin(b).count("1") for m, b in bits.items()}
