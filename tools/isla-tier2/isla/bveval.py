"""Tiny evaluator for Isla define-const chains (concrete subset only).
Values are (int, width) or bool; anything outside the subset (declare-const, uninterpreted ops) is None."""
import re, sys
sys.setrecursionlimit(200000)
TOK = re.compile(r'\s+|[()]|\|[^|]*\||[^\s()]+')
def sexp(s):
    stack = [[]]
    for m in TOK.finditer(s):
        t = m.group(0)
        if t.isspace(): continue
        if t == '(': stack.append([])
        elif t == ')': x = stack.pop(); stack[-1].append(x)
        else: stack[-1].append(t)
    return stack[0][0] if stack[0] else None
DEF = re.compile(r'^\s*\(define-const (v\d+) (.*)\)\s*(;.*)?$')
def defs(trace):
    env = {}
    for line in trace.splitlines():
        m = DEF.match(line)
        if m: env[m.group(1)] = m.group(2)
    return env
class Ev:
    def __init__(self, env): self.env = env; self.memo = {}
    def var(self, n):
        if n in self.memo: return self.memo[n]
        self.memo[n] = None
        e = self.env.get(n); v = self.ev(sexp(e)) if e is not None else None
        self.memo[n] = v; return v
    def ev(self, e):
        try: return self._ev(e)
        except (KeyError, ValueError, TypeError, IndexError, RecursionError): return None
    def _ev(self, e):
        if isinstance(e, str):
            if e.startswith('#x'): return (int(e[2:], 16), 4 * (len(e) - 2))
            if e.startswith('#b'): return (int(e[2:], 2), len(e) - 2)
            if e == 'true': return True
            if e == 'false': return False
            if re.fullmatch(r'v\d+', e): return self.var(e)
            return None
        if not e: return None
        h = e[0]
        if isinstance(h, list) and h[:1] == ['_']:
            op = h[1]; a = self._ev(e[1])
            if a is None or a is True or a is False: return None
            v, w = a
            if op == 'extract': hi, lo = int(h[2]), int(h[3]); return ((v >> lo) & ((1 << (hi - lo + 1)) - 1), hi - lo + 1)
            if op == 'zero_extend': return (v, w + int(h[2]))
            if op == 'sign_extend':
                n = int(h[2]); s = v - (1 << w) if w and v >> (w - 1) else v; return (s % (1 << (w + n)), w + n)
            return None
        if h == 'ite':
            c = self._ev(e[1])
            if c is True: return self._ev(e[2])
            if c is False: return self._ev(e[3])
            return None
        args = [self._ev(x) for x in e[1:]]
        if any(a is None for a in args): return None
        if h == 'not': return not args[0]
        if h in ('and', 'or'):
            return all(args) if h == 'and' else any(args)
        if h == '=': return args[0] == args[1]
        if any(a is True or a is False for a in args): return None
        if h == 'concat':
            v, w = 0, 0
            for (x, xw) in args: v = (v << xw) | x; w += xw
            return (v, w)
        w = args[0][1]; m = (1 << w) - 1
        if h == 'bvnot': return ((~args[0][0]) & m, w)
        if h == 'bvand': return (args[0][0] & args[1][0], w)
        if h == 'bvor': return (args[0][0] | args[1][0], w)
        if h == 'bvxor': return (args[0][0] ^ args[1][0], w)
        if h == 'bvadd': return ((args[0][0] + args[1][0]) & m, w)
        if h == 'bvsub': return ((args[0][0] - args[1][0]) & m, w)
        if h == 'bvmul': return ((args[0][0] * args[1][0]) & m, w)
        if h == 'bvneg': return ((-args[0][0]) & m, w)
        if h == 'bvshl': return ((args[0][0] << args[1][0]) & m if args[1][0] < w else 0, w)
        if h == 'bvlshr': return (args[0][0] >> args[1][0] if args[1][0] < w else 0, w)
        if h == 'bvashr':
            x = args[0][0] - (1 << w) if args[0][0] >> (w - 1) else args[0][0]
            return ((x >> min(args[1][0], w)) & m, w)
        sg = lambda a: a[0] - (1 << a[1]) if a[1] and a[0] >> (a[1] - 1) else a[0]
        if h == 'bvult': return args[0][0] < args[1][0]
        if h == 'bvule': return args[0][0] <= args[1][0]
        if h == 'bvugt': return args[0][0] > args[1][0]
        if h == 'bvuge': return args[0][0] >= args[1][0]
        if h == 'bvslt': return sg(args[0]) < sg(args[1])
        if h == 'bvsle': return sg(args[0]) <= sg(args[1])
        if h == 'bvsgt': return sg(args[0]) > sg(args[1])
        if h == 'bvsge': return sg(args[0]) >= sg(args[1])
        return None
