#!/usr/bin/env python3
"""verify_alt.py -- standalone independent verification for `casares-ohlmann-2502-05840-q2`.

Run:   python3 scripts/verify_parity_games.py            (about 6 s)
       python3 scripts/verify_parity_games.py --full     (about 50 s:
           all 128 Muller objectives over 3 letters x all 64 two-state memories)
Needs only the standard library and PySAT (python-sat).  Self-contained: nothing is
imported from external files.  Prints `VERIFY_ALT PASS`.

Claim under test (Theorem A = Vandenhove Conj. 9.1.2(1); Casares-Ohlmann Question 2 = NO):
for an omega-regular objective W = L(B) and a chromatic memory M = (k, m0, upd), if M suffices
for Eve on all finite one-player arenas, then M suffices for Eve on all two-player arenas.

Conventions (identical to Statement.lean): deterministic complete transition-based MIN-parity
automata (even accepts); arenas are eps-free and sinkless; optimality is UNIFORM: one next-move
function nxt : V x M -> E, memory starts in m0, and nxt must win from EVERY winning vertex.

Three layers that check each other:
  SEMANTIC   brute force on explicit arenas: winning regions, complete search for a uniformly
             optimal nxt (`find_strategy`), Zielonka's algorithm for two-player parity games.
  DECIDERS   suff_1p: M-monotone + M-selective (Bouyer-Le Roux-Oualhadj-Randour-Vandenhove
             2020; Vandenhove's thesis Thm 4.4.3), rewritten over cycle profiles;
             suff_2p: k-wise eps-completability of B x M (arXiv:2502.05840v4 Thm 3.1), by
             counterexample-guided SAT search.
  PROOF      the constructions of NOTE.md, as formalised in
             CasaresOhlmann/Proof.lean, executed on concrete instances.

What is verified:
  1. anchors      Buchi(0) & Buchi(1) has chromatic memory 2; W_3 = {|Inf| >= 2} has uniform
                  chromatic memory 3 (the flip memory dies on the 2-vertex petal arena, every
                  2-state memory dies on <= 2 vertices) while the pointed per-game reading
                  collapses to 2; C* a^3 C^omega has memory 3 (a 4-vertex one-player arena
                  kills each of the 16 two-state memories).
  2. 1P = 2P      suff_1p(B, M) == suff_2p(B, M) on Muller objectives over 3 letters, on all
                  DPAs with 2 states / 2 letters / priorities {0, 1}, and on random DPAs, for
                  k in {1, 2, 3}; every verdict is confronted with random explicit arenas.
  3. proof chain  Lemma 2: the strategy built in the proof (attractor rank to a reset edge,
                  optimal M-strategy on the safe subarena) is optimal for W# with M#;
                  cycle alphabet: reset letters r_q, `equiv_infCycles`, `equiv_finCyclesInf`;
                  Lemma 3 + Cor. 4: V_m^{q*} is positional, and the positional strategy read off
                  the expansion B^exp is optimal;
                  Theorem A: in G x M Eve's choices can be fixed memory state by memory state
                  without losing Win(G) x {m0}; the final M-strategy beats every Adam strategy.
"""
import itertools
import random
import sys
import time

from pysat.solvers import Glucose4

T_START = time.time()
CHECKS = []


def check(cond, msg):
    if not cond:
        print("VERIFY_ALT FAIL:", msg)
        sys.exit(1)


def section(name, t0, detail):
    CHECKS.append(name)
    print("[PASS] %-34s %s  [%.2fs]" % (name, detail, time.time() - t0))


# =============================================================================== 0. basics
def scc_ids(n, adj):
    """Tarjan (iterative): component id of every node of the digraph adj on range(n)."""
    idx, low, comp, onst = [0] * n, [0] * n, [-1] * n, [False] * n
    stack, counter, ncomp = [], 1, 0
    for root in range(n):
        if idx[root]:
            continue
        idx[root] = low[root] = counter
        counter += 1
        stack.append(root)
        onst[root] = True
        work = [(root, 0)]
        while work:
            u, i = work[-1]
            if i < len(adj[u]):
                work[-1] = (u, i + 1)
                v = adj[u][i]
                if not idx[v]:
                    idx[v] = low[v] = counter
                    counter += 1
                    stack.append(v)
                    onst[v] = True
                    work.append((v, 0))
                elif onst[v] and idx[v] < low[u]:
                    low[u] = idx[v]
            else:
                work.pop()
                if work and low[u] < low[work[-1][0]]:
                    low[work[-1][0]] = low[u]
                if low[u] == idx[u]:
                    while True:
                        w = stack.pop()
                        onst[w] = False
                        comp[w] = ncomp
                        if w == u:
                            break
                    ncomp += 1
    return comp


def even_cycle_nodes(n, edges):
    """Nodes lying on a cycle whose minimal priority is even; edges = [(u, v, prio)]."""
    res = set()
    for x in sorted({p for (_, _, p) in edges if p % 2 == 0}):
        adj = [[] for _ in range(n)]
        for (u, v, p) in edges:
            if p >= x:
                adj[u].append(v)
        comp = scc_ids(n, adj)
        hit = {comp[u] for (u, v, p) in edges if p == x and comp[u] == comp[v]}
        if hit:
            res.update(u for u in range(n) if comp[u] in hit)
    return res


def closure(n, adj, sources):
    seen = set(sources)
    todo = list(seen)
    while todo:
        u = todo.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return seen


class DPA:
    """delta[q][a], prio[q][a]; d = least even number above every priority."""

    def __init__(self, delta, prio, q0=0):
        self.delta = [list(r) for r in delta]
        self.prio = [list(r) for r in prio]
        self.nQ, self.nS, self.q0 = len(delta), len(delta[0]), q0
        mx = max(max(r) for r in prio)
        self.d = mx + 2 - (mx % 2)


class Mem:
    def __init__(self, upd, m0=0):
        self.upd = [list(r) for r in upd]
        self.k, self.m0 = len(upd), m0


def all_mems(k, nS):
    """All chromatic memories with k states; m0 = 0 without loss of generality."""
    for flat in itertools.product(range(k), repeat=k * nS):
        yield Mem([flat[m * nS:(m + 1) * nS] for m in range(k)])


def step_word(B, q, w):
    for a in w:
        q = B.delta[q][a]
    return q


def upd_word(M, m, w):
    for a in w:
        m = M.upd[m][a]
    return m


def lasso_accepts(B, q, u, v):
    """Does B accept u v^omega from state q?"""
    q = step_word(B, q, u)
    seen, mins = {}, []
    while q not in seen:
        seen[q] = len(mins)
        mn = None
        for a in v:
            p = B.prio[q][a]
            if mn is None or p < mn:
                mn = p
            q = B.delta[q][a]
        mins.append(mn)
    return min(mins[seen[q]:]) % 2 == 0


def minimize(B):
    """Reachable part, then Moore refinement on (successor class, priority) signatures."""
    reach = [B.q0]
    for q in reach:
        for a in range(B.nS):
            if B.delta[q][a] not in reach:
                reach.append(B.delta[q][a])
    cls = {q: 0 for q in reach}
    while True:
        sig = {q: (cls[q],) + tuple((cls[B.delta[q][a]], B.prio[q][a]) for a in range(B.nS))
               for q in reach}
        names = {}
        new = {q: names.setdefault(sig[q], len(names)) for q in reach}
        stable = len(names) == len(set(cls.values()))
        cls = new
        if stable:
            break
    ren = {}
    for q in reach:
        ren.setdefault(cls[q], len(ren))
    delta = [[0] * B.nS for _ in ren]
    prio = [[0] * B.nS for _ in ren]
    for q in reach:
        for a in range(B.nS):
            delta[ren[cls[q]]][a] = ren[cls[B.delta[q][a]]]
            prio[ren[cls[q]]][a] = B.prio[q][a]
    return DPA(delta, prio, 0)


def compress(B):
    """Language-preserving priority compression (Carton-Maceiras style), then `minimize`:
    in every strongly connected piece the minimal priority p becomes the least admissible
    value of the parity of p, and the piece minus its p-edges is treated recursively."""
    n = B.nQ
    new = {}

    def label(E, lo):
        adj = [[] for _ in range(n)]
        for (q, _, t, _) in E:
            adj[q].append(t)
        comp = scc_ids(n, adj)
        groups = {}
        for e in E:
            if comp[e[0]] == comp[e[2]]:
                groups.setdefault(comp[e[0]], []).append(e)
            else:
                new[e[:2]] = lo
        for C in groups.values():
            p = min(e[3] for e in C)
            val = lo + (lo - p) % 2
            for e in C:
                if e[3] == p:
                    new[e[:2]] = val
            rest = [e for e in C if e[3] != p]
            if rest:
                label(rest, val)

    label([(q, a, B.delta[q][a], B.prio[q][a]) for q in range(n) for a in range(B.nS)], 0)
    return minimize(DPA(B.delta, [[new[(q, a)] for a in range(B.nS)] for q in range(n)], B.q0))


def lar_dpa(nS, fam):
    """Latest-appearance-record automaton of the Muller objective {w : Inf(w) in fam}."""
    perms = list(itertools.permutations(range(nS)))
    idx = {p: i for i, p in enumerate(perms)}
    delta = [[0] * nS for _ in perms]
    prio = [[0] * nS for _ in perms]
    for p in perms:
        for a in range(nS):
            i = p.index(a)
            delta[idx[p]][a] = idx[(a,) + p[:i] + p[i + 1:]]
            prio[idx[p]][a] = 2 * (nS - 1 - i) + (0 if frozenset(p[:i + 1]) in fam else 1)
    return DPA(delta, prio, 0)


def muller_dpa(nS, fam):
    return compress(lar_dpa(nS, fam))


def prod_states(B, M):
    S = [(B.q0, M.m0)]
    idx = {S[0]: 0}
    for (q, m) in S:
        for a in range(B.nS):
            t = (B.delta[q][a], M.upd[m][a])
            if t not in idx:
                idx[t] = len(S)
                S.append(t)
    return S, idx


def reset_ext(B, M):
    """Step 1: the reset letter # = B.nS (priorities shifted by 2, # -> q0 with priority 0)."""
    Bh = DPA([row + [B.q0] for row in B.delta],
             [[p + 2 for p in row] + [0] for row in B.prio], B.q0)
    Mh = Mem([row + [M.m0] for row in M.upd], M.m0)
    return Bh, Mh


# =============================================================================== 1. semantic layer
def win_region(B, out, q_start=None):
    """One-player arena out[v] = [(letter, v2)]: vertices with an accepted infinite path."""
    n, nQ = len(out), B.nQ
    q_start = B.q0 if q_start is None else q_start
    edges = [(v * nQ + q, v2 * nQ + B.delta[q][c], B.prio[q][c])
             for v in range(n) for q in range(nQ) for (c, v2) in out[v]]
    core = even_cycle_nodes(n * nQ, edges)
    radj = [[] for _ in range(n * nQ)]
    for (u, v, _) in edges:
        radj[v].append(u)
    can = closure(n * nQ, radj, core)
    return {v for v in range(n) if v * nQ + q_start in can}


def play_wins(B, M, nxt, v):
    """Outcome of the unique play from (v, m0, q0) under nxt(v, m) -> (letter, v2)."""
    cur = (v, M.m0, B.q0)
    seen, pr = {}, []
    while cur not in seen:
        seen[cur] = len(pr)
        u, m, q = cur
        c, u2 = nxt(u, m)
        pr.append(B.prio[q][c])
        cur = (u2, M.upd[m][c], B.delta[q][c])
    return min(pr[seen[cur]:]) % 2 == 0


def find_strategy(B, M, out, starts):
    """Complete lazy backtracking for nxt : V x M -> out-edge whose plays from (v, m0), v in
    starts, are all accepted.  Returns the (partial) dictionary or None if no nxt exists."""
    starts = list(starts)
    sigma = {}

    def run(si, cur, seen, pr):
        while True:
            if cur in seen:
                if min(pr[seen[cur]:]) % 2:
                    return False
                if si + 1 == len(starts):
                    return True
                return run(si + 1, (starts[si + 1], M.m0, B.q0), {}, [])
            u, m, q = cur
            mv = sigma.get((u, m))
            if mv is None:
                for mv in out[u]:
                    sigma[(u, m)] = mv
                    if run(si, cur, dict(seen), list(pr)):
                        return True
                    del sigma[(u, m)]
                return False
            seen[cur] = len(pr)
            pr.append(B.prio[q][mv[0]])
            cur = (mv[1], M.upd[m][mv[0]], B.delta[q][mv[0]])

    if not starts:
        return {}
    return sigma if run(0, (starts[0], M.m0, B.q0), {}, []) else None


def random_arena(rng, n, letters, maxdeg):
    out = []
    for _ in range(n):
        deg = rng.randint(1, maxdeg)
        out.append(sorted({(rng.choice(letters), rng.randrange(n)) for _ in range(deg)}))
    return out


def suffices_on(B, M, out):
    """Uniform optimality of M on the one-player arena `out` (the Lean `SufficesOn`)."""
    return find_strategy(B, M, out, sorted(win_region(B, out))) is not None


def solve_parity(owner, edges):
    """Two-player MIN-parity game with priorities on edges (Zielonka on the subdivision).
    owner[u] True = Eve; edges[u] = [(v, prio)], nonempty.  Returns Eve's winning nodes."""
    n = len(owner)
    big = 2 + 2 * max(p for es in edges for (_, p) in es)
    prio, own, succ = [big] * n, list(owner), [[] for _ in range(n)]
    for u in range(n):
        for (v, p) in edges[u]:
            succ[u].append(len(prio))
            prio.append(p)
            own.append(True)
            succ.append([v])
    N = len(prio)
    pred = [[] for _ in range(N)]
    for u in range(N):
        for v in succ[u]:
            pred[v].append(u)

    def attr(nodes, target, player):
        A, cnt, todo = set(target), {}, list(target)
        while todo:
            v = todo.pop()
            for u in pred[v]:
                if u not in nodes or u in A:
                    continue
                if own[u] == player:
                    A.add(u)
                    todo.append(u)
                else:
                    c = cnt[u] if u in cnt else sum(1 for w in succ[u] if w in nodes)
                    cnt[u] = c - 1
                    if c == 1:
                        A.add(u)
                        todo.append(u)
        return A

    def solve(nodes):
        if not nodes:
            return set()
        p = min(prio[v] for v in nodes)
        eve = p % 2 == 0
        A = attr(nodes, {v for v in nodes if prio[v] == p}, eve)
        W1 = solve(nodes - A)
        opp = (nodes - A) - W1 if eve else W1
        if not opp:
            return set(nodes) if eve else set()
        Bs = attr(nodes, opp, not eve)
        W2 = solve(nodes - Bs)
        return W2 if eve else W2 | Bs

    W = solve(set(range(N)))
    return {u for u in range(n) if u in W}


# =============================================================================== 2. exact deciders
def lang_leq(B):
    """leq[a][b] iff L(B_a) is a subset of L(B_b)."""
    n = B.nQ
    E = [(a * n + b, B.delta[a][c] * n + B.delta[b][c], B.prio[a][c], B.prio[b][c])
         for a in range(n) for b in range(n) for c in range(B.nS)]
    bad = set()
    for x in range(0, B.d, 2):
        for z in range(1, B.d, 2):
            adj = [[] for _ in range(n * n)]
            for (u, v, p1, p2) in E:
                if p1 >= x and p2 >= z:
                    adj[u].append(v)
            comp = scc_ids(n * n, adj)
            hx = {comp[u] for (u, v, p1, p2) in E if p1 == x and p2 >= z and comp[u] == comp[v]}
            hz = {comp[u] for (u, v, p1, p2) in E if p2 == z and p1 >= x and comp[u] == comp[v]}
            good = hx & hz
            if good:
                bad.update(u for u in range(n * n) if comp[u] in good)
    radj = [[] for _ in range(n * n)]
    for (u, v, _, _) in E:
        radj[v].append(u)
    can = closure(n * n, radj, bad)
    return [[a * n + b not in can for b in range(n)] for a in range(n)]


def compose(p1, p2):
    """Profile of w1 w2 from the profiles of w1 and w2 (tuples over states of (q', min prio))."""
    return tuple((p2[s][0], pr if pr < p2[s][1] else p2[s][1]) for (s, pr) in p1)


def profiles_between(B, M):
    """words[m1][m2] : {profile: shortest nonempty word w with upd(m1, w) = m2}."""
    nQ = B.nQ
    letter = [tuple((B.delta[q][a], B.prio[q][a]) for q in range(nQ)) for a in range(B.nS)]
    words = [[dict() for _ in range(M.k)] for _ in range(M.k)]
    todo = []
    for m in range(M.k):
        for a in range(B.nS):
            m2 = M.upd[m][a]
            if letter[a] not in words[m][m2]:
                words[m][m2][letter[a]] = (a,)
                todo.append((m, m2, letter[a]))
    i = 0
    while i < len(todo):
        m1, m2, pf = todo[i]
        i += 1
        w = words[m1][m2][pf]
        for a in range(B.nS):
            m3, c = M.upd[m2][a], compose(pf, letter[a])
            if c not in words[m1][m3]:
                words[m1][m3][c] = w + (a,)
                todo.append((m1, m3, c))
    return words


def iter_accepts(tau, q):
    """Is the omega-iteration of the profile tau accepting from q?"""
    seen, prs = {}, []
    while q not in seen:
        seen[q] = len(prs)
        q, p = tau[q]
        prs.append(p)
    return min(prs[seen[q]:]) % 2 == 0


def suff_1p(B, M, leq=None):
    """EXACT one-player decider: M suffices on all finite one-player arenas for L(B) iff
    L(B) is M-monotone and M-selective, i.e. on S = reach(B x M), S_m = {q : (q, m) in S},
    Pi_m = profiles of nonempty cycles on m:
      (1) the languages of the states of S_m are pairwise comparable;
      (2) q in S_m, tau in Pi_m, L(q) strictly inside L(tau(q))  ==>  tau^omega accepted from q;
      (3) no cycle with even minimal priority is reachable from q in the graph of the
          profiles of Pi_m whose omega-iteration is rejected from q."""
    leq = leq or lang_leq(B)
    S, _ = prod_states(B, M)
    fib = [[q for (q, m) in S if m == mm] for mm in range(M.k)]
    for Sm in fib:
        for a in Sm:
            for b in Sm:
                if not (leq[a][b] or leq[b][a]):
                    return False
    words = profiles_between(B, M)
    for mm, Sm in enumerate(fib):
        Pi = list(words[mm][mm])
        for q in Sm:
            rej = [tau for tau in Pi if not iter_accepts(tau, q)]
            for tau in rej:
                if leq[q][tau[q][0]] and not leq[tau[q][0]][q]:
                    return False
            if rej:
                edges = [(s, tau[s][0], tau[s][1]) for tau in rej for s in range(B.nQ)]
                core = even_cycle_nodes(B.nQ, edges)
                if core:
                    adj = [[] for _ in range(B.nQ)]
                    for (u, v, _) in edges:
                        adj[u].append(v)
                    if closure(B.nQ, adj, [q]) & core:
                        return False
    return True


def find_bad_lasso(nP, nQ, d, base, init, eps):
    """eps: eps-transitions (i, y, j) added to P.  Returns witnesses that P + eps is not a legal
    completion, each given by the eps-transitions it uses: eps-cycles with even minimal
    priority, and reachable cycles of (P + eps) x B accepted by P + eps and rejected by B
    (one per pair of priorities and strongly connected component).  Empty list: legal."""
    N = nP * nQ

    def path(adj, src, dst):
        par = {src: None}
        todo = [src]
        for u in todo:
            for (v, tag) in adj[u]:
                if v not in par:
                    par[v] = (u, tag)
                    todo.append(v)
        tags = []
        while par[dst] is not None:
            dst, tag = par[dst]
            tags.append(tag)
        return tags

    for x in range(0, d, 2):
        adj = [[] for _ in range(nP)]
        for (i, y, j) in eps:
            if y >= x:
                adj[i].append((j, (i, y, j)))
        comp = scc_ids(nP, [[v for (v, _) in a] for a in adj])
        for (i, y, j) in eps:
            if y == x and comp[i] == comp[j]:
                inner = [[(v, t) for (v, t) in a if comp[v] == comp[i]] for a in adj]
                return [[(i, y, j)] + path(inner, j, i)]
    found = []
    E = base + [(i * nQ + q, j * nQ + q, y, None, (i, y, j))
                for (i, y, j) in eps for q in range(nQ)]
    full = [[] for _ in range(N)]
    for (u, v, _, _, tag) in E:
        full[u].append((v, tag))
    live = closure(N, [[v for (v, _) in a] for a in full], [init])
    for x in range(0, d, 2):
        for z in range(1, d, 2):
            sub = [[] for _ in range(N)]
            for (u, v, p1, p2, tag) in E:
                if u in live and p1 >= x and (p2 is None or p2 >= z):
                    sub[u].append((v, tag))
            comp = scc_ids(N, [[v for (v, _) in a] for a in sub])
            ex, ez = {}, {}
            for e in E:
                u, v, p1, p2, _ = e
                if u in live and comp[u] == comp[v] and p1 >= x and (p2 is None or p2 >= z):
                    if p1 == x:
                        ex.setdefault(comp[u], e)
                    if p2 == z:
                        ez.setdefault(comp[u], e)
            for c in ex:
                if c in ez:
                    e1, e2 = ex[c], ez[c]
                    inner = [[(v, t) for (v, t) in a if comp[v] == c] for a in sub]
                    tags = ([e1[4], e2[4]] + path(inner, e1[1], e2[0]) + path(inner, e2[1], e1[0])
                            + path(full, init, e1[0]))
                    found.append([t for t in tags if t is not None])
    return found


def suff_2p(B, M, leq=None, max_iter=20000):
    """EXACT two-player decider (arXiv:2502.05840v4 Thm 3.1, per update function): M suffices on
    all two-player games for L(B) iff P = reach(B x M) is k-wise eps-completable, i.e. one can
    add eps-transitions inside the memory classes such that for every even x and every ordered
    pair p != p' of one class  p -eps:x-> p'  or  p' -eps:x+1-> p,  no cycle of eps-transitions
    has even minimal priority, and the language is unchanged.  Counterexample-guided search:
    a SAT solver proposes a minimal completion, `find_bad_lasso` refutes it or accepts it.
    Two prunings that keep the search exact: an eps-transition p -> p' with L(p') not inside
    L(p) always enlarges the language, so it is excluded; and a legal completion stays legal
    when p -eps:x-> p' (x even) is copied to all priorities above x and p -eps:y-> p' (y odd)
    to all odd priorities below y, so only such closed completions are searched."""
    leq = leq or lang_leq(B)
    S, idx = prod_states(B, M)
    nP, nQ, d = len(S), B.nQ, B.d
    base = []
    for i, (qi, mi) in enumerate(S):
        for a in range(B.nS):
            j = idx[(B.delta[qi][a], M.upd[mi][a])]
            for q in range(nQ):
                base.append((i * nQ + q, j * nQ + B.delta[q][a], B.prio[qi][a], B.prio[q][a], None))
    init = idx[(B.q0, M.m0)] * nQ + B.q0
    var = {}
    for i in range(nP):
        for j in range(nP):
            if i != j and S[i][1] == S[j][1]:
                for y in range(d):
                    var[(i, y, j)] = len(var) + 1
    if not var:
        return True
    sol = Glucose4(bootstrap_with=[[var[(i, x, j)], var[(j, x + 1, i)]]
                                   for (i, x, j) in var if x % 2 == 0]
                   + [[-v] for (i, _, j), v in var.items() if not leq[S[j][0]][S[i][0]]]
                   + [[-v, var[(i, y + 2, j)]] for (i, y, j), v in var.items()
                      if y % 2 == 0 and y + 2 < d]
                   + [[-v, var[(i, y - 2, j)]] for (i, y, j), v in var.items()
                      if y % 2 == 1 and y >= 3])
    try:
        for _ in range(max_iter):
            if not sol.solve():
                return False
            model = sol.get_model()
            eps = {(i, x, j) if model[var[(i, x, j)] - 1] > 0 else (j, x + 1, i)
                   for (i, x, j) in var if x % 2 == 0}
            witnesses = find_bad_lasso(nP, nQ, d, base, init, eps)
            if not witnesses:
                return True
            for tags in witnesses:
                check(tags, "suff_2p: the product B x M itself must recognise L(B)")
                sol.add_clause([-var[t] for t in set(tags)])
        check(False, "suff_2p: iteration cap reached")
    finally:
        sol.delete()


# =============================================================================== 3. anchors
BUCHI2 = DPA([[1, 0], [1, 0]], [[1, 1], [1, 0]])            # Buchi(0) & Buchi(1)
LAST2 = Mem([[0, 1], [0, 1]])                               # remembers the last letter
W3 = muller_dpa(3, {frozenset(s) for r in (2, 3) for s in itertools.combinations(range(3), r)})
LAST3 = Mem([[0, 1, 2]] * 3)
A3 = DPA([[1, 0], [2, 0], [3, 0], [3, 3]], [[1, 1], [1, 1], [1, 1], [0, 0]])   # C* a^3 C^omega
COUNT3 = Mem([[1, 0], [2, 0], [2, 0]])                      # counts consecutive a's up to 2
# Explicit 4-vertex one-player arenas (found by lane 1's CEGAR search, re-verified here):
# for every 2-state memory an arena on which it is not optimal for C* a^3 C^omega.
A3_KILLERS = {
    (0, 0, 0, 0): "0a1 0a3 0b1 1b1 1b3 2a0 2a1 3a1 3b0 3b2 3b3",
    (0, 0, 0, 1): "0a1 0a3 0b1 1b1 1b3 2a0 2a1 3a1 3b0 3b2 3b3",
    (0, 0, 1, 0): "0a1 0a3 0b1 1b1 1b3 2a0 2a1 3a1 3b0 3b2 3b3",
    (0, 0, 1, 1): "0a1 0a3 0b1 1b1 1b3 2a0 2a1 3a1 3b0 3b2 3b3",
    (0, 1, 0, 0): "0a1 0a3 0b2 0b3 1a3 1b0 1b3 2a0 2b1 3b1 3b3",
    (0, 1, 0, 1): "0b0 1a0 1b0 1b2 1b3 2a0 2a1 2b3 3a2 3b1 3b2",
    (0, 1, 1, 0): "0a1 0b3 1b0 1b1 2a3 2b0 2b2 3a0 3b2 3b3",
    (0, 1, 1, 1): "0a2 0b1 0b3 1a3 1b1 2b0 2b2 2b3 3a0 3b0 3b3",
    (1, 0, 0, 0): "0a1 0b0 0b2 0b3 1b1 2a0 2a1 2b0 2b2 3a1 3a2 3b1",
    (1, 0, 0, 1): "0a2 0b1 1b1 1b2 1b3 2a1 2a3 2b3 3a1 3b0 3b2 3b3",
    (1, 0, 1, 0): "0a2 0b3 1b2 2a1 2a3 3a1 3b0 3b2 3b3",
    (1, 0, 1, 1): "0a2 0b0 1a3 1b1 2a1 2a3 2b0 2b2 3b1 3b2",
    (1, 1, 0, 0): "0a2 0b0 0b3 1a0 1b3 2b2 3a1 3b1",
    (1, 1, 0, 1): "0a2 0a3 0b1 1a3 1b0 1b2 1b3 2a1 2a3 3b1 3b3",
    (1, 1, 1, 0): "0b0 0b2 1a2 1b0 2a0 2a3 2b3 3a0 3b0 3b1 3b3",
    (1, 1, 1, 1): "0b0 0b1 0b3 1a0 1b2 1b3 2a3 2b2 3a1 3b2",
}


def parse_arena(text, n):
    out = [[] for _ in range(n)]
    for tok in text.split():
        out[int(tok[0])].append(("ab".index(tok[1]), int(tok[2])))
    return out


def small_arenas(n, nS, maxdeg):
    """All sinkless one-player arenas on n vertices with out-degree <= maxdeg."""
    opts = [(c, v) for c in range(nS) for v in range(n)]
    per_vertex = [list(s) for r in range(1, maxdeg + 1) for s in itertools.combinations(opts, r)]
    return itertools.product(per_vertex, repeat=n)


def anchors():
    t0 = time.time()
    # --- Buchi(0) & Buchi(1): memory 1 fails on the 2-loop bouquet, the last-letter memory works.
    bouquet = [[(0, 0), (1, 0)]]
    check(win_region(BUCHI2, bouquet) == {0}, "bouquet is winning")
    check(not suffices_on(BUCHI2, Mem([[0, 0]]), bouquet), "Buchi2: k = 1 must fail on the bouquet")
    check(suffices_on(BUCHI2, LAST2, bouquet), "Buchi2: last-letter memory wins on the bouquet")
    leqb = lang_leq(BUCHI2)
    ok1 = [suff_1p(BUCHI2, M, leqb) for M in all_mems(2, 2)]
    ok2 = [suff_2p(BUCHI2, M, leqb) for M in all_mems(2, 2)]
    check(ok1 == ok2 and sum(ok1) == 2, "Buchi2: exactly 2 of 16 two-state memories suffice")
    check(not suff_1p(BUCHI2, Mem([[0, 0]])) and not suff_2p(BUCHI2, Mem([[0, 0]])), "Buchi2: k=1")
    for arena in small_arenas(2, 2, 2):
        check(suffices_on(BUCHI2, LAST2, list(arena)), "Buchi2: last-letter memory on 2 vertices")
    # --- W_3 = {|Inf| >= 2}: uniform chromatic memory 3, pointed per-game reading collapses to 2.
    leqw = lang_leq(W3)
    check(not any(suff_1p(W3, M, leqw) for M in all_mems(2, 3)), "W3: no 2-state memory is 1P-ok")
    check(suff_1p(W3, LAST3, leqw) and suff_2p(W3, LAST3, leqw), "W3: last-letter memory (k=3)")
    petal = [[(0, 1)], [(0, 0), (2, 1)]]                     # v0 -0-> v1 -0-> v0, v1 -2-> v1
    flip = Mem([[1, 1, 1], [0, 0, 0]])
    check(win_region(W3, petal) == {0, 1}, "petal arena is winning everywhere")
    check(not suffices_on(W3, flip, petal), "W3: flip memory must fail on the petal arena")
    check(suffices_on(W3, LAST3, petal), "W3: last-letter memory wins on the petal arena")
    arenas2 = [list(a) for a in small_arenas(2, 3, 2)]
    killed = 0
    for M in all_mems(2, 3):
        if any(not suffices_on(W3, M, a) for a in [[[(0, 0), (1, 0)]], [[(0, 0), (2, 0)]],
                                                    [[(1, 0), (2, 0)]]] + arenas2):
            killed += 1
    check(killed == 64, "W3: every 2-state memory dies on a one-player arena with <= 2 vertices")
    pair_mems = [Mem([[{a: 0, b: 1}.get(c, m) for c in range(3)] for m in range(2)])
                 for (a, b) in ((0, 1), (0, 2), (1, 2))]
    pointed = 0
    for a in arenas2:
        for v0 in win_region(W3, a):
            pointed += 1
            check(any(find_strategy(W3, M, a, [v0]) is not None for M in pair_mems),
                  "W3: pointed per-game reading needs only 2 states")
    # --- C* a^3 C^omega: the 3-state counter suffices, every 2-state memory dies on 4 vertices.
    leqa = lang_leq(A3)
    check(suff_1p(A3, COUNT3, leqa) and suff_2p(A3, COUNT3, leqa), "a^3: counter memory (k=3)")
    for M in all_mems(2, 2):
        key = tuple(M.upd[0] + M.upd[1])
        arena = parse_arena(A3_KILLERS[key], 4)
        check(not suff_1p(A3, M, leqa) and not suff_2p(A3, M, leqa), "a^3: 2-state deciders")
        check(not suffices_on(A3, M, arena), "a^3: 4-vertex killer arena for %s" % (key,))
        check(suffices_on(A3, COUNT3, arena), "a^3: counter wins on the killer arena")
    for arena in small_arenas(2, 2, 2):
        check(suffices_on(A3, Mem([[0, 0]]), list(arena)), "a^3: positional on 2 vertices")
    section("anchors", t0, "Buchi2 k=2 | W_3 k=3 uniform vs k=2 pointed (%d pointed games) | "
            "C*a^3C^w k=3 (16 killer arenas)" % pointed)


# =============================================================================== 4. 1P vs 2P sweep
def random_dpa(rng, nQ, nS, d):
    while True:
        B = minimize(DPA([[rng.randrange(nQ) for _ in range(nS)] for _ in range(nQ)],
                         [[rng.randrange(d) for _ in range(nS)] for _ in range(nQ)]))
        if B.nQ == nQ:
            return B


def sweep(full):
    """Vandenhove's conjecture per pair (B, M): suff_1p(B, M) == suff_2p(B, M); when all
    memories of a size are enumerated this also gives equal one- and two-player chromatic
    memory (Question 2 = NO) on that objective.  `--full` enumerates all 128 Muller objectives
    over 3 letters against all 64 two-state memories (8320 pairs, about a minute)."""
    t0 = time.time()
    rng, rng2 = random.Random(20261128), random.Random(7)
    stats = {}
    good = []
    sem = [0, 0, 0]

    def compare(tag, B, M, leq, arenas=8):
        r1, r2 = suff_1p(B, M, leq), suff_2p(B, M, leq)
        check(r1 == r2, "1P/2P SEPARATION on %s: %s %s upd=%s 1P=%s 2P=%s"
              % (tag, B.delta, B.prio, M.upd, r1, r2))
        n, y = stats.get((tag, M.k), (0, 0))
        stats[(tag, M.k)] = (n + 1, y + r1)
        if r1 and M.k >= 2 and not suff_1p(B, Mem([[0] * B.nS]), leq):
            good.append((B, M))
        # semantic cross-check of the verdict on explicit small one-player arenas
        killed = False
        for _ in range(arenas):
            out = random_arena(rng2, rng2.randint(1, 3), list(range(B.nS)), 3)
            if not suffices_on(B, M, out):
                check(not r1, "decider says sufficient, but M is not optimal on %s (%s %s %s)"
                      % (out, B.delta, B.prio, M.upd))
                killed = True
                break
        sem[0] += r1
        sem[1] += (not r1) and killed
        sem[2] += not r1
        return r1

    subsets = [frozenset(s) for r in (1, 2, 3) for s in itertools.combinations(range(3), r)]
    fams = [{s for i, s in enumerate(subsets) if (bits >> i) & 1} for bits in range(128)]
    mullers = [muller_dpa(3, f) for f in fams]
    leqs = [lang_leq(B) for B in mullers]
    mem2 = list(all_mems(2, 3))
    for B, leq in zip(mullers, leqs):                        # all 128 Muller objectives, k = 1
        pos = compare("muller", B, Mem([[0] * 3]), leq)
        if full:                                             # ... and all 64 two-state memories
            check(pos <= all([compare("muller", B, M, leq) for M in mem2]), "positional => any M")
    for _ in range(0 if full else 500):                      # k = 2, random pairs
        i = rng.randrange(128)
        compare("muller", mullers[i], rng.choice(mem2), leqs[i])
    for _ in range(300 if full else 100):                    # k = 3, random memories
        i = rng.randrange(128)
        compare("muller", mullers[i], Mem([[rng.randrange(3) for _ in range(3)] for _ in range(3)]),
                leqs[i])
    for delta in itertools.product(range(2), repeat=4):      # all DPAs with 2 states, 2 letters,
        for prio in itertools.product(range(2), repeat=4):   # priorities {0, 1}: k = 1 and k = 2
            B = DPA([delta[:2], delta[2:]], [prio[:2], prio[2:]])
            leq = lang_leq(B)
            k1 = compare("dpa2x2", B, Mem([[0, 0]]), leq, 4)
            k2 = [compare("dpa2x2", B, M, leq, 4) for M in all_mems(2, 2)]
            check(k1 <= all(k2), "positional => any M")
    for _ in range(600 if full else 200):                    # random DPAs, k in {1, 2, 3}
        B = compress(random_dpa(rng, rng.choice((2, 3)), 2, rng.choice((2, 3, 4))))
        leq = lang_leq(B)
        compare("random", B, Mem([[0, 0]]), leq)
        for k in (2, 2, 3):
            compare("random", B, Mem([[rng.randrange(k) for _ in range(2)] for _ in range(k)]), leq)
    total = sum(v[0] for v in stats.values())
    yes = sum(v[1] for v in stats.values())
    by = ", ".join("%s k=%d: %d" % (t, k, stats[(t, k)][0]) for (t, k) in sorted(stats))
    section("1P = 2P (Conj 9.1.2, not Q2)", t0, "%d pairs (B, M): %d sufficient, %d insufficient, "
            "0 mismatches  {%s}; on random arenas with <= 3 vertices no sufficient M ever fails "
            "and %d of the %d insufficient M fail" % (total, yes, total - yes, by, sem[1], sem[2]))
    return good


# =============================================================================== 5. proof chain
def lemma2_strategy(B, M, out):
    """The next-move function built in the proof of Lemma 2 (`resetMem_sufficesOn` in Lean):
    attractor rank towards a reset edge into the winning region, an optimal M-strategy for
    L(B) on the reset-free safe subarena, anything elsewhere."""
    hsh, n = B.nS, len(out)
    Bh, _ = reset_ext(B, M)
    Z = win_region(Bh, out)
    rank = {v: 0 for v in range(n) if any(c == hsh and v2 in Z for (c, v2) in out[v])}
    r = 0
    while True:
        new = [v for v in range(n) if v not in rank
               and any(c != hsh and rank.get(v2) == r for (c, v2) in out[v])]
        if not new:
            break
        r += 1
        rank.update((v, r) for v in new)
    safe = set(range(n)) - set(rank)
    while True:
        drop = {v for v in safe if not any(c != hsh and v2 in safe for (c, v2) in out[v])}
        if not drop:
            break
        safe -= drop
    order = sorted(safe)
    pos = {v: i for i, v in enumerate(order)}
    out0 = [[(c, pos[v2]) for (c, v2) in out[v] if c != hsh and v2 in safe] for v in order]
    sig0 = find_strategy(B, M, out0, sorted(win_region(B, out0)))
    check(sig0 is not None, "Lemma 2: M must be optimal on the safe subarena (hypothesis)")

    def nxt(v, m):
        if v in rank:
            if rank[v] == 0:
                return next((c, v2) for (c, v2) in out[v] if c == hsh and v2 in Z)
            return next((c, v2) for (c, v2) in out[v] if c != hsh and rank.get(v2) == rank[v] - 1)
        if v in safe:
            c, w = sig0.get((pos[v], m), out0[pos[v]][0])
            return (c, order[w])
        return out[v][0]

    return Z, rank, safe, nxt


def lemma2(pairs):
    t0 = time.time()
    rng = random.Random(2)
    arenas = mixed = 0
    for (B, M) in pairs:
        Bh, Mh = reset_ext(B, M)
        leq, leqh = lang_leq(B), lang_leq(Bh)
        check(suff_1p(Bh, Mh, leqh), "Lemma 2 (decider): M# must be 1P-sufficient for W#")
        check(suff_2p(Bh, Mh, leqh), "Lemma 2 + Theorem A (decider): M# 2P-sufficient for W#")
        check(leq == leqh, "L#(q) and L(q) have the same inclusion order")
        letters = list(range(B.nS)) * 3 + [B.nS]             # the reset letter is rarer
        for _ in range(120):
            out = random_arena(rng, rng.randint(2, 6), letters, 3)
            Z, rank, safe, nxt = lemma2_strategy(B, M, out)
            check(all(v in rank or v in safe for v in Z), "Lemma 2: Z inside Attr + Safe")
            check(all(play_wins(Bh, Mh, nxt, v) for v in Z), "Lemma 2: constructed nxt wins on Z")
            check(suffices_on(Bh, Mh, out), "Lemma 2: brute-force optimality of M#")
            arenas += 1
            mixed += bool(Z & set(rank)) and bool(Z & safe)
    section("Lemma 2 (reset letter #)", t0, "%d pairs (B, M): deciders on (B#, M#); proof strategy "
            "optimal on %d random one-player arenas over Sigma+# (%d with both attractor and "
            "safe winning vertices)" % (len(pairs), arenas, mixed))


def cycle_alphabet(Bh, Mh, m):
    """Delta_m (profile -> shortest cycle on m over Sigma#) and T (Acc set -> lasso (u, v))."""
    delta_m = profiles_between(Bh, Mh)[m][m]
    allw = profiles_between(Bh, Mem([[0] * Bh.nS]))[0][0]     # all nonempty words
    ident = tuple((q, Bh.d) for q in range(Bh.nQ))
    T = {}
    for pv, v in allw.items():
        acc = [iter_accepts(pv, q) for q in range(Bh.nQ)]
        for pu, u in [(ident, ())] + list(allw.items()):
            T.setdefault(frozenset(q for q in range(Bh.nQ) if acc[pu[q][0]]), (u, v))
    return delta_m, T


def build_vm(Bh, qstar, delta_m, T):
    """The automaton `vmAut` of V_m^{q*}: states of B#, accepting sink nQ, rejecting sink nQ+1."""
    nQ = Bh.nQ
    letters = [("c", pf) for pf in delta_m] + [("t", S) for S in T]
    delta = [[0] * len(letters) for _ in range(nQ + 2)]
    prio = [[0] * len(letters) for _ in range(nQ + 2)]
    for li, (kind, x) in enumerate(letters):
        for s in range(nQ):
            if kind == "c":
                delta[s][li], prio[s][li] = x[s]
            else:
                delta[s][li] = nQ if s in x else nQ + 1
        delta[nQ][li], prio[nQ][li] = nQ, 0
        delta[nQ + 1][li], prio[nQ + 1][li] = nQ + 1, 1
    index = {letter: li for li, letter in enumerate(letters)}
    return DPA(delta, prio, qstar), letters, index


def word_profile(Bh, w):
    res = []
    for q in range(Bh.nQ):
        mn = Bh.d
        for a in w:
            mn = min(mn, Bh.prio[q][a])
            q = Bh.delta[q][a]
        res.append((q, mn))
    return tuple(res)


def expand_arena(Bh, outL, letters, delta_m, T, ustar):
    """B^exp of Lemma 3: start paths # u*, cycle representatives, lassos with a shared loop.
    Returns the arena over Sigma# and, for every vertex b of B, the map from the first
    letter-edge of an expanded edge to the edge (letter, target) of B it comes from."""
    n = len(outL)
    exp = [[] for _ in range(2 * n)]
    first = {}

    def path(src, word, tgt):
        cur = src
        for i, a in enumerate(word):
            if i == len(word) - 1:
                exp[cur].append((a, tgt))
            else:
                exp.append([])
                exp[cur].append((a, len(exp) - 1))
                cur = len(exp) - 1
        return exp[src][-1]

    loops = {}
    for b in range(n):
        path(n + b, (Bh.nS - 1,) + tuple(ustar), b)
        for (li, b2) in outL[b]:
            kind, x = letters[li]
            if kind == "c":
                first.setdefault((b, path(b, delta_m[x], b2)), (li, b2))
            else:
                u, v = T[x]
                if li not in loops:
                    exp.append([])
                    loops[li] = len(exp) - 1
                    path(loops[li], v, loops[li])
                first.setdefault((b, path(b, u + v, loops[li])), (li, b2))
    return exp, first


def lemma3(pairs):
    t0 = time.time()
    rng = random.Random(3)
    fibers = arenas = winning = words = accepted = 0
    for (B, M) in pairs:
        Bh, Mh = reset_ext(B, M)
        S, _ = prod_states(B, M)
        reach_word = {S[0]: ()}
        for (q, m) in S:
            for a in range(B.nS):
                reach_word.setdefault((B.delta[q][a], M.upd[m][a]), reach_word[(q, m)] + (a,))
        for m in range(M.k):
            Sm = [q for (q, mm) in S if mm == m]
            if not Sm:
                continue
            fibers += 1
            delta_m, T = cycle_alphabet(Bh, Mh, m)
            qstar = Sm[-1]
            Vm, letters, index = build_vm(Bh, qstar, delta_m, T)
            triv = Mem([[0] * Vm.nS])

            def cyc_letter(w):
                key = ("c", word_profile(Bh, w))
                check(upd_word(Mh, m, w) == m and key in index, "cycle word without a letter")
                return index[key]

            reset = {q: cyc_letter((B.nS,) + reach_word[(q, m)]) for q in Sm}
            check(all(Vm.delta[s][reset[q]] == q and Vm.prio[s][reset[q]] == 0
                      for q in Sm for s in range(B.nQ)), "reset letter r_q = (q, 0)")
            # --- Lemma 3 and Corollary 4 at the level of the deciders.
            leqv = lang_leq(Vm)
            check(suff_1p(Vm, triv, leqv), "Lemma 3 (decider): V_m must be 1P-positional")
            check(suff_2p(Vm, triv, leqv), "Corollary 4 (decider): V_m must be 2P-positional")
            # --- interface equivalences equiv_infCycles / equiv_finCyclesInf on random lassos.
            cyc = [w for L in range(1, 5) for w in itertools.product(range(B.nS), repeat=L)
                   if upd_word(M, m, w) == m]
            for _ in range(40 if cyc else 0):
                q = rng.choice(Sm)
                g = [rng.choice(cyc) for _ in range(rng.randint(1, 4))]
                cut = rng.randrange(len(g))
                y = [reset[q]] + [cyc_letter(w) for w in g]
                flat = [a for w in g[:cut] for a in w], [a for w in g[cut:] for a in w]
                res = lasso_accepts(B, q, flat[0], flat[1])
                check(lasso_accepts(Vm, qstar, y[:cut + 1], y[cut + 1:]) == res, "equiv_infCycles")
                u = [rng.randrange(B.nS) for _ in range(rng.randint(0, 3))]
                v = [rng.randrange(B.nS) for _ in range(rng.randint(1, 3))]
                acc = frozenset(s for s in range(B.nQ) if lasso_accepts(B, s, u, v))
                check(acc in T, "Acc(w) must be a terminal letter")
                check(all(lasso_accepts(Bh, s, *T[acc]) == (s in acc) for s in range(B.nQ)),
                      "lasso representative of a terminal letter")
                res2 = lasso_accepts(B, q, flat[0] + flat[1] + u, v)
                check(lasso_accepts(Vm, qstar, y + [index[("t", acc)]], [rng.randrange(Vm.nS)])
                      == res2, "equiv_finCyclesInf")
                words += 2
                accepted += res + res2
            # --- Lemma 3 (construction): expand a Lambda_m-arena, play optimally with M# for W#,
            #     read off a positional strategy and check that it is optimal for V_m^{q*}.
            short = [li for li, (kind, x) in enumerate(letters)
                     if len(delta_m[x] if kind == "c" else T[x][0] + T[x][1]) <= 4]
            for _ in range(40):
                outL = random_arena(rng, rng.randint(1, 4), short, 3)
                n = len(outL)
                exp, first = expand_arena(Bh, outL, letters, delta_m, T, reach_word[(qstar, m)])
                winL, winH = win_region(Vm, outL), win_region(Bh, exp)
                check(all((b in winL) == (n + b in winH) for b in range(n)),
                      "Eve wins V_m from b iff she wins W# from i_b")
                sig = find_strategy(Bh, Mh, exp, sorted(winH))
                check(sig is not None, "Lemma 2 instance on the expansion")
                pos = [first[(b, sig[(b, m)])] if (b, m) in sig else outL[b][0] for b in range(n)]
                check(all(play_wins(Vm, triv, lambda b, _m: pos[b], b) for b in winL),
                      "Lemma 3: the extracted positional strategy must be optimal")
                arenas += 1
                winning += bool(winL)
    section("Lemma 3 + Cor. 4 (V_m^{q*})", t0, "%d fibers (B, M, m): V_m positional (1P and 2P "
            "deciders); %d interface-equivalence instances (%d accepted); %d expansions B^exp "
            "(%d with winning vertices)" % (fibers, words, accepted, arenas, winning))


def theorem_a(pairs, extra):
    """Constructive Step 4 on two-player arenas G (random ones, plus the one-player anchor
    arenas `extra[i]` for the i-th pair): in G x M fix Eve's edge at the vertices of memory
    state 0, then 1, ... (one vertex at a time), always keeping Eve's win of L(B) from
    Win(G) x {m0}.  By Lemma 5 this never gets stuck.  The result is an M-based strategy,
    which is finally checked against every Adam strategy."""
    t0 = time.time()
    rng = random.Random(4)
    games = need_memory = 0
    for pi, (B, M) in enumerate(pairs):
        nQ, k = B.nQ, M.k
        todo = list(extra.get(pi, []))
        done = -len(todo)
        while done < 40:
            if todo:
                out = todo.pop()
                n, eve = len(out), [True] * len(out)
            else:
                n = rng.randint(3, 6)
                eve = [rng.random() < 0.7 for _ in range(n)]
                out = random_arena(rng, n, list(range(B.nS)), 3)

            def node(u, m, q):
                return (u * k + m) * nQ + q

            def eve_wins(arena, kk=k, upd=M.upd):
                owner = [eve[u] for u in range(n) for _ in range(kk * nQ)]
                edges = [None] * (n * kk * nQ)
                for (u, m), es in arena.items():
                    for q in range(nQ):
                        edges[(u * kk + m) * nQ + q] = [((v * kk + upd[m][c]) * nQ + B.delta[q][c],
                                                         B.prio[q][c]) for (c, v) in es]
                return solve_parity(owner, edges)

            cur = {(u, m): list(out[u]) for u in range(n) for m in range(k)}
            W0 = eve_wins(cur)
            win = [u for u in range(n) if node(u, M.m0, B.q0) in W0]
            if not win:
                continue
            done += 1
            for mfix in range(k):
                for u in range(n):
                    if not eve[u]:
                        continue
                    for e in cur[(u, mfix)]:
                        cand = dict(cur)
                        cand[(u, mfix)] = [e]
                        W = eve_wins(cand)
                        if all(node(v, M.m0, B.q0) in W for v in win):
                            cur = cand
                            break
                    else:
                        check(False, "Theorem A: pruning stuck at vertex %d, memory %d" % (u, mfix))
            edges = [(node(u, m, q), node(v, M.upd[m][c], B.delta[q][c]), B.prio[q][c])
                     for (u, m), es in cur.items() for q in range(nQ) for (c, v) in es]
            odd = even_cycle_nodes(n * k * nQ, [(a, b, p + 1) for (a, b, p) in edges])
            adj = [[] for _ in range(n * k * nQ)]
            for (a, b, _) in edges:
                adj[a].append(b)
            check(not (closure(n * k * nQ, adj, [node(u, M.m0, B.q0) for u in win]) & odd),
                  "Theorem A: the M-based strategy must beat every Adam strategy")
            games += 1
            # how often is memory really needed?  (no positional strategy is uniformly optimal)
            evs = [u for u in range(n) if eve[u]]
            triv_upd = [[0] * B.nS]
            positional = False
            for choice in itertools.product(*[out[u] for u in evs]):
                cand = {(u, 0): list(out[u]) for u in range(n)}
                for u, e in zip(evs, choice):
                    cand[(u, 0)] = [e]
                W = eve_wins(cand, 1, triv_upd)
                if all(u * nQ + B.q0 in W for u in win):
                    positional = True
                    break
            need_memory += not positional
    section("Theorem A (state-by-state pruning)", t0, "%d random two-player arenas with winning "
            "vertices: pruning never stuck, final M-strategy beats Adam (%d of them have no "
            "optimal positional strategy)" % (games, need_memory))


def main():
    full = "--full" in sys.argv[1:]
    anchors()
    good = sweep(full)
    seen, chain = set(), [(BUCHI2, LAST2), (A3, COUNT3), (W3, LAST3)]
    for (B, M) in good:                                      # non-positional pairs from the sweep
        key = (tuple(map(tuple, B.delta)), tuple(map(tuple, B.prio)))
        if key not in seen and len(chain) < 9:
            seen.add(key)
            chain.append((B, M))
    lemma2(chain)
    lemma3(chain)
    theorem_a(chain, {0: [[[(0, 0), (1, 0)]]],
                      1: [parse_arena(a, 4) for a in sorted(set(A3_KILLERS.values()))],
                      2: [[[(0, 1)], [(0, 0), (2, 1)]]]})
    print("checks: %s | total %.2fs" % (", ".join(CHECKS), time.time() - T_START))
    print("VERIFY_ALT PASS")


if __name__ == "__main__":
    main()
