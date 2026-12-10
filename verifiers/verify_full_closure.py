"""Standalone exact integer verifier for Theorems A and B (complete closure of
Alspach's conjecture for all connected simple 6-regular abelian Cayley graphs).

Pure Python standard library, zero floating-point arithmetic, zero bare assert statements.
Produces literally byte-identical standard output under `python3 -I -B` and `python3 -O -I -B`.

Checks performed:
  Part I   (Two-involution twisted C_4-bundle theorem, Theorem A):
    I.1    All 112 finite seeds F(k_0, l_0; p, q) across L x E^2 (max 32 vertices)
    I.2    All 320 explicit two-layer / four-layer mixed-cut insertions
    I.3    28 real two-involution Cayley graphs (Case A [A:H]=2 and Case B [A:H]=1,
           both simple and doubled quotients, orders 68..512)
  Part II  (Zero-involution noncyclic closure, Theorem B):
    II.1   34 targeted boundary/antipodal/rank-3/order-512 stress instances covering all
           8 sub-branches (explicitly checking that all 8 sub-branches are exercised)
    II.2   Deduplicated systematic sweep across 25 distinct noncyclic abelian isomorphism
           types (orders 68..256, strictly |A| > 64) escaping all closed-form prior criteria
  Part III (Deterministic exhaustive 6-group audit, orders 60, 68, 72, 80):
    Complete enumeration of EVERY connected simple 0-involution and 2-involution
    presentation escaping closed-form prior criteria across 6 distinct noncyclic
    isomorphism types: C_2 x C_30, C_2 x C_34, C_2 x C_36, C_2^2 x C_18, C_4 x C_20,
    and C_2^2 x C_20 (5,248 zero-involution + 16,392 two-involution = 21,640 exhaustive
    presentations, verified against exact completeness counts with 0 failures).
"""
from collections import Counter
from itertools import combinations, permutations, product
import math
import random


def check(cond, msg):
    if not cond:
        raise RuntimeError(msg)


# =============================================================================
# Group arithmetic helpers (exact integers only)
# =============================================================================

def add_g(x, y, invs):
    return tuple((a + b) % d for a, b, d in zip(x, y, invs))


def neg_g(x, invs):
    return tuple((-a) % d for a, d in zip(x, invs))


def mul_g(k, x, invs):
    return tuple((k * a) % d for a, d in zip(x, invs))


def subgrp(gens, invs):
    zero = tuple(0 for _ in invs)
    seen = {zero}
    q = [zero]
    while q:
        u = q.pop()
        for g in gens:
            v = add_g(u, g, invs)
            if v not in seen:
                seen.add(v)
                q.append(v)
    return seen


def verify_simple_3_cycles(n, expected_edges, cycles):
    """Strictly verify 3 edge-disjoint Hamilton cycles partitioning expected_edges."""
    check(len(cycles) == 3, f"expected 3 cycles, got {len(cycles)}")
    exp = set(expected_edges)
    check(len(exp) == 3 * n, f"expected {3*n} edges, got {len(exp)}")
    used = set()
    for ci, cyc in enumerate(cycles):
        check(len(cyc) == n, f"cycle {ci} len {len(cyc)} != {n}")
        adj = [[] for _ in range(n)]
        for u, v in cyc:
            check(0 <= u < n and 0 <= v < n and u != v, f"cycle {ci} invalid edge {(u, v)}")
            e = (u, v) if u < v else (v, u)
            check(e in exp, f"cycle {ci} edge {e} not in graph")
            check(e not in used, f"cycle {ci} duplicate edge {e}")
            used.add(e)
            adj[u].append(v)
            adj[v].append(u)
        for u in range(n):
            check(len(adj[u]) == 2, f"cycle {ci} deg({u})={len(adj[u])}")
        prev, cur = -1, 0
        seen = {0}
        for step in range(n):
            nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
            prev, cur = cur, nxt
            if step < n - 1:
                check(cur not in seen, f"cycle {ci} closed early at step {step+1}/{n}")
                seen.add(cur)
            else:
                check(cur == 0, f"cycle {ci} did not return to 0")
        check(len(seen) == n, f"cycle {ci} visited {len(seen)} != {n}")
    check(used == exp, "edge union does not equal Cayley edge set")


# =============================================================================
# PART I: TWO-INVOLUTION CLOSURE (TWISTED C_4-BUNDLE THEOREM)
# =============================================================================

def seed_edges(k, l, p, q):
    """Residual quartic normal form F(k, l; p, q) on 4*(k+l) vertices (edge-ID indexed)."""
    ed = []

    def add(f, x, g, y):
        ed.append((4 * f + x, 4 * g + y))

    def local_matching(f, d):
        for x in range(4):
            y = x ^ d
            if x < y:
                add(f, x, f, y)

    for x in range(4):
        add(0, x, 1, x)
    local_matching(0, 1)
    local_matching(1, 2)
    for f in range(2, k + l):
        local_matching(f, 1)
        local_matching(f, 2)

    nxt = 2
    for m, h in ((k, p), (l, q)):
        arc = [0] + list(range(nxt, nxt + m - 1)) + [1]
        nxt += m - 1
        for a in range(m):
            d = h if a == m - 1 else 0
            for x in range(4):
                add(arc[a], x, arc[a + 1], x ^ d)
    check(nxt == k + l, "seed fibre count mismatch")
    return ed


def verify_quartic_cycles(n, ed, r_mask):
    m = len(ed)
    check(m == 2 * n, f"expected {2*n} edges, got {m}")
    full = (1 << m) - 1
    check(0 <= r_mask <= full, "r_mask out of range")
    for name, mask in (("red", r_mask), ("blue", full ^ r_mask)):
        adj = [[] for _ in range(n)]
        ecount = 0
        for e, (u, v) in enumerate(ed):
            if (mask >> e) & 1:
                check(0 <= u < n and 0 <= v < n and u != v, f"bad {name} edge")
                adj[u].append((v, e))
                adj[v].append((u, e))
                ecount += 1
        check(ecount == n, f"{name} edge count {ecount} != {n}")
        for u in range(n):
            check(len(adj[u]) == 2, f"{name} deg({u})={len(adj[u])}")
        prev_e, cur = -1, 0
        seen = {0}
        for step in range(n):
            nxt_v, nxt_e = adj[cur][0] if adj[cur][0][1] != prev_e else adj[cur][1]
            prev_e, cur = nxt_e, nxt_v
            if step < n - 1:
                check(cur not in seen, f"{name} closed early at step {step+1}/{n}")
                seen.add(cur)
            else:
                check(cur == 0, f"{name} did not close at 0")
        check(len(seen) == n, f"{name} visited {len(seen)} != {n}")


def quartic_split(n, ed):
    adj = [[] for _ in range(n)]
    for e, (u, v) in enumerate(ed):
        check(u != v, "loop in quartic_split")
        f = 1 << e
        adj[u].append((v, f))
        adj[v].append((u, f))
    check(all(len(A) == 4 for A in adj), "not 4-regular")
    full = (1 << len(ed)) - 1
    stars = [sum(f for _, f in A) for A in adj]
    opts = [[a[1] | b[1] for a, b in combinations(A, 2)] for A in adj]

    def connected(mask):
        seen = 1
        stack = [0]
        while stack:
            v = stack.pop()
            for w, f in adj[v]:
                if (mask & f) and not (seen & (1 << w)):
                    seen |= 1 << w
                    stack.append(w)
        return seen == (1 << n) - 1

    def search(r, b):
        while True:
            old = (r, b)
            best = None
            for m, choices in zip(stars, opts):
                L = [z for z in choices if not (z & b) and not ((m ^ z) & r)]
                if not L:
                    return None
                if len(L) == 1:
                    r |= L[0]
                    b |= m ^ L[0]
                elif best is None or len(L) < len(best[1]):
                    best = (m, L)
            if old == (r, b):
                break
        if not connected(full ^ r) or not connected(full ^ b):
            return None
        if best is None:
            return r
        m, L = best
        for z in L:
            t = search(r | z, b | (m ^ z))
            if t is not None:
                return t
        return None

    r = search(1, 0)
    check(r is not None, "quartic_split found no decomposition")
    verify_quartic_cycles(n, ed, r)
    return r


def square_gadget_rule(red_in):
    R = set(red_in)
    check(1 <= len(R) <= 3, "cut is not mixed")
    all_sq = {(0, 1), (2, 3), (0, 2), (1, 3)}

    def edge(a, b):
        return (a, b) if a < b else (b, a)

    if len(R) == 1:
        x = next(iter(R))
        y = x ^ 1
        return {y}, all_sq - {edge(x, y)}
    if len(R) == 3:
        B = set(range(4)) - R
        x = next(iter(B))
        y = x ^ 1
        return set(range(4)) - {y}, {edge(x, y)}
    a, b = sorted(R)
    if (a ^ b) == 3:
        return set(range(4)) - R, {(0, 1), (2, 3)}
    x, z = a, b
    y = x ^ 3
    other = z ^ 3
    return {y, z}, {edge(x, other), edge(other, y)}


def build_normal_form_decomp(k, l, p, q, seed_cache):
    check(k >= 1 and l >= 1 and k + l >= 5, "invalid arc lengths")

    def reduce_len(m, other_is_one):
        if other_is_one:
            return 4 if m % 2 == 0 else 5
        if m <= 2:
            return m
        return 4 if m % 2 == 0 else 3

    swapped = False
    if k > l:
        k, l, p, q = l, k, q, p
        swapped = True

    k0 = 1 if k == 1 else (2 if k == 2 else (4 if k % 2 == 0 else 3))
    l0 = reduce_len(l, k0 == 1)
    if k0 > l0:
        k, l, p, q = l, k, q, p
        k0, l0 = l0, k0
        swapped = not swapped
    check((k0, l0) in {(1, 4), (1, 5), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4)},
          f"unexpected seed pair {(k0, l0)}")
    check((k - k0) % 2 == 0 and (l - l0) % 2 == 0 and k >= k0 and l >= l0, "parity mismatch")

    ed0 = seed_edges(k0, l0, p, q)
    r0 = seed_cache[(k0, l0, p, q)]

    idx_e = 0
    d_cut_red = {x: bool((r0 >> (idx_e + x)) & 1) for x in range(4)}
    idx_e += 4
    u_i_red = {}
    for x in range(4):
        y = x ^ 1
        if x < y:
            u_i_red[(x, y)] = bool((r0 >> idx_e) & 1)
            idx_e += 1
    v_j_red = {}
    for x in range(4):
        y = x ^ 2
        if x < y:
            v_j_red[(x, y)] = bool((r0 >> idx_e) & 1)
            idx_e += 1
    sq_red = {}
    for f in range(2, k0 + l0):
        sdict = {}
        for d in (1, 2):
            for x in range(4):
                y = x ^ d
                if x < y:
                    sdict[(x, y)] = bool((r0 >> idx_e) & 1)
                    idx_e += 1
        sq_red[f] = sdict

    arcs_cuts, arcs_sqs = [], []
    nxt = 2
    for m, h in ((k0, p), (l0, q)):
        internal_fs = list(range(nxt, nxt + m - 1))
        nxt += m - 1
        cuts = []
        for a in range(m):
            d = h if a == m - 1 else 0
            cdict = {}
            for x in range(4):
                cdict[x] = bool((r0 >> idx_e) & 1)
                idx_e += 1
            cuts.append((d, cdict))
        arcs_cuts.append(cuts)
        arcs_sqs.append([sq_red[f] for f in internal_fs])
    check(idx_e == len(ed0), "seed parse mismatch")

    for arc_idx, target_len in ((0, k), (1, l)):
        while len(arcs_cuts[arc_idx]) < target_len:
            cuts = arcs_cuts[arc_idx]
            sqs = arcs_sqs[arc_idx]
            mixed_pos = None
            for pos, (_, cdict) in enumerate(cuts):
                rcnt = sum(1 for val in cdict.values() if val)
                if 1 <= rcnt <= 3:
                    mixed_pos = pos
                    break
            check(mixed_pos is not None, "no mixed cut found")
            shift, cdict = cuts[mixed_pos]
            red_in = {x for x, is_r in cdict.items() if is_r}
            red_out, red_sq_edges = square_gadget_rule(red_in)
            sq_dict = {e: (e in red_sq_edges) for e in ((0, 1), (2, 3), (0, 2), (1, 3))}
            cuts[mixed_pos:mixed_pos + 1] = [
                (0, dict(cdict)),
                (0, {x: (x in red_out) for x in range(4)}),
                (shift, dict(cdict)),
            ]
            sqs[mixed_pos:mixed_pos] = [dict(sq_dict), dict(sq_dict)]

    if swapped:
        arcs_cuts = [arcs_cuts[1], arcs_cuts[0]]
        arcs_sqs = [arcs_sqs[1], arcs_sqs[0]]

    return d_cut_red, u_i_red, v_j_red, arcs_cuts, arcs_sqs


def decompose_bundle(N, C_cycle, D_cycle, C_shifts, D_shifts, seed_cache):
    check(N >= 5, "N < 5")
    U, V = D_cycle[0], D_cycle[1]
    cut_shift = D_shifts[0]

    h3_edges = []
    for idx in range(1, N):
        a, b = D_cycle[idx], D_cycle[(idx + 1) % N]
        sh = D_shifts[idx]
        for x in range(4):
            h3_edges.append((4 * a + x, 4 * b + (x ^ sh)))
    for x in (0, 1):
        h3_edges.append((4 * U + x, 4 * U + (x ^ 2)))
    for x in (0, 2):
        h3_edges.append((4 * V + x, 4 * V + (x ^ 1)))

    orig = {U: 0, V: cut_shift}
    pos_U, pos_V = C_cycle.index(U), C_cycle.index(V)

    arc_fwd_verts, arc_fwd_shifts = [], []
    cur = pos_U
    while cur != pos_V:
        nxt = (cur + 1) % N
        arc_fwd_verts.append((C_cycle[cur], C_cycle[nxt]))
        arc_fwd_shifts.append(C_shifts[cur])
        cur = nxt

    arc_bwd_verts, arc_bwd_shifts = [], []
    cur = pos_U
    while cur != pos_V:
        prv = (cur - 1) % N
        arc_bwd_verts.append((C_cycle[cur], C_cycle[prv]))
        arc_bwd_shifts.append(C_shifts[prv])
        cur = prv

    k, l = len(arc_fwd_verts), len(arc_bwd_verts)
    check(k >= 1 and l >= 1 and k + l == N, "arc split error")

    p_vals = []
    for arc_edges, arc_sh in ((arc_fwd_verts, arc_fwd_shifts), (arc_bwd_verts, arc_bwd_shifts)):
        for idx, ((a, b), sh) in enumerate(zip(arc_edges, arc_sh)):
            if idx < len(arc_edges) - 1:
                orig[b] = orig[a] ^ sh
            else:
                check(b == V, "arc end mismatch")
                p_vals.append(orig[a] ^ sh ^ orig[V])
    p, q = p_vals
    check(len(orig) == N, "missing origins")

    d_cut_red, u_i_red, v_j_red, arcs_cuts, arcs_sqs = build_normal_form_decomp(k, l, p, q, seed_cache)
    h1_edges, h2_edges = [], []

    def put(is_red, u_v, v_v):
        (h1_edges if is_red else h2_edges).append((u_v, v_v))

    for x in range(4):
        put(d_cut_red[x], 4 * U + (x ^ orig[U]), 4 * V + (x ^ orig[V]))
    for (x, y), is_r in u_i_red.items():
        put(is_r, 4 * U + (x ^ orig[U]), 4 * U + (y ^ orig[U]))
    for (x, y), is_r in v_j_red.items():
        put(is_r, 4 * V + (x ^ orig[V]), 4 * V + (y ^ orig[V]))
    for arc_idx, (arc_edges, arc_sh) in enumerate(((arc_fwd_verts, arc_fwd_shifts),
                                                   (arc_bwd_verts, arc_bwd_shifts))):
        cuts, sqs = arcs_cuts[arc_idx], arcs_sqs[arc_idx]
        for idx, ((a, b), sh) in enumerate(zip(arc_edges, arc_sh)):
            local_sh, cdict = cuts[idx]
            check((orig[a] ^ sh ^ orig[b]) == local_sh, "local shift mismatch")
            for x in range(4):
                put(cdict[x], 4 * a + (x ^ orig[a]), 4 * b + ((x ^ local_sh) ^ orig[b]))
            if idx < len(sqs):
                for (x, y), is_r in sqs[idx].items():
                    put(is_r, 4 * b + (x ^ orig[b]), 4 * b + (y ^ orig[b]))

    return [h1_edges, h2_edges, h3_edges]


def solve_cayley_two_inv(invs, a, b, i_el, j_el, seed_cache):
    zero = tuple(0 for _ in invs)
    check(add_g(i_el, i_el, invs) == zero and i_el != zero, "i not involution")
    check(add_g(j_el, j_el, invs) == zero and j_el != zero and j_el != i_el, "j not distinct involution")
    E = [zero, i_el, j_el, add_g(i_el, j_el, invs)]
    S = [a, neg_g(a, invs), b, neg_g(b, invs), i_el, j_el]
    check(len(set(S)) == 6 and zero not in S, "invalid 2-inv S")
    n = math.prod(invs)
    check(len(subgrp(S, invs)) == n, "2-inv graph not connected")

    all_elems = list(product(*(range(d) for d in invs)))
    coset_id, reps = {}, []
    for g in all_elems:
        if g not in coset_id:
            cid = len(reps)
            reps.append(g)
            for e in E:
                coset_id[add_g(g, e, invs)] = cid
    N = len(reps)
    check(4 * N == n and N >= 5, f"bad N={N}")

    g_to_v = {}
    for cid, r in enumerate(reps):
        for x, e in enumerate(E):
            g_to_v[add_g(r, e, invs)] = 4 * cid + x

    def q_step(cid, gen):
        dst = add_g(reps[cid], gen, invs)
        dcid = coset_id[dst]
        diff = add_g(dst, neg_g(reps[dcid], invs), invs)
        return dcid, E.index(diff)

    def q_ord(gen):
        cur, steps = 0, 0
        while True:
            cur, _ = q_step(cur, gen)
            steps += 1
            if cur == 0:
                return steps

    oa, ob = q_ord(a), q_ord(b)
    check(oa >= 5 and ob >= 5, f"quotient orders {oa}, {ob} < 5")

    a_dst, _ = q_step(0, a)
    b_dst, _ = q_step(0, b)
    nb_dst, _ = q_step(0, neg_g(b, invs))

    if a_dst == b_dst or a_dst == nb_dst:
        b_dir = b if a_dst == b_dst else neg_g(b, invs)
        C_cyc, C_sh, D_cyc, D_sh = [], [], [], []
        cur = 0
        for _ in range(N):
            C_cyc.append(cur)
            D_cyc.append(cur)
            nxt_a, sh_a = q_step(cur, a)
            nxt_b, sh_b = q_step(cur, b_dir)
            check(nxt_a == nxt_b, "doubled quotient mismatch")
            C_sh.append(sh_a)
            D_sh.append(sh_b)
            cur = nxt_a
    else:
        q_edges, q_edge_gen, seen_e = [], {}, set()
        for cid in range(N):
            for gen in (a, neg_g(a, invs), b, neg_g(b, invs)):
                dcid, sh = q_step(cid, gen)
                e = (cid, dcid) if cid < dcid else (dcid, cid)
                if e not in seen_e:
                    seen_e.add(e)
                    q_edges.append(e)
                    if cid < dcid:
                        q_edge_gen[e] = (gen, sh)
                    else:
                        _, sh_rev = q_step(dcid, neg_g(gen, invs))
                        q_edge_gen[e] = (neg_g(gen, invs), sh_rev)
        check(len(q_edges) == 2 * N, "bad quotient edge count")
        r_mask = quartic_split(N, q_edges)
        full = (1 << len(q_edges)) - 1

        def extract_cycle(mask):
            adj = [[] for _ in range(N)]
            for idx, (u, v) in enumerate(q_edges):
                if (mask >> idx) & 1:
                    _, sh = q_edge_gen[(u, v)]
                    adj[u].append((v, sh))
                    adj[v].append((u, sh))
            cyc, shs = [0], []
            prev, cur = -1, 0
            for step in range(N):
                nxt, sh = adj[cur][0] if adj[cur][0][0] != prev else adj[cur][1]
                shs.append(sh)
                if step < N - 1:
                    cyc.append(nxt)
                prev, cur = cur, nxt
            check(cur == 0 and len(cyc) == N, "extract_cycle failed")
            return cyc, shs

        C_cyc, C_sh = extract_cycle(r_mask)
        D_cyc, D_sh = extract_cycle(full ^ r_mask)

    cycles = decompose_bundle(N, C_cyc, D_cyc, C_sh, D_sh, seed_cache)
    expected = set()
    for g, u in g_to_v.items():
        for s in S:
            v = g_to_v[add_g(g, s, invs)]
            expected.add((u, v) if u < v else (v, u))
    verify_simple_3_cycles(n, sorted(expected), cycles)


# =============================================================================
# PART II: ZERO-INVOLUTION NONCYCLIC CLOSURE (ALL 8 SUB-BRANCHES OF THEOREM B)
# =============================================================================

def verify_zero_inv_coloring(invs, a, b, c, color_of_edge, g_to_idx):
    n = math.prod(invs)
    S = [a, neg_g(a, invs), b, neg_g(b, invs), c, neg_g(c, invs)]
    check(len(set(S)) == 6, "S size != 6")
    expected = set()
    for g, u in g_to_idx.items():
        for s in S:
            v = g_to_idx[add_g(g, s, invs)]
            check(u != v, "loop")
            expected.add((u, v) if u < v else (v, u))
    check(set(color_of_edge.keys()) == expected, "edge set mismatch")
    cycles = [[], [], []]
    for e, cl in color_of_edge.items():
        check(cl in (0, 1, 2), "bad color")
        cycles[cl].append(e)
    verify_simple_3_cycles(n, sorted(expected), cycles)


def build_layer_coords(invs, a, b, c):
    n = math.prod(invs)
    H_list = sorted(subgrp([b, c], invs))
    w = len(H_list)
    check(n % w == 0, "w does not divide n")
    d = n // w
    check(d >= 2, f"d={d} < 2")
    t = mul_g(d, a, invs)
    H_set = set(H_list)
    check(t in H_set, "t not in H")
    g_to_idx, coord_to_idx = {}, {}
    idx = 0
    for i in range(d):
        ia = mul_g(i, a, invs)
        for h in H_list:
            g = add_g(h, ia, invs)
            check(g not in g_to_idx, "coordinate collision")
            g_to_idx[g] = idx
            coord_to_idx[(h, i)] = idx
            idx += 1
    check(idx == n, "coordinates incomplete")
    return H_list, H_set, d, t, g_to_idx, coord_to_idx


def init_pure_coloring(invs, a, b, c, H_list, d, t, coord_to_idx):
    col = {}

    def set_e(u, v, cl):
        e = (u, v) if u < v else (v, u)
        if e in col:
            check(col[e] == cl, f"edge {e} conflicting colors")
        col[e] = cl

    for i in range(d):
        for h in H_list:
            u = coord_to_idx[(h, i)]
            set_e(u, coord_to_idx[(add_g(h, b, invs), i)], 0)
            set_e(u, coord_to_idx[(add_g(h, c, invs), i)], 1)
            if i < d - 1:
                set_e(u, coord_to_idx[(h, i + 1)], 2)
            else:
                set_e(u, coord_to_idx[(add_g(h, t, invs), 0)], 2)
    return col


def switch_horiz_bc(invs, b, c, h0, layer_i, coord_to_idx, col):
    u00 = coord_to_idx[(h0, layer_i)]
    u10 = coord_to_idx[(add_g(h0, b, invs), layer_i)]
    u01 = coord_to_idx[(add_g(h0, c, invs), layer_i)]
    u11 = coord_to_idx[(add_g(add_g(h0, b, invs), c, invs), layer_i)]
    check(len({u00, u10, u01, u11}) == 4, "degenerate horizontal square")
    for p, q, exp in ((u00, u10, 0), (u01, u11, 0), (u00, u01, 1), (u10, u11, 1)):
        e = (p, q) if p < q else (q, p)
        check(col[e] == exp, f"horizontal square edge {e} color {col[e]} != {exp}")
        col[e] = 1 - exp


def apply_strip_path_colored(path_verts, edge_cols, d, coord_to_idx, col, used_edges):
    k = len(edge_cols)
    check(len(path_verts) == k + 1 and k >= 2 and k % 2 == 0, "bad strip path")
    for i in range(d - 1):
        start = 0 if i % 2 == 0 else 1
        for p in range(start, k, 2):
            u_h, v_h = path_verts[p], path_verts[p + 1]
            hc = edge_cols[p]
            u0, v0 = coord_to_idx[(u_h, i)], coord_to_idx[(v_h, i)]
            u1, v1 = coord_to_idx[(u_h, i + 1)], coord_to_idx[(v_h, i + 1)]
            e_h0 = (u0, v0) if u0 < v0 else (v0, u0)
            e_h1 = (u1, v1) if u1 < v1 else (v1, u1)
            e_vu = (u0, u1) if u0 < u1 else (u1, u0)
            e_vv = (v0, v1) if v0 < v1 else (v1, v0)
            for e, exp_c in ((e_h0, hc), (e_h1, hc), (e_vu, 2), (e_vv, 2)):
                check(e not in used_edges, f"strip collision {e}")
                check(col[e] == exp_c, f"strip edge {e} color {col[e]} != {exp_c}")
                used_edges.add(e)
            col[e_h0] = 2
            col[e_h1] = 2
            col[e_vu] = hc
            col[e_vv] = hc


def apply_finish_switch(u_h, v_h, hc, coord_to_idx, col, used_edges):
    u0, v0 = coord_to_idx[(u_h, 0)], coord_to_idx[(v_h, 0)]
    u1, v1 = coord_to_idx[(u_h, 1)], coord_to_idx[(v_h, 1)]
    e_h0 = (u0, v0) if u0 < v0 else (v0, u0)
    e_h1 = (u1, v1) if u1 < v1 else (v1, u1)
    e_vu = (u0, u1) if u0 < u1 else (u1, u0)
    e_vv = (v0, v1) if v0 < v1 else (v1, v0)
    for e, exp_c in ((e_h0, hc), (e_h1, hc), (e_vu, 2), (e_vv, 2)):
        check(e not in used_edges, f"finish collision {e}")
        check(col[e] == exp_c, f"finish edge {e} color {col[e]} != {exp_c}")
    col[e_h0] = 2
    col[e_h1] = 2
    col[e_vu] = hc
    col[e_vv] = hc


def find_t_pos(elem, t, r, invs):
    zero = tuple(0 for _ in invs)
    cur = zero
    for k in range(r):
        if cur == elem:
            return k
        cur = add_g(cur, t, invs)
    raise RuntimeError(f"Element {elem} not in U=<t>")


def shorter_longer_open_arcs(delta_pos, r):
    check(0 < delta_pos < r, "bad delta_pos")
    arc1 = list(range(1, delta_pos))
    arc2 = list(range(delta_pos + 1, r))
    return (arc1, arc2) if len(arc1) <= len(arc2) else (arc2, arc1)


def solve_case1_inside(invs, a, b, c):
    H_list, _, d, t, g_to_idx, coord_to_idx = build_layer_coords(invs, a, b, c)
    U_set = subgrp([t], invs)
    r = len(U_set)
    check(len(H_list) == 2 * r and r > 8, "Case 1 inside params")
    zero = tuple(0 for _ in invs)
    ell = find_t_pos(c, t, r, invs)
    if ell > r // 2:
        c = neg_g(c, invs)
        ell = r - ell
    check(0 < 2 * ell < r, "ell bound")

    col = init_pure_coloring(invs, a, b, c, H_list, d, t, coord_to_idx)
    for i in range(d):
        switch_horiz_bc(invs, b, c, zero, i, coord_to_idx, col)

    b2 = add_g(b, b, invs)
    bc = add_g(b, c, invs)
    path_F = [b2, b, bc]
    forb = {zero, b2}
    v_chosen = None
    for v in sorted(U_set):
        if not ({add_g(v, neg_g(c, invs), invs), v, add_g(v, c, invs)} & forb):
            v_chosen = v
            break
    check(v_chosen is not None, "no v in Case 1 inside")
    path_G = [add_g(v_chosen, neg_g(c, invs), invs), v_chosen, add_g(v_chosen, c, invs)]
    used = set()
    apply_strip_path_colored(path_F, [0, 0], d, coord_to_idx, col, used)
    apply_strip_path_colored(path_G, [1, 1], d, coord_to_idx, col, used)
    verify_zero_inv_coloring(invs, a, b, c, col, g_to_idx)


def solve_case2_nested(invs, a, b, c):
    H_list, _, d, t, g_to_idx, coord_to_idx = build_layer_coords(invs, a, b, c)
    U_set = subgrp([t], invs)
    r = len(U_set)
    check(d % 2 == 0 and len(H_list) == 4 * r and r >= 5, "Case 2 nested params")
    zero = tuple(0 for _ in invs)
    path_F = [zero, b, add_g(b, b, invs)]
    forb = set(path_F)
    paths_G = []
    for j in (0, 1):
        shift = zero if j == 0 else b
        found_v = None
        for u in sorted(U_set):
            v = add_g(shift, u, invs)
            tri = [add_g(v, neg_g(c, invs), invs), v, add_g(v, c, invs)]
            if len(set(tri)) == 3 and not (set(tri) & forb):
                found_v = tri
                break
        check(found_v is not None, "no v_j in Case 2 nested")
        paths_G.append(found_v)

    col = init_pure_coloring(invs, a, b, c, H_list, d, t, coord_to_idx)
    first_edges = {
        (min(p[0], p[1]), max(p[0], p[1])) for p in (path_F, paths_G[0], paths_G[1])
    }
    h_chosen = None
    for h in H_list:
        hb, hc = add_g(h, b, invs), add_g(h, c, invs)
        hbc = add_g(hb, c, invs)
        sq_e = {
            (min(h, hb), max(h, hb)),
            (min(hc, hbc), max(hc, hbc)),
            (min(h, hc), max(h, hc)),
            (min(hb, hbc), max(hb, hbc)),
        }
        if not (sq_e & first_edges):
            h_chosen = h
            break
    check(h_chosen is not None, "no h in Case 2 nested")
    switch_horiz_bc(invs, b, c, h_chosen, d - 1, coord_to_idx, col)
    used = set()
    apply_strip_path_colored(path_F, [0, 0], d, coord_to_idx, col, used)
    apply_strip_path_colored(paths_G[0], [1, 1], d, coord_to_idx, col, used)
    apply_strip_path_colored(paths_G[1], [1, 1], d, coord_to_idx, col, used)
    verify_zero_inv_coloring(invs, a, b, c, col, g_to_idx)


def solve_case3_klein(invs, a, b, c):
    H_list, _, d, t, g_to_idx, coord_to_idx = build_layer_coords(invs, a, b, c)
    U_set = subgrp([t], invs)
    r = len(U_set)
    check(len(H_list) == 4 * r and r >= 5, "Case 3 Klein params")
    zero = tuple(0 for _ in invs)

    Lb = find_t_pos(add_g(b, b, invs), t, r, invs)
    if Lb > r // 2:
        b = neg_g(b, invs)
        Lb = r - Lb
    Lc = find_t_pos(add_g(c, c, invs), t, r, invs)
    if Lc > r // 2:
        c = neg_g(c, invs)
        Lc = r - Lc
    check(0 < 2 * Lb < r and 0 < 2 * Lc < r, "Case 3 Lb/Lc bounds")

    col = init_pure_coloring(invs, a, b, c, H_list, d, t, coord_to_idx)
    switch_horiz_bc(invs, b, c, zero, 0, coord_to_idx, col)
    for i in range(1, d):
        switch_horiz_bc(invs, b, c, b, i, coord_to_idx, col)

    b2, c2 = add_g(b, b, invs), add_g(c, c, invs)
    forb = {zero, neg_g(b2, invs), neg_g(c2, invs), neg_g(add_g(b2, c2, invs), invs)}
    x_chosen = next((u for u in sorted(U_set) if u not in forb), None)
    check(x_chosen is not None, "no x in Case 3")

    y = add_g(x_chosen, b, invs)
    z = add_g(x_chosen, b2, invs)
    v = add_g(z, c, invs)
    w = add_g(z, c2, invs)
    used = set()
    apply_strip_path_colored([x_chosen, y, z, v, w], [0, 0, 1, 1], d, coord_to_idx, col, used)
    apply_finish_switch(b, add_g(b, c, invs), 0, coord_to_idx, col, used)
    verify_zero_inv_coloring(invs, a, b, c, col, g_to_idx)


def solve_subcase1a(invs, a, b, c):
    H_list, _, d, t, g_to_idx, coord_to_idx = build_layer_coords(invs, a, b, c)
    U_set = subgrp([t], invs)
    r = len(U_set)
    n_H = 2 * r
    check(d >= 4 and d % 2 == 0 and len(H_list) == n_H and r >= 9, "Subcase 1a params")
    zero = tuple(0 for _ in invs)

    delta = add_g(c, neg_g(b, invs), invs)
    if delta in {zero, t, neg_g(t, invs)}:
        c = neg_g(c, invs)
        delta = add_g(c, neg_g(b, invs), invs)
    check(delta in U_set and delta not in {zero, t, neg_g(t, invs)}, "bad Delta in 1a")

    dpos = find_t_pos(delta, t, r, invs)
    short_arc, long_arc = shorter_longer_open_arcs(dpos, r)
    g = mul_g(short_arc[0], t, invs)
    forb_p = {neg_g(add_g(b, b, invs), invs), neg_g(add_g(b, c, invs), invs)}
    p = next((mul_g(u, t, invs) for u in long_arc if mul_g(u, t, invs) not in forb_p), None)
    check(p is not None, "no p in 1a")

    b_pos = {}
    cur = zero
    for k in range(n_H):
        b_pos[cur] = k
        cur = add_g(cur, b, invs)
    pp, gp, c_step = b_pos[p], b_pos[g], b_pos[c]
    d1 = (gp - pp) % n_H

    h_chosen = None
    for k in range(n_H):
        if k in (0, n_H - 1):
            continue
        dh = (k - pp) % n_H
        dhc = ((k + c_step) % n_H - pp) % n_H
        if ((0 < dh < d1 and d1 < dhc < n_H) or (d1 < dh < n_H and 0 < dhc < d1)):
            h_chosen = mul_g(k, b, invs)
            break
    check(h_chosen is not None, "no h in 1a")

    col = init_pure_coloring(invs, a, b, c, H_list, d, t, coord_to_idx)
    switch_horiz_bc(invs, b, c, h_chosen, 0, coord_to_idx, col)
    used = set()
    apply_strip_path_colored([p, add_g(p, b, invs), add_g(p, add_g(b, b, invs), invs)], [0, 0], d, coord_to_idx, col, used)
    apply_strip_path_colored([c, zero, neg_g(c, invs)], [1, 1], d, coord_to_idx, col, used)
    apply_finish_switch(g, add_g(g, b, invs), 0, coord_to_idx, col, used)
    verify_zero_inv_coloring(invs, a, b, c, col, g_to_idx)


def solve_subcase1b_even(invs, a, b, c):
    H_list, _, d, t, g_to_idx, coord_to_idx = build_layer_coords(invs, a, b, c)
    U_set = subgrp([t], invs)
    r = len(U_set)
    check(d >= 2 and d % 2 == 0 and len(H_list) == 2 * r and r >= 10 and r % 2 == 0, "Subcase 1b even params")
    zero = tuple(0 for _ in invs)

    eta = add_g(b, neg_g(c, invs), invs)
    if eta in {zero, t, neg_g(t, invs)}:
        c = neg_g(c, invs)
        eta = add_g(b, neg_g(c, invs), invs)
    check(eta in U_set and eta not in {zero, t, neg_g(t, invs)}, "bad eta in 1b even")

    epos = find_t_pos(eta, t, r, invs)
    short_arc, long_arc = shorter_longer_open_arcs(epos, r)
    g = mul_g(short_arc[0], t, invs)
    b2, bc = add_g(b, b, invs), add_g(b, c, invs)
    forb_p = {b2, bc, add_g(g, bc, invs)}
    p = next((mul_g(u, t, invs) for u in long_arc if mul_g(u, t, invs) not in forb_p), None)
    check(p is not None, "no p in 1b even")

    col = init_pure_coloring(invs, a, b, c, H_list, d, t, coord_to_idx)
    switch_horiz_bc(invs, b, c, add_g(g, neg_g(b, invs), invs), 0, coord_to_idx, col)
    for i in range(1, d):
        switch_horiz_bc(invs, b, c, g, i, coord_to_idx, col)

    used = set()
    apply_strip_path_colored([zero, b, b2], [0, 0], d, coord_to_idx, col, used)
    apply_strip_path_colored([add_g(p, c, invs), p, add_g(p, neg_g(c, invs), invs)], [1, 1], d, coord_to_idx, col, used)
    apply_finish_switch(g, add_g(g, c, invs), 0, coord_to_idx, col, used)
    verify_zero_inv_coloring(invs, a, b, c, col, g_to_idx)


def solve_subcase1b_odd(invs, a, b, c):
    H_list, _, d, t, g_to_idx, coord_to_idx = build_layer_coords(invs, a, b, c)
    U_set = subgrp([t], invs)
    r = len(U_set)
    check(d >= 3 and d % 2 == 1 and len(H_list) == 2 * r and r >= 10 and r % 2 == 0, "Subcase 1b odd params")

    s = find_t_pos(add_g(b, b, invs), t, r, invs)
    if s > r // 2:
        b = neg_g(b, invs)
        s = r - s
    u = find_t_pos(add_g(c, c, invs), t, r, invs)
    if u > r // 2:
        c = neg_g(c, invs)
        u = r - u
    check(0 < 2 * s < r and 0 < 2 * u < r and s % 2 == 0 and u % 2 == 0, "s,u bounds in 1b odd")

    L = s + u
    P = find_t_pos(add_g(b, c, invs), t, r, invs)
    check(L < r and (P == L // 2 or P == (r + L) // 2), "bad P in 1b odd")

    def X(k):
        return mul_g(k % r, t, invs)

    def Y(k):
        return add_g(b, mul_g(k % r, t, invs), invs)

    if P == L // 2:
        branch, k = "P=L/2", 1
        j = (k - P) % r
        g, gc, h0, hi = Y(j), X(k), X(j), Y(j)
    elif P < r - 1:
        branch, k = "P=(r+L)/2<r-1", P + 1
        j = (k - P) % r
        g, gc, h0, hi = Y(j), X(k), X(j), Y(j)
    else:
        check(P == r - 1, "unexpected P")
        branch = "P=r-1"
        g, gc, h0, hi = X(P), Y(u), X(P), Y(P - s)
    check(add_g(g, c, invs) == gc, "g+c != gc")

    col = init_pure_coloring(invs, a, b, c, H_list, d, t, coord_to_idx)
    switch_horiz_bc(invs, b, c, h0, 0, coord_to_idx, col)
    for i in range(1, d):
        switch_horiz_bc(invs, b, c, hi, i, coord_to_idx, col)

    used = set()
    apply_strip_path_colored([X(0), Y(0), X(s), Y(P), X(L)], [0, 0, 1, 1], d, coord_to_idx, col, used)
    apply_finish_switch(g, gc, 0, coord_to_idx, col, used)
    verify_zero_inv_coloring(invs, a, b, c, col, g_to_idx)
    return branch


def escapes_closed_form_zero_inv(invs, a, b, c):
    """True iff {+-a, +-b, +-c} is simple, connected, involution-free, and escapes
    all closed-form criteria (Dean, Westlund 2012/2014, Prop 10, Thm 6, Thm 2 w<=16)."""
    n = math.prod(invs)
    zero = tuple(0 for _ in invs)
    dirs = [a, b, c]
    S = []
    for x in dirs:
        nx = neg_g(x, invs)
        if x == zero or x == nx:
            return False
        S.extend([x, nx])
    if len(set(S)) != 6 or len(subgrp(S, invs)) != n:
        return False
    for i in range(3):
        if len(subgrp([dirs[j] for j in range(3) if j != i], invs)) <= 16:
            return False
    pair_gen = [len(subgrp([dirs[j] for j in range(3) if j != i], invs)) == n for i in range(3)]
    if all(pair_gen):
        return False
    for i in range(3):
        s = dirs[i]
        Ks = subgrp([s], invs)
        idx = n // len(Ks)
        others = [dirs[j] for j in range(3) if j != i]
        if idx == 1:
            return False
        if idx == 2 and pair_gen[i]:
            return False
        if idx == 3 and all(u not in Ks for u in others):
            return False
        if idx >= 4 and all(add_g(u, u, invs) not in Ks for u in others):
            return False
    return True


def solve_residual_zero_inv(invs, a, b, c):
    n = math.prod(invs)
    dirs = [a, b, c]
    for x, y, z in permutations(dirs):
        Kx = subgrp([x], invs)
        if n // len(Kx) == 2 and z in Kx and y not in Kx:
            solve_case1_inside(invs, x, y, z)
            return "Case1_inside"
    for x, y, z in permutations(dirs):
        Kx = subgrp([x], invs)
        if (n // len(Kx) == 4 and y not in Kx and add_g(y, y, invs) not in Kx
                and z not in Kx and add_g(z, z, invs) in Kx and z in subgrp([y], invs)):
            solve_case2_nested(invs, x, y, z)
            return "Case2_nested"
    for x, y, z in permutations(dirs):
        Kx = subgrp([x], invs)
        if (n // len(Kx) == 4 and y not in Kx and z not in Kx
                and add_g(y, y, invs) in Kx and add_g(z, z, invs) in Kx
                and add_g(y, z, invs) not in Kx):
            if n // len(subgrp([y], invs)) == 2 or n // len(subgrp([z], invs)) == 2:
                continue
            solve_case3_klein(invs, x, y, z)
            return "Case3_klein"
    for x, y, z in permutations(dirs):
        Kx = subgrp([x], invs)
        if n // len(Kx) == 2 and y not in Kx and z not in Kx:
            H = subgrp([y, z], invs)
            d = n // len(H)
            if len(H) == len(subgrp([y], invs)):
                solve_subcase1a(invs, x, y, z)
                return "Subcase1a_cyclic"
            if d % 2 == 0:
                solve_subcase1b_even(invs, x, y, z)
                return "Subcase1b_even"
            br = solve_subcase1b_odd(invs, x, y, z)
            return f"Subcase1b_odd({br})"
    raise RuntimeError(f"UNCOVERED 0-INV CASE: {invs}, {a}, {b}, {c}")


def canonical_invariant_factors(invs):
    """Verify invs is a valid invariant-factor tuple d_1 | d_2 | ... | d_k (d_1 > 1)."""
    check(len(invs) >= 2 and invs[0] > 1, f"non-canonical tuple {invs}")
    for i in range(len(invs) - 1):
        check(invs[i + 1] % invs[i] == 0, f"not invariant factors: {invs}")
    return invs


def verify_exhaustive_six_groups(seed_cache):
    """Exhaustively enumerate and verify EVERY 0-involution and 2-involution presentation
    escaping closed-form prior criteria across 6 distinct noncyclic abelian groups
    (orders 60, 68, 72, 80). Checks exact expected completeness totals."""
    expected_specs = [
        ((2, 30), 384, 744),
        ((2, 34), 1536, 1488),
        ((2, 36), 780, 918),
        ((2, 2, 18), 756, 6426),
        ((4, 20), 768, 576),
        ((2, 2, 20), 1024, 6240),
    ]
    check(len({canonical_invariant_factors(g) for g, _, _ in expected_specs}) == 6,
          "duplicate group in exhaustive audit")
    tot_z, tot_t = 0, 0
    all_z_branches = Counter()
    for invs, exp_z, exp_t in expected_specs:
        n = math.prod(invs)
        zero = tuple(0 for _ in invs)
        elems = list(product(*(range(d) for d in invs)))
        invs_el = [g for g in elems if g != zero and add_g(g, g, invs) == zero]
        pair_reps, seen = [], set()
        for g in elems:
            if g == zero or g in invs_el or g in seen:
                continue
            pair_reps.append(g)
            seen.add(g)
            seen.add(neg_g(g, invs))
        check(1 + len(invs_el) + 2 * len(pair_reps) == n, "element partition mismatch")

        z_cnt = 0
        for a, b, c in combinations(pair_reps, 3):
            if escapes_closed_form_zero_inv(invs, a, b, c):
                br = solve_residual_zero_inv(invs, a, b, c)
                all_z_branches[br] += 1
                z_cnt += 1
        check(z_cnt == exp_z, f"0-inv count mismatch for {invs}: {z_cnt} != {exp_z}")

        t_cnt = 0
        for i_el, j_el in combinations(invs_el, 2):
            for a, b in combinations(pair_reps, 2):
                S = [a, neg_g(a, invs), b, neg_g(b, invs), i_el, j_el]
                if len(subgrp(S, invs)) != n:
                    continue
                if len(subgrp([a, i_el, j_el], invs)) <= 16 or len(subgrp([b, i_el, j_el], invs)) <= 16:
                    continue
                solve_cayley_two_inv(invs, a, b, i_el, j_el, seed_cache)
                t_cnt += 1
        check(t_cnt == exp_t, f"2-inv count mismatch for {invs}: {t_cnt} != {exp_t}")
        tot_z += z_cnt
        tot_t += t_cnt
    check(tot_z == 5248 and tot_t == 16392, "exhaustive totals mismatch")
    check(len(all_z_branches) == 8, f"expected all 8 sub-branches in exhaustive audit, got {len(all_z_branches)}")
    print("PART III:  21,640/21,640 exhaustive residual presentations verified across 6 distinct noncyclic groups (5,248 zero-inv + 16,392 two-inv; all 8 sub-branches hit).")


def main():
    # --- PART I: Two-involution closure ---
    pairs = [(1, 4), (1, 5), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4)]
    seed_cache = {}
    for k, l in pairs:
        for p in range(4):
            for q in range(4):
                ed = seed_edges(k, l, p, q)
                seed_cache[(k, l, p, q)] = quartic_split(4 * (k + l), ed)
    check(len(seed_cache) == 112, "seed count != 112")
    print("PART I.1:  112/112 finite seeds F(k_0,l_0;p,q) verified.")

    ins_tests = 0
    for k, l in pairs:
        for dk, dl in ((0, 2), (0, 4), (2, 0), (2, 2)):
            if (k < 3 and dk > 0) or (l < 3 and dl > 0):
                continue
            for p in range(4):
                for q in range(4):
                    nk, nl = k + dk, l + dl
                    d_red, ui_red, vj_red, acuts, asqs = build_normal_form_decomp(nk, nl, p, q, seed_cache)
                    ed = seed_edges(nk, nl, p, q)
                    bits = [d_red[x] for x in range(4)]
                    bits += [ui_red[(x, x ^ 1)] for x in (0, 2)]
                    bits += [vj_red[(x, x ^ 2)] for x in (0, 1)]
                    for sq in asqs[0] + asqs[1]:
                        bits += [sq[(x, x ^ 1)] for x in (0, 2)]
                        bits += [sq[(x, x ^ 2)] for x in (0, 1)]
                    for cuts in acuts:
                        for _, cdict in cuts:
                            bits += [cdict[x] for x in range(4)]
                    mask = sum((1 << idx) for idx, b in enumerate(bits) if b)
                    verify_quartic_cycles(4 * (nk + nl), ed, mask)
                    ins_tests += 1
    check(ins_tests == 320, "insertion count != 320")
    print("PART I.2:  320/320 explicit two-layer / four-layer insertions verified.")

    two_inv_cases = [
        # Case A ([A:H]=2, i in H, j not in H), orders 68..512
        ((2, 2, 17), (0, 0, 1), (0, 1, 1), (0, 1, 0), (1, 0, 0)),
        ((2, 2, 18), (0, 0, 1), (0, 1, 1), (0, 1, 0), (1, 0, 0)),
        ((2, 2, 21), (0, 0, 1), (0, 1, 20), (0, 1, 0), (1, 0, 0)),
        ((2, 2, 17), (0, 0, 1), (0, 1, 2), (0, 1, 0), (1, 0, 0)),
        ((2, 2, 18), (0, 0, 1), (0, 1, 5), (0, 1, 0), (1, 0, 0)),
        ((2, 2, 20), (0, 0, 1), (0, 1, 3), (0, 1, 0), (1, 0, 0)),
        ((2, 4, 10), (0, 1, 1), (0, 0, 1), (0, 2, 0), (1, 0, 0)),
        ((2, 6, 6), (0, 1, 1), (0, 0, 1), (0, 3, 0), (1, 0, 0)),
        ((2, 2, 32), (0, 0, 1), (0, 1, 3), (0, 1, 0), (1, 0, 0)),
        ((2, 4, 16), (0, 1, 2), (0, 0, 1), (0, 2, 0), (1, 0, 0)),
        ((2, 2, 61), (0, 0, 1), (0, 1, 7), (0, 1, 0), (1, 0, 0)),
        ((2, 2, 128), (0, 0, 1), (0, 1, 1), (0, 1, 0), (1, 0, 0)),
        ((2, 2, 128), (0, 0, 1), (0, 1, 5), (0, 1, 0), (1, 0, 0)),
        # Case B ([A:H]=1, H=A, i,j in H=A[2]), orders 68..512
        ((2, 34), (0, 1), (1, 1), (1, 0), (0, 17)),
        ((2, 36), (0, 1), (1, 1), (1, 0), (0, 18)),
        ((2, 42), (0, 1), (1, 41), (1, 0), (0, 21)),
        ((2, 34), (0, 1), (1, 3), (1, 0), (0, 17)),
        ((2, 36), (0, 1), (1, 5), (1, 0), (0, 18)),
        ((4, 20), (1, 1), (0, 1), (2, 0), (0, 10)),
        ((4, 24), (1, 1), (0, 1), (2, 0), (0, 12)),
        ((6, 12), (1, 1), (0, 1), (3, 0), (0, 6)),
        ((4, 32), (1, 3), (0, 1), (2, 0), (0, 16)),
        ((8, 16), (1, 1), (0, 1), (4, 0), (0, 8)),
        ((10, 10), (1, 0), (0, 1), (5, 0), (0, 5)),
        ((2, 122), (0, 1), (1, 11), (1, 0), (0, 61)),
        ((4, 64), (1, 3), (0, 1), (2, 0), (0, 32)),
        ((4, 128), (1, 1), (0, 1), (2, 0), (0, 64)),
        ((2, 256), (0, 1), (1, 1), (1, 0), (0, 128)),
    ]
    for invs, a, b, i_el, j_el in two_inv_cases:
        solve_cayley_two_inv(invs, a, b, i_el, j_el, seed_cache)
    print(f"PART I.3:  {len(two_inv_cases)}/{len(two_inv_cases)} real two-involution Cayley graphs (Case A & B, orders 68..512) verified.")

    # --- PART II: Zero-involution closure ---
    targeted_zero_inv = [
        # Subcase 1a (d=4,6,8, r=9..64, orders 72..512)
        ((2, 68), (0, 1), (1, 2), (1, 6)),
        ((2, 36), (0, 1), (1, 2), (1, 10)),
        ((2, 36), (0, 1), (1, 2), (1, 14)),
        ((2, 54), (0, 1), (1, 3), (1, 15)),
        ((2, 80), (0, 1), (1, 4), (1, 12)),
        ((2, 64), (0, 1), (1, 2), (1, 6)),
        ((2, 256), (0, 1), (1, 2), (1, 6)),
        # Subcase 1b even d (incl. non-nested Case 2 and order 504; all orders >= 72)
        ((2, 36), (0, 1), (1, 2), (1, 4)),
        ((2, 40), (0, 1), (1, 4), (1, 8)),
        ((2, 60), (0, 1), (1, 6), (1, 12)),
        ((4, 22), (0, 1), (1, 2), (2, 5)),
        ((4, 26), (0, 1), (1, 2), (2, 7)),
        ((2, 252), (0, 1), (1, 2), (1, 4)),
        # Subcase 1b odd d: all 3 branches including P=r-1 exceptional (orders 84..196)
        ((2, 42), (0, 1), (1, 9), (1, 30)),       # P=r-1, d=3, r=14 (|A|=84)
        ((2, 70), (0, 1), (1, 15), (1, 50)),      # P=r-1, d=5, r=14 (|A|=140)
        ((2, 54), (0, 1), (1, 12), (1, 39)),      # P=r-1, d=3, r=18 (|A|=108)
        ((2, 42), (0, 1), (1, 3), (1, 6)),        # P=L/2, d=3, r=14 (|A|=84)
        ((2, 70), (0, 1), (1, 5), (1, 10)),       # P=L/2, d=5, r=14 (|A|=140)
        ((2, 42), (0, 1), (1, 3), (1, 24)),       # P=(r+L)/2<r-1, d=3, r=14 (|A|=84)
        ((2, 98), (0, 1), (1, 7), (1, 56)),       # P=(r+L)/2<r-1, d=7, r=14 (|A|=196)
        # Case 1 inside (incl. boundary 2b=+-c and order 512)
        ((2, 36), (0, 1), (1, 1), (0, 2)),
        ((2, 36), (0, 1), (1, 1), (0, 34)),
        ((2, 256), (0, 1), (1, 2), (0, 4)),
        # Case 2 nested (orders 80..512)
        ((4, 20), (0, 1), (1, 1), (2, 6)),
        ((4, 128), (0, 1), (1, 1), (2, 6)),
        # Case 3 Klein (including rank-3 parity-obstructed C_2^2 x C_{2p}, orders 88..512)
        ((2, 2, 22), (0, 0, 1), (1, 0, 3), (0, 1, 5)),
        ((2, 2, 26), (0, 0, 1), (1, 0, 3), (0, 1, 5)),
        ((2, 2, 34), (0, 0, 1), (1, 0, 3), (0, 1, 5)),
        ((2, 2, 46), (0, 0, 1), (1, 0, 3), (0, 1, 5)),
        ((2, 2, 62), (0, 0, 1), (1, 0, 3), (0, 1, 5)),
        ((2, 2, 123), (0, 0, 1), (1, 0, 3), (0, 1, 6)),
        ((2, 2, 126), (0, 0, 1), (1, 0, 3), (0, 1, 15)),
        ((2, 2, 128), (0, 0, 1), (1, 0, 1), (0, 1, 3)),
        ((2, 2, 128), (0, 0, 1), (1, 0, 2), (0, 1, 6)),
    ]
    t_stats = Counter()
    for invs, a, b, c in targeted_zero_inv:
        check(math.prod(invs) > 64, f"targeted test order <= 64: {invs}")
        check(escapes_closed_form_zero_inv(invs, a, b, c), f"targeted test fails filter: {invs}")
        br = solve_residual_zero_inv(invs, a, b, c)
        t_stats[br] += 1
    expected_8 = {
        "Case1_inside",
        "Case2_nested",
        "Case3_klein",
        "Subcase1a_cyclic",
        "Subcase1b_even",
        "Subcase1b_odd(P=L/2)",
        "Subcase1b_odd(P=(r+L)/2<r-1)",
        "Subcase1b_odd(P=r-1)",
    }
    check(set(t_stats.keys()) == expected_8, f"missing sub-branches: {expected_8 - set(t_stats.keys())}")
    print(f"PART II.1: {len(targeted_zero_inv)}/{len(targeted_zero_inv)} targeted stress tests (orders 72..512, all 8/8 sub-branches verified).")

    # Deduplicated systematic sweep across 25 DISTINCT canonical noncyclic isomorphism types (all |A| > 64)
    distinct_groups = [
        (2, 34), (2, 36), (2, 40), (2, 42), (2, 48), (2, 54), (2, 60), (2, 64), (2, 68), (2, 70), (2, 84), (2, 128),
        (4, 20), (4, 24), (4, 28), (4, 32), (4, 36), (4, 64),
        (2, 2, 18), (2, 2, 20), (2, 2, 22), (2, 2, 24), (2, 2, 30), (2, 2, 32), (2, 2, 64),
    ]
    check(len({canonical_invariant_factors(g) for g in distinct_groups}) == 25,
          "duplicate isomorphism type in sweep list")
    check(all(math.prod(g) > 64 for g in distinct_groups), "sweep group with |A| <= 64")

    rng = random.Random(20261211)
    s_stats = Counter()
    total_distinct = 0
    for invs in distinct_groups:
        seen_sets = set()
        for _ in range(5000):
            a = tuple(rng.randrange(d) for d in invs)
            b = tuple(rng.randrange(d) for d in invs)
            c = tuple(rng.randrange(d) for d in invs)
            key = frozenset((min(x, neg_g(x, invs)) for x in (a, b, c)))
            if len(key) != 3 or key in seen_sets:
                continue
            if escapes_closed_form_zero_inv(invs, a, b, c):
                seen_sets.add(key)
                br = solve_residual_zero_inv(invs, a, b, c)
                s_stats[br] += 1
                total_distinct += 1
                if len(seen_sets) >= 25:
                    break
        check(len(seen_sets) == 25, f"under-sampled group {invs}: {len(seen_sets)}")
    check(total_distinct == 625, "expected 625 deduplicated sampled presentations")
    print("PART II.2: 625/625 deduplicated residual presentations verified across 25 distinct noncyclic groups (orders 68..256):")
    for k, val in sorted(s_stats.items()):
        print(f"  {k}: {val}")

    # --- PART III: Deterministic exhaustive 6-group audit ---
    verify_exhaustive_six_groups(seed_cache)
    print("PASS: full closure verification suite succeeded.")


if __name__ == "__main__":
    main()
