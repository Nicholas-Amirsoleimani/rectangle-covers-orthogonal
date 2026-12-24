"""Theorem 1.1: builds the regions P_0, P_1, ... of Section 3 from the description in the paper and compares them with the proof.
usage: check_growth.py [largest m]     (default 4: about a second; P_4 has 5760 rectangles and is not painted)"""
import bisect
import sys
from fractions import Fraction
from regions import paint, transpose, pieces, prune, is_connected, corner_contacts, is_antirectangle


class Plan:
    """X = the sides from left to right, ('l', i) or ('r', i);  T = the events from top to bottom, ('s', i) or ('e', i)"""
    def __init__(self, X, T, nodes, open_):
        self.X, self.T, self.nodes, self.open = X, T, nodes, open_
        self.x = {u: i for i, u in enumerate(X)}
        self.t = {u: i for i, u in enumerate(T)}
        self.names = [i for side, i in X if side == 'l']
        self.node_set = set(nodes)

    def rects(self):
        return [(self.x['l', i], self.x['r', i], self.t['s', i], self.t['e', i]) for i in self.names]

    def states(self):
        """the runs after every event, as lists of pairs (place of the left side, place of the right side)"""
        place = {i: (self.x['l', i], self.x['r', i]) for i in self.names}
        active = []                                          # sorted intervals of the active rectangles
        for kind, i in self.T:
            if kind == 's':
                bisect.insort(active, place[i])
            else:
                del active[bisect.bisect_left(active, place[i])]
            out, start, end = [], None, -1
            for a, b in active:
                if a < end:
                    if b > end: end = b
                else:
                    if start is not None: out.append((start, end))
                    start, end = a, b
            if start is not None: out.append((start, end))
            yield out


P0 = Plan([('l', 'v'), ('l', 'w'), ('r', 'v'), ('r', 'w')], [('s', 'v'), ('s', 'w'), ('e', 'v'), ('e', 'w')], ['v'], ['w'])


def step(P):
    A, N = len(P.open), len(P.nodes)
    copy = lambda K, symbols: [(kind, (K, i)) for kind, i in symbols]
    windows = [(P.x['l', w], P.x['r', w]) for w in P.open]
    assert all(q < p for (_, q), (p, _) in zip(windows, windows[1:]))
    cuts = [-1] + [q for _, q in windows], [p for p, _ in windows] + [len(P.X)]
    Y = [P.X[q + 1:p] for q, p in zip(*cuts)]
    X = []
    for j in range(A + 1):
        for v in P.nodes:
            X += copy(('C', v), Y[j])
        if j < A:
            Z = P.X[windows[j][0]:windows[j][1] + 1]
            for side, i in P.X:
                here = [(side, (('B', j), i))]
                X += copy(('C', i), Z[:1]) + here + copy(('C', i), Z[1:]) if side == 'r' and i in P.node_set else here
    T, late, nodes, is_open = [], [], [], set(P.open)
    for kind, i in P.T:
        T += [(kind, (('B', j), i)) for j in range(A)]
        if kind == 's' and i in P.node_set:
            for u in copy(('C', i), P.T):
                (late if u[0] == 'e' and u[1][1] in is_open else T).append(u)
    nodes = [(K, v) for K in [('B', j) for j in range(A)] + [('C', v) for v in P.nodes] for v in P.nodes]
    X_pos = {u: k for k, u in enumerate(X)}
    open_ = sorted(((('C', v), w) for v in P.nodes for w in P.open), key=lambda i: X_pos['l', i])
    return Plan(X, T + late, nodes, open_)


def check(P):
    """the conditions (H1) to (H4); returns the set D(P)"""
    k, A = len(P.names), len(P.open)
    assert not set(P.nodes) & set(P.open)
    last = -1
    for w in P.open:                                                              # (H1)
        p, q = P.x['l', w], P.x['r', w]
        assert last < p and all(side == 'r' for side, _ in P.X[p + 1:q])
        last = q
    assert set(P.T[2 * k - A:]) == {('e', w) for w in P.open}                       # (H2)
    right = {P.x['r', v]: v for v in P.nodes}                                     # the places of the right sides of the nodes
    D, left = set(), {}
    for (kind, i), row in zip(P.T, P.states()):
        D.update(row)
        for a, b in row:
            if b in right:
                assert left.setdefault(b, a) == a                                 # (H4)
        if kind == 's' and i in P.node_set:
            assert any(b == P.x['r', i] for _, b in row)                          # (H3)
    return D


if __name__ == '__main__':
    P, harmonic = P0, Fraction(0)
    for m in range(int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 5):
        if m > 0:
            P = step(P)
        harmonic += Fraction(1, m + 1)
        k, N, A = len(P.names), len(P.nodes), len(P.open)
        D = check(P)
        assert k == 2 * N and N == (m + 1) * A and k <= 2 ** 2 ** m and len(D) >= k * (1 + harmonic / 2)
        print(f'm = {m}: {k} rectangles, N = {N}, A = {A}, |D| = {len(D)}, k(1 + H/2) = {k * (1 + harmonic / 2)}, ratio {len(D) / k:.4f}')
        if m <= 3:
            R = paint(P.rects())
            rows, cols = pieces(R), pieces(transpose(R))
            assert is_connected(R) and corner_contacts(R) == 0 and len(rows) >= len(D)
            print(f'       painted: Partition/Extend gives {len(rows)} by rows, {len(cols)} by columns; connected; no corner contact')
            # one cell in every rectangle (first column, last row), no two in a common rectangle: so theta(P_m) = k_m
            assert is_antirectangle(R, [(a, d - 1) for a, b, c, d in P.rects()])
            print(f'       {k} cells, no two in a common rectangle: theta = {k}')
            print(f'       after deleting rectangles covered by narrower ones: {len(prune(rows))} by rows, {len(prune(cols))} by columns')
            n = 2 * k - 1                                                         # Section 5: the region Q_m
            Q = R | paint([(0, n, n, 2 * n + 1)]) | {(y + n, x + n + 1) for x, y in R}
            rows, cols = pieces(Q), pieces(transpose(Q))
            assert is_connected(Q) and corner_contacts(Q) == 0 and min(len(rows), len(cols)) >= len(D)
            print(f'       Q_{m}: {2 * k + 1} rectangles, {len(rows)} pieces by rows, {len(cols)} by columns')
    print('OK')
