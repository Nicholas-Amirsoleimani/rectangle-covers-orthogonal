"""Section 6: Partition/Extend followed by the deletion of covered rectangles.  Checks, directly in the regions,
(1) Lemma 6.2 on random regions, for both rules and random orders of the deletions;
(2) Proposition 6.6 (the step) on random plans, among them plans that also have the runs that a list must not contain;
(3) the plans of Section 6 with 3, 15 and 300 rectangles: lists, hubs and leaves, and the numbers at the end of the section;
(4) the regions for both directions in the proof of Theorem 6.3.
It takes about a minute."""
import random
from check_growth import Plan
from regions import paint, transpose, pieces, prune, is_connected, corner_contacts


def private_cells(R):
    """{extended run with a private cell: its private cells (column, row)};  an extended run is (first column, last column, first row, last row)"""
    P = pieces(R)
    width, height = max(q[1] for q in P) + 1, max(q[3] for q in P) + 1
    count = [[0] * (width + 1) for _ in range(height + 1)]
    for a, b, c, d in P:                                      # number of extended runs through every cell, by summing differences
        count[c][a] += 1; count[c][b + 1] -= 1; count[d + 1][a] -= 1; count[d + 1][b + 1] += 1
    for y in range(height):
        for x in range(1, width): count[y][x] += count[y][x - 1]
    for y in range(1, height):
        for x in range(width): count[y][x] += count[y - 1][x]
    single = {y: [x for x in range(width) if count[y][x] == 1] for y in range(height)}
    out = {q: [(x, y) for y in range(q[2], q[3] + 1) for x in single[y] if q[0] <= x <= q[1]] for q in P}
    return {q: cells for q, cells in out.items() if cells}


# ------------------------------------------------------------------ plans with early and late rectangles
class TwoSided(Plan):
    def __init__(self, X, T, early, late):
        super().__init__(X, T, [], late)
        left = lambda names: sorted(names, key=lambda i: self.x['l', i])
        self.early, self.late, self.A, self.k = left(early), left(late), len(early), len(self.names)
        ends = sorted((self.x['l', i], self.x['r', i]) for i in early + late)
        assert all(q < p for (_, q), (p, _) in zip(ends, ends[1:])) and len(late) == self.A                        # (E1)
        assert set(T[:self.A]) == {('s', y) for y in early} and set(T[-self.A:]) == {('e', x) for x in late}       # (E2)

    def private(self):
        """{(a, b): private cells in middle states whose run is (a, b)}, and the number of extended runs with a private cell"""
        found, out = private_cells(paint(self.rects())), {}
        for (a, b, _, _), cells in found.items():
            cells = [c for c in cells if self.A - 1 <= c[1] <= 2 * self.k - self.A - 1]
            if cells: out.setdefault((self.X[a], self.X[b + 1]), []).extend(cells)
        return out, len(found)

    def allowed(self, a, b):                                                                                       # (L2)
        return a[1] == b[1] or not (a[1] in self.late or b[1] in self.early)


def cut(X, P, names):
    """X = the parts outside and inside of the windows of the given rectangles"""
    outside, inside, last = [], [], 0
    for i in names:
        a, b = P.x['l', i], P.x['r', i]
        outside.append(X[last:a]); inside.append(X[a:b + 1]); last = b + 1
    return outside + [X[last:]], inside


def step(P, nodes):
    """nodes = list of (c_t, rho_t, tau_t) in the order of the states tau_t"""
    A, k, ts = P.A, P.k, range(len(nodes))
    copy = lambda K, symbols: [(kind, (K, i)) for kind, i in symbols]
    V, late = cut(P.X, P, P.late)
    W, early = cut(P.X, P, P.early)
    left, right = {c: t for t, (c, _, _) in enumerate(nodes)}, {r: t for t, (_, r, _) in enumerate(nodes)}
    assert len(left) == len(right) == len(nodes) >= 1
    X = []
    for j in range(A + 1):
        for t in ts: X += copy(('C', t), V[j]) + copy(('D', t), W[j])
        for u in P.X if j < A else []:
            here = copy(('B', j), [u])
            if u in right: here = copy(('C', right[u]), late[j][:1]) + here + copy(('C', right[u]), late[j][1:])
            if u in left: here = copy(('D', left[u]), early[j][:-1]) + here + copy(('D', left[u]), early[j][-1:])
            X += here
    inserted = [(K, t) for t in ts for K in 'CD']
    T = [('s', (K, y)) for K in inserted for y in P.early]
    for number, event in enumerate(P.T):
        T += [e for j in range(A) for e in copy(('B', j), [event])]
        for K in inserted:
            if nodes[K[1]][2] == number: T += copy(K, P.T[A:2 * k - A])
    T += [('e', (K, x)) for K in inserted for x in P.late]
    return TwoSided(X, T, [(K, y) for K in inserted for y in P.early], [(K, x) for K in inserted for x in P.late])


def new_list(P, E, nodes, Q, runs):
    """the pairs (1), (2), (3) of Proposition 6.6 for the list E; every one of them is tested in the region of Q = P'"""
    copy = lambda K, u: (u[0], (K, u[1]))
    out = []
    for a, b in E:
        for j in range(P.A):
            starts = [copy(('B', j), a)] + [copy(('D', t), ('l', P.early[j])) for t, n in enumerate(nodes) if n[0] == a]
            stops = [copy(('B', j), b)] + [copy(('C', t), ('r', P.late[j])) for t, n in enumerate(nodes) if n[1] == b]
            if (a, b) in [n[:2] for n in nodes]:
                out += [(starts[1], stops[0]), (starts[0], stops[1])]                                              # (2)
            else:
                out.append([(u, v) for u in starts for v in stops if (u, v) in runs][0])                           # (1)
        out += [(copy((K, t), a), copy((K, t), b)) for K in 'CD' for t in range(len(nodes))]                       # (3)
    N = len(nodes)
    assert Q.k == (P.A + 2 * N) * P.k and Q.A == 2 * P.A * N
    assert all(q in runs for q in out) and all(Q.allowed(*q) for q in out)
    assert len(set(out)) == len(out) == (P.A + 2 * N) * len(E) + P.A * N
    return out


def random_plan(A, extra):
    """a plan with rectangles z and w that join two early and two late rectangles, and some more rectangles"""
    windows = ['y%d' % i for i in range(A)] + ['x%d' % i for i in range(A)]
    order = random.sample(windows, 2 * A)
    X = [u for i in order for u in (('l', i), ('r', i))]
    def insert(i, p, q): X[q:q] = [('r', i)]; X[p:p] = [('l', i)]
    for i, kind in (('z', 'y'), ('w', 'x')):                                 # from inside one window into another one of the same kind
        l, r = [i for i in order if i[0] == kind][:2]
        insert(i, random.randint(X.index(('l', l)) + 1, X.index(('r', l))), random.randint(X.index(('l', r)) + 1, X.index(('r', r))))
    others = ['v%d' % i for i in range(extra)]
    for i in others: insert(i, *sorted((random.randint(0, len(X)), random.randint(0, len(X)))))
    middle = [('e', i) for i in windows[:A]] + [('s', i) for i in windows[A:]]
    random.shuffle(middle)
    for i in ['z', 'w'] + others:
        p, q = sorted((random.randint(0, len(middle)), random.randint(0, len(middle))))
        middle[q:q] = [('e', i)]; middle[p:p] = [('s', i)]
    return TwoSided(X, [('s', i) for i in windows[:A]] + middle + [('e', i) for i in windows[A:]], windows[:A], windows[A:])


def long_runs(P, runs):
    """the numbers i < j for which both (p+_i, q+_j) and (p-_i, q-_j) are runs of private cells"""
    return [(i, j) for j in range(P.A) for i in range(j) if (('l', P.late[i]), ('r', P.late[j])) in runs and (('l', P.early[i]), ('r', P.early[j])) in runs]


def check_step(P, most):
    runs, _ = P.private()
    E, nodes = [q for q in runs if P.allowed(*q)], []
    for a, b in random.sample(E, len(E)):
        if len(nodes) < most and all(a != c and b != r for c, r, _ in nodes): nodes.append((a, b, random.choice(runs[a, b])[1]))
    nodes.sort(key=lambda n: n[2])
    Q = step(P, nodes)
    new, _ = Q.private()
    new_list(P, E, nodes, Q, new)
    assert corner_contacts(paint(Q.rects())) == 0
    for i, j in long_runs(P, runs):                                          # why a list must not contain these runs: C_t and D_t give the same run
        for t in range(len(nodes)):
            a, b = Q.x['l', (('D', t), P.early[i])], Q.x['r', (('C', t), P.late[j])]
            times = [s for s, row in enumerate(Q.states()) if (a, b) in row]
            change = Q.t[P.T[-P.A - 1][0], (('C', t), P.T[-P.A - 1][1])]                                           # the last event of C_t in its period
            assert min(times) < change < max(times)
    return len(long_runs(P, runs))


# ------------------------------------------------------------------ hubs and leaves
def names(text):
    return [(u[0], u[1:]) for u in text.split()]


def first_plan():
    """the first plan of Section 6, its list and its hubs with their leaves"""
    P = TwoSided(names('ly lv ry lx rv rx'), names('sy sv sx ey ev ex'), ['y'], ['x'])
    return P, [(('l', a), ('r', b)) for a, b in ('yy', 'yv', 'vx', 'xx')], {('l', 'y'): [('r', 'y'), ('r', 'v')], ('r', 'x'): [('l', 'x'), ('l', 'v')]}


def pair(hub, leaf):
    return (hub, leaf) if hub[0] == 'l' else (leaf, hub)


def check_hubs(P, E, leaves):
    every = [g for L in leaves.values() for g in L]
    assert all(L for L in leaves.values()) and len(set(every)) == len(every) and not set(every) & set(leaves)       # (S1)
    assert all(h[0] != g[0] and pair(h, g) in E for h, L in leaves.items() for g in L)                              # (S2)
    assert all(('l', y) in leaves for y in P.early) and all(('r', x) in leaves for x in P.late)                     # (S3)
    assert 3 * len(leaves) == 2 * P.k and 3 * len(every) == 4 * P.k


def next_plan(P, E, leaves, runs):
    chosen = {}
    for h, L in leaves.items():
        if len(L) > 1:                                                       # the first leaf of a left hub, the last leaf of a right hub
            state = {g: runs[pair(h, g)][0][1] for g in L}
            g = min(L, key=state.get) if h[0] == 'l' else max(L, key=state.get)
            chosen[h] = (*pair(h, g), state[g])
    hubs = sorted(chosen, key=lambda h: chosen[h][2])
    nodes = [chosen[h] for h in hubs]
    Q = step(P, nodes)
    new, number = Q.private()
    F = new_list(P, E, nodes, Q, new)
    copy = lambda K, u: (u[0], (K, u[1]))
    copies = [('B', j) for j in range(P.A)] + [(K, t) for K in 'CD' for t in range(len(nodes))]
    moved = {copy(K, h): [copy(K, g) for g in L] for K in copies for h, L in leaves.items()}
    for t, h in enumerate(hubs):
        g = nodes[t][1] if h[0] == 'l' else nodes[t][0]
        for j in range(P.A):
            moved[copy(('B', j), h)].remove(copy(('B', j), g))
            moved[copy(('D', t), ('l', P.early[j])) if h[0] == 'l' else copy(('C', t), ('r', P.late[j]))].append(copy(('B', j), g))
    return Q, F, moved, new, number, len(nodes)


def ends_uncover(P, R):
    """k cells in different rows, each with a cell below it that is not in R: they form an antirectangle"""
    cells = []
    for i in P.names:
        row = P.t['e', i] - 1
        free = [x for x in range(P.x['l', i], P.x['r', i]) if (x, row) in R and (x, row + 1) not in R]
        if not free: return False
        cells.append((free[0], row))
    return len({y for _, y in cells}) == P.k


if __name__ == '__main__':
    random.seed(1)
    # (1) the deletions
    area = lambda q: {(x, y) for x in range(q[0], q[1] + 1) for y in range(q[2], q[3] + 1)}
    shorter = 0
    for _ in range(1500):
        width, height, density = random.randint(3, 8), random.randint(3, 8), random.uniform(0.4, 0.9)
        R = {(x, y) for x in range(width) for y in range(height) if random.random() < density}
        if not R: continue
        stay = set(private_cells(R))
        for narrower in (False, True):
            left, again = list(pieces(R)), True
            shorter += len(stay) < len(left)
            while again:
                random.shuffle(left)
                again = [q for q in left if area(q) <= set().union(*(area(o) for o in left if o != q and (not narrower or o[1] - o[0] < q[1] - q[0])))][:1]
                left = [q for q in left if q not in again]
            assert set(left) == stay
    print('Lemma 6.2: 1500 random regions, both rules, random orders: the extended runs with a private cell remain; something is deleted in', shorter, 'of 3000 cases')
    # (2) the step
    P = TwoSided(names('ly1 lz ry1 ly2 rz ry2 lx1 lw rx1 lx2 rw rx2'), names('sy1 sy2 sz ez ey1 ey2 sx1 sx2 sw ew ex1 ex2'), ['y1', 'y2'], ['x1', 'x2'])
    assert check_step(P, 1) == 1
    tested = both = 0
    while both < 40:
        A = random.choice((2, 2, 3))
        both += check_step(random_plan(A, random.randint(0, 2)), random.choice((1, 2))) > 0
        tested += 1
    print(f'Proposition 6.6: {tested + 1} plans with 2 or 3 early rectangles, {both + 1} of them with both long runs')
    # (3) the plans of Section 6, and (4) both directions
    P, E, leaves = first_plan()
    runs, number = P.private()
    for m in range(3):
        if m > 0:
            P, E, leaves, runs, number, N = next_plan(P, E, leaves, runs)
            print(f'       N = {N}')
        R = paint(P.rects())
        assert all(q in runs for q in E) and number == len(E)
        check_hubs(P, set(E), leaves)
        assert is_connected(R) and corner_contacts(R) == 0 and ends_uncover(P, R)
        columns = len(private_cells(transpose(R)))
        print(f'm = {m}: k = theta = alpha = {P.k}, A = {P.A}, |E| = {len(E)}; Partition/Extend gives {len(pieces(R))}, after the deletions {number} by rows, {columns} by columns')
        if m < 2:
            assert len(prune(pieces(R))) == number
        n = 2 * P.k - 1
        Q = R | paint([(0, n, n, 2 * n + 1)]) | {(y + n, x + n + 1) for x, y in R}
        both = len(private_cells(Q)), len(private_cells(transpose(Q)))
        assert min(both) >= len(E) and is_connected(Q) and corner_contacts(Q) == 0
        print(f'       both directions: {2 * P.k + 1} rectangles, after the deletions {both[0]} by rows, {both[1]} by columns')
    N = sum(len(L) > 1 for L in leaves.values())
    print(f'       N = {N}\nm = 3: k = {(P.A + 2 * N) * P.k}, A = {2 * P.A * N}, |E| = {(P.A + 2 * N) * len(E) + P.A * N} (from the formulas)')
    print('OK')
