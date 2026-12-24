"""Theorem 1.3: the regions S_{m,n} of Section 8 with theta = n(3m + 4) and alpha = n(2m + 4) + m, checked from the definitions.
usage: check_three_halves.py [m n]     (default: all m, n <= 5, then S_{3,6} and S_{12,22}; a few seconds)"""
import sys
from regions import is_connected, corner_contacts, holes

E1, E2 = 'pqruv', 'ABCDE'                       # A_j contains p_j and q_j, B_j contains q_j and r_j, ..., E_j contains v_j and p_j


def ring(m, j):
    """a_j, b_j, the five rectangles (x1, x2, y1, y2), both ends included, and the five cells, relative to the center"""
    a, b = 2 * j, 2 * m + 2 - 2 * j
    A = {'A': (-a, -1, -b, b - 1), 'B': (-a, a, 1, b - 1), 'C': (1, a, 1, b), 'D': (1, a - 1, -b, b), 'E': (-a, a - 1, -b, -1)}
    c = {'p': (1 - a, 1 - b), 'q': (1 - a, b - 1), 'r': (a, b - 1), 'u': (a - 1, b), 'v': (a - 1, 1 - b)}
    return a, b, A, c


def arms(m):
    s = 2 * m + 2
    return [(1, s, 0, 0), (0, 0, 1, s), (1 - s, -1, 0, 0), (0, 0, 1 - s, -1)], [(s - 1, 0), (0, s - 1), (1 - s, 0), (0, 1 - s)]


def cells(r, z=0):
    return {(x + z, y + z) for x in range(r[0], r[1] + 1) for y in range(r[2], r[3] + 1)}


def region(m, n):
    s, R = 2 * m + 2, set()
    F = set().union(*(cells(r) for r in arms(m)[0]), *(cells(r) for j in range(1, m + 1) for r in ring(m, j)[2].values()))
    for t in range(n):
        R |= {(x + t * s, y + t * s) for x, y in F}
    return R


class Boxes:
    """do two cells lie in a common rectangle in R?  (exactly if the box that they span has no cell outside R; counted with sums over boxes)"""
    def __init__(self, R):
        self.x0, self.y0 = min(x for x, _ in R), min(y for _, y in R)
        w, h = max(x for x, _ in R) - self.x0 + 1, max(y for _, y in R) - self.y0 + 1
        self.sum = [[0] * (h + 1) for _ in range(w + 1)]
        for x in range(w):
            col = 0
            for y in range(h):
                col += (x + self.x0, y + self.y0) in R
                self.sum[x + 1][y + 1] = self.sum[x][y + 1] + col

    def inside(self, p, q):
        x1, x2 = sorted((p[0] - self.x0, q[0] - self.x0))
        y1, y2 = sorted((p[1] - self.y0, q[1] - self.y0))
        S = self.sum
        return S[x2 + 1][y2 + 1] - S[x1][y2 + 1] - S[x2 + 1][y1] + S[x1][y1] == (x2 - x1 + 1) * (y2 - y1 + 1)


def check(m, n):
    s, R = 2 * m + 2, region(m, n)
    B = Boxes(R)
    rect_ok = lambda r, z: B.inside((r[0] + z, r[2] + z), (r[1] + z, r[3] + z))
    # upper bounds: a cover with n(3m + 4) rectangles; 4n arms, mn sets W and m cells that contain every cell of the region
    cover, groups, left, two = [], set(), set(), 0
    for t in range(n):
        z = t * s
        for r in arms(m)[0]:
            assert rect_ok(r, z)
            cover.append((r, z))
            groups |= cells(r, z)
        for j in range(1, m + 1):
            a, b, rects, _ = ring(m, j)
            assert all(rect_ok(r, z) for r in rects.values())
            cover += [(rects[i], z) for i in 'ACD']
            count = {}
            for r in rects.values():
                for c in cells(r, z):
                    count[c] = count.get(c, 0) + 1
            groups |= {c for c, k in count.items() if k >= 2}           # W_j: at most two cells of an antirectangle, as 2 * 3 > 5
            two += 1
    corners = {(ring(m, j)[0] + (n - 1) * s, ring(m, j)[1] + (n - 1) * s) for j in range(1, m + 1)}
    assert set().union(*(cells(r, z) for r, z in cover)) == R and len(cover) == n * (3 * m + 4)
    assert R - groups == corners and len(corners) == m
    theta, alpha = len(cover), 4 * n + 2 * two + m
    # lower bound for theta: the ends and the rings; all pairs of these cells, directly in the region
    marked = [((x + t * s, y + t * s), ('end', t, i)) for t in range(n) for i, (x, y) in enumerate(arms(m)[1])]
    marked += [((x + t * s, y + t * s), ('ring', t, j, E1.index(i))) for t in range(n) for j in range(1, m + 1) for i, (x, y) in ring(m, j)[3].items()]
    assert all(c in R for c, _ in marked) and len(marked) == n * (5 * m + 4)
    for i, (c, g) in enumerate(marked):
        for c2, g2 in marked[:i]:
            together = g[:3] == g2[:3] and g[0] == 'ring' and (g[3] - g2[3]) % 5 in (1, 4)    # neighbors in the cyclic order p, q, r, u, v
            assert B.inside(c, c2) == together
    # lower bound for alpha: the ends, q_j and v_j of every ring, and the m corners of the last center
    M = [c for c, g in marked if g[0] == 'end' or E1[g[3]] in 'qv'] + sorted(corners)
    assert len(M) == alpha == n * (2 * m + 4) + m
    assert not any(B.inside(M[i], M[k]) for i in range(len(M)) for k in range(i))
    assert is_connected(R) and corner_contacts(R) == 0 and len(R) == n * (8 * m * m + 11 * m + 6) + m
    print(f'm = {m}, n = {n}: {len(R)} cells, {holes(R)} holes, connected, no corner contact; theta = {theta}, alpha = {alpha}, ratio {theta / alpha:.4f}')


def check_gaps(m):
    """the gaps named in the proofs of Lemmas 8.1 and 8.2, for all pairs of rings of one center and of two consecutive centers"""
    s, J = 2 * m + 2, range(1, m + 1)
    a, b, c = [{j: ring(m, j)[i] for j in J} for i in (0, 1, 3)]
    P = {(x, s - x) for x in range(1, s, 2)}
    f, f2 = {j: (a[j] + 1, b[j] - 1) for j in J}, {j: (a[j] - 1, b[j] + 1) for j in J}
    g, g2 = {j: (a[j], 1 - b[j]) for j in J}, {j: (1 - a[j], b[j]) for j in J}
    neg = lambda p: (-p[0], -p[1])
    gaps = {(0, 0)} | P | set(map(neg, P)) | set(g.values()) | set(g2.values()) | {(s - 1, -1), (-1, s - 1), (1, 1 - s), (1 - s, 1)}
    assert set(f.values()) | set(f2.values()) == P and gaps == {(y, x) for x, y in gaps}
    R = region(m, 3)
    assert not any((x + t * s, y + t * s) in R for x, y in gaps for t in range(3))
    F = region(m, 1)                                                      # the number of cells, as in the text after the proof
    count = lambda u, v: sum(u * x > 0 and v * y > 0 for x, y in F)
    assert [count(1, 1), count(-1, -1), count(1, -1), count(-1, 1)] == [2 * m * (m + 1)] * 2 + [2 * m * m] * 2 and len(F) == 8 * m * m + 12 * m + 6
    assert F & {(x + s, y + s) for x, y in F} == {(a[j], b[j]) for j in J}
    in_box = lambda h, p, q: h in gaps and min(p[0], q[0]) <= h[0] <= max(p[0], q[0]) and min(p[1], q[1]) <= h[1] <= max(p[1], q[1])
    for j in J:
        cj = c[j]
        assert in_box(g2[j], cj['q'], cj['u']) and in_box(g[j], cj['r'], cj['v'])
        assert all(in_box((0, 0), cj[x], cj[y]) for x, y in ('pr', 'pu', 'qv'))
        for i in range(1, j):                                             # the table for i < j
            ci = c[i]
            assert all(in_box(neg(f[i]), ci['p'], cj[y]) for y in 'pq') and all(in_box((0, 0), ci['p'], cj[y]) for y in 'ru')
            assert all(in_box(g2[j], ci[x], cj[y]) for x in 'qru' for y in 'pq') and all(in_box(f[i], ci[x], cj[y]) for x in 'qru' for y in 'ru')
        for i in J:                                                       # ring j of the center 0, ring m + 1 - i of the center (s, s)
            d = {x: (y[0] + s, y[1] + s) for x, y in c[m + 1 - i].items()}
            assert d['p'] == (a[i] + 1, b[i] + 1) and d['q'] == (a[i] + 1, s + a[i] - 1) and d['v'] == (s + b[i] - 1, b[i] + 1)
            assert all(in_box((0, 0), cj['p'], d[y]) for y in 'pqv')
            assert all(p[0] < s < d[y][0] and p[1] < s < d[y][1] for p in cj.values() for y in 'ru')
            assert all(in_box(g2[j] if d[y][1] >= b[j] else f2[i], cj['q'], d[y]) for y in 'pqv')
            assert all(in_box(f[j] if i >= j else f2[j], cj['r'], d[y]) for y in 'pq')
            assert in_box(f2[j], cj['u'], d['q'])


if __name__ == '__main__':
    if len(sys.argv) > 2:
        check(int(sys.argv[1]), int(sys.argv[2]))
        sys.exit()
    for m in range(1, 16):
        check_gaps(m)
    print('the gaps named in the proofs: right for m <= 15')
    for m in range(1, 6):
        for n in range(1, 6):
            check(m, n)
    # the regions of the family with the fewest cells for which theta/alpha is larger than 21/17 and than 7/5
    size = lambda m, n: n * (8 * m * m + 11 * m + 6) + m
    for num, den, bound in ((21, 17, 1000), (7, 5, 30000)):
        found = min((size(m, n), m, n) for m in range(1, 100) for n in range(1, 2000) if size(m, n) <= bound
                    and den * n * (3 * m + 4) > num * (n * (2 * m + 4) + m))
        print(f'fewest cells with theta/alpha > {num}/{den}:', end=' ')
        check(*found[1:])
    print('fewest cells with theta/alpha >= 5/4:', end=' ')
    check(*min((size(m, n), m, n) for m in range(1, 100) for n in range(1, 2000) if 4 * n * (3 * m + 4) >= 5 * (n * (2 * m + 4) + m))[1:])
    print('OK')
