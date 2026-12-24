"""Section 9: the region S with 152 cells, theta = 20 and alpha = 16.  Checks (9.1), (9.2), (9.3), the set E,
the covers and the antirectangle of the proof of Proposition 9.1, and the weights in Remark 9.2.  It does not search for theta or alpha."""
from fractions import Fraction
from regions import runs, is_connected, corner_contacts, holes, is_antirectangle


def turn(p):                                    # the quarter turn phi about the center of S
    return (14 - p[1], p[0])


def box(r):                                     # r = (x1, x2, y1, y2): columns x1..x2, rows y1..y2
    return {(x, y) for x in range(r[0], r[1] + 1) for y in range(r[2], r[3] + 1)}


def turned(C, times):
    for _ in range(times):
        C = {turn(p) for p in C}
    return C


def images(C):
    return [turned(C, i) for i in range(4)]


A = [(1, 8, 2, 3), (4, 8, 2, 5), (4, 13, 4, 5), (11, 13, 2, 5), (1, 13, 2, 2)]         # A_1, ..., A_5
V = [(1, 2), (6, 3), (6, 4), (13, 5), (13, 2)]                                         # v_1, ..., v_5
TIPS = [(12, 14, 9, 11), (11, 14, 3, 3)]
IN_TIPS = [(14, 10), (14, 3)]                                                          # the cells chosen in these two tips
S = set().union(*(C for r in A + TIPS for C in images(box(r))))

# the columns of the runs in the rows 0..8, as in (9.1), and the rectangles in (9.2)
RUNS = {0: [(3, 3), (9, 11)], 1: [(2, 5), (9, 12)], 2: [(1, 13)], 3: [(0, 8), (11, 14)], 4: [(0, 2), (4, 13)], 5: [(0, 2), (4, 13)],
        6: [(2, 5), (9, 12)], 7: [(2, 5), (9, 12)], 8: [(2, 5), (9, 12)]}
THROUGH = {(14, 10): [TIPS[0]], (14, 3): [TIPS[1]], V[0]: [A[0], A[4], (1, 2, 2, 5)], V[1]: [A[0], A[1], (0, 8, 3, 3)],
           V[2]: [A[1], A[2]], V[3]: [A[2], A[3]], V[4]: [A[3], A[4]]}


def rectangles_through(R, p):
    """all rectangles in R that contain the cell p"""
    x0, y0 = p
    out = []
    for x1 in range(x0, -1, -1):
        for x2 in range(x0, 15):
            row = {y for y in range(15) if all((x, y) in R for x in range(x1, x2 + 1))}
            top = bottom = y0
            if y0 not in row: break
            while top - 1 in row: top -= 1
            while bottom + 1 in row: bottom += 1
            out += [(x1, x2, a, b) for a in range(top, y0 + 1) for b in range(y0, bottom + 1)]
    return out


inside = lambda r, q: q[0] <= r[0] and r[1] <= q[1] and q[2] <= r[2] and r[3] <= q[3]

if __name__ == '__main__':
    for y in range(15):
        print(''.join('#' if (x, y) in S else '.' for x in range(15)))
    # the runs, the number of cells, corner contacts, connectedness
    by_row = {}
    for y, a, b in sorted(runs(S)):
        by_row.setdefault(y, []).append((a, b))
    assert all(by_row[y] == RUNS[y] for y in RUNS) and {(14 - x, 14 - y) for x, y in S} == S
    assert len(S) == 152 and is_connected(S) and corner_contacts(S) == 0
    print('cells', len(S), ' holes', holes(S), ' connected, no corner contact')
    # upper bounds: the set E, three rectangles cover it, and the tips and the images of E cover S
    E = {p for p in S if sum(p in box(r) for r in A) >= 2}
    assert E == box((4, 8, 2, 5)) | box((1, 8, 2, 2)) | box((11, 13, 2, 2)) | box((11, 13, 4, 5))
    assert E <= box(A[0]) | box(A[2]) | box(A[3])
    tips = [C for r in TIPS for C in images(box(r))]
    assert len(tips) == 8 and set().union(*tips, *images(E)) == S
    # lower bounds: the 28 chosen cells and all rectangles that contain one of them
    rings = [{p for p in turned(set(V), i)} for i in range(4)]
    group = {p: ('ring', i) for i in range(4) for p in rings[i]}
    group.update({p: ('tip', q, i) for q in IN_TIPS for i in range(4) for p in turned({q}, i)})
    assert len(group) == 28 and set(group) <= S and all(sum(p in group for p in C) == 1 for C in tips)
    for p, rects in THROUGH.items():
        assert all(any(inside(r, q) for q in rects) for r in rectangles_through(S, p)) and all(box(q) <= S and p in box(q) for q in rects)
    weight = {p: Fraction(1) if g[0] == 'tip' else Fraction(1, 2) for p, g in group.items()}
    for p in group:
        for r in rectangles_through(S, p):
            found = [q for q in box(r) if q in group]
            assert {group[q] for q in found} == {group[p]} and len(found) <= 2 and sum(weight[q] for q in found) <= 1
    print('chosen cells', len(group), ' a rectangle contains one of them in a tip and no other, or at most two of one ring')
    anti = [p for p, g in group.items() if g[0] == 'tip'] + [p for i in range(4) for p in turned({V[0], V[2]}, i)]
    assert len(anti) == 16 and is_antirectangle(S, anti)
    print('theta = 8 + 4 * 3 = 20, alpha = 8 + 4 * 2 =', len(anti))
    # the fractional cover number: weight 1 for each tip, 1/2 for the images of A_1..A_5; and the weights of the chosen cells
    system = [(C, Fraction(1)) for C in tips] + [(C, Fraction(1, 2)) for r in A for C in images(box(r))]
    assert all(sum(w for C, w in system if p in C) >= 1 for p in S)
    assert sum(w for _, w in system) == sum(weight.values()) == 18
    assert Fraction(20, 18) > Fraction(16, 15) and Fraction(18, 16) > Fraction(15, 14)
    print('theta_f = 18')
    print('OK')
