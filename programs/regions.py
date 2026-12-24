"""Helpers shared by the programs.  A region is a set of cells (x, y): column x, row y; the rows are numbered downward.
Everything is counted from the definitions, with whole numbers only."""
from collections import defaultdict


def paint(rects):
    """the cells of a list of rectangles (a, b, c, d) = columns a..b-1, rows c..d-1"""
    return {(x, y) for a, b, c, d in rects for x in range(a, b) for y in range(c, d)}


def transpose(R):
    return {(y, x) for x, y in R}


def row_sets(R):
    rows = defaultdict(set)
    for x, y in R:
        rows[y].add(x)
    return rows


def runs(R):
    """all runs, as triples (row, first column, last column)"""
    out = []
    for y, xs in row_sets(R).items():
        s = sorted(xs)
        first = s[0]
        for u, v in zip(s, s[1:] + [None]):
            if v != u + 1:
                out.append((y, first, u))
                first = v
    return out


def pieces(R):
    """the rectangles of Partition/Extend by rows, as (first column, last column, first row, last row)"""
    rows = row_sets(R)
    out = set()
    for y, a, b in runs(R):
        need = set(range(a, b + 1))
        top = bottom = y
        while need <= rows.get(top - 1, set()):
            top -= 1
        while need <= rows.get(bottom + 1, set()):
            bottom += 1
        out.add((a, b, top, bottom))
    return out


def prune(P):
    """delete every rectangle that is covered by narrower ones (Franzblau, p. 319).  The order of the deletions does not
    matter (Lemma 6.2): a rectangle is covered by narrower rectangles of P exactly if it is covered by narrower ones that stay."""
    keep = []
    for a, b, c, d in P:
        cells = {(x, y) for x in range(a, b + 1) for y in range(c, d + 1)}
        for a2, b2, c2, d2 in P:
            if b2 - a2 < b - a:
                cells -= {(x, y) for x in range(max(a, a2), min(b, b2) + 1) for y in range(max(c, c2), min(d, d2) + 1)}
        if cells:
            keep.append((a, b, c, d))
    return keep


def is_connected(R):
    start = next(iter(R))
    seen, todo = {start}, [start]
    while todo:
        x, y = todo.pop()
        for q in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)):
            if q in R and q not in seen:
                seen.add(q)
                todo.append(q)
    return len(seen) == len(R)


def corner_contacts(R):
    """places where two cells of R touch in a corner while the two other cells at this corner are not in R"""
    return sum((x + s, y + 1) in R and (x + s, y) not in R and (x, y + 1) not in R for x, y in R for s in (1, -1))


def holes(R):
    """bounded components of the complement (cells of the complement that touch in a corner count as joined)"""
    xs, ys = [x for x, _ in R], [y for _, y in R]
    x0, x1, y0, y1 = min(xs) - 1, max(xs) + 1, min(ys) - 1, max(ys) + 1
    free = {(x, y) for x in range(x0, x1 + 1) for y in range(y0, y1 + 1)} - R
    count = -1                                      # the unbounded component is not a hole
    while free:
        todo = [free.pop()]
        count += 1
        while todo:
            x, y = todo.pop()
            for dx in (-1, 0, 1):
                for dy in (-1, 0, 1):
                    q = (x + dx, y + dy)
                    if q in free:
                        free.remove(q)
                        todo.append(q)
    return count


def box_in(R, p, q):
    """do the cells p and q lie in a common rectangle of R?  (exactly if the box they span lies in R)"""
    return all((x, y) in R for x in range(min(p[0], q[0]), max(p[0], q[0]) + 1)
               for y in range(min(p[1], q[1]), max(p[1], q[1]) + 1))


def is_antirectangle(R, cells):
    c = sorted(cells)
    return all(p in R for p in c) and not any(box_in(R, c[i], c[j]) for i in range(len(c)) for j in range(i))
