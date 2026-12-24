"""Theorem 7.1: the regions T_M (M copies of a block of 26 rectangles, each moved 52 rows down) and the 82M - 17 rectangles of Partition/Extend.
The proof in the paper needs M = 1, 2, 3, 4; the others are checked as well."""
import re
from collections import Counter
from regions import paint, pieces, transpose, is_connected, corner_contacts

BLOCK = """
10-23/0-7 24-27/2-27 3-13/4-13 22-29/6-19 14-31/8-15 32-36/10-17 10-17/12-29 30-34/14-31 28-35/16-21 20-23/18-35 18-29/20-25 26-33/22-63 14-19/24-49
12-25/26-33 8-11/28-53 22-27/30-37 6-13/32-45 4-21/34-41 18-25/36-55 0-3/38-43 1-5/40-57 2-7/42-47 12-15/44-61 6-17/46-51 2-9/48-91 16-21/50-75
"""
B = [tuple(map(int, m)) for m in re.findall(r'(\d+)-(\d+)/(\d+)-(\d+)', BLOCK)]
assert len(set(B)) == 26
assert (12, 52) in paint(B) and (12, 0) in paint(B)          # a common cell of B and B moved down by 52 rows

for M in range(1, 11):
    R = paint([(a, b, c + 52 * i, d + 52 * i) for i in range(M) for a, b, c, d in B])
    P, by_columns = pieces(R), len(pieces(transpose(R)))
    band = Counter(c // 52 for _, _, c, _ in P)
    print('M =', M, ' rectangles', 26 * M, ' pieces', len(P), ' tallest', max(d - c + 1 for _, _, c, d in P),
          ' first rows by band', [band[i] for i in range(M + 1)], ' pieces with rows and columns exchanged', by_columns)
    assert by_columns == 35 * M + 16
    assert len(P) == 82 * M - 17 and [band[i] for i in range(M + 1)] == [65] + [82] * (M - 1) + [0]
    assert max(d - c + 1 for _, _, c, d in P) <= 43 and is_connected(R) and corner_contacts(R) == 0
print('OK')
