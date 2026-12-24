"""Theorem 1.2: a connected region formed by 52 rectangles for which Partition/Extend gives 157 rectangles, by rows and by columns."""
import re
from regions import paint, transpose, pieces, prune, is_connected, corner_contacts, holes, is_antirectangle

# a-b/c-d = columns a..b-1, rows c..d-1 (Table 1 of the paper)
TABLE = """
56-86/0-5 50-63/1-17 80-88/2-14 27-70/3-8 68-77/6-21 65-89/7-11 15-47/4-29 59-67/9-27 84-90/10-33 55-83/12-19 9-53/13-22 52-58/18-34 75-85/15-45
49-74/20-25 6-23/16-50 62-87/24-36 44-51/23-48 28-60/26-31 57-66/28-60 5-42/30-39 37-54/32-44 29-73/35-41 1-14/38-61 69-81/37-63 18-33/40-59 48-82/43-51
16-41/42-53 39-46/46-68 36-67/49-56 12-17/52-84 64-78/54-84 32-38/55-73 28-61/58-65 8-25/57-67 45-79/61-77 21-30/62-92 19-42/66-71 0-4/47-74 3-10/64-86
2-20/70-76 35-53/69-89 18-34/72-83 11-55/75-80 54-72/79-93 6-13/78-97 31-76/82-87 15-24/81-100 5-40/85-91 43-61/88-98 26-71/90-95 7-27/94-99 22-44/96-101
"""
RECTS = [tuple(map(int, m)) for m in re.findall(r'(\d+)-(\d+)/(\d+)-(\d+)', TABLE)]

# one cell (column, row) in each of the 52 rectangles, in the same order, no two in a common rectangle of the region
CELLS = [(56, 0), (51, 1), (80, 6), (27, 3), (68, 11), (65, 8), (15, 4), (59, 19), (84, 14), (55, 17), (11, 15), (52, 25), (75, 23), (49, 22),
         (7, 28), (62, 27), (44, 31), (28, 29), (58, 31), (5, 32), (39, 41), (32, 39), (1, 39), (69, 42), (18, 54), (48, 48), (35, 42), (41, 46),
         (47, 50), (12, 69), (64, 60), (37, 65), (28, 61), (8, 61), (45, 68), (21, 71), (19, 69), (0, 49), (3, 77), (2, 74), (38, 71), (18, 80),
         (11, 76), (54, 81), (6, 93), (31, 83), (15, 84), (5, 86), (43, 89), (26, 92), (7, 97), (22, 100)]

if __name__ == '__main__':
    R = paint(RECTS)
    print('rectangles', len(set(RECTS)), ' cells', len(R), ' columns', max(x for x, _ in R) + 1, ' rows', max(y for _, y in R) + 1)
    print('connected', is_connected(R), ' corner contacts', corner_contacts(R), ' holes', holes(R))
    P, Q = pieces(R), pieces(transpose(R))
    print('Partition/Extend by rows', len(P), ' by columns', len(Q), ' three times 52 =', 3 * 52)
    print('52 cells, no two in a common rectangle:', len(set(CELLS)) == 52 and is_antirectangle(R, CELLS))
    print('after deleting rectangles covered by narrower ones: by rows', len(prune(P)), ' by columns', len(prune(Q)))
    assert len(set(RECTS)) == 52 and is_connected(R) and corner_contacts(R) == 0 and len(P) == len(Q) == 157
    assert is_antirectangle(R, CELLS)
    assert (len(R), max(x for x, _ in R) + 1, max(y for _, y in R) + 1, holes(R)) == (7343, 90, 101, 54) and (len(prune(P)), len(prune(Q))) == (62, 60)
    print('OK')
