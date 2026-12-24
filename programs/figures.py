"""Writes the figures of the paper (TikZ) into ../paper/figs/."""
import os
from regions import paint, pieces
from check_52 import RECTS, CELLS
from check_growth import P0, step
from check_deletion import first_plan, next_plan
from check_three_halves import arms, ring, region as nested
from check_152 import S, A, V, TIPS, IN_TIPS, box, images, turned

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'paper', 'figs')


def outline(R):
    """the boundary of a region as a TikZ path of closed polygons (to be filled with the even-odd rule)"""
    nxt = {}
    for x, y in R:                                           # edges with the region on their right side (y points down)
        if (x, y - 1) not in R: nxt.setdefault((x, y), []).append((x + 1, y))
        if (x + 1, y) not in R: nxt.setdefault((x + 1, y), []).append((x + 1, y + 1))
        if (x, y + 1) not in R: nxt.setdefault((x + 1, y + 1), []).append((x, y + 1))
        if (x - 1, y) not in R: nxt.setdefault((x, y + 1), []).append((x, y))
    path = []
    while nxt:
        start = min(nxt)
        p, poly = start, [start]
        while True:
            q = nxt[p].pop()
            if not nxt[p]: del nxt[p]
            if q == start: break
            poly.append(q)
            p = q
        n = len(poly)
        corners = [poly[i] for i in range(n) if (poly[i][0] - poly[i - 1][0]) * (poly[(i + 1) % n][1] - poly[i][1])
                   != (poly[i][1] - poly[i - 1][1]) * (poly[(i + 1) % n][0] - poly[i][0])]
        path.append(' -- '.join('(%g,%g)' % c for c in corners) + ' -- cycle')
    return '\n  '.join(path)


def rect(r, d=0.0):
    a, b, c, e = r
    return '(%g,%g) rectangle (%g,%g)' % (a + d, c + d, b - d, e - d)


def write(name, text):
    with open(os.path.join(OUT, name + '.tex'), 'w') as f:
        f.write('% written by programs/figures.py\n' + text + '\n')


# ------------------------------------------------------------------ Figure 1: the heuristic
rs = [(0, 5, 0, 3), (3, 8, 2, 5), (6, 11, 0, 3)]
R = paint(rs)
P = sorted(pieces(R), key=lambda r: (r[2], r[0]))
t = [r'\begin{tikzpicture}[x=3.6mm,y=-3.6mm]', r'\begin{scope}', r'\path[room] %s;' % outline(R)]
for x1, x2, y in ((0, 5, 2), (6, 11, 2), (3, 8, 3)):                # the horizontal chords
    t.append(r'\draw[cut] (%d,%d) -- (%d,%d);' % (x1, y, x2, y))
t += [r'\node[lab] at (5.5,6.2) {(a)};', r'\end{scope}', r'\begin{scope}[xshift=48mm]', r'\path[room] %s;' % outline(R)]
for i, (a, b, c, d) in enumerate(P):
    t.append(r'\draw[piece] %s;' % rect((a, b + 1, c, d + 1), 0.16 + 0.11 * (i % 3)))
t += [r'\node[lab] at (5.5,6.2) {(b)};', r'\end{scope}', r'\begin{scope}[xshift=96mm]', r'\path[room] %s;' % outline(R)]
for i, r in enumerate(rs):
    t.append(r'\draw[piece] %s;' % rect(r, 0.18 + 0.12 * (i % 2)))
t += [r'\node[lab] at (5.5,6.2) {(c)};', r'\end{scope}', r'\end{tikzpicture}']
write('fig_heuristic', '\n'.join(t))
print('Figure 1: pieces', len(P), P)

# ------------------------------------------------------------------ Figure 7: 52 rectangles
R = paint(RECTS)
t = [r'\begin{tikzpicture}[x=0.82mm,y=-0.82mm]', r'\path[room,line width=0.35pt] %s;' % outline(R), r'\begin{scope}[xshift=81mm]',
     r'\path[fill=lightq] %s;' % ' '.join(rect(r) for r in RECTS)]
t += [r'\draw[line width=0.25pt] %s;' % rect(r) for r in RECTS]
t += [r'\fill %s;' % rect((x, x + 1, y, y + 1)) for x, y in CELLS]
t += [r'\end{scope}', r'\end{tikzpicture}']
write('fig_52', '\n'.join(t))

# ------------------------------------------------------------------ Figure 3: the first regions P_m
P = [P0]
for _ in range(3): P.append(step(P[-1]))


def plan_picture(p, unit, shift_mm, label, colored=True, cells=()):
    n = 2 * len(p.names) - 1
    R = paint(p.rects())
    t = [r'\begin{scope}[xshift=%gmm,x=%gmm,y=-%gmm]' % (shift_mm, unit, unit)]
    if colored:
        t.append(r'\path[fill=lightq] %s;' % ' '.join(rect(r) for i, r in zip(p.names, p.rects()) if i[0][0] != 'B' and i != 'v'))
        t.append(r'\path[fill=darkq] %s;' % ' '.join(rect(r) for i, r in zip(p.names, p.rects()) if i[0][0] == 'B' or i == 'v'))
        t += [r'\draw[line width=0.3pt] %s;' % rect(r) for r in p.rects()]
        t.append(r'\path[draw,line width=0.7pt] %s;' % outline(R))
        t += [r'\fill %s;' % rect((x, x + 1, y, y + 1), 0.22) for x, y in cells]
    else:
        t.append(r'\path[room,line width=0.2pt] %s;' % outline(R))
    t.append(r'\node[lab] at (%g,%g) {%s};' % (n / 2, n + 3.2 / unit, label))
    t.append(r'\end{scope}')
    return t


t = [r'\begin{tikzpicture}']
t += plan_picture(P[0], 4.0, 0, '$P_0$') + plan_picture(P[1], 3.2, 19, '$P_1$') + plan_picture(P[2], 1.9, 49, '$P_2$')
t += plan_picture(P[3], 0.31, 101, '$P_3$', colored=False) + [r'\end{tikzpicture}']
write('fig_growth', '\n'.join(t))

# ------------------------------------------------------------------ Figure 6: the first two plans of Section 6, with a private cell for every pair in the lists
P, E, leaves = first_plan()
runs = P.private()[0]
t = [r'\begin{tikzpicture}'] + plan_picture(P, 5.0, 0, r'$\widehat P_0$', cells=[runs[q][0] for q in E])
P, E, leaves, runs, number, N = next_plan(P, E, leaves, runs)
t += plan_picture(P, 3.1, 42, r'$\widehat P_1$', cells=[runs[q][len(runs[q]) // 2] for q in E]) + [r'\end{tikzpicture}']
write('fig_deletion', '\n'.join(t))
print('Figure 6:', P.k, 'rectangles,', len(E), 'pairs')

# ------------------------------------------------------------------ Figure 8: the regions F = S_{3,1} and S_{3,2}
m, s = 3, 8
F, S2 = nested(m, 1), nested(m, 2)
closed = lambda r: (r[0], r[1] + 1, r[2], r[3] + 1)          # (x1, x2, y1, y2), both ends included -> half-open
grid = lambda R: r'\draw[black!30,line width=0.2pt] ' + ' '.join('(%d,%d) rectangle (%d,%d)' % (x, y, x + 1, y + 1) for x, y in sorted(R)) + ';'
cell = lambda style, p, text='': r'\node[%s] at (%g,%g) {%s};' % (style, p[0] + .5, p[1] + .5, text)
DOT = r'circle,fill=black,text=white,inner sep=0pt,minimum size=3.7mm,font=\scriptsize'
t = [r'\begin{tikzpicture}', r'\begin{scope}[x=4.3mm,y=-4.3mm]', r'\path[fill=lightq] %s;' % outline(F), grid(F), r'\path[draw,line width=0.8pt] %s;' % outline(F)]
odd = [(x, s - x) for x in range(1, s, 2)]
gaps = [(0, 0)] + odd + [(-x, -y) for x, y in odd] + [(s - 1, -1), (-1, s - 1), (1, 1 - s), (1 - s, 1)]
gaps += [p for j in range(1, m + 1) for a, b in [ring(m, j)[:2]] for p in ((a, 1 - b), (1 - a, b))]
for x, y in gaps:
    t.append(r'\draw[line width=0.5pt] (%g,%g) -- (%g,%g) (%g,%g) -- (%g,%g);' % (x + .3, y + .3, x + .7, y + .7, x + .3, y + .7, x + .7, y + .3))
for r, d in zip(ring(m, 2)[2].values(), (0.10, 0.22, 0.10, 0.22, 0.34)):
    t.append(r'\draw[piece] %s;' % rect(closed(r), d))
for j in range(1, m + 1):
    for name, p in ring(m, j)[3].items():
        t.append(cell(DOT, p, '$%s$' % name) if j == 2 else cell('circle,draw=black,fill=white,inner sep=0pt,minimum size=2mm', p))
t += [cell('rectangle,fill=black,inner sep=0pt,minimum size=1.9mm', p) for p in arms(m)[1]]
t += [cell('inner sep=0pt,font=\\tiny', p, '$%s_2$' % name) for name, p in zip('ABCDE', ((-3, 0), (0, 2), (4, 4), (2, 0), (0, -3)))]
t += [r'\node[slab] at (%g,-7.6) {$%d$};' % (x + .5, x) for x in range(-6, 9, 2)] + [r'\node[slab] at (-7.7,%g) {$%d$};' % (y + .5, y) for y in range(-6, 9, 2)]
t += [r'\end{scope}', r'\begin{scope}[xshift=61.5mm,yshift=8.6mm,x=3.05mm,y=-3.05mm]', r'\path[fill=lightq] %s;' % outline(S2), grid(S2), r'\path[draw,line width=0.8pt] %s;' % outline(S2)]
for j, d in zip(range(1, m + 1), (0.12, 0.24, 0.12)):
    a, b = ring(m, j)[:2]
    t.append(r'\draw[piece] %s;' % rect((1, a + 1, 1, b + 1), d))
    t.append(r'\draw[cut] %s;' % rect((s - a, s, s - b, s), d))
for j in range(1, m + 1):
    a, b = ring(m, j)[:2]
    t.append(r'\fill (%d,%d) rectangle (%d,%d);' % (a, b, a + 1, b + 1))
    t.append(cell(r'text=white,inner sep=0pt,font=\scriptsize', (a, b), str(j)))
t += [cell('slab', (k * s, k * s), '$z_%d$' % k) for k in (0, 1)] + [r'\end{scope}', r'\end{tikzpicture}']
write('fig_three_halves', '\n'.join(t))

# ------------------------------------------------------------------ Figure 9: the region S with 152 cells
half_open = lambda r: (r[0], r[1] + 1, r[2], r[3] + 1)       # (x1, x2, y1, y2), both ends included -> half-open
extent = lambda C: (min(x for x, _ in C), max(x for x, _ in C), min(y for _, y in C), max(y for _, y in C))
t = [r'\begin{tikzpicture}[x=4mm,y=-4mm]', r'\path[fill=lightq] %s;' % outline(S)]
t += [r'\path[fill=darkq] %s;' % rect(half_open(extent(C))) for r in TIPS for C in images(box(r))]
t += [grid(S), r'\path[draw,line width=0.8pt] %s;' % outline(S)]
t += [r'\draw[piece] %s;' % rect(half_open(r), d) for r, d in zip(A, (0.10, 0.22, 0.10, 0.22, 0.34))]
t += [cell(r'circle,fill=black,text=white,inner sep=0pt,minimum size=3.7mm,font=\tiny', p, str(j + 1)) for j, p in enumerate(V)]
t += [cell('fill=%s,inner sep=0.5pt,font=\\tiny' % c, p, '$A_%d$' % j) for j, c, p in ((1, 'darkq', (2, 3)), (2, 'lightq', (8.28, 3.95)), (3, 'lightq', (9.5, 4.9)), (4, 'darkq', (12, 3)), (5, 'darkq', (9.5, 2)))]
t += [cell('circle,draw=black,fill=white,inner sep=0pt,minimum size=2mm', p) for i in (1, 2, 3) for v in V for p in turned({v}, i)]
t += [cell('rectangle,fill=black,inner sep=0pt,minimum size=1.8mm', p) for q in IN_TIPS for i in range(4) for p in turned({q}, i)]
t += [r'\node[slab] at (%g,-0.7) {$%d$};' % (x + .5, x) for x in range(0, 15, 2)] + [r'\node[slab] at (-0.8,%g) {$%d$};' % (y + .5, y) for y in range(0, 15, 2)]
write('fig_152', '\n'.join(t + [r'\end{tikzpicture}']))
print('done')
