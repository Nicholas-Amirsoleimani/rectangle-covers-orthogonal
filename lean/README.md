# Covering orthogonal polygons with rectangles: formal proofs in Lean 4

These files prove four theorems and a lemma of the paper [*Covering orthogonal polygons with rectangles: Franzblau's heuristic and a question of Erdős*](../paper/main.pdf), Theorems 1.1, 5.1, 6.3 and 1.3 and Lemma 6.2, and one consequence of each of Theorems 1.1, 5.1 and 1.3. A *region* is a finite nonempty set
of cells of the square grid. `θ` is the smallest number of rectangles in the region whose union is the region. *Partition/Extend* is the heuristic of D. S. Franzblau (1989): cut the region along all
horizontal chords from reflex corners, extend every piece upward and downward as far as possible, delete repeated rectangles. *Used vertically* means: with rows and columns exchanged. `α` is the largest number of cells of the region no two of which lie in a common rectangle in the region. The regions that the theorems below give are connected and have no corner contacts, so they
are orthogonal polygons, in general with holes. (The lemma holds for every region.)

After the heuristic, rectangles that are covered by other ones can be *deleted*, one at a time and as long as possible. There are two rules. Rule (i): a rectangle can be deleted if it is contained in the union of the other rectangles that are still present.
Rule (ii), the one that Franzblau suggested: a rectangle can be deleted if it is contained in the union of the narrower rectangles that are still present (narrower: with fewer columns). A cell is *private* if exactly one rectangle of the heuristic contains it.

| name in `Challenge.lean` | what it says |
|---|---|
| `franzblau_growth` | **Theorem 1.1.** For every m there is a region that is a union of k ≤ 2^(2^m) rectangles, for which the heuristic yields at least (1 + (1 + 1/2 + ... + 1/(m+1))/2) · k rectangles. |
| `franzblau_unbounded` | For every c there is a region for which the heuristic yields more than c · θ rectangles. So both conjectures in Franzblau's paper (at most 3θ; at most a constant times θ) are false. |
| `franzblau_both_growth` | **Theorem 5.1.** For every m there is a region for which the heuristic, used horizontally and used vertically, yields at least 2/5 · (1 + (1 + 1/2 + ... + 1/(m+1))/2) · θ rectangles both times. |
| `franzblau_both_unbounded` | For every c there is a region for which it yields more than c · θ rectangles both times. |
| `deletion_order_irrelevant` | **Lemma 6.2.** For every region, for both rules and for every order of the deletions, exactly those rectangles of the heuristic remain that contain a private cell. They cover the region, and they belong to every set of rectangles of the heuristic that covers it. |
| `deletion_unbounded` | **Theorem 6.3.** For every c there is a region for which more than c · θ rectangles remain after the deletions, by rule (i) and by rule (ii), in every order, horizontally and vertically. So the heuristic has no constant factor with this improvement either. |
| `three_halves` | **Theorem 1.3.** For all m, n ≥ 1 there is a region with θ = n(3m + 4) and α = n(2m + 4) + m. |
| `close_to_three_halves` | For every ε > 0 there is a region with 3/2 − ε < θ/α < 3/2. |

Erdős asked whether θ/α is bounded. This question is open. The last two theorems only show that a bound, if there is one, cannot be smaller than 3/2.

* **Complete:** no `sorry` outside `Challenge.lean`, no `native_decide`, no axioms of its own. Axioms used: `propext`, `Classical.choice`, `Quot.sound` (Lean's three standard ones); `Check.lean`, `BothCheck.lean`, `DelCheck.lean`, `ThreeCheck.lean` and `ThreeFaithful.lean` compile only if this is so.
* **To read the statements** only `Challenge.lean` is needed (about 280 lines: the definitions, and eight theorems, one of which is the lemma). The same definitions are in `Statement.lean`, `BothStatement.lean`, `DelStatement.lean` and `ThreeStatement.lean` in the folder `RectangleCovers`, where the proofs use them.
* **Checked:** on 23 December 2026, these files were built from nothing on a Mac and on Linux, exit code 0 (Mathlib's compiled files were trusted). Lean's separate checker (`leanchecker`) replayed all 47 modules, exit code 0. On Linux, `lake comparator` accepted all eight theorems. The output of the build on the Mac is in `build.log`.
  Separate sessions of Claude (Anthropic) that had not written the statements
  compared them and the definitions with the words of the paper, for each of the four theorems, and tested the definitions with programs of their own. `Faithful.lean`, `DelFaithful.lean` and `ThreeFaithful.lean` are the work of three of these readers. Claude wrote these files from the proofs in the paper, under the author's direction. No human expert has read the formal proof yet.

## The files, in an order for reading

| file in `RectangleCovers/` | paper | content |
|---|---|---|
| `Statement` | Section 1, Theorem 1.1 | the definitions and the statement |
| `Boxes`, `Cells` | Section 2 | `θ` is a true minimum; runs of a region; the heuristic yields at least as many rectangles as there are different sets of columns of runs, inequality (2.1) |
| `Plan` | Section 3 | plans, runs of a plan, admissible plans, the step from P to P′, the plans P₀, P₁, P₂, ... |
| `Runs`, `Region`, `Start` | Lemma 3.1, Section 3.3 | the region of a plan and its properties; the first plan |
| `Main` | end of Section 3 | Theorem 1.1 from Proposition 3.3 |
| `Place`, `BaseRun`, `InsRun` | Section 4.1, Lemmas 4.1 and 4.2 | the order of the sides and events of P′, its active rectangles and its runs |
| `StepFields`, `StepGood`, `StepCount` | Sections 4.2 and 4.3 | Proposition 3.3: P′ is admissible, and the number of its runs |
| `BothStatement`, `Both` | Section 5 | Theorem 5.1 |
| `DelStatement` | Section 6.1 | private cells, the numbers p\*, the two rules, the statements of Lemma 6.2 and Theorem 6.3 |
| `DelCells` | Section 6.1 | private cells in terms of runs, as in Lemma 6.1; Lemma 6.2 |
| `DelPlan` | Sections 6.2 and 6.3 | two-sided plans, nodes, the step from P to P′ |
| `DelPlace`, `DelTime` | Sections 6.3 and 6.5 | the order of the sides of P′; the states of the copies, clean moments, the active rectangles |
| `DelRun`, `DelBase` | Section 6.5, Lemmas 6.8 to 6.10 | which rectangles can cover a column; the pairs of Proposition 6.6 have private cells |
| `DelStep` | Sections 6.3 and 6.8 | P′ is a two-sided plan |
| `DelHubs` | Section 6.6, Lemma 6.11 | hubs and leaves, the choice of the nodes |
| `DelCount` | Sections 6.4 and 6.6 | the pairs are different; the counts of Proposition 6.6 and of the leaves |
| `DelStart` | Section 6.6 | the first plan, with four rectangles |
| `DelRegion`, `DelDouble` | Section 6.8 | the region of a two-sided plan; its union with a copy with rows and columns exchanged |
| `DelNum` | Section 6.7, Proposition 6.13 | growth |
| `DelMain` | Section 6.8 | Theorem 6.3 |
| `ThreeStatement` | Sections 1.1 and 1.3 | antirectangles, `α`, and the statement of Theorem 1.3 |
| `ThreeBasic` | Section 1.1 | `α` is a true maximum; a cell outside the region in the box spanned by two cells separates them |
| `ThreeRegion`, `ThreeGood` | Section 8.1, end of Section 8.4 | the regions S_{m,n}; they are connected and have no corner contacts |
| `ThreeUpper` | Section 8.2 | the upper bounds for θ and α |
| `ThreeGaps`, `ThreeLower` | Sections 8.3 and 8.4, Lemmas 8.1 and 8.2 | the gaps; the lower bounds for θ and α |
| `ThreeMain` | end of Section 8.4 | Theorem 1.3 |
| `Check`, `BothCheck`, `DelCheck`, `ThreeCheck` | | the axioms behind the theorems |
| `Faithful` | Sections 1.2 and 2 | not needed by the theorems; for readers who do not want to take the definition of the heuristic on trust. It proves that a side is `Cut` exactly if it lies on a horizontal chord from a reflex corner, that the pieces are rectangles, that `extend` makes them as high as possible, and that the result covers the region |
| `DelFaithful` | Section 6.1 | not needed by the theorems. It proves Lemma 6.1(b), that θ ≤ p\* ≤ p̄, that p\* is the smallest number of rectangles of the heuristic that cover the region, and that the same rectangles remain if several are deleted at once and if both rules are used in turn |
| `ThreeFaithful` | Sections 1.1, 1.3 and 8.1 | not needed by `three_halves`. It proves that two cells lie in a common rectangle exactly if the box that they span lies in the region, that `α ≤ θ`, that the regions of the proof are the regions S_{m,n} of the paper, and that θ/α can be arbitrarily close to 3/2 (`close_to_three_halves`) |

`Solution.lean` proves the statements of `Challenge.lean` from these files. `comparator.json` tells `lake comparator` to check that the statements agree and which axioms are allowed. `formalization.yaml` lists
sources, the way the proof was made, its limits, and the state of review.

## Build

Lean `v4.37.1` and Mathlib `v4.37.1`: `lake exe cache get`, then `lake build` (about one minute on a recent laptop, after the download). The only warnings to expect are the eight about `sorry` in `Challenge.lean`. To replay
the proof with Lean's separate checker: `lake env leanchecker Solution`, and the same for the other modules. To compare statements and proofs: `lake comparator` (Linux, with `bubblewrap`). All files use Lean's module system.

## What is not in Lean

* **For Theorems 1.1 and 5.1, the regions are not exactly those of the paper.** For Theorem 1.1 the inserted copies are interleaved in another order between the windows (`Plan.lean` says how), admissible plans are defined without condition (H4), and for Theorem 5.1
  the construction starts from the smallest box around the region instead of a fixed square. So Lean verifies the theorems, by essentially the proof of the paper, but not every sentence of it.
  (For Theorem 1.3 the regions are the S_{m,n} of the paper: `mem_S_paper` in `ThreeFaithful.lean`. The proof is that of Section 8, with other distinctions of cases.)
* **For Theorem 6.3, the regions are not those of the paper either.** The proof follows Section 6, with the following changes. All early rectangles start in the first row, and all late ones end in the last row. There is a base copy for every pair of an early and a late rectangle, not only one for every number; there are also more
  inserted copies, in the same proportion. The first plan has four rectangles instead of three. So the first plans have 4, 20 and 1600 rectangles, those of the paper 3, 15 and 300. Pairs that begin with the left side of a late rectangle or end with the right side of an early one are not counted; therefore condition (L2) and Remark 6.7
  are not needed. Lemmas 6.8 and 6.9 are proved in one, only as far as they are needed. That the number of pairs grows faster than the number of rectangles follows from a harmonic sum, without Lemma 6.12 and without the Borel–Cantelli lemma. (`DelPlan.lean`, `DelHubs.lean` and `DelNum.lean` say more.)
* **Also from Section 6:** the exact number of pairs in Proposition 6.6 (Lean has "at least"), the numbers and the figure for the first regions of the paper, and the values of p\* for the region of Theorem 1.2 and for P₀, ..., P₃.
* **That the number of different runs of P_m is exactly (1 + (1 + 1/2 + ... + 1/(m+1))/2) · k_m.** Lean has only "at least", which is all that the theorems need. The bound 1 + ½ ln(m + 2) for the ratio is not in Lean either; `franzblau_unbounded` takes its place.
* **The remarks after the proof of Theorem 1.3:** the numbers of cells of the regions S_{m,n}, which of these regions is the smallest one with a ratio above 21/17 or 7/5, and the limit (3m + 4)/(2m + 4) for fixed m.
* **The other results of the paper:** the region with 52 rectangles (Theorem 1.2) and Section 7, which rest on programs; the region with 152 cells (Section 9); the upper bounds (Theorems 1.4 and 1.5, Section 10);
  the results on holes (Section 11).
* The remark that connected regions without corner contacts are the same as orthogonal polygons whose boundary consists of disjoint simple polygons. The theorems are stated for sets of cells.
