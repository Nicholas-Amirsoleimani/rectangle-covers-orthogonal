# Covering orthogonal polygons with rectangles

Take a room whose walls are all horizontal or vertical. It may have pillars. What is the smallest number of rectangles that can cover it, if the rectangles must stay inside the room and may overlap?

This repository contains a paper on two old questions about this problem, along with formal proofs of four of its theorems and the programs that check its examples.

**1. Franzblau's heuristic (1989).** There is a simple recipe to cover any such room: cut it into rectangles along horizontal lines, then stretch each rectangle up and down as far as it goes, and delete duplicates. D. S. Franzblau conjectured that this recipe never uses more than 3 times as many rectangles as necessary, or at least never more than some constant times as many. Both conjectures are false:

- There is a room made of 52 rectangles for which the recipe uses 157, one more than 3 × 52. This holds whether you cut horizontally or vertically.
- The ratio can even be as large as you like, though only in enormous rooms.
- Franzblau also suggested deleting rectangles that are covered by the others. In the room above, this leaves 62 rectangles instead of 157, but in other rooms the ratio can still be as large as you like.

**2. A question of Erdős (reported in 1981).** Mark as many unit squares of the room as you can so that no two of them fit into one rectangle inside the room. To cover the room, you need at least one rectangle for each mark. Can the ratio of rectangles needed to the number of marks be arbitrarily large? The paper gives rooms for which this ratio comes as close to 3/2 as you like. The largest value I found in the literature is 6/5, though values close to 21/17 are claimed there without an example. A small room with 152 squares needs 20 rectangles and can hold only 16 marks. There are also upper bounds for special classes of rooms. **The question itself remains open.**

> **Preprint, 23 December 2026.** The paper has not been peer reviewed, and no human expert has checked it yet. Only Theorems 1.1, 1.3, 5.1 and 6.3 and Lemma 6.2 are verified in a proof assistant (folder [`lean/`](lean/README.md)). Claude (Anthropic) was used throughout the work; see the note at the end of the paper. If you find an error, please open an issue.

| Folder | Content |
|---|---|
| [`paper/`](paper/main.pdf) | The paper (38 pages) with its LaTeX source |
| [`lean/`](lean/README.md) | Complete formal proofs of Theorems 1.1, 1.3, 5.1 and 6.3 and Lemma 6.2 in Lean 4 with Mathlib |
| `programs/` | Programs that check the examples and draw the figures |

## The formal proofs

Theorems 1.1, 5.1 and 6.3 say that the ratio in question 1 can be as large as you like: for the recipe itself, for the better one of its horizontal and vertical versions, and after covered rectangles are deleted. Lemma 6.2 says that the order of the deletions does not matter. Theorem 1.3 gives the rooms with ratio close to 3/2.

The folder `lean/` proves these results completely, with no axioms other than Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To judge whether it says the right thing, you only need to read [`lean/Challenge.lean`](lean/Challenge.lean), about 280 lines: the definitions and the theorems, with nothing but Mathlib behind them. `lean/Solution.lean` contains the same theorems with their proofs.

The other results of the paper are not verified in Lean, among them the room made of 52 rectangles, the room with 152 squares and the upper bounds. The formal proofs differ in places from those in the paper, so Lean verifies the theorems, not every sentence. [`lean/README.md`](lean/README.md) lists the differences and says how to build and check the proofs.

## The programs

They need only Python 3 and work with exact numbers. Each takes a few seconds at most, except `check_deletion.py`, which takes a minute or two.

```
python3 programs/check_52.py            # Theorem 1.2: 52 rectangles, the heuristic gives 157
python3 programs/check_family.py        # Theorem 7.1: a family whose ratio is at least 41/13 in the limit
python3 programs/check_growth.py        # Theorem 1.1: the first regions of the growing family
python3 programs/check_deletion.py      # Section 6: the heuristic with covered rectangles deleted
python3 programs/check_three_halves.py  # Theorem 1.3: the regions with ratio close to 3/2
python3 programs/check_152.py           # Section 9: the room with 152 squares, 20 rectangles and 16 marks
python3 programs/figures.py             # rewrites six of the eight figure files in paper/figs/ (fig_step.tex and fig_twosided.tex are drawn by hand)
```

`regions.py` holds what the programs share: runs, the heuristic, holes, corner contacts, the test for an antirectangle. The outputs of `check_152.py` and `check_three_halves.py` are stored beside the programs (`check_152_out.txt`, `check_three_halves_out.txt`).

Theorems 1.2 and 7.1 rest on the first two programs. The other proofs do not depend on a computer; there the programs only test the constructions.

To build the paper: `tectonic paper/main.tex`, or `pdflatex`, `bibtex`, then `pdflatex` twice, inside `paper/`.

## License

The paper (text and figures in `paper/`) is under [CC BY 4.0](LICENSE-paper). The Lean files and the programs (`lean/`, `programs/`) are under the [Apache License 2.0](LICENSE).
