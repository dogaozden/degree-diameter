# Literature check, 1 Nov 2026: data and checkers

Write-up: [`../LITCHECK-2026-11.md`](../LITCHECK-2026-11.md).

- `wiki_rev649.raw`: the Combinatorics Wiki page source (revision 649, 18 Feb 2022). `wiki_cells.json` holds its
  112 cells with colour-code holders; `wiki_ub.json` holds the upper-bound table (82 cells parsed).
- `records.json`: the live tracker's record list (1 Nov 2026, 10:30 PT, 121 cells).
- `families.py`: values of published constructions at every record cell: Moore graphs, Araujo-Pardo–López, the
  D = 4 duplication pattern, odd copies of W(q) / H(q), C(k,q), Gómez ΩH_q, and monotonicity. Writes
  `families_out.json`.
- `build_table.py`: joins the wiki, the post-2012 values and the census values into `litcheck_rows.json`.
- `ecc.c`: all-pairs BFS. Input `n m` then edges; prints maximum degree, bipartiteness and exact diameter.
  `s6check.py FILE K`: decodes the K-th graph of a sparse6 file (networkx) and runs `ecc`. Example: Foster census
  `CSS_6272.s6` graph 3 → n = 6272, cubic, bipartite, diameter 14.
- `build_B.py`: rebuilds the bipartite (15,5) graph B of [Y26] from its published quotient. `ecc` on the output
  gives n = 27216, maxdeg = 15, bipartite, diameter 5.
- `bipadj.c` / `bipjson.py`: bipartiteness of adjacency-list files and of metacyclic Cayley/lift specifications
  (used on all Yugeswardeenoo graphs; none is bipartite).
