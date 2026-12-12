# (16, 3): 402 vertices from PG(2, 13) with a doubled coordinate triangle

Contributed by Milo ([@milo417](https://github.com/milo417)), December 2026, under this repository's CC BY 4.0 data license.

The graph is bipartite with 402 vertices (201 + 201) and 3,216 edges. Every vertex has degree 16. The diameter is 3.
Labels 0..200 are one side and 201..401 are the other side.
The previous values are 394 in the Combinatorics Wiki table and 396 in this repository
(`396-d3d6-sym3_q13_d16_n396.json`). The bipartite Moore bound is 482.

## Construction

Let q ≡ 1 (mod 4) be a prime power with q ≥ 13. Start from the point-line incidence graph of PG(2, q) with a coordinate triangle.
Indices i are taken modulo 3.

- Points: ordinary points (all coordinates nonzero), corners Pᵢ = eᵢ, and side points Xᵢₜ with xᵢ = 0, xᵢ₊₁ = 1, xᵢ₊₂ = t ≠ 0.
- Lines: ordinary lines (all coefficients nonzero), sides Lᵢ: xᵢ = 0, and lines Yᵢₜ: xᵢ₊₂ = t·xᵢ₊₁. The line Yᵢₜ goes through Pᵢ and Xᵢₜ.

For i = 0, 1 choose five distinct nonzero squares, and for i = 2 choose five nonsquares. Write them as tᵢⱼ with j ∈ Z₅.
Double all corners and sides, and double Xᵢₜ and Yᵢₜ only at the chosen parameters. The two copies have colours 0 and 1.
This adds 18 vertices on each side, which gives 2(q² + q + 19) vertices.

- Keep each original incidence that has an ordinary end, for all copies.
- Join both copies of Pᵢ to both copies of each Lₖ with k ≠ i.
- An undoubled Xᵢₜ meets both copies of Lᵢ and its own Yᵢₜ. An undoubled Yᵢₜ meets both copies of Pᵢ.
- A doubled X meets only the side copy of the same colour. A doubled Y meets only the corner copy of the same colour.
- For doubled X and Y with the same index i, join point (j, a) to lines (j, a), (j + 3, a) and (j + 1, 1 − a).

An ordinary line meets the three sides at parameters whose product is −1, and the three Y lines through an ordinary point have
parameter product 1. Both products are squares, but three doubled parameters have a nonsquare product. Thus an ordinary vertex gets
at most two new neighbours, and the maximum degree is q + 3. Each two vertices on the same side have a common neighbour. For two
copies of different doubled parameters, the index differences {0, 3} − {1} and {1} − {0, 3} cover all nonzero residues modulo 5.
Thus the diameter is 3.

For q = 13 the result has 402 vertices and maximum degree 16. In this file, the first five residues of each type are used in
numerical order. Then 129 edges are added between the two sides to make the graph 16-regular. An added edge between the sides
cannot make a distance longer. The record is the explicit edge list. To trust it, you do not need the construction.

## Scope

Only q = 13 gives a record. For other q the family gives a maximum degree q + 3, not a regular graph, and no table covers those cells.

## Check

```sh
python scripts/verify_record.py records/bipartite_dd/d16D3/402-milo417-triangle-q13.json 16 3
python records/bipartite_dd/d16D3/402-milo417-triangle-q13.build.py   # prints [402, edges], equal to the JSON
```
