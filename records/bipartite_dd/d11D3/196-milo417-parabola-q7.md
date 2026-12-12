# (11, 3): 196 vertices from a parabola over F_7

Contributed by Milo ([@milo417](https://github.com/milo417)), December 2026, under this repository's CC BY 4.0 data license.

The graph is bipartite with 196 vertices (98 + 98) and 1,078 edges. Every vertex has degree 11. The diameter is 3.
The previous values are 190 in the Combinatorics Wiki table and 192 in this repository
(`192-c-d3fam-g001-c00.json`). The bipartite Moore bound is 222 and the known upper bound is 220.

## Construction

Let q be an odd prime power, F = F_q and H = (F², +). Take B₀ ⊆ F that contains 0 and exactly one element of each pair {b, −b}
with b ≠ 0. Set P = {(t, t²) : t ∈ F} and B = {(0, b) : b ∈ B₀}.

Take four copies L₀, L₁, R₀, R₁ of H. Join (Lᵢ, x) to (Rⱼ, y) when y − x is in block Sᵢⱼ of

```
S = [[ P,  B ],
     [ B, -P ]]
```

The graph has 4q² vertices and is (3q + 1)/2-regular.

- P − P contains every vector with a nonzero first coordinate, and B₀ − B₀ = F. Thus two vertices in one copy have a common neighbour.
- For L₀ and L₁ the differences with a common neighbour are P + (B ∪ −B) = H. The same holds for R₀ and R₁.
- Thus each two vertices on the same side are at distance 2, and the diameter is 3.

For q = 7 and B₀ = {0, 1, 2, 3}, this gives 196 vertices at degree 11. The labels are
Lᵢ(a, b) = (7i + a)·7 + b and Rⱼ(a, b) = 98 + (7j + a)·7 + b.
`196-milo417-parabola-q7.build.py` rebuilds the edge list from this definition.

The graph is vertex-transitive. Translations act on each copy. The map (x, y) ↦ (x, y + 2x²) on L₀ and R₁, together with
(x, y) ↦ (−x, y − 2x²) on L₁ and R₀, exchanges the copy indices. The map z ↦ −z exchanges the sides.

## Scope

- Only degree 11 gives a record. At the other table degrees that the family reaches (5, 8, 14), d − 1 is a prime power, and the Moore graph is larger.
- For q ≡ 1 (mod 4) the family has the same parameters as the closed-neighbourhood bipartite double of the
  McKay–Miller–Širáň graphs. For q ≡ 3 (mod 4), q = 7 included, the family has one less degree than that double at the same order.

## Check

```sh
python scripts/verify_record.py records/bipartite_dd/d11D3/196-milo417-parabola-q7.json 11 3
python records/bipartite_dd/d11D3/196-milo417-parabola-q7.build.py   # prints [196, edges], equal to the JSON
```
