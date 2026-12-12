"""Rebuild the (11,3) 196-vertex bipartite graph from its finite-field construction (q = 7).

Vertex sets L0, L1, R0, R1, each indexed by F_7^2. Join (L_i, x) to (R_j, y) when y - x lies in block S_ij of
    S = [[P, B], [B, -P]],  P = {(t, t^2)}, B = {(0, b) : b in {0, 1, 2, 3}}.
Labels: L_i(a, b) = (7i + a) * 7 + b, R_j(a, b) = 98 + (7j + a) * 7 + b.
Prints n and the sorted edge list as JSON [n, edges].
"""
import json

q = 7
P = [(t % q, t * t % q) for t in range(q)]
B = [(0, b) for b in (0, 1, 2, 3)]
neg = lambda s: [((-x) % q, (-y) % q) for x, y in s]
S = {(0, 0): P, (0, 1): B, (1, 0): B, (1, 1): neg(P)}
L = lambda i, a, b: (q * i + a) * q + b
R = lambda j, a, b: 2 * q * q + (q * j + a) * q + b
edges = set()
for (i, j), block in S.items():
    for a in range(q):
        for b in range(q):
            for dx, dy in block:
                edges.add((L(i, a, b), R(j, (a + dx) % q, (b + dy) % q)))
print(json.dumps([4 * q * q, sorted(map(list, edges))]))
