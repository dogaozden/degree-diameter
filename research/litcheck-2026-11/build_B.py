"""Rebuild Yugeswardeenoo's bipartite (15,5) graph B (Zenodo 10.5281/zenodo.23691325) from the published
13,608-vertex polarity quotient deg15_diam4_n13608.txt: B is its bipartite double cover, plus the edge
(0,v)-(1,v) at each absolute (degree-14) vertex. Writes an edge list for ecc.c:  python3 build_B.py IN OUT"""
import sys
adj = {}
for line in open(sys.argv[1]):
    p = line.split()
    if p and p[0].isdigit():
        adj[int(p[0])] = [int(x) for x in p[1:]]
n = len(adj)
E = {(min(v, w), max(v, w)) for v, ns in adj.items() for w in ns if v != w}
absolute = [v for v, ns in adj.items() if len(set(ns)) == 14]
edges = [(u, n + w) for u, w in E] + [(w, n + u) for u, w in E] + [(v, n + v) for v in absolute]
with open(sys.argv[2], "w") as f:
    f.write(f"{2 * n} {len(edges)}\n")
    f.writelines(f"{a} {b}\n" for a, b in edges)
print(n, len(E), len(absolute), len(edges))
