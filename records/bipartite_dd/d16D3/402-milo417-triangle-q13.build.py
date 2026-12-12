"""Rebuild the (16, 3) 402-vertex bipartite graph.

construct(q) builds the triangle extension of PG(2, q) for a prime q = 1 (mod 4), q >= 13 (see the .md file next to this one).
Points and lines use the same labels, because the construction is self-dual. regular() adds 129 edges between the two sides
by augmenting paths in the complement, so that every vertex has degree 16. Added edges between the sides cannot make a distance longer.
Prints [402, edges] as JSON, with labels 0..200 on one side and 201..401 on the other. The output equals the record JSON.
"""
import json
from collections import deque
from itertools import product

def construct(q):
    if q < 13 or q%4!=1 or any(q%d==0 for d in range(2,q)):
        raise ValueError(q)
    square=sorted({i*i%q for i in range(1,q)})
    nonsquare=sorted(set(range(1,q))-set(square))
    sets=[square[:5],square[:5],nonsquare[:5]]
    labels=[]
    for x,y in product(range(1,q),repeat=2):
        labels.append(('O',0,0,0,(1,x,y)))
    for i in range(3):
        for a in range(2): labels.append(('C',i,0,a,None))
        for t in range(1,q):
            v=[0]*3
            v[(i+1)%3]=1
            v[(i+2)%3]=t
            for a in range(2 if t in sets[i] else 1):
                labels.append(('X',i,t,a,tuple(v)))
    def adjacent(p,l):
        P,i,t,a,v=p
        L,j,u,b,w=l
        if P=='O' or L=='O':
            if P=='C' or L=='C': return False
            if L=='X': return (v[(j+2)%3]-u*v[(j+1)%3])%q==0
            return sum(x*y for x,y in zip(v,w))%q==0
        if P==L=='C': return i!=j
        if i!=j: return False
        if P=='C': return u not in sets[i] or a==b
        if L=='C': return t not in sets[i] or a==b
        if t not in sets[i] or u not in sets[i]: return t==u
        r=(sets[i].index(u)-sets[i].index(t))%5
        return r in ((0,3) if a==b else (1,))
    return [[j for j,l in enumerate(labels) if adjacent(p,l)] for p in labels]


def regular():
    rows=list(map(set,construct(13)))
    n=len(rows)
    add=[set() for _ in rows]
    free=[16-sum(i in r for r in rows) for i in range(n)]
    for i in range(n):
        for _ in range(16-len(rows[i])):
            parent={i:None}
            queue=deque([i])
            while queue:
                u=queue.popleft()
                if u<n:
                    choices=(v+n for v in range(n) if v not in rows[u] and v not in add[u])
                elif free[u-n]:
                    break
                else:
                    choices=(v for v in range(n) if u-n in add[v])
                for v in choices:
                    if v not in parent:
                        parent[v]=u
                        queue.append(v)
            else:
                raise ValueError("no augmenting path")
            free[u-n]-=1
            while u is not None:
                v=parent[u]
                add[v].add(u-n)
                u=parent[v]
                if u is not None:
                    add[v].remove(u-n)
    return [[i,n+j] for i,r in enumerate(rows) for j in sorted(r|add[i])]


if __name__ == "__main__":
    print(json.dumps([402, regular()]))
