import json,sys,itertools
for fn in sys.argv[1:]:
    d=json.load(open(fn)); m,n,r,h=d['m'],d['n'],d['r'],d['h']
    homs=[]
    for a in (0,1):
        if a==1 and m%2==1: continue
        for b in (0,1):
            if b==1 and n%2==1: continue
            if a==1:
                # need phi(i)=i mod 2 compatible with action i->i*r^j: r odd required (m even)
                if r%2==0: continue
            homs.append((a,b))
    def phi(ab,g):
        a,b=ab; i=g%m; j=g//m; return (a*i+b*j)%2
    bip=False
    for ab in homs:
        if ab==(0,0): pass
        for cols in itertools.product((0,1),repeat=h):
            ok=True
            for u in d['units']:
                k,i,j,v=u['kind'],u['i'],u['j'],u['val']
                if k in (0,1): ok &= (cols[i]+phi(ab,v)+cols[i])%2==1
                else: ok &= (cols[i]+phi(ab,v)+cols[j])%2==1
            if ok: bip=True
    print(fn,d['d'],d['D'],d['order'],'BIPARTITE' if bip else 'not bipartite')
