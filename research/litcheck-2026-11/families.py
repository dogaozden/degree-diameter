import json
pp=[2,3,4,5,7,8,9,11,13,16,17,19]
def gp(q,n): return 2*sum(q**i for i in range(n))  # incidence graph of gen. n-gon of order (q,q): Moore at D=n, deg q+1
w={tuple(map(int,k.split(','))):v['value'] for k,v in json.load(open('wiki_cells.json')).items()}
r=json.load(open('records.json'))
def fam(d,D):
    c=[]
    for (a,b),v in w.items():
        if a<=d and b<=D: c.append((v,f"monotone from wiki ({a},{b})"))
    for q in pp:
        for n in (3,4,6):
            if q+1<=d and n<=D: c.append((gp(q,n),f"Moore graph GP n={n} q={q}"))
        if D>=3 and q+2<=d: c.append((2*(q*q+q+5),f"Araujo-Pardo-Lopez q={q}"))
        if D>=4 and q+2<=d: c.append((gp(q,4)+q*q+q+4,f"D=4 duplication fit q={q}"))
        for j in range(0,d-q):
            if q+1+j<=d and D>=5: c.append(((2*j+1)*gp(q,4),f"(2j+1) copies of GQ(q) q={q} j={j}"))
            if q+1+j<=d and D>=7: c.append(((2*j+1)*gp(q,6),f"(2j+1) copies of H(q) q={q} j={j}"))
        if q+3<=d and D>=8:
            al=(q+3)//2; c.append((5*(al+1)*gp(q,6),f"Gomez Omega H_q q={q} (claimed D=8; lab proves diam>=9)"))
        for k in (1,2,3):
            if (q+1)**k<=d and 2*k+1<=D:
                # C(k,q): 2*[2k+1]_q!/(q+1)^k ... use order = 2 * #even-rank partial flags
                import math
                def qint(n): return sum(q**i for i in range(n))
                fact=1
                for i in range(1,2*k+2): fact*=qint(i)
                c.append((2*fact//(q+1)**k,f"C({k},{q}) compatibility graph"))
    return max(c)
out=[]
for x in sorted(r,key=lambda x:(x['diameter'],x['degree'])):
    d,D=x['degree'],x['diameter']
    v,src=fam(d,D)
    flag='LOSS' if v>=x['ours'] else ''
    out.append((d,D,x['ours'],v,src,flag))
    print(d,D,x['ours'],v,round(x['ours']/v,4),src,flag)
json.dump(out,open('families_out.json','w'))
