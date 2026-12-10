import json
r=json.load(open('records.json'))
w={tuple(map(int,k.split(','))):v for k,v in json.load(open('wiki_cells.json')).items()}
fam={(a,b):(v,src) for a,b,o,v,src,fl in json.load(open('families_out.json'))}
HOLD={'Moore':'Moore graph','Delorme-Farhi duplication':'Delorme–Farhi','Delorme-Gomez-Quisquater':'Delorme–Gómez–Quisquater',
 'Loz (Loz-Perez-Roses-Pineda-Villavicencio project)':'Loz','Hafner / Loz':'Hafner; Loz','Araujo-Lopez':'Araujo-Pardo–López [AL22]',
 'Bar-Yehuda-Etzion / Bond-Delorme (optimal)':'Bar-Yehuda–Etzion','Conder-Nedela / DGQ / Loz':'Conder–Nedela; DGQ; Loz',
 'Feria-Puron-Miller-Pineda-Villavicencio / Araujo-Lopez':'Feria-Purón–Miller–Pineda-Villavicencio [FMP13]; Araujo-Pardo–López [AL22]'}
# post-2012 published bipartite values and census values (verified), per cell: (value, citation)
extra={
 (16,5):[(31460,'C(2,3) halved-flag compatibility graph [CK26, ILMP26]')],
 (15,5):[(27216,'bipartite route-chart lift B over SmallGroup(336,20) [Y26]')],
 (9,5):[(2170,'C(2,2) [ILMP26]')],
 (19,3):[(622,'Araujo-Pardo–López family, q = 17 [AL22]')],
 (3,8):[(234,'cubic VT census [PSV13]'),(216,'Foster census [CP26]')],
 (3,10):[(768,'cubic VT census [PSV13]'),(720,'Foster census CAT(720,3), CSS(720,1) [CP26]')],
 (3,11):[(1250,'CVT(1250,153), cubic VT census [PSV13]'),(1200,'CAT(1200,1), Foster census [CP26]')],
 (3,12):[(2304,'CSS(2304,2), Foster census [CP26]')],
 (3,13):[(3360,'CAT(3360,4), Foster census [CP26]')],
 (3,14):[(6272,'CSS(6272,3) and CSS(6272,7), Foster census [CP26]')],
}
CONTESTED={(19,8):(111848100,'Gómez ΩH₁₆ (claimed diameter 8 [G86]; diameter ≥ 9 as defined, lab SYNTHETIC.md §6)'),
           (20,8):(165945780,'Gómez ΩH₁₇ (claimed diameter 8 [G86]; diameter ≥ 9 as defined, lab SYNTHETIC.md §6)')}
rows=[]
for x in sorted(r,key=lambda x:(x['diameter'],x['degree'])):
    d,D=x['degree'],x['diameter'];ours=x['ours']
    cands=[]
    if (d,D) in w: cands.append((w[(d,D)]['value'],'wiki table, '+HOLD[w[(d,D)]['holder']]))
    cands+=extra.get((d,D),[])
    fv,fs=fam[(d,D)]
    if (d,D) in CONTESTED:
        cands.append((36201060,'wiki cell (16,8) (monotonicity)'))
    elif (d,D) not in w:
        cands.append((fv,'best value from published constructions: '+fs.replace('monotone from wiki','wiki cell')))
    best=max(cands)
    if (d,D) in CONTESTED:
        st='CONTESTED'
        cv,cs=CONTESTED[(d,D)]
        best2=max(c for c in cands) if cands else None
        bestv,bests=cv,cs
        # also record valid best below
        bests=cs+f'; best valid published value: {best[0]:,} ({best[1]})'
    else:
        bestv,bests=best
        st='holds' if ours>bestv else 'LOST'
    rows.append(dict(d=d,D=D,wiki=w[(d,D)]['value'] if (d,D) in w else None,ours=ours,best=bestv,src=bests,status=st))
json.dump(rows,open('litcheck_rows.json','w'),indent=0)
import collections;print(collections.Counter(x['status'] for x in rows))
for x in rows:
    if x['status']!='holds' or x['ours']/x['best']<1.01: print(x)
