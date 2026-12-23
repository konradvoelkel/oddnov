"""Classes and differentials against 185_BPAANSS_table.txt of ebelmont/ANSS_data: OUTPUT N TABLE, for t <= N."""
import re,sys
from collections import Counter
N=int(sys.argv[2]) # compare for t <= N (internal degree /4)
def deg(m): return int(m[0]),int(m[1])
ref=Counter(); mx=0; bad=0
for l in open(sys.argv[3]):
    l=l.strip()
    if not l: continue
    names=re.findall(r'\[(\d+)-(\d+)\]',l); d=re.findall(r'deg=\((\d+),\s*(\d+)\)',l)
    if not d: bad+=1; continue
    n,f=map(int,d[-1])
    if '<-' in l:
        r=int(re.search(r'\|\s*d(\d+)',l)[1]); s=int(names[-1][0]); n+=1; f-=r; assert int(names[0][0])==s+1
    else: r=0; s=int(names[0][0])
    t=(n+s)
    assert t%4==0,(l,)
    mx=max(mx,t//4)
    if t//4<=N: ref[(n,f,s,r)]+=1
mine=Counter()
for l in open(sys.argv[1]):
    if l[0]!='E': continue
    w=l.split(); s,t,k,n,f=map(int,w[1:6]); r=int(w[7]) if len(w)>7 else 0
    if t<=N: mine[(n,f,s,r)]+=1
print('unparsed',bad,'max t',mx,'mine',sum(mine.values()),'ref',sum(ref.values()),'common',sum((mine&ref).values()))
print('only mine',sorted((mine-ref).items())[:12]); print('only ref',sorted((ref-mine).items())[:12])

d=[x for x in list((mine-ref))+list((ref-mine)) if x[0]!=0]
print('least filtration of a difference outside stem 0:',min((x[1] for x in d),default=None), 'number', len(d))
