"""Compare identical row indices. Run from this experiment directory or the repository root."""
from pathlib import Path
from fractions import Fraction as Q
import json, csv
D=Path(__file__).resolve().parents[2] / 'output/interval-01'
C=D.parents[1]/'certificates'
def load(path):return json.loads(path.read_text())
def compare_arrays(old,new):
    assert len(old)==len(new)
    # One bit per byte. Bitwise masks count additions and losses separately.
    x=int.from_bytes(old,'little')
    y=int.from_bytes(new,'little')
    return dict(before=old.count(1),after=new.count(1),lost=(x&~y).bit_count(),gained=(y&~x).bit_count(),
                change=new.count(1)-old.count(1),percent_change=round(100*(new.count(1)/old.count(1)-1),5))
def check_data(name):
    assert (D/(name+'.meta.json')).read_bytes()==(C/(name+'.meta.json')).read_bytes()
    orig=(C/(name+'.dat')).read_text().splitlines()
    new=(D/(name+'.dat')).read_text().splitlines()
    _, S, E, L, H, T, P=orig[0].split()
    S,E,L,H,T,P=map(int,[S,E,L,H,T,P])
    pos=1+T+P+(H-L+2)
    assert orig[:pos]==new[:pos]
    transitions=scales=0
    meta=load(D/(name+'.meta.json'))
    for s in range(S):
        a,b=orig[pos+1].split(),new[pos+1].split()
        assert a[0]==b[0] and a[3:]==b[3:]
        assert int(b[1])<=int(a[1])<=int(a[2])<=int(b[2])
        pos+=2
        n=int(a[-1]);assert orig[pos:pos+n]==new[pos:pos+n];pos+=n
        for j in range(E):
            u=orig[pos+j].split();v=new[pos+j].split()
            assert u[:3]==v[:3] and u[5:]==v[5:]
            if len(u)>1:
                assert int(v[3])<=int(u[3]) and int(v[4])>=int(u[4])
                transitions+=1;scales+=u!=v
        pos+=E
    assert pos==len(orig)==len(new)
    return dict(states=S,transitions=transitions,widened_scales=scales)
def inspect_bands(name,alive):
    roots=load(C/'roots.json')[name]['rows']
    meta=load(D/(name+'.meta.json'))
    result=[]
    for row in roots:
        off=(row['state_pair_id']*(meta['high']-meta['low']+1)+row['bin']-meta['low'])*32
        lo,hi=map(Q,row['band'])
        bands=sorted(tuple(map(Q,p)) for p,t in zip(meta['bands'],alive[off:off+32]) if t)
        x=lo
        for l,r in bands:
            if x<l:break
            x=max(x,r)
        result.append(dict(a=row['a'],b=row['b'],band=row['band'],covered=x>=hi,all_selected=all(alive[off+i] for i in row['types'])))
    return result
output={}
curves={}
for i,name in enumerate(['original','table'],1):
    info=check_data(name)
    saved=(C/(name+'.alive.bin')).read_bytes()
    tables={}
    for run in ['control','trial']:
        key=run+str(i)
        record=load(D/(key+'.json'))
        a=(D/(key+'.json.alive.bin')).read_bytes()
        assert len(a)==len(saved)==record['round_counts'][0]
        assert a.count(1)==record['adopted_rows']==record['round_counts'][-1]
        assert record['status']=='empty' or (record['status']=='passed' and record['round_counts'][-1]==record['round_counts'][-2])
        assert set(a)<={0,1}
        tables[run]=a
        curves[key]=record['round_counts']
        band_checks=inspect_bands(name,a)
        (D/(key+'-bands.json')).write_text(json.dumps(band_checks,indent=2)+'\n')
        info[run]=dict(status=record['status'],rounds=len(curves[key])-1,adopted=a.count(1),
            percent=round(a.count(1)*100/len(a),5),covered_bands=sum(r['covered'] for r in band_checks),bands=len(band_checks))
    info['candidates']=len(saved)
    info['saved_to_control']=compare_arrays(saved,tables['control'])
    info['control_to_trial']=compare_arrays(tables['control'],tables['trial'])
    info['saved_to_trial']=compare_arrays(saved,tables['trial'])
    output[name]=info
with open(D/'rounds.csv','w') as f:
    w=csv.writer(f)
    w.writerow(['round']+list(curves))
    for k in range(max(map(len,curves.values()))):w.writerow([k]+[v[k] if k<len(v) else '' for v in curves.values()])
print(json.dumps(output,indent=2))
(D/'summary.json').write_text(json.dumps(output,indent=2)+'\n')
