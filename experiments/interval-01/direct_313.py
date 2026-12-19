"""Use the [0,1] generator's state bounds for one direct check, without the Freiman extension."""
from pathlib import Path
import json,sys
D=Path(__file__).resolve().parents[2] / 'output/interval-01'
sys.path.insert(0,str(D.parents[1]))
import verify_intervals as vi
import prepare_01
vi.state_r_bounds=prepare_01.state_r_bounds
m=json.loads((D/'original.meta.json').read_text())
table=dict(meta=m,alive=(D/'trial1.json.alive.bin').read_bytes())
row=json.loads((D.parents[1]/'certificates/ray.json').read_text())['endpoint']['rows'][4]
assert row.pop('entrance')==0 and row['a']==row['b']=='313'
s=vi.state_id('313',m)
row.update(state_pair_id=s*len(m['keys'])+s,types=list(range(4,28)))
print('r, R',vi.prefix_r('313'),vi.state_parameters(s,m)[0])
for k in [-1,0]:
    row['bin']=k
    print(row,vi.check_row(row,table))
