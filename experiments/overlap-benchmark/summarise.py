import csv,json,statistics,pathlib
D=pathlib.Path(__file__).resolve().parents[2] / 'output/overlap-benchmark'
def data(p):
    with p.open() as f:return list(csv.DictReader(f))
def paired(records):
    ans={}
    for mode in ('normal','direct'):
        group=[r for r in records if r['method']==mode]
        assert all(int(g['failed_rows'])==0 for g in group)
        ans[mode]={k:statistics.median(float(g[k]) for g in group) for k in ['wall_s','aggregate_graph_s','aggregate_children_s']}
    assert len({(r['cells'],r['rows'],r['children']) for r in records})==1
    ans['cells']=int(records[0]['cells'])
    ans['rows']=int(records[0]['rows'])
    ans['wall_ratio']=ans['direct']['wall_s']/ans['normal']['wall_s']
    ans['graph_ratio']=ans['direct']['aggregate_graph_s']/ans['normal']['aggregate_graph_s']
    return ans
ans={}
for stem in ('original','table'):
    full=paired(data(D/(stem+'.csv')))
    sample=paired(data(D/(stem+'-serial.csv')))
    test=data(D/(stem+'-counts.csv'))
    details={}
    for mask in ('saved','initial'):
        a,b=[row for row in test if row['mask']==mask]
        details[mask]=dict(first_stage_percent=100*(1-int(a['entered_direct'])/int(a['cells'])),cells=int(a['cells']),
          normal_pair_tests=int(a['pair_tests']),direct_pair_tests=int(b['pair_tests']),disagreements=int(b['disagreements']))
    timing=data(D/(stem+'-paired.csv'))
    assert all(int(r['failed_rows'])==0 and int(r['rows'])==full['rows'] for r in timing)
    a,b=timing
    g0,g1=[float(r['aggregate_graph_s']) for r in timing]
    c=float(a['aggregate_children_s'])
    assert c==float(b['aggregate_children_s'])
    shared=dict(normal_graph_s=g0,direct_graph_s=g1,common_children_s=c,
                graph_ratio=g1/g0,including_children_ratio=(c+g1)/(c+g0))
    ans[stem]=dict(full=full,serial_sample=sample,counts=details,paired=shared)
ans['combined_wall_ratio']=sum(ans[k]['full']['direct']['wall_s'] for k in ans)/sum(ans[k]['full']['normal']['wall_s'] for k in ans)
(D/'summary.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps(ans,indent=2))
