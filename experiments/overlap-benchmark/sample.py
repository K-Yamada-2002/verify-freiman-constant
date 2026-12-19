"""Count direct overlap tests on the same deterministic sample as the serial benchmark."""
from pathlib import Path
d=Path(__file__).resolve().parents[2]/'output/overlap-benchmark'
s=(d/'../../kernel.cpp').read_text()
f=s[s.index('vector<bool> check_cell('):s.index('ScanResult scan_rows(')]
direct=(d/'direct.inc').read_text()
def instrument(f):
    return (f.replace('    // Check the remaining pairs', '    ++entered;\n    // Check the remaining pairs')
             .replace('            if (endpoint_geq(vertices[first]', '            ++pairs;\n            if (endpoint_geq(vertices[first]')
             .replace('                components.join(first, second);','                ++joins;\n                components.join(first, second);'))
src=r'''
#define main stock_main
#include "../../kernel.cpp"
#undef main
long long entered=0,pairs=0,joins=0;
''' + instrument(f.replace('check_cell(', 'normal_cell('))+instrument(direct)+r'''
int main(int argc,char**argv) {
    if(argc!=3)return 2;
    const string base=argv[1];
    int stride=stoi(argv[2]);
    ifstream in(base+".dat");auto data=read_input(in);
    const auto& h=data.header;
    ifstream mask(base+".alive.bin",ios::binary);
    vector<char> alive((istreambuf_iterator<char>(mask)),{});
    if(alive.size()!=h.row_count)throw runtime_error("bad mask size");
    prepare_tail_differences(data);
    ParentGrid grid(data.bands);
    cout<<"mask,method,cells,rows,entered_direct,pair_tests,direct_joins,failed_rows,disagreements\n";
    for(int sweep=0;sweep<2;sweep++){
        if(sweep)fill(alive.begin(),alive.end(),1);
        AdoptionIndex adoption(h,alive);
        vector<bool> before;
        for(bool direct:{false,true}){
            entered=pairs=joins=0;
            long long cells=0,rows=0,fail=0,diff=0;
            for(size_t id=0;id<h.row_count/h.type_count;id++){
                if((uint32_t(id)*2654435761u)%stride!=0)continue;
                size_t start=id*h.type_count;
                vector<int> requested;
                for(int k=0;k<h.type_count;k++)if(alive[start+k])requested.push_back(k);
                if(requested.empty())continue;
                auto row=decode_row(start,h);
                auto active=active_children(row,data,alive,&adoption);
                auto children=merge_child_bands(active,data.bands);
                auto covered=direct?direct_cell(row,data,children,grid,requested):
                                    normal_cell(row,data,children,grid,requested);
                cells++;
                for(int k:requested){
                    if(!direct)before.push_back(covered[k]);else diff+=covered[k]!=before.at(rows);
                    rows++;fail+=!covered[k];
                }
            }
            cout<<(sweep?"initial":"saved")<<","<<(direct?"direct":"normal")<<","<<cells<<","<<rows<<","<<entered<<","<<pairs<<","<<joins<<","<<fail<<","<<diff<<endl;
        }
    }
}
'''
(d/'sample.cpp').write_text(src)
