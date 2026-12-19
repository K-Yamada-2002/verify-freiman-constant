// Local experiment. Reuse the V2 kernel's bin mapping and coverage test.
#include <atomic>
#include <thread>
#include <cassert>
#include <numeric>
#include <tuple>
#define main v2_entry_point
#include "../../../kernel.cpp"
#undef main

// One arc per admissible extension pair, before checking adoption.
// A bit in pieces is one of the 32 subintervals between successive knots.
struct Arc { unsigned begin, end, pieces; uint16_t u,v; };
using Bits=uint32_t;
static constexpr int64_t unit=DENOMINATOR/32;
static Bits merged(Bits mask) {
    return mask&1 ? ~Bits(0) : (mask>>1)|mask;
}
static void append_pieces(const Arc &a, vector<ChildInterval>& children){
    Bits bits=a.pieces;
    while(bits){
        int lo=__builtin_ctz(bits);
        Bits rest=(~bits)&(~Bits(0)<<lo);
        int hi=rest ? __builtin_ctz(rest):32;
        children.push_back({a.u,a.v,Interval::from_numerators(lo*unit,hi*unit)});
        bits=hi==32 ? 0 : (bits&(~Bits(0)<<hi));
    }
}

int main(int argc, char** argv){
    assert(argc==4);
    Arguments args=parse_args(3,argv);
    ifstream fin(args.input_path);
    InputData data=read_input(fin);
    auto h=data.header;
    assert(h.type_count==32 && h.extension_count<65536);
    ParentGrid grid(data.bands);
    for(int i=0;i<32;i++){
        assert(grid.types[i].first==(i?i-1:0) && grid.types[i].last==(i?i+1:32));
    }
    // All types share the same mapped bin ranges. Ask for type 0 only.
    InputData geometry=data;
    geometry.header.type_count=1;
    int n=h.row_count/32;
    vector<char> ones(n,1);
    prepare_tail_differences(data);
    vector<vector<Arc>> arcs(n);
    vector<Bits> alive(n,~Bits(0)), next(n);
    int workers=stoi(argv[3]);
    SearchResult result;
    auto &report=result.report;
    report.round_counts.push_back(h.row_count);
    auto start=chrono::steady_clock::now();
    for(int round=1;;++round){
        atomic<int> task{0}, checks{0};
        atomic<long long> rows{0};
        vector<thread> threads;
        for(int t=0;t<workers;t++)threads.emplace_back([&]{
            vector<ChildInterval> children;
            vector<int> requested;
            int work=0;long long tested=0;
            while(true){
                int first=task.fetch_add(32);
                if(first>=n)break;
                for(int cell=first;cell<min(first+32,n);cell++){
                    next[cell]=alive[cell];
                    if(!alive[cell])continue;
                    auto row=decode_row(size_t(cell)*32,h);
                    auto &list=arcs[cell];
                    if(round==1){
                        auto choices=active_children(row,geometry,ones);
                        list.reserve(choices.size());
                        for(auto &a:choices){
                            int base=(a.left_state_id*h.state_count+a.right_state_id)*h.bin_count-h.low;
                            list.push_back({unsigned(base+a.first_bin),unsigned(base+a.last_bin),0,
                                        uint16_t(a.left_extension_id),uint16_t(a.right_extension_id)});
                        }
                        sort(list.begin(),list.end(),[](auto& a,auto& b){return tie(a.u,a.v)<tie(b.u,b.v);});
                    }
                    bool dirty=round==1;
                    for(auto &arc:list){
                        Bits types=alive[arc.begin];
                        for(unsigned j=arc.begin+1;types && j<=arc.end;j++) types&=alive[j];
                        Bits bits=merged(types);
                        if(bits!=arc.pieces){arc.pieces=bits;dirty=true;}
                    }
                    // With identical merged successors, all surviving requests still pass.
                    if(!dirty)continue;
                    requested.clear();children.clear();
                    for(int i=0;i<32;i++)if((alive[cell]>>i)&1)requested.push_back(i);
                    for(auto &arc:list)append_pieces(arc,children);
                    auto covered=check_cell(row,data,children,grid,requested);
                    for(int i:requested)if(!covered[i]) next[cell]&=~(Bits(1)<<i);
                    ++work;tested+=requested.size();
                }
            }
            checks+=work;rows+=tested;
        });
        for(auto& th:threads)th.join();
        alive.swap(next);
        size_t remaining=0;
        for(auto bits:alive)remaining+=__builtin_popcount(bits);
        report.checked_rows+=rows; report.checked_cells+=checks;
        report.adopted_rows=remaining;
        bool stable=remaining==report.round_counts.back();
        report.round_counts.push_back(remaining);
        cerr<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"s round "<<round<<" checked "<<checks<<" remaining "<<remaining<<endl;
        if(stable || !remaining){report.closed_family_found=stable && remaining;break;}
    }
    for(auto bits:alive)for(int i=0;i<32;i++)result.alive.push_back((bits>>i)&1);
    write_adoption_array(args,result.alive);
    write_report(args,report);
}
