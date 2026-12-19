// Local experiment for the ordinary 32-type tables. Include the V2 input
// reader and interval primitives. Compare a sample of cells to V2 check_cell
// in each round, then replay the final mask externally with the stock verifier.
#include <atomic>
#include <thread>
#include <cassert>
#include <numeric>
#include <tuple>
#define main v2_entry_point
#include "../../kernel.cpp"
#undef main

// One arc per admissible extension pair, before checking adoption.
// A bit in pieces is one of the 32 subintervals between successive knots.
struct Arc { unsigned begin, end, pieces; uint8_t u,v,first,last; };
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


struct CachedSide { int64_t value; uint64_t key; };
static inline int64_t side_lower(int state, int a, int64_t x, int b, int64_t y, const InputData& data){
    static thread_local CachedSide cache[65536];
    uint64_t key=((((uint64_t(state)+1)*256+a)*256+b)*33+x/unit)*33+y/unit;
    auto &slot=cache[(key*11400714819323198485ull)>>48];
    if(slot.key!=key){
        slot.value=side_endpoint_difference(data.states[state],a,x,b,y).lower_numerator();
        slot.key=key;
    }
    return slot.value;
}
static inline bool memo_geq(const Endpoint& a,const Endpoint& b,const Row& row,const InputData& data){
    auto l=side_lower(row.left_state_id,a.left_extension_id,a.position,b.left_extension_id,b.position,data);
    auto r=side_lower(row.right_state_id,a.right_extension_id,a.position,b.right_extension_id,b.position,data);
    size_t k=row.bin-data.header.low;
    // The ratio is positive, so the lower product uses the lower right difference.
    int64_t q=r<0 ? data.ratio_cuts[k+1].upper_numerator() : data.ratio_cuts[k].lower_numerator();
    // l + floor(q*r/D) >= 0 iff l*D + q*r >= 0, exactly.
    return __int128_t(l)*DENOMINATOR+__int128_t(q)*r>=0;
}
// Bound the positions at a single common corner, for pruning disjoint
// pairs only. All accepted edges still need both uniform inequalities.
struct Limits {int64_t lo,hi;};
static Limits pos[32][256][33];
void init_point(const InputData &data){
    assert(data.header.state_count<=32);
    for(int k=0;k<data.header.state_count;k++){
        StateData st=data.states[k]; st.tail_differences.clear();
        st.r_bounds=st.r_bounds.lower_point();
        for(auto &x:st.endpoints)x=x.lower_point();
        for(int j=0;j<data.header.extension_count;j++){
            auto &e=st.transitions[j]; if(e.child_id<0)continue;
            Interval low=normalized_tail_difference(st,e.lower_endpoint_id,st.anchor_id);
            Interval high=normalized_tail_difference(st,e.upper_endpoint_id,st.anchor_id);
            for(int i=0;i<=32;i++){
                WeightedIntervalSum z;z.add((32-i)*unit,low);z.add(i*unit,high);
                auto iv=z.value();
                pos[k][j][i]={iv.lower_numerator(),iv.upper_numerator()};
            }
        }
    }
}
static inline Bits span(int lo,int hi){
    if(hi-lo<2)return 0;
    if(hi-lo==32)return ~Bits(0);
    return ((Bits(1)<<(hi-lo-1))-1)<<(lo+1);
}
struct Node {
    uint8_t u,v,lo,hi;
    int first,last,root;
    Endpoint left()const{return {u,v,lo*unit};}
    Endpoint right()const{return {u,v,hi*unit};}
};
struct Place{int64_t lo,hi; int index;};
Bits certified(const Row& row,const InputData& data,vector<Arc>& arcs,Bits requested){
    static thread_local vector<Node> nodes;
    static thread_local vector<Place> places;
    nodes.clear();places.clear();
    int owner[33];fill(owner,owner+33,-1);
    auto find=[&](int id){
        while(nodes[id].root!=id){nodes[id].root=nodes[nodes[id].root].root;id=nodes[id].root;}
        return id;
    };
    Bits ok=0;
    auto join=[&](int a,int b){
        a=find(a);b=find(b);if(a==b)return;
        nodes[b].root=a;
        auto &v=nodes[a];v.first=min(v.first,nodes[b].first);v.last=max(v.last,nodes[b].last);
        ok|=span(v.first,v.last);
    };
    for(auto &arc:arcs){
        Bits bits=arc.pieces;
        while(bits){
            int lo=__builtin_ctz(bits);
            Bits rest=(~bits)&(~Bits(0)<<lo);
            int hi=rest ? __builtin_ctz(rest):32;
            int id=nodes.size();
            Node v{arc.u,arc.v,uint8_t(lo),uint8_t(hi),0,0,id};
            // Store knot searches for the first merged interval of this arc.
            // A change to its set of unit subintervals invalidates the cache.
            if(bits==arc.pieces && arc.first){
                v.first=arc.first-1;v.last=arc.last-1;
            }else{
                int a=0,b=33;
                while(a<b){
                    int j=(a+b)/2;
                    if(memo_geq({0,0,j*unit},v.left(),row,data))b=j;else a=j+1;
                }
                v.first=a;a=0;b=33;
                while(a<b){
                    int j=(a+b)/2;
                    if(memo_geq(v.right(),{0,0,j*unit},row,data))a=j+1;else b=j;
                }
                v.last=a-1;
                if(bits==arc.pieces){arc.first=v.first+1;arc.last=v.last+1;}
            }
            nodes.push_back(v);
            if(v.first<=v.last){
                ok|=span(v.first,v.last);
                for(int k=v.first;k<=v.last;k++){
                    if(owner[k]<0)owner[k]=id;
                    else join(id,owner[k]);
                }
                if((ok&requested)==requested)return requested;
            }
            bits=hi==32 ? 0 : (bits&(~Bits(0)<<hi));
        }
    }
    int64_t q=data.ratio_cuts[row.bin-data.header.low].lower_numerator();
    for(int i=0;i<(int)nodes.size();i++){
        const Node& v=nodes[i];
        auto l=pos[row.left_state_id][v.u],r=pos[row.right_state_id][v.v];
        int64_t lo=l[v.lo].lo+int64_t((__int128_t(q)*r[v.lo].lo)>>48);
        int64_t hi=l[v.hi].hi+int64_t((__int128_t(q)*r[v.hi].hi+DENOMINATOR-1)>>48);
        places.push_back({lo,hi,i});
    }
    sort(places.begin(),places.end(),[](auto &a,auto &b){return a.lo<b.lo;});
    for(int i=0;i<(int)places.size();i++){
        int a=places[i].index;
        for(int j=i+1;j<(int)places.size()&&places[j].lo<=places[i].hi;j++){
            int b=places[j].index;
            if(find(a)==find(b))continue;
            if(memo_geq(nodes[a].right(),nodes[b].left(),row,data) &&
               memo_geq(nodes[b].right(),nodes[a].left(),row,data)){
                join(a,b);
                if((ok&requested)==requested)return requested;
            }
        }
    }
    return ok&requested;
}
int main(int argc, char** argv){
    assert(argc==4);
    Arguments args=parse_args(3,argv);
    ifstream fin(args.input_path);
    InputData data=read_input(fin);
    auto h=data.header;
    assert(h.type_count==32 && h.extension_count<=256);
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
    init_point(data);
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
                                        uint8_t(a.left_extension_id),uint8_t(a.right_extension_id),0,0});
                        }
                        sort(list.begin(),list.end(),[](auto& a,auto& b){return tie(a.u,a.v)<tie(b.u,b.v);});
                    }
                    bool dirty=round==1;
                    for(auto &arc:list){
                        Bits types=alive[arc.begin];
                        for(unsigned j=arc.begin+1;types && j<=arc.end;j++) types&=alive[j];
                        Bits bits=merged(types);
                        if(bits!=arc.pieces){arc.pieces=bits;arc.first=arc.last=0;dirty=true;}
                    }
                    // With identical merged successors, all surviving requests still pass.
                    if(!dirty)continue;

                    next[cell]=certified(row,data,list,alive[cell]);
                    if((cell+round*73)%2048==0){
                        requested.clear();children.clear();
                        for(int i=0;i<32;i++)if((alive[cell]>>i)&1)requested.push_back(i);
                        for(auto &arc:list)append_pieces(arc,children);
                        auto covered=check_cell(row,data,children,grid,requested);
                        for(int i:requested) assert(covered[i]==bool((next[cell]>>i)&1));
                    }
                    ++work;tested+=__builtin_popcount(alive[cell]);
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
