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
