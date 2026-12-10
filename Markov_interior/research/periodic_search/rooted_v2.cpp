#define main original_main
#include "kernel.cpp"
#undef main
#include <map>
#include <queue>
#include <unordered_map>
#include <unordered_set>
#include <optional>
#include <set>

struct Candidate {
    Endpoint low, high;
    vector<size_t> requirements;
    int cost;
};

size_t encode(const ActiveChild& a, int bin, const Header& h) {
    return (((size_t(a.left_state_id) * h.state_count + a.right_state_id) * h.bin_count
             + (bin - h.low)) * h.type_count + a.type_id);
}

vector<Candidate> candidates_for(const vector<ActiveChild>& active, const InputData& data,
                                 const vector<char>& status) {
    map<pair<int,int>, vector<ActiveChild>> groups;
    for (auto a : active) groups[{a.left_extension_id,a.right_extension_id}].push_back(a);
    vector<Candidate> candidates;
    for (auto& [words, types] : groups) {
        sort(types.begin(), types.end(), [&](auto a, auto b){
            const auto& x = data.bands[a.type_id];
            const auto& y = data.bands[b.type_id];
            if (x.lower_numerator() != y.lower_numerator())
                return x.lower_numerator() < y.lower_numerator();
            return x.upper_numerator() > y.upper_numerator();
        });
        for (bool settled_only : {true, false}) {
            vector<ActiveChild> admitted;
            for (auto d : types) {
                bool settled = true;
                for (int b=d.first_bin; b<=d.last_bin; ++b)
                    settled &= status[encode(d,b,data.header)] >= 2;
                if (!settled_only || settled) admitted.push_back(d);
            }
            size_t k=0;
            while(k<admitted.size()) {
                auto iv = data.bands[admitted[k].type_id];
                int64_t low=iv.lower_numerator(), high=iv.upper_numerator();
                vector<size_t> deps;
                auto add = [&](const auto& a) {
                    for (int b=a.first_bin; b<=a.last_bin; ++b)
                        deps.push_back(encode(a,b,data.header));
                };
                add(admitted[k++]);
                while(k<admitted.size()) {
                    const auto& v=data.bands[admitted[k].type_id];
                    if(v.lower_numerator()>high) break;
                    if(v.upper_numerator()>high) { high=v.upper_numerator(); add(admitted[k]); }
                    ++k;
                }
                int cost=0;
                for(auto i:deps) cost+=status[i]<2;
                if (settled_only || cost>0)
                    candidates.push_back({{words.first,words.second,low},
                                          {words.first,words.second,high},move(deps),cost});
            }
        }
    }
    return candidates;
}

optional<vector<size_t>> find_path(const vector<Candidate>& candidates, const Row& row,
                                  const InputData& data) {
    const auto& band=data.bands[row.type_id];
    Endpoint low{0,0,band.lower_numerator()}, high{0,0,band.upper_numerator()};
    const int n=candidates.size(), inf=numeric_limits<int>::max();
    vector<int> previous(n,-1), distance(n,inf);
    priority_queue<pair<int,int>, vector<pair<int,int>>, greater<pair<int,int>>> q;
    for (int i=0;i<n;++i) if (endpoint_geq(low,candidates[i].low,row,data)) {
        distance[i]=1+10*candidates[i].cost;
        q.emplace(distance[i],i);
    }
    while(!q.empty()) {
        auto [cost,i]=q.top();q.pop();
        if (cost!=distance[i]) continue;
        const auto& x=candidates[i];
        if (endpoint_geq(x.high,high,row,data)) {
            vector<size_t> deps;
            for(;i!=-1;i=previous[i])
                deps.insert(deps.end(),candidates[i].requirements.begin(),candidates[i].requirements.end());
            sort(deps.begin(),deps.end());deps.erase(unique(deps.begin(),deps.end()),deps.end());
            return deps;
        }
        for(int j=0;j<n;++j) {
            const auto& y=candidates[j];
            int next=cost+1+10*y.cost;
            if (next>=distance[j]) continue;
            if(!endpoint_geq(x.high,y.low,row,data) || !endpoint_geq(y.high,x.low,row,data)) continue;
            distance[j]=next;previous[j]=i;q.emplace(next,j);
        }
    }
    return nullopt;
}

int main(int argc,char** argv) {
    if(argc<7){cerr<<"data seed output root-cell target-type-count work-limit\n";return 2;}
    ifstream in(argv[1]);auto data=read_input(in);
    const auto& h=data.header;
    size_t root=stoull(argv[4])*h.type_count, target=stoull(argv[5]), limit=stoull(argv[6]);
    if(root+target>=h.row_count||target>=size_t(h.type_count))return 2;
    vector<char> alive(h.row_count,1),status(h.row_count);
    if(string(argv[2])!="-") {
        ifstream seed(argv[2],ios::binary);
        seed.read(status.data(),status.size());
        if(!seed||seed.peek()!=EOF)return 2;
        for(char& s:status) s=s?3:0;
    }
    vector<size_t> pending;
    unordered_map<size_t,vector<size_t>> uses, parents;
    auto queue=[&](size_t i){if(!status[i]&&alive[i]){status[i]=1;pending.push_back(i);}};
    for(size_t i=target;i>=1;--i)queue(root+i);
    prepare_tail_differences(data);
    const ParentGrid grid(data.bands);
    size_t work=0,rejected=0;
    while(!pending.empty()&&work<limit) {
        size_t i=pending.back();pending.pop_back();
        if(status[i]!=1||!alive[i])continue;
        const Row row=decode_row(i,h);
        auto active=active_children(row,data,alive);
        auto candidates=candidates_for(active,data,status);
        auto witness=find_path(candidates,row,data);
        ++work;
        if(work%1000==0) cerr<<"checks "<<work<<" pending "<<pending.size()<<" witnesses "<<uses.size()<<" removed "<<rejected<<"\n";
        if(witness) {
            status[i]=2;uses[i]=*witness;
            for(auto j:*witness){if(status[j]!=3)parents[j].push_back(i);}
            for(auto j:*witness)queue(j);
            continue;
        }
        if (check_cell(row,data,merge_child_bands(active,data.bands),grid,{row.type_id})[row.type_id]) {
            cerr<<"UNKNOWN: unable to extract a witness accepted by V2\n";return 3;
        }
        alive[i]=0;status[i]=0;++rejected;
        if(root<i&&i<=root+target){
            cerr<<"REJECTED root type "<<row.type_id<<" after "<<work<<" checks and "<<rejected<<" deletions\n";
            return 1;
        }
        for(auto j:parents[i]) {
            if(status[j]==2&&binary_search(uses[j].begin(),uses[j].end(),i)){
                status[j]=0;uses.erase(j);queue(j);
            }
        }
    }
    if(!pending.empty()){
        cerr<<"UNKNOWN: limit; "<<work<<" checks, "<<uses.size()<<" current witnesses, "<<rejected<<" deletions\n";
        return 3;
    }
    for(size_t i=root+1;i<=root+target;++i)if(status[i]<2)return 2;
    // Take only witnesses reachable from the target. Unreachable provisional rows
    // may have dependencies rejected after they were displaced.
    vector<char> proposed(status.size());
    for(size_t i=0;i<status.size();++i) proposed[i]=(status[i]==3);
    pending.clear();
    for(size_t i=root+1;i<=root+target;++i)pending.push_back(i);
    while(!pending.empty()){
        size_t i=pending.back();pending.pop_back();
        if(proposed[i])continue;
        if(status[i]!=2) return 2;
        proposed[i]=1;
        for(auto j:uses.at(i))pending.push_back(j);
    }
    ofstream output(argv[3],ios::binary);output.write(proposed.data(),proposed.size());
    cerr<<"CANDIDATE: "<<count(proposed.begin(),proposed.end(),1)<<" rows after "<<work<<" checks and "<<rejected<<" deletions\n";
}
