// For the regular 48-bit tables. Benchmark both algorithms on the same cells.
#define main stock_main
#include "../../kernel.cpp"
#undef main
#include "direct.inc"
#include <atomic>
#include <thread>
#include <iomanip>
#include <array>
using Clock=chrono::steady_clock;
struct Stats{
    long long count=0,rows=0,vertices=0,failed=0;
    double graph=0,construct=0;
};
int main(int argc,char**argv){
    if(argc!=6) return 2;
    string base=argv[1];
    int workers=stoi(argv[2]),stride=stoi(argv[3]),repeat=stoi(argv[4]);
    bool directFirst=stoi(argv[5]);
    ifstream in(base+".dat"); auto data=read_input(in);
    const auto& h=data.header;
    ifstream mask(base+".alive.bin",ios::binary);
    vector<char> alive((istreambuf_iterator<char>(mask)),{});
    if(alive.size()!=h.row_count)throw runtime_error("bad mask size");
    auto init=Clock::now();
    prepare_tail_differences(data);
    ParentGrid grid(data.bands);
    AdoptionIndex adoption(h,alive);
    auto setup=chrono::duration<double>(Clock::now()-init).count();
    const int n=h.row_count/h.type_count;
    vector<int> tasks;
    for(int id=0;id<n;id++){
        int start=id*h.type_count;
        if((stride==1||((uint32_t(id)*2654435761u)%stride==0))&&
           find(alive.begin()+start,alive.begin()+start+h.type_count,1)!=alive.begin()+start+h.type_count)
            tasks.push_back(id);
    }
    cout<<"pass,method,workers,stride,cells,rows,children,failed_rows,wall_s,setup_s,aggregate_children_s,aggregate_graph_s\n";
    for(int pass=0;pass<repeat;pass++)for(int turn=0;turn<2;turn++){
        // Reverse the order between consecutive pairs of runs.
        bool direct=(pass+turn+directFirst)%2;
        atomic<size_t> cur(0); vector<thread> pool;
        vector<Stats> stats(workers);
        auto begin=Clock::now();
        for(int j=0;j<workers;j++)pool.emplace_back([&,j](){
            Stats stat;
            for(;;){
                size_t b=cur.fetch_add(16);
                if(b>=tasks.size())break;
                if(b%16384==0)cerr<<(direct?"direct":"normal")<<" "<<b<<"/"<<tasks.size()<<endl;
                for(size_t i=b;i<min(b+16,tasks.size());i++){
                    size_t start=tasks[i]*h.type_count;
                    vector<int> requested;
                    for(int k=0;k<h.type_count;k++)if(alive[start+k])requested.push_back(k);
                    auto row=decode_row(start,h);
                    auto t0=Clock::now();
                    auto active=active_children(row,data,alive,&adoption);
                    auto children=merge_child_bands(active,data.bands);
                    auto t1=Clock::now();
                    auto covered=direct?direct_cell(row,data,children,grid,requested):
                                        check_cell(row,data,children,grid,requested);
                    auto t2=Clock::now();
                    stat.count++;stat.vertices+=children.size();
                    stat.rows+=requested.size();
                    for(int k:requested)if(!covered[k])stat.failed++;
                    stat.construct+=chrono::duration<double>(t1-t0).count();
                    stat.graph+=chrono::duration<double>(t2-t1).count();
                }
            }
            stats[j]=stat;
        });
        for(auto &t:pool)t.join();
        double wall=chrono::duration<double>(Clock::now()-begin).count();
        Stats sum;for(auto&s:stats){sum.count+=s.count;sum.rows+=s.rows;sum.failed+=s.failed;
            sum.vertices+=s.vertices;sum.construct+=s.construct;sum.graph+=s.graph;}
        cout<<pass<<","<<(direct?"direct":"normal")<<","<<workers<<","<<stride<<","<<sum.count<<","<<sum.rows<<","<<sum.vertices<<","<<sum.failed<<","<<setprecision(10)<<wall<<","<<setup<<","<<sum.construct<<","<<sum.graph<<endl;
    }
}
