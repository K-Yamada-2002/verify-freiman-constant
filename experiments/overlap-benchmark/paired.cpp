// Reuse exactly the same successor list for both methods. Reverse which
// method runs first in alternate cells to offset cache and thermal effects.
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
    if(argc!=3)return 2;
    const string base=argv[1]; int workers=stoi(argv[2]);
    ifstream in(base+".dat");auto data=read_input(in);
    const auto& h=data.header;
    ifstream mask(base+".alive.bin",ios::binary);
    vector<char> alive((istreambuf_iterator<char>(mask)),{});
    if(alive.size()!=h.row_count)throw runtime_error("bad mask size");
    prepare_tail_differences(data);
    ParentGrid grid(data.bands); AdoptionIndex adoption(h,alive);
    atomic<size_t> cur(0); vector<thread> pool;
    vector<array<Stats,2>> stats(workers);
    cout<<"method,workers,cells,rows,children,failed_rows,aggregate_children_s,aggregate_graph_s\n";
    for(int j=0;j<workers;j++)pool.emplace_back([&,j](){
        array<Stats,2> both{};
        const size_t n=h.row_count/h.type_count;
        for(;;){
            size_t b=cur.fetch_add(16);
            if(b>=n)break;
            if(b%32768==0)cerr<<b<<"/"<<n<<endl;
            for(size_t i=b;i<min(b+16,n);i++){
                size_t start=i*h.type_count;
                vector<int> requested;
                for(int k=0;k<h.type_count;k++)if(alive[start+k])requested.push_back(k);
                if(requested.empty())continue;
                auto row=decode_row(start,h);
                auto t0=Clock::now();
                auto active=active_children(row,data,alive,&adoption);
                auto children=merge_child_bands(active,data.bands);
                auto build=chrono::duration<double>(Clock::now()-t0).count();
                for(int pass=0;pass<2;pass++){
                    int mode=(i+pass)%2;
                    auto t1=Clock::now();
                    auto covered=mode?direct_cell(row,data,children,grid,requested):
                                      check_cell(row,data,children,grid,requested);
                    auto t2=Clock::now();
                    auto& stat=both[mode];
                    stat.count++;stat.vertices+=children.size();stat.rows+=requested.size();
                    for(int k:requested)if(!covered[k])stat.failed++;
                    stat.construct+=build;
                    stat.graph+=chrono::duration<double>(t2-t1).count();
                }
            }
        }
        stats[j]=both;
    });
    for(auto &t:pool)t.join();
    for(int mode=0;mode<2;mode++){
        Stats sum;
        for(auto &v:stats){auto&s=v[mode];sum.count+=s.count;sum.rows+=s.rows;sum.failed+=s.failed;
            sum.vertices+=s.vertices;sum.construct+=s.construct;sum.graph+=s.graph;}
        cout<<(mode?"direct":"normal")<<","<<workers<<","<<sum.count<<","<<sum.rows<<","<<sum.vertices<<","<<sum.failed<<","<<setprecision(10)<<sum.construct<<","<<sum.graph<<endl;
    }
}
