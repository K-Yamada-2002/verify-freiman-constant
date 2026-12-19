"""Generate an optional memoized version of V2 check_cell for the two ordinary grids."""
from pathlib import Path
here=Path(__file__).resolve().parent
root=here.parents[2]
out=root/'output/interval-01/preliminary'
out.mkdir(parents=True, exist_ok=True)
kernel=(root/'kernel.cpp').read_text()
cell=kernel[kernel.index("vector<bool> check_cell("):kernel.index("ScanResult scan_rows(")]
# Only side differences depend on the state and the endpoint IDs/positions.
# The parent ratio and the sign comparison are still evaluated in every bin.
memo=r"""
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
"""
code=(here/'search.cpp').read_text()
code=code.replace('h.extension_count<65536','h.extension_count<=256').replace('auto covered=check_cell(', 'auto covered=memo_cell(')
code=code.replace('int main(int argc,',memo+cell.replace('check_cell(', 'memo_cell(').replace('endpoint_geq(', 'memo_geq(')+'int main(int argc,')
(out/'memo_search.cpp').write_text(code)
