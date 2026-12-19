from pathlib import Path
d=Path(__file__).resolve().parent
out=d.parents[2]/'output/interval-01/preliminary'
orig=(out/'memo_search.cpp').read_text()
orig=orig.replace('uint16_t u,v;', 'uint8_t u,v,first,last;').replace('uint16_t(a.left_extension_id),uint16_t(a.right_extension_id)','uint8_t(a.left_extension_id),uint8_t(a.right_extension_id),0,0')
code=orig[:orig.index("vector<bool> memo_cell")] + (d/'cell.inc').read_text() + orig[orig.index("int main(int argc,"):]
code=code.replace('prepare_tail_differences(data);','prepare_tail_differences(data);\n    init_point(data);')
code=code.replace('if(bits!=arc.pieces){arc.pieces=bits;dirty=true;}', 'if(bits!=arc.pieces){arc.pieces=bits;arc.first=arc.last=0;dirty=true;}')
code=code[:code.index('                    requested.clear();')]+"""
                    next[cell]=certified(row,data,list,alive[cell]);
                    if((cell+round*73)%2048==0){
                        requested.clear();children.clear();
                        for(int i=0;i<32;i++)if((alive[cell]>>i)&1)requested.push_back(i);
                        for(auto &arc:list)append_pieces(arc,children);
                        auto covered=check_cell(row,data,children,grid,requested);
                        for(int i:requested) assert(covered[i]==bool((next[cell]>>i)&1));
                    }
                    ++work;tested+=__builtin_popcount(alive[cell]);
""" + code[code.index('                }\n            }\n            checks+=work;'):]
(out/'fast.cpp').write_text(code)
