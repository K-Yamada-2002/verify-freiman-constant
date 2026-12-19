"""Create a benchmark fork by removing only the union step using shared knots."""
from pathlib import Path
here=Path(__file__).resolve().parents[2]/'output/overlap-benchmark'
here.mkdir(parents=True, exist_ok=True)
s=(here/'../../kernel.cpp').read_text()
f=s[s.index('vector<bool> check_cell('):s.index('ScanResult scan_rows(')]
begin=f.index('    vector<size_t> owner(')
end=f.index('    vector<bool> covered =',begin)
direct=f[:begin]+f[end:]
(here/'direct.inc').write_text(direct.replace('check_cell(', 'direct_cell('))
