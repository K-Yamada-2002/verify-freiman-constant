# Timing the overlap test on fixed tables

The inputs are the two saved ordinary tables. Both methods check all adopted rows of each nonempty cell (an ordered pair of states and a ratio bin). Both keep the two binary searches for parent endpoints, the ordering of successors, the exact same direct overlap tests, and early termination. The alternative omits only unions based on a common parent point. The check for a single successor covering all requested rows is preserved.

The full runs time one six-worker scan for each method. They include child enumeration and merging, graph construction, and checking the requested rows. They exclude file I/O, setting up the common data, and the search that produced the adoption arrays. The order is reversed on the second table. The wall times are specific to this machine. The aggregate timing columns are sums over workers and must not be interpreted as wall times.

The paired run shares child generation between methods. Within each cell it times both calls to the graph test, alternating the order with cell index. The graph ratio divides the sums of per-cell durations. The ratio including child generation adds the same measured child generation cost to each sum.

The serial check repeats each method four times on the same deterministic sample of about 1% of cells, reversing the order between passes. The summary uses medians. Separate untimed instrumentation counts pairs that trigger the direct test on the sample, with both the saved mask and the initial mask of all rows. The initial mask is only a single search round.

Start in the repository root using Apple clang 17 or another C++17 compiler. The sources include the repository kernel. No certificate or production code changes are needed.

```sh
mkdir -p output/overlap-benchmark
cd output/overlap-benchmark
src=../../experiments/overlap-benchmark
python3 "$src/generate.py"
python3 "$src/sample.py"
c++ -std=c++17 -O3 -pthread -I. "$src/bench.cpp" -o bench
c++ -std=c++17 -O3 -pthread sample.cpp -o sample
c++ -std=c++17 -O3 -pthread -I. "$src/paired.cpp" -o paired
./bench ../../certificates/original 6 1 1 0 > original.csv
./bench ../../certificates/table 6 1 1 1 > table.csv
for family in original table; do
    ./bench ../../certificates/"$family" 1 101 4 0 > "$family-serial.csv"
    ./sample ../../certificates/"$family" 101 > "$family-counts.csv"
    ./paired ../../certificates/"$family" 6 > "$family-paired.csv"
done
python3 "$src/summarise.py"
```
