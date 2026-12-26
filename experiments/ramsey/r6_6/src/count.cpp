// Standalone counter using the search-engine bitmask routines.
#include "graph.hpp"

#include <iostream>

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "usage: count graph.g6\n";
        return 1;
    }
    Graph g;
    if (!load_graph_file(argv[1], g)) {
        std::cerr << "failed to read " << argv[1] << "\n";
        return 1;
    }
    long long k6 = 0, i6 = 0;
    long long sc = score66(g, &k6, &i6);
    std::cout << "count n=" << g.n << " edges=" << g.nedges() << " K6=" << k6 << " I6=" << i6
              << " score=" << sc << "\n";
    return sc == 0 ? 0 : 2;
}
