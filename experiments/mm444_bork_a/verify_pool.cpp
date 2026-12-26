// Independent exact Brent verification of a harvested JSONL pool.
#include "gf2.hpp"
#include <iostream>

int main(int argc, char** argv) {
    const char* path = argc > 1 ? argv[1] : "pool/rank47_pool.jsonl";
    std::ifstream in(path);
    if (!in) {
        std::cerr << "missing " << path << "\n";
        return 1;
    }
    std::string line;
    long long n = 0, bad = 0, rankbad = 0;
    int best = 999;
    while (std::getline(in, line)) {
        if (line.empty()) continue;
        Scheme S;
        if (!load_jsonl_line_terms(line, S)) {
            bad++;
            continue;
        }
        n++;
        if (S.r < best) best = S.r;
        if (S.r != 47) rankbad++;
        int fail = brent_failures(S);
        if (fail != 0 || !scheme_equals_matmul(S)) {
            bad++;
            if (bad <= 5) std::cerr << "FAIL line " << n << " rank=" << S.r << " brent=" << fail << "\n";
        }
    }
    std::cout << "checked=" << n << " bad=" << bad << " rank_ne_47=" << rankbad
              << " best_rank=" << best << "\n";
    return bad ? 1 : 0;
}
