// Classify rank-47 JSONL schemes by the GL(4,2)^3 / S3 neighbor-rank invariant.
#include "gf2.hpp"
#include <iostream>
#include <unordered_map>
#include <unordered_set>

static bool load_path(const char* path, std::vector<Scheme>& out) {
    std::ifstream in(path);
    if (!in) return false;
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty()) continue;
        Scheme S;
        if (!load_jsonl_line_terms(line, S)) continue;
        full_reduce(S);
        if (S.r == 47 && scheme_equals_matmul(S)) out.push_back(S);
    }
    return true;
}

int main(int argc, char** argv) {
    const char* seeds = argc > 1 ? argv[1] : "seeds/rank47.jsonl";
    const char* pool = argc > 2 ? argv[2] : "pool/rank47_pool.jsonl";
    std::vector<Scheme> Sseed, Spool;
    if (!load_path(seeds, Sseed)) {
        std::cerr << "missing " << seeds << "\n";
        return 1;
    }
    if (!load_path(pool, Spool)) {
        std::cerr << "missing " << pool << "\n";
        return 1;
    }
    std::unordered_set<std::string> seed_cls;
    std::unordered_map<std::string, int> seed_n, pool_n;
    for (auto& S : Sseed) {
        std::string c = neighbor_rank_sig(S);
        seed_cls.insert(c);
        seed_n[c]++;
    }
    int new_schemes = 0;
    std::unordered_set<uint64_t> seed_hash;
    for (auto& S : Sseed) seed_hash.insert(scheme_hash(S));
    int new_termsets = 0;
    for (auto& S : Spool) {
        std::string c = neighbor_rank_sig(S);
        pool_n[c]++;
        if (!seed_cls.count(c)) new_schemes++;
        if (!seed_hash.count(scheme_hash(S))) new_termsets++;
    }
    int new_cls = 0;
    for (auto& kv : pool_n) if (!seed_cls.count(kv.first)) new_cls++;
    std::cout << "seed_schemes=" << Sseed.size()
              << " seed_classes=" << seed_cls.size()
              << " pool_schemes=" << Spool.size()
              << " pool_classes=" << pool_n.size()
              << " new_classes=" << new_cls
              << " schemes_in_new_classes=" << new_schemes
              << " new_termsets_vs_seeds=" << new_termsets
              << "\n";
    std::vector<std::pair<int, std::string>> rows;
    for (auto& kv : pool_n) rows.push_back({kv.second, kv.first.substr(0, 24)});
    std::sort(rows.begin(), rows.end(), [](auto& a, auto& b) { return a.first > b.first; });
    for (auto& r : rows) std::cout << "class_size=" << r.first << " prefix=" << r.second << "\n";
    return 0;
}
