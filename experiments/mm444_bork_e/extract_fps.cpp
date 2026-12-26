// Extract the five PR #232 neighbor-rank fingerprints. Seeds are used only as
// class labels; they are never descent or ALS initializers.
#include "gf2.hpp"
#include <iostream>
#include <unordered_map>
#include <unordered_set>

int main(int argc, char** argv) {
    const char* path = argc > 1 ? argv[1] : "/tmp/pr232_rank47_seeds.jsonl";
    std::ifstream in(path);
    if (!in) {
        std::cerr << "missing " << path << "\n";
        return 1;
    }
    std::unordered_map<std::string, int> cls;
    std::string line;
    int n = 0, bad = 0;
    while (std::getline(in, line)) {
        if (line.empty()) continue;
        Scheme S;
        if (!load_jsonl_line_terms(line, S)) { bad++; continue; }
        full_reduce(S);
        if (S.r != 47 || !scheme_equals_matmul(S)) { bad++; continue; }
        cls[neighbor_rank_sig(S)]++;
        n++;
    }
    std::cout << "verified_seeds=" << n << " bad=" << bad << " classes=" << cls.size() << "\n";
    int i = 0;
    for (auto& kv : cls) {
        std::cout << "CLASS " << i << " size=" << kv.second << "\n";
        std::cout << kv.first << "\n";
        i++;
    }
    return cls.size() == 5 ? 0 : 2;
}
