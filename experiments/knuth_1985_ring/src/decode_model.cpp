// Decode a SAT model of cnf.cpp into a witness JSON and verify it.
// Usage: decode_model MS MODEL.txt OUT.json
// MODEL.txt contains DIMACS "v" lines or a list of true variables.

#include "ring.hpp"
#include <fstream>
#include <iostream>
#include <sstream>
#include <unordered_set>

static std::vector<int> parse_ms(const std::string& s) {
    std::vector<int> ms; int v=0; bool in=false;
    for (char ch: s) {
        if (ch>='0'&&ch<='9') { v=v*10+(ch-'0'); in=true; }
        else if (in) { ms.push_back(v); v=0; in=false; }
    }
    if (in) ms.push_back(v);
    return ms;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: decode_model MS MODEL OUT.json\n");
        return 2;
    }
    auto ms = parse_ms(argv[1]);
    Ring R; R.init_ms(ms);
    std::unordered_set<int> tru;
    std::ifstream in(argv[2]);
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty()) continue;
        std::stringstream ss(line[0]=='v' ? line.substr(1) : line);
        int v;
        while (ss >> v) if (v > 0) tru.insert(v);
    }
    int var = 1;
    int n = R.n;
    for (int i = 0; i < n; ++i) {
        int ml = ms[(i-1+n)%n], mr = ms[(i+1)%n];
        for (int a = 0; a < ml; ++a)
            for (int x = 0; x < ms[i]; ++x)
                for (int b = 0; b < mr; ++b) {
                    int chosen = -1, cnt = 0;
                    for (int y = 0; y < ms[i]; ++y) {
                        if (tru.count(var)) { chosen = y; ++cnt; }
                        ++var;
                    }
                    if (cnt != 1) {
                        fprintf(stderr, "rule not one-hot site %d (%d,%d,%d) cnt=%d\n",
                                i,a,x,b,cnt);
                        return 1;
                    }
                    R.set_rule(i, a, x, b, chosen);
                }
    }
    VerifyResult vr = verify_rules(R);
    write_witness_json(argv[3], R, vr, "complete SAT model decoded by decode_model.cpp");
    printf("%s %s cycle=%d\n", vr.ok ? "PASS" : "FAIL", vr.msg.c_str(), vr.cycle_length);
    return vr.ok ? 0 : 1;
}
