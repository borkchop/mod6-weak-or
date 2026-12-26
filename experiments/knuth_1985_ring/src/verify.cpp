// Independent exhaustive verifier.  Checks liveness, mutual exclusion,
// closure, convergence, fairness, and connectedness of the good cycle.
//
// Usage:
//   verify witness.json
//   verify --ms 2,2,2,3 rules.txt
//
// Exit 0 iff the system is valid.

#include "ring.hpp"
#include <iostream>

static std::vector<int> parse_ms(const std::string& s) {
    std::vector<int> ms;
    int v = 0; bool in = false;
    for (char ch : s) {
        if (ch >= '0' && ch <= '9') { v = v*10 + (ch-'0'); in = true; }
        else if (in) { ms.push_back(v); v = 0; in = false; }
    }
    if (in) ms.push_back(v);
    return ms;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: verify WITNESS.json\n");
        return 2;
    }
    Ring R;
    if (!load_witness_json(argv[1], R)) {
        fprintf(stderr, "failed to load %s\n", argv[1]);
        return 2;
    }
    VerifyResult vr = verify_rules(R);
    printf("ms=");
    for (int i = 0; i < R.n; ++i) printf("%s%d", i?",":"", R.ms[i]);
    printf(" product=%d configs=%d\n", R.P, R.P);
    printf("liveness_sinks=%d\n", vr.sinks);
    printf("cycle_length=%d\n", vr.cycle_length);
    printf("unfair_missing=%d\n", vr.unfair);
    printf("core=%d n_cycles_flag=%d\n", vr.bad_core, vr.n_cycles);
    printf("%s  %s\n", vr.ok ? "PASS" : "FAIL", vr.msg.c_str());
    if (vr.ok) {
        // Explicit six-property report.
        printf("property liveness: PASS (no sink among %d configs)\n", R.P);
        printf("property mutual_exclusion: PASS (cycle outdegree 1)\n");
        printf("property closure: PASS (unique cycle closed)\n");
        printf("property convergence: PASS (unique cycle, no sink => every schedule hits it)\n");
        printf("property fairness: PASS (all %d sites move)\n", R.n);
        printf("property connectedness: PASS (good set is one directed cycle)\n");
        printf("movers:");
        std::vector<int> cnt(R.n, 0);
        for (int m : vr.movers) cnt[m]++;
        for (int i = 0; i < R.n; ++i) printf(" %d", cnt[i]);
        printf("\n");
    }
    return vr.ok ? 0 : 1;
}
