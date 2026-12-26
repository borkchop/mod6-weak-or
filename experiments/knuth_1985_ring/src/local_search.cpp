// Local search for a valid token-ring system on a fixed state vector.
// Mutates one rule entry at a time; scores with the exhaustive verifier.
//
// Usage: local_search MS [--seed S] [--iters N] [--restarts R] [--out W.json]
//                       [--init witness.json]

#include "ring.hpp"
#include <chrono>
#include <cmath>
#include <iostream>
#include <random>
#include <string>

static std::vector<int> parse_ms(const std::string& s) {
    std::vector<int> ms; int v=0; bool in=false;
    for (char ch: s) {
        if (ch>='0'&&ch<='9') { v=v*10+(ch-'0'); in=true; }
        else if (in) { ms.push_back(v); v=0; in=false; }
    }
    if (in) ms.push_back(v);
    return ms;
}

struct Entry { int i,a,x,b; };

static std::vector<Entry> all_entries(const Ring& R) {
    std::vector<Entry> e;
    for (int i = 0; i < R.n; ++i) {
        int ml = R.ms[(i-1+R.n)%R.n], mr = R.ms[(i+1)%R.n];
        for (int a=0;a<ml;++a) for (int x=0;x<R.ms[i];++x) for (int b=0;b<mr;++b)
            e.push_back({i,a,x,b});
    }
    return e;
}

static void random_rules(Ring& R, std::mt19937& rng) {
    for (int i = 0; i < R.n; ++i) {
        int ml = R.ms[(i-1+R.n)%R.n], mr = R.ms[(i+1)%R.n];
        std::uniform_int_distribution<int> dy(0, R.ms[i]-1);
        for (int a=0;a<ml;++a) for (int x=0;x<R.ms[i];++x) for (int b=0;b<mr;++b)
            R.set_rule(i,a,x,b, dy(rng));
    }
}

int main(int argc, char** argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: local_search MS [--seed S] [--iters N] [--restarts R] [--out F] [--init W.json]\n");
        return 2;
    }
    auto ms = parse_ms(argv[1]);
    uint64_t seed = 1;
    int iters = 200000;
    int restarts = 20;
    std::string outp, initp;
    for (int i = 2; i < argc; ++i) {
        std::string a = argv[i];
        if (a=="--seed" && i+1<argc) seed = strtoull(argv[++i], nullptr, 10);
        else if (a=="--iters" && i+1<argc) iters = atoi(argv[++i]);
        else if (a=="--restarts" && i+1<argc) restarts = atoi(argv[++i]);
        else if (a=="--out" && i+1<argc) outp = argv[++i];
        else if (a=="--init" && i+1<argc) initp = argv[++i];
    }
    Ring R; R.init_ms(ms);
    auto entries = all_entries(R);
    std::mt19937 rng(seed);
    auto t0 = std::chrono::steady_clock::now();
    int best_global = 1e9;
    VerifyResult best_vr;
    Ring bestR = R;

    for (int rst = 0; rst < restarts; ++rst) {
        if (!initp.empty() && rst == 0) {
            if (!load_witness_json(initp, R)) { fprintf(stderr, "bad init\n"); return 2; }
            if (R.ms != ms) {
                // Allow init with larger alphabets: project by clamping.
                Ring S = R;
                R.init_ms(ms);
                for (int i = 0; i < R.n; ++i) {
                    int ml = std::min(R.ms[(i-1+R.n)%R.n], S.ms[(i-1+S.n)%S.n]);
                    int mr = std::min(R.ms[(i+1)%R.n], S.ms[(i+1)%S.n]);
                    int mx = std::min(R.ms[i], S.ms[i]);
                    for (int a=0;a<R.ms[(i-1+R.n)%R.n];++a)
                        for (int x=0;x<R.ms[i];++x)
                            for (int b=0;b<R.ms[(i+1)%R.n];++b) {
                                int y = 0;
                                if (a<ml && x<mx && b<mr && i < S.n)
                                    y = S.get_rule(i, a, x, b) % R.ms[i];
                                else
                                    y = x;
                                R.set_rule(i,a,x,b,y);
                            }
                }
            }
        } else {
            R.init_ms(ms);
            random_rules(R, rng);
        }
        VerifyResult vr;
        int score = score_rules(R, &vr);
        int best = score;
        Ring cur = R;
        double T = 5.0;
        std::uniform_int_distribution<int> pick(0, (int)entries.size()-1);
        std::uniform_real_distribution<double> U(0,1);
        for (int it = 0; it < iters; ++it) {
            if (score == 0) break;
            Entry e = entries[pick(rng)];
            int old = R.get_rule(e.i, e.a, e.x, e.b);
            int ny = old;
            if (R.ms[e.i] == 2) ny = 1 - old;
            else {
                std::uniform_int_distribution<int> dy(0, R.ms[e.i]-2);
                ny = dy(rng);
                if (ny >= old) ny++;
            }
            R.set_rule(e.i, e.a, e.x, e.b, ny);
            VerifyResult vr2;
            int sc2 = score_rules(R, &vr2);
            int delta = sc2 - score;
            if (delta <= 0 || U(rng) < std::exp(-delta / std::max(T, 1e-6))) {
                score = sc2; vr = vr2;
                if (score < best) { best = score; cur = R; best_vr = vr; }
            } else {
                R.set_rule(e.i, e.a, e.x, e.b, old);
            }
            T *= 0.99995;
            if ((it+1) % 20000 == 0) {
                auto t1 = std::chrono::steady_clock::now();
                double sec = std::chrono::duration<double>(t1-t0).count();
                printf("restart %d iter %d score %d best %d sinks %d core %d unfair %d  %.1fs\n",
                       rst, it+1, score, best, vr.sinks, vr.bad_core, vr.unfair, sec);
                fflush(stdout);
            }
        }
        if (best < best_global) {
            best_global = best;
            bestR = cur;
            best_vr = verify_rules(bestR);
        }
        printf("restart %d done best_score %d global %d valid=%d\n",
               rst, best, best_global, best_vr.ok);
        fflush(stdout);
        if (best_global == 0) break;
        initp.clear();
    }
    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1-t0).count();
    printf("DONE best_score=%d valid=%d cycle=%d time=%.2fs\n",
           best_global, best_vr.ok, best_vr.cycle_length, sec);
    if (!outp.empty()) {
        write_witness_json(outp, bestR, best_vr, "local_search.cpp");
    }
    return best_vr.ok ? 0 : 1;
}
