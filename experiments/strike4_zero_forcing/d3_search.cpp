// Complete / heuristic partner search.
// b(0)=0, deg(b)<=D, b(x) != 0 for every listed nonzero point.
// Build: g++ -O3 -std=c++17 d3_search.cpp -o d3_search
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <signal.h>
#include <unistd.h>

using namespace std;

static volatile sig_atomic_t timed_out = 0;
static void on_alarm(int) { timed_out = 1; }

static int N, M, D;
static vector<int> pts, monos;
static vector<vector<int>> supp; // for each point, monomial indices it contains
static long long nodes = 0, budget = 0;
static bool found = false, incomplete = false;
static vector<int> best_coef;

static inline int mod3(int x) { x %= 3; return x < 0 ? x + 3 : x; }
static inline int wt(int x) { return __builtin_popcount((unsigned)x); }

struct State {
    vector<int> coef;     // -1 unassigned
    vector<int> partial;  // current sum for each point, assigned monomials only
    vector<int> left;     // unassigned supporting monomials per point
};

static bool propagate(State &st, vector<pair<int,int>> &trail) {
    // Force values when a point has one monomial left.
    bool changed = true;
    while (changed) {
        changed = false;
        for (int i = 0; i < (int)pts.size(); i++) {
            if (st.left[i] == 0) {
                if (mod3(st.partial[i]) == 0) return false;
                continue;
            }
            if (st.left[i] != 1) continue;
            int j = -1;
            for (int idx : supp[i]) if (st.coef[idx] < 0) { j = idx; break; }
            if (j < 0) continue;
            int forbidden = mod3(-st.partial[i]); // value that makes sum 0
            int choices[2], nc = 0;
            for (int v = 0; v < 3; v++) if (v != forbidden) choices[nc++] = v;
            // cannot force a unique value; two choices remain
            (void)choices;
            (void)nc;
            (void)j;
        }
        // unit-force only when exactly one admissible value
        for (int i = 0; i < (int)pts.size(); i++) {
            if (st.left[i] != 1) continue;
            int j = -1;
            for (int idx : supp[i]) if (st.coef[idx] < 0) { j = idx; break; }
            if (j < 0) { if (mod3(st.partial[i]) == 0) return false; continue; }
            int forbidden = mod3(-st.partial[i]);
            int only = -1, cnt = 0;
            for (int v = 0; v < 3; v++) if (v != forbidden) { only = v; cnt++; }
            // two values always remain if forbidden is one of 0,1,2? 
            // forbidden is a single residue, so TWO values remain. Never unique!
            (void)only; (void)cnt;
        }
    }
    (void)trail;
    return true;
}

static void rec(State &st, int start) {
    if (found || timed_out || incomplete) return;
    if (budget > 0 && nodes >= budget) { incomplete = true; return; }
    nodes++;
    if (!propagate(st, *(vector<pair<int,int>>*)nullptr)) return;

    // pick next unassigned monomial: prefer one that closes many points
    int jbest = -1, best_score = -1;
    for (int j = 0; j < (int)monos.size(); j++) {
        if (st.coef[j] >= 0) continue;
        int score = 0;
        for (int i = 0; i < (int)pts.size(); i++) {
            if (st.left[i] == 1) {
                for (int idx : supp[i]) if (idx == j) { score += 3; break; }
            } else if (st.left[i] == 2) {
                for (int idx : supp[i]) if (idx == j) { score += 1; break; }
            }
        }
        if (score > best_score) { best_score = score; jbest = j; }
    }
    if (jbest < 0) {
        for (int i = 0; i < (int)pts.size(); i++)
            if (mod3(st.partial[i]) == 0) return;
        found = true;
        best_coef = st.coef;
        return;
    }
    (void)start;
    int j = jbest;
    // value order: 1,2,0 often better for partners
    int order[3] = {1, 2, 0};
    for (int t = 0; t < 3; t++) {
        int v = order[t];
        // apply
        st.coef[j] = v;
        vector<int> touched;
        for (int i = 0; i < (int)pts.size(); i++) {
            bool hit = false;
            for (int idx : supp[i]) if (idx == j) { hit = true; break; }
            if (!hit) continue;
            st.partial[i] = mod3(st.partial[i] + v);
            st.left[i]--;
            touched.push_back(i);
        }
        bool bad = false;
        for (int i : touched) if (st.left[i] == 0 && mod3(st.partial[i]) == 0) { bad = true; break; }
        if (!bad) rec(st, 0);
        // undo
        for (int i : touched) {
            st.partial[i] = mod3(st.partial[i] - v);
            st.left[i]++;
        }
        st.coef[j] = -1;
        if (found || timed_out || incomplete) return;
    }
}

static bool random_search(int trials, vector<int> &coef_out) {
    uint32_t rng = 0xA341316Cu ^ (uint32_t)(N * 911 + D * 17 + pts.size());
    auto rnd = [&]() { rng = rng * 1664525u + 1013904223u; return rng; };
    int C = (int)monos.size();
    vector<int> coef(C);
    auto ok = [&]() {
        for (int x : pts) {
            int s = 0;
            for (int j = 0; j < C; j++)
                if (coef[j] && (x & monos[j]) == monos[j]) s += coef[j];
            if (mod3(s) == 0) return false;
        }
        return true;
    };
    for (int t = 0; t < trials; t++) {
        for (int j = 0; j < C; j++) coef[j] = (int)(rnd() % 3);
        if (ok()) { coef_out = coef; return true; }
        for (int pass = 0; pass < 4; pass++) {
            for (int j = 0; j < C; j++) {
                int bestv = coef[j], bestbad = 1e9;
                for (int v = 0; v < 3; v++) {
                    coef[j] = v;
                    int bad = 0;
                    for (int x : pts) {
                        int s = 0;
                        for (int k = 0; k < C; k++)
                            if (coef[k] && (x & monos[k]) == monos[k]) s += coef[k];
                        if (mod3(s) == 0) bad++;
                    }
                    if (bad < bestbad) { bestbad = bad; bestv = v; }
                    if (bad == 0) { coef_out = coef; return true; }
                }
                coef[j] = bestv;
            }
        }
        if (timed_out) return false;
    }
    return false;
}

int main(int argc, char **argv) {
    signal(SIGALRM, on_alarm);
    alarm(180);
    if (argc < 4) {
        fprintf(stderr, "usage: d3_search N D budget [--complete] --masks ...\n");
        return 2;
    }
    N = atoi(argv[1]); D = atoi(argv[2]); budget = atoll(argv[3]);
    M = 1 << N;
    bool complete_mode = false;
    int trials = 200;
    vector<int> masks;
    for (int i = 4; i < argc; i++) {
        string a = argv[i];
        if (a == "--complete") complete_mode = true;
        else if (a == "--trials" && i+1 < argc) trials = atoi(argv[++i]);
        else if (a == "--masks") {
            for (int j = i+1; j < argc; j++) masks.push_back(atoi(argv[j]));
            break;
        } else if (a == "--file" && i+1 < argc) {
            FILE *f = fopen(argv[++i], "r");
            int x; while (fscanf(f, "%d", &x) == 1) masks.push_back(x);
            fclose(f);
        }
    }
    pts.clear();
    vector<uint8_t> seen(M, 0);
    for (int x : masks) if (x > 0 && x < M && !seen[x]) { seen[x] = 1; pts.push_back(x); }

    monos.clear();
    for (int m = 1; m < M; m++) if (wt(m) <= D) monos.push_back(m);
    sort(monos.begin(), monos.end(), [](int a, int b){ return wt(a) < wt(b) || (wt(a)==wt(b) && a<b); });
    supp.assign(pts.size(), {});
    for (int i = 0; i < (int)pts.size(); i++)
        for (int j = 0; j < (int)monos.size(); j++)
            if ((pts[i] & monos[j]) == monos[j]) supp[i].push_back(j);

    vector<int> coef;
    bool got = random_search(trials, coef);
    string how = got ? "random" : "none";
    if (!got && complete_mode) {
        State st;
        st.coef.assign(monos.size(), -1);
        st.partial.assign(pts.size(), 0);
        st.left.resize(pts.size());
        for (int i = 0; i < (int)pts.size(); i++) st.left[i] = (int)supp[i].size();
        rec(st, 0);
        if (found) { got = true; coef = best_coef; how = "complete"; }
        else if (incomplete || timed_out) how = "incomplete";
        else how = "exhausted";
    }
    printf("FOUND %d HOW %s NODES %lld TIMEOUT %d\n", got ? 1 : 0, how.c_str(), nodes, timed_out ? 1 : 0);
    if (got) {
        printf("PART");
        for (int j = 0; j < (int)monos.size(); j++)
            if (coef[j] > 0) printf(" %d:%d", monos[j], coef[j]);
        printf("\n");
    }
    return 0;
}
