// Enumerate GF(2) decompositions of F_16 multiplication into rank-1 terms.
// Terms are indexed 0..3374. A decomposition is an unordered set of distinct terms
// whose XOR equals the multiplication tensor (64 bits).
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

static uint64_t TERM[3375];
static int NTERM = 0;

struct Solver {
    int nneed;
    uint64_t target;
    long long solutions = 0;
    long long nodes = 0;
    int max_store;
    std::vector<std::vector<int>> stored;
    int chosen[16];

    void dfs(int start, int depth, uint64_t residual) {
        nodes++;
        if (depth == nneed) {
            if (residual == 0) {
                solutions++;
                if ((int)stored.size() < max_store) {
                    stored.emplace_back(chosen, chosen + depth);
                }
            }
            return;
        }
        int remain = nneed - depth;
        // Terms left must be able to hit every residual bit; cheap prune:
        // if residual has more bits than remain * 16, impossible. Each term has <= 16 bits? 
        // multiplication terms can have up to 64 bits, so skip that prune.
        if (residual == 0) {
            // extra zero terms are disallowed (distinct nonzero contribution not required,
            // but a zero tensor term does not exist). Stop this branch.
            return;
        }
        // Choose the lowest residual bit and branch on terms covering it,
        // in increasing index order to enumerate combinations.
        int bit = __builtin_ctzll(residual);
        for (int i = start; i < NTERM; i++) {
            if (((TERM[i] >> bit) & 1ULL) == 0) continue;
            // even if it covers the bit, residual update is XOR
            chosen[depth] = i;
            dfs(i + 1, depth + 1, residual ^ TERM[i]);
        }
        (void)remain;
    }
};

int main(int argc, char** argv) {
    int nneed = argc > 1 ? atoi(argv[1]) : 9;
    int max_store = argc > 2 ? atoi(argv[2]) : 0;
    const char* path = argc > 3 ? argv[3] : "data/f16_terms.bin";
    FILE* f = fopen(path, "rb");
    if (!f) {
        fprintf(stderr, "cannot open %s\n", path);
        return 1;
    }
    uint64_t target = 0;
    if (fread(&target, 8, 1, f) != 1) return 1;
    NTERM = (int)fread(TERM, 8, 3375, f);
    fclose(f);
    fprintf(stderr, "terms %d target %016llx nneed %d\n", NTERM,
            (unsigned long long)target, nneed);

    Solver s;
    s.nneed = nneed;
    s.target = target;
    s.max_store = max_store;
    s.dfs(0, 0, target);
    printf("nneed %d solutions %lld nodes %lld stored %zu\n",
           nneed, s.solutions, s.nodes, s.stored.size());
    if (max_store > 0) {
        FILE* o = fopen("data/f16_decomps.txt", "w");
        for (auto& sol : s.stored) {
            for (size_t i = 0; i < sol.size(); i++) {
                if (i) fputc(' ', o);
                fprintf(o, "%d", sol[i]);
            }
            fputc('\n', o);
        }
        fclose(o);
    }
    return 0;
}
