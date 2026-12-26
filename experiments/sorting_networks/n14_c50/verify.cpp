// Independent C++ verifier: evaluates every Boolean input one at a time.
// Does not use the AVX2 bit-plane evaluator.

#include "common.hpp"
#include <iostream>

// Independent scalar checker: one Boolean input at a time, no AVX path.
static int independent_failing_count(const std::vector<Gate>& gates, int* distinct_out = nullptr,
                                     int* bad_classes_out = nullptr) {
    uint8_t present[N_INPUTS];
    uint8_t bad_present[N_INPUTS];
    std::memset(present, 0, sizeof(present));
    std::memset(bad_present, 0, sizeof(bad_present));
    int failing = 0, distinct = 0, bad_classes = 0;
    for (int x = 0; x < N_INPUTS; ++x) {
        int w[N_WIRES];
        for (int i = 0; i < N_WIRES; ++i) w[i] = (x >> i) & 1;
        for (auto g : gates) {
            int a = g.i, b = g.j;
            if (a > b) std::swap(a, b);
            if (w[a] > w[b]) std::swap(w[a], w[b]);
        }
        uint16_t out = 0;
        bool sorted = true;
        for (int i = 0; i < N_WIRES; ++i) if (w[i]) out |= (uint16_t)(1u << i);
        for (int i = 0; i < N_WIRES - 1; ++i) if (w[i] > w[i + 1]) sorted = false;
        if (!present[out]) { present[out] = 1; distinct++; }
        if (!sorted) {
            failing++;
            if (!bad_present[out]) { bad_present[out] = 1; bad_classes++; }
        }
    }
    if (distinct_out) *distinct_out = distinct;
    if (bad_classes_out) *bad_classes_out = bad_classes;
    return failing;
}

static void usage() {
    std::fprintf(stderr, "usage: verify <network.json|gates.txt>\n");
}

int main(int argc, char** argv) {
    if (argc < 2) { usage(); return 2; }
    std::vector<Gate> gates;
    if (!load_gates_file(argv[1], gates)) {
        std::fprintf(stderr, "failed to parse gates from %s\n", argv[1]);
        return 2;
    }
    std::printf("parsed_comparators %zu\n", gates.size());
    int bad_pairs = 0;
    for (size_t t = 0; t < gates.size(); ++t) {
        if (!valid_gate(gates[t])) {
            std::printf("invalid_gate index=%zu pair=(%d,%d)\n", t, gates[t].i, gates[t].j);
            bad_pairs++;
        }
        if (!(gates[t].i < gates[t].j && gates[t].j < N_WIRES)) bad_pairs++;
    }
    int distinct = 0, bad_classes = 0;
    int failing = independent_failing_count(gates, &distinct, &bad_classes);

    // Gate-26 diversity, still scalar and independent of AVX.
    int g26 = -1;
    if ((int)gates.size() >= GATE26) {
        std::vector<Gate> pref(gates.begin(), gates.begin() + GATE26);
        int dummy_f = 0, dummy_b = 0;
        independent_failing_count(pref, &g26, &dummy_b);
        (void)dummy_f;
    }

    std::printf("n_wires %d\n", N_WIRES);
    std::printf("n_inputs %d\n", N_INPUTS);
    std::printf("failing_inputs %d\n", failing);
    std::printf("sorted_inputs %d\n", N_INPUTS - failing);
    std::printf("distinct_outputs %d\n", distinct);
    std::printf("bad_output_classes %d\n", bad_classes);
    std::printf("gate26_distinct_outputs %d\n", g26);
    std::printf("invalid_comparators %d\n", bad_pairs);
    bool ok = (failing == 0 && (int)gates.size() == N_GATES && bad_pairs == 0 && distinct == N_SORTED);
    std::printf("verdict %s\n", ok ? "SORTS_ALL_16384" : "NOT_A_50_SORTER");
    return ok ? 0 : 1;
}
