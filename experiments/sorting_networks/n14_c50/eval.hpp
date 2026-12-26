#pragma once

#include "common.hpp"
#include <immintrin.h>

struct alignas(32) Planes {
    uint64_t w[N_WIRES][N_PLANES];
};

inline void planes_init_inputs(Planes& p) {
    std::memset(&p, 0, sizeof(p));
    for (int wire = 0; wire < N_WIRES; ++wire) {
        for (int x = 0; x < N_INPUTS; ++x) {
            if ((x >> wire) & 1) p.w[wire][x >> 6] |= (1ULL << (x & 63));
        }
    }
}

inline void apply_gate_avx(Planes& p, Gate g) {
    uint64_t* a = p.w[g.i];
    uint64_t* b = p.w[g.j];
    for (int k = 0; k < N_PLANES; k += 4) {
        __m256i va = _mm256_load_si256((const __m256i*)(a + k));
        __m256i vb = _mm256_load_si256((const __m256i*)(b + k));
        _mm256_store_si256((__m256i*)(a + k), _mm256_and_si256(va, vb));
        _mm256_store_si256((__m256i*)(b + k), _mm256_or_si256(va, vb));
    }
}

inline void apply_gate_scalar(Planes& p, Gate g) {
    uint64_t* a = p.w[g.i];
    uint64_t* b = p.w[g.j];
    for (int k = 0; k < N_PLANES; ++k) {
        uint64_t x = a[k], y = b[k];
        a[k] = x & y;
        b[k] = x | y;
    }
}

inline int popcnt_planes_fail(const Planes& p) {
    int fail = 0;
    for (int k = 0; k < N_PLANES; ++k) {
        uint64_t bad = 0;
        for (int i = 0; i < N_WIRES - 1; ++i)
            bad |= p.w[i][k] & ~p.w[i + 1][k];
        fail += __builtin_popcountll(bad);
    }
    return fail;
}

inline uint16_t output_of_input(const Planes& p, int x) {
    int k = x >> 6;
    int b = x & 63;
    uint16_t out = 0;
    for (int w = 0; w < N_WIRES; ++w)
        if ((p.w[w][k] >> b) & 1ULL) out |= (uint16_t)(1u << w);
    return out;
}

inline bool is_sorted_bits(uint16_t v) {
    // Non-decreasing 0-1 vector: bits are a block of 0s then a block of 1s
    // when wire 0 is the first/lowest position. Standard representation:
    // wire 0 is the first output channel. Sorted means v[0] <= v[1] <= ... <= v[13],
    // i.e. once a 1 appears, all later wires are 1. Equiv: no 1 followed by 0.
    for (int i = 0; i < N_WIRES - 1; ++i) {
        int bi = (v >> i) & 1;
        int bj = (v >> (i + 1)) & 1;
        if (bi > bj) return false;
    }
    return true;
}

inline int inversion_count(uint16_t v) {
    int inv = 0;
    for (int i = 0; i < N_WIRES; ++i)
        for (int j = i + 1; j < N_WIRES; ++j)
            if (((v >> i) & 1) > ((v >> j) & 1)) inv++;
    return inv;
}

struct EvalDetail {
    Score score;
    uint16_t seen[N_INPUTS];
    int n_seen = 0;
    uint16_t bad[N_INPUTS];
    int n_bad = 0;
};

inline void analyze_planes(const Planes& p, EvalDetail& d, bool collect_bad) {
    uint8_t present[N_INPUTS];
    uint8_t bad_present[N_INPUTS];
    std::memset(present, 0, sizeof(present));
    std::memset(bad_present, 0, sizeof(bad_present));
    int distinct = 0, failing = 0, bad_classes = 0, inversions = 0;
    d.n_seen = 0;
    d.n_bad = 0;
    for (int x = 0; x < N_INPUTS; ++x) {
        uint16_t out = output_of_input(p, x);
        if (!present[out]) {
            present[out] = 1;
            distinct++;
            d.seen[d.n_seen++] = out;
        }
        if (!is_sorted_bits(out)) {
            failing++;
            inversions += inversion_count(out);
            if (!bad_present[out]) {
                bad_present[out] = 1;
                bad_classes++;
                if (collect_bad) d.bad[d.n_bad++] = out;
            }
        }
    }
    d.score.failing = failing;
    d.score.distinct = distinct;
    d.score.bad_classes = bad_classes;
    d.score.inversions = inversions;
}

inline int distinct_outputs(const Planes& p) {
    uint8_t present[N_INPUTS];
    std::memset(present, 0, sizeof(present));
    int distinct = 0;
    for (int x = 0; x < N_INPUTS; ++x) {
        uint16_t out = output_of_input(p, x);
        if (!present[out]) {
            present[out] = 1;
            distinct++;
        }
    }
    return distinct;
}

struct Evaluator {
    Planes init;
    Planes snap[N_GATES + 1];  // snap[g] = state after g gates
    bool avx = true;

    Evaluator() { planes_init_inputs(init); snap[0] = init; }

    void apply(Planes& p, Gate g) const {
        if (avx) apply_gate_avx(p, g);
        else apply_gate_scalar(p, g);
    }

    void eval_full(const std::vector<Gate>& gates, EvalDetail& d, bool collect_bad = false) {
        snap[0] = init;
        int m = (int)gates.size();
        for (int g = 0; g < m; ++g) {
            snap[g + 1] = snap[g];
            apply(snap[g + 1], gates[g]);
        }
        analyze_planes(snap[m], d, collect_bad);
        if (m >= GATE26) {
            d.score.gate26_distinct = distinct_outputs(snap[GATE26]);
        } else {
            d.score.gate26_distinct = distinct_outputs(snap[m]);
        }
    }

    // Incremental: gates[0..from) already reflected in snap[from]. Recompute suffix.
    void eval_from(const std::vector<Gate>& gates, int from, EvalDetail& d, bool collect_bad = false) {
        int m = (int)gates.size();
        if (from < 0) from = 0;
        if (from > m) from = m;
        for (int g = from; g < m; ++g) {
            snap[g + 1] = snap[g];
            apply(snap[g + 1], gates[g]);
        }
        analyze_planes(snap[m], d, collect_bad);
        if (m >= GATE26) d.score.gate26_distinct = distinct_outputs(snap[GATE26]);
        else d.score.gate26_distinct = distinct_outputs(snap[m]);
    }

    Score score_only_fail_distinct(const std::vector<Gate>& gates) {
        Planes p = init;
        for (auto g : gates) apply(p, g);
        Score s;
        s.failing = popcnt_planes_fail(p);
        s.distinct = distinct_outputs(p);
        s.bad_classes = 0;
        s.inversions = 0;
        s.gate26_distinct = 0;
        return s;
    }
};

// Independent scalar checker used by verify.cpp as well: one input at a time.
inline int independent_failing_count(const std::vector<Gate>& gates, int* distinct_out = nullptr,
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
            if (w[g.i] > w[g.j]) std::swap(w[g.i], w[g.j]);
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
