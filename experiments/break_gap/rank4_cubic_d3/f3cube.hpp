// Shared F_3^r polynomial utilities for the rank-4/5 cubic attack.
#pragma once

#include <algorithm>
#include <cstdint>
#include <functional>
#include <stdexcept>
#include <utility>
#include <vector>

struct F3Cube {
    int R = 4;
    int Q = 81;
    struct Mono {
        uint8_t e[5]{};
        int deg = 0;
    };
    std::vector<Mono> monos;          // all 3^R reduced monomials
    std::vector<int> idx_le3;         // deg 1..3
    std::vector<int> idx_hom;         // function-reduced homogeneous cubics
    std::vector<uint8_t> pts;         // Q * R
    std::vector<uint8_t> eval_mono;   // Q * nmono

    static int mod3(int x) {
        x %= 3;
        return x < 0 ? x + 3 : x;
    }
    static long long ipow(int a, int e) {
        long long r = 1;
        while (e--) r *= a;
        return r;
    }

    uint8_t pt(int p, int k) const { return pts[p * R + k]; }
    uint8_t em(int p, int m) const { return eval_mono[p * (int)monos.size() + m]; }

    int point_index(const uint8_t* v) const {
        int id = 0, mul = 1;
        for (int k = 0; k < R; ++k) {
            id += v[k] * mul;
            mul *= 3;
        }
        return id;
    }

    void init(int r) {
        if (r < 1 || r > 5) throw std::runtime_error("R must be in 1..5");
        R = r;
        Q = (int)ipow(3, R);
        pts.assign(Q * R, 0);
        for (int i = 0; i < Q; ++i) {
            int t = i;
            for (int k = 0; k < R; ++k) {
                pts[i * R + k] = (uint8_t)(t % 3);
                t /= 3;
            }
        }
        monos.clear();
        int nall = (int)ipow(3, R);
        for (int code = 0; code < nall; ++code) {
            Mono m;
            int t = code, deg = 0;
            for (int k = 0; k < R; ++k) {
                m.e[k] = (uint8_t)(t % 3);
                deg += m.e[k];
                t /= 3;
            }
            m.deg = deg;
            monos.push_back(m);
        }
        int nmono = (int)monos.size();
        eval_mono.assign(Q * nmono, 0);
        for (int p = 0; p < Q; ++p) {
            for (int m = 0; m < nmono; ++m) {
                int v = 1;
                for (int k = 0; k < R; ++k) {
                    int e = monos[m].e[k];
                    int x = pt(p, k);
                    if (e == 1) v *= x;
                    else if (e == 2) v *= x * x;
                }
                eval_mono[p * nmono + m] = (uint8_t)mod3(v);
            }
        }
        idx_le3.clear();
        idx_hom.clear();
        for (int m = 0; m < nmono; ++m) {
            if (monos[m].deg >= 1 && monos[m].deg <= 3) idx_le3.push_back(m);
            if (monos[m].deg == 1 || monos[m].deg == 3) idx_hom.push_back(m);
        }
    }

    void eval_on_idx(const std::vector<int>& idx, const std::vector<int>& coeff,
                     std::vector<uint8_t>& val) const {
        val.assign(Q, 0);
        for (int p = 0; p < Q; ++p) {
            int s = 0;
            for (size_t i = 0; i < idx.size(); ++i)
                s += coeff[i] * em(p, idx[i]);
            val[p] = (uint8_t)mod3(s);
        }
    }

    int zeros(const std::vector<uint8_t>& val) const {
        int z = 0;
        for (int p = 0; p < Q; ++p) z += val[p] == 0;
        return z;
    }

    bool periodic_direction(const std::vector<uint8_t>& val, int v) const {
        uint8_t y[5];
        for (int p = 0; p < Q; ++p) {
            for (int k = 0; k < R; ++k) y[k] = (uint8_t)mod3(pt(p, k) + pt(v, k));
            if (val[point_index(y)] != val[p]) return false;
        }
        return true;
    }

    // True iff B is not invariant under translation by any nonzero vector,
    // i.e. effective rank equals R (does not factor through R-1 forms).
    bool full_rank(const std::vector<uint8_t>& val) const {
        for (int v = 1; v < Q; ++v) {
            int first = 0;
            while (first < R && pt(v, first) == 0) ++first;
            if (first == R || pt(v, first) != 1) continue;
            if (periodic_direction(val, v)) return false;
        }
        return true;
    }

    bool zeros_are_subspace(const std::vector<uint8_t>& val) const {
        std::vector<char> inZ(Q, 0);
        std::vector<int> Z;
        for (int p = 0; p < Q; ++p)
            if (val[p] == 0) {
                inZ[p] = 1;
                Z.push_back(p);
            }
        uint8_t w[5];
        for (int a : Z) {
            for (int k = 0; k < R; ++k) w[k] = (uint8_t)mod3(2 * pt(a, k));
            if (!inZ[point_index(w)]) return false;
            for (int b : Z) {
                for (int k = 0; k < R; ++k) w[k] = (uint8_t)mod3(pt(a, k) + pt(b, k));
                if (!inZ[point_index(w)]) return false;
            }
        }
        return true;
    }
};

// Norm F_27/F_3 with t^3 = t+1.
inline void mul_f27(int a, int b, int c, int x, int y, int z, int& u, int& v, int& w) {
    int c0 = a * x, c1 = a * y + b * x, c2 = a * z + b * y + c * x;
    int c3 = b * z + c * y, c4 = c * z;
    u = F3Cube::mod3(c0 + c3);
    v = F3Cube::mod3(c1 + c3 + c4);
    w = F3Cube::mod3(c2 + c4);
}
inline int norm_f27(int a, int b, int c) {
    int x2u, x2v, x2w, x4u, x4v, x4w, x8u, x8v, x8w, t1u, t1v, t1w, t2u, t2v, t2w;
    mul_f27(a, b, c, a, b, c, x2u, x2v, x2w);
    mul_f27(x2u, x2v, x2w, x2u, x2v, x2w, x4u, x4v, x4w);
    mul_f27(x4u, x4v, x4w, x4u, x4v, x4w, x8u, x8v, x8w);
    mul_f27(x8u, x8v, x8w, x4u, x4v, x4w, t1u, t1v, t1w);
    mul_f27(t1u, t1v, t1w, a, b, c, t2u, t2v, t2w);
    return t2u;
}
