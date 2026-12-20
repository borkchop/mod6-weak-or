// Standalone exhaustive checker. No SAT code, seed, subset transform,
// bit planes, generated tables or nonstandard libraries. Input on stdin:
// N d number_of_terms, then decimal triples (support mask, q, b).
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>

struct Sum {
    unsigned q = 0, b = 0;
    void add(Sum s) { q += s.q; b += s.b; }
};
struct Half {
    Sum pure;
    std::array<Sum, 15> linear{};
};
int weight(unsigned m) {
    int w = 0;
    for (; m; m >>= 1) w += m & 1;
    return w;
}
int main() {
    int n, degree, count;
    if (!(std::cin >> n >> degree >> count) || n < 2 || n > 30 ||
        degree < 1 || degree > 3 || count < 0) return 2;
    int split = n/2;
    unsigned width = 1u << split, height = 1u << (n-split);
    std::vector<Half> left(width), right(height);
    std::set<unsigned> seen;
    for (int t = 0; t < count; ++t) {
        unsigned mask;
        Sum coeff;
        if (!(std::cin >> mask >> coeff.q >> coeff.b) || mask == 0 ||
            mask >= (1u<<n) || weight(mask) > degree || coeff.q > 1 ||
            coeff.b > 2 || !seen.insert(mask).second) return 2;
        unsigned lo = mask % width, hi = mask / width;
        // Every mixed cubic or quadratic is linear in at least one
        // half. Store its coefficient for each assignment to the other.
        bool use_left = !hi || (lo && weight(hi) == 1);
        auto& table = use_left ? left : right;
        unsigned fixed = use_left ? lo : hi, bit = use_left ? hi : lo;
        int index = 0;
        while (bit > 1) { bit >>= 1; ++index; }
        for (unsigned x = 0; x < table.size(); ++x)
            if ((x & fixed) == fixed)
                (bit ? table[x].linear[index] : table[x].pure).add(coeff);
    }
    std::cin >> std::ws;
    if (!std::cin.eof()) return 2;
    uint64_t checked = 0, bad = 0;
    unsigned first = 0;
    for (unsigned hi = 0; hi < height; ++hi) {
        for (unsigned lo = (hi == 0); lo < width; ++lo) {
            Sum value = left[lo].pure;
            value.add(right[hi].pure);
            for (int i = 0; i < n-split; ++i)
                if (hi & (1u << i)) value.add(left[lo].linear[i]);
            for (int i = 0; i < split; ++i)
                if (lo & (1u << i)) value.add(right[hi].linear[i]);
            ++checked;
            if (value.q % 2 == 0 && value.b % 3 == 0) {
                if (!bad) first = hi * width + lo;
                ++bad;
            }
        }
    }
    std::cout << "checked=" << checked << " violations=" << bad
              << " first=" << first << '\n';
    return bad ? 1 : 0;
}
