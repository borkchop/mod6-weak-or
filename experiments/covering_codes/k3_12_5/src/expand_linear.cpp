// Expand a Leaps-in-Bounds linear/coset witness into an explicit word list.
#include "k3_common.hpp"
#include <iostream>

int main(int argc, char** argv) {
    k3_init();
    // Known 54-word certificate covering-code-3-12-5-upper-54.
    std::vector<std::string> seeds = {"001122220000", "100221020000"};
    std::vector<std::string> gens = {"200121112100", "111101021010", "021112122001"};
    if (argc >= 2 && std::string(argv[1]) == "--k9_4") {
        seeds = {"201020100", "221220200"};
        gens = {"020101000", "121210121"};
        std::cerr << "this helper is length-12 only\n";
        return 2;
    }
    std::vector<uint32_t> G;
    for (auto& g : gens) G.push_back(parse_word(g));
    std::vector<uint32_t> code;
    for (auto& s : seeds) {
        uint32_t seed = parse_word(s);
        for (int a = 0; a < 3; ++a)
            for (int b = 0; b < 3; ++b)
                for (int c = 0; c < 3; ++c) {
                    uint32_t w = seed;
                    w = add_words(w, scale_word(G[0], a));
                    w = add_words(w, scale_word(G[1], b));
                    w = add_words(w, scale_word(G[2], c));
                    code.push_back(w);
                }
    }
    std::sort(code.begin(), code.end());
    code.erase(std::unique(code.begin(), code.end()), code.end());
    int unc = count_uncovered(code);
    std::cerr << "expanded M=" << code.size() << " uncovered=" << unc << "\n";
    for (auto w : code) std::cout << format_word(w) << "\n";
    return unc == 0 ? 0 : 1;
}
