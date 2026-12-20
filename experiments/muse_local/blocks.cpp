// Exact two-block CRT feasibility for M=24 and w=4.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>

int bin(int t, int j) {
    if (j == 1)
        return t;
    if (j == 2)
        return t * (t - 1) / 2;
    return t * (t - 1) * (t - 2) / 6;
}

int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    int n = std::stoi(argv[1]);
    if (n < 2 || n > 140)
        return 2;
    int allowed[2][512][9]{};
    for (int m = 0; m < 512; ++m)
        for (int i = 0; i < 9; ++i) {
            int hit = 0;
            for (int u = 0; u < 9; ++u)
                if (m >> u & 1)
                    hit |= 1 << ((u % 3 * (i % 3) + u / 3 * (i / 3)) % 3);
            allowed[0][m][i] = hit != 7;
            allowed[1][m][i] = !(hit & 1);
        }
    for (int a = 1; a <= n / 2; ++a) {
        int b = n - a;
        int tested = 0, viable = 0;
        for (int p = 0; p < 65536; ++p) {
            auto t = [&](int i, int j) {
                return ((p & 7) * i + (p >> 3 & 7) * j +
                        2 * ((p >> 6 & 3) * bin(i, 2) + (p >> 8 & 3) * i * j +
                             (p >> 10 & 3) * bin(j, 2)) +
                        4 * ((p >> 12 & 1) * bin(i, 3) + (p >> 13 & 1) * bin(i, 2) * j +
                             (p >> 14 & 1) * i * bin(j, 2) + (p >> 15) * bin(j, 3))) &
                       7;
            };
            bool stop = false;
            for (int i = 0; i <= a; i += 9)
                for (int j = 0; j <= b; j += 9)
                    if ((i + j) && t(i % 8, j % 8) == 0)
                        stop = true;
            if (stop)
                continue;
            ++tested;
            int masks[9]{};
            for (int i = 0; i <= a; ++i)
                for (int j = 0; j <= b; ++j)
                    if ((i + j) && t(i % 8, j % 8) == 0)
                        masks[i % 3 + 3 * (j % 3)] |= 1 << (i / 3 % 3 + 3 * (j / 3 % 3));
            for (int c = 0; c < 9; ++c)
                if (allowed[1][masks[0]][c]) {
                    ++viable;
                    for (int x = 0; x < 9; ++x)
                        for (int y = 0; y < 9; ++y) {
                            int k = 1;
                            for (; k < 9; ++k) {
                                int v = (c % 3 + k % 3 * (x % 3) + k / 3 * (y % 3)) % 3 +
                                        3 * ((c / 3 + k % 3 * (x / 3) + k / 3 * (y / 3)) % 3);
                                if (!allowed[0][masks[k]][v])
                                    break;
                            }
                            if (k == 9) {
                                std::cout << "found " << n << " " << a << " " << p << " " << c
                                          << " " << x << " " << y << "\n";
                                return 0;
                            }
                        }
                }
        }
        std::cout << "excluded " << n << " " << a << " " << tested << " " << viable << "\n";
    }
}
