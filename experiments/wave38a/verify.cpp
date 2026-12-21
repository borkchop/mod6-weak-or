// Independent Wave 38A verifier. Reloads raw (Z/6Z)^m vectors and checks
// every ordered inner product. Does not call the search program.

#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using namespace std;

struct Family {
    int m = 0;
    vector<vector<int>> u, v;
};

static bool load_family(const string& path, Family& f) {
    ifstream in(path);
    if (!in) return false;
    int M = 0;
    in >> f.m >> M;
    if (!in || f.m <= 0 || M <= 0) return false;
    f.u.assign(M, vector<int>(f.m));
    f.v.assign(M, vector<int>(f.m));
    for (int i = 0; i < M; ++i) {
        for (int k = 0; k < f.m; ++k) {
            if (!(in >> f.u[i][k]) || f.u[i][k] < 0 || f.u[i][k] > 5) return false;
        }
        for (int k = 0; k < f.m; ++k) {
            if (!(in >> f.v[i][k]) || f.v[i][k] < 0 || f.v[i][k] > 5) return false;
        }
    }
    return true;
}

static bool check_mv(const Family& f) {
    const int M = (int)f.u.size();
    const int m = f.m;
    for (int i = 0; i < M; ++i) {
        int diag = 0;
        for (int k = 0; k < m; ++k) diag += f.u[i][k] * f.v[i][k];
        if (diag % 6 != 0) return false;
        for (int j = 0; j < M; ++j) {
            if (i == j) continue;
            int s = 0;
            for (int k = 0; k < m; ++k) s += f.u[i][k] * f.v[j][k];
            if (s % 6 == 0) return false;
        }
    }
    return true;
}

static int standing(int m) {
    switch (m) {
        case 6: return 124;
        case 17: return 8228;
        case 18: return 9844;
        case 19: return 14554;
        case 20: return 19114;
        case 21: return 24360;
        case 22: return 33649;
        case 23: return 38962;
        case 24: return 45357;
        default: return 0;
    }
}

int main(int argc, char** argv) {
    if (argc < 2) {
        cerr << "usage: verify family.txt [family.txt ...]\n";
        return 2;
    }
    int verified = 0;
    int tamper_rejected = 0;
    bool capture = false;
    for (int a = 1; a < argc; ++a) {
        Family f;
        if (!load_family(argv[a], f) || !check_mv(f)) {
            cout << "FAILED " << argv[a] << "\n";
            return 1;
        }
        ++verified;
        Family t = f;
        if ((int)t.v.size() >= 2) {
            t.v[0] = t.v[1];
        } else {
            t.u[0][0] = (t.u[0][0] + 1) % 6;
        }
        bool rejected = !check_mv(t);
        if (!rejected) {
            cout << "TAMPER_ACCEPTED " << argv[a] << "\n";
            return 1;
        }
        ++tamper_rejected;
        int M = (int)f.u.size();
        int st = standing(f.m);
        cout << "OK m=" << f.m << " M=" << M << " pairs=" << (1LL * M * M)
             << " standing=" << st << "\n";
        if (st > 0 && M > st) capture = true;
    }
    cout << "VERIFIED " << verified << "/" << (argc - 1) << "\n";
    cout << "TAMPER_REJECTED " << tamper_rejected << "/" << (argc - 1) << "\n";
    cout << (capture ? "CAPTURE" : "NO_CAPTURE") << "\n";
    return 0;
}
