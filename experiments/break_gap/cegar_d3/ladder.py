"""Run the full ordered master and the independent modulo-6 scanner."""
import argparse
import subprocess

from check import HERE, save, verify
from core import search
from master import supports


def check_candidate(text):
    it = iter(text.splitlines())
    _, c, g = next(line for line in it if line.startswith("candidate ")).split()
    c, g = int(c), int(g)
    data = {}
    for line in it:
        y, a, b, h = map(int, line.split())
        data[y] = (a, b, h)
    return check_terms(c, g, data)


def expand(n, c, g, data):
    pair = {}
    for m in supports(n, 3):
        r = (m & ((1 << c)-1)).bit_count()
        value = g if r == 3 else data[m >> c][r]
        pair[m] = value % 2, value % 3
    return pair


def check_terms(c, g, data):
    pair = expand(28, c, g, data)
    print(verify(28, 3, pair), flush=True)
    save(28, 3, pair, 2*len(pair))


def scan(c):
    proc = subprocess.run([HERE / 'profile_scan', str(c)], text=True, stdout=subprocess.PIPE)
    if proc.returncode == 10:
        check_candidate(proc.stdout)
        return "SAT"
    proc.check_returncode()
    print(proc.stdout, end='', flush=True)
    return proc.stdout.splitlines()[-1].split()[2]


def gate():
    if search(19, 7, 601, 60, True) != 'SAT':
        raise SystemExit("19+7 gate failed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument('first', type=int, nargs='?', default=19)
    parser.add_argument('--last', type=int, default=10)
    parser.add_argument('--method', choices=['scan', 'sat', 'both'], default='both')
    args = parser.parse_args()
    gate()
    for c in range(args.first, args.last-1, -1):
        a = b = None
        if args.method != 'sat':
            a = scan(c)
            if a == 'SAT':
                break
        if args.method != 'scan':
            b = search(c, 28-c, None, 180, True, full=True, ordered=True)
            if b == 'SAT':
                break
        if 'UNSAT' not in (a, b):
            break
