"""Upper bounds for scalar substitution. See higher.md for the hypotheses."""

from itertools import combinations_with_replacement


def separator_cost(a, n):
    if a == 1:
        return n // 2
    if a == 2:
        return max(n // 3, 5 if n >= 11 else 0)
    if a == 3:
        return max(0, (5 * n - 17 + 27) // 28)
    raise ValueError(a)


def maximum(d, outer, cubic_cap):
    # All slots with a nonzero ternary root cost their full binary degree.
    # At zero raw input, ternary-only slots cost one per site in addition
    # to the sum of the separator costs of the coupled slots.
    arity = {1: 13, 2: 20, 3: cubic_cap}
    result = []
    for k in range(outer + 1):
        for degrees in combinations_with_replacement((1, 2, 3), k):
            left = min(outer - k, d - sum(degrees))
            if left < 0:
                continue
            # The derivative on raw sites has binary degree <= left.
            # The ternary degree there is at most outer.
            raw_cap = (2 * outer, 4 * outer + 1, 6 * outer + 2, (56 * outer + 17) // 5)[
                left
            ]
            if left == 2 and outer == 2:
                raw_cap = 10
            best = {0: 0}
            for a in degrees:
                new = {}
                for cost, size in best.items():
                    for m in range(1, arity[a] + 1):
                        s = separator_cost(a, m)
                        if s <= 6 and cost + s <= 2 * d:
                            new[cost + s] = max(new.get(cost + s, 0), size + m)
                best = new
            total = max(size + 2 * d - cost for cost, size in best.items()) + raw_cap
            result.append((total, degrees, raw_cap))
    return max(result)


if __name__ == "__main__":
    for d in [6, 7]:
        for outer in [2, 3]:
            print(f"d={d} outer={outer}")
            for cap in [27, 28, 29, 30, 31, 32, 37]:
                size, degrees, raw = maximum(d, outer, cap)
                print(
                    f"  cubic arity <= {cap}, N <= {size}, degrees {degrees}, raw <= {raw} for this profile"
                )
