"""Count the finite large-prime tests for the two nine-entry windows of Erdős 396."""
import json
from math import comb, isqrt, prod
from pathlib import Path

PREFIXES = (4096, 65536, 262144)
EXPONENTS = (1, 2, 3, 4, 8, 98)

def factor_rows(limit):
    least = list(range(limit + 1))
    for prime in range(2, isqrt(limit) + 1):
        if least[prime] == prime:
            for multiple in range(prime * prime, limit + 1, prime):
                if least[multiple] == multiple:
                    least[multiple] = prime
    rows = [[] for _ in range(limit + 1)]
    for original in range(2, limit + 1):
        value = original
        while value > 1:
            prime = least[value]
            power = 0
            while value % prime == 0:
                power += 1
                value //= prime
            if prime > 17:
                rows[original].append((prime, power))
    return rows

def central_valuation(n, prime):
    left, doubled, value = n, 2 * n, 0
    while doubled >= prime:
        left //= prime
        doubled //= prime
        value += doubled - 2 * left
    return value

def endpoints(factors):
    missing = [1] * len(factors)
    full = [False] * len(factors)
    for n in range(9, len(factors)):
        ok = True
        largest = 1
        for value in range(n - 8, n + 1):
            for prime, power in factors[value]:
                level = central_valuation(n, prime)
                if level == 0:
                    largest = max(largest, prime)
                if level < power:
                    ok = False
        missing[n], full[n] = largest, ok
    return missing, full

def direct_check(factors, missing, full, stop):
    for n in range(9, stop):
        window = prod(range(n - 8, n + 1))
        coefficient = comb(2 * n, n)
        primes = {p for v in range(n - 8, n + 1) for p, _ in factors[v]}
        product = 1
        for p in primes:
            q = p
            while window % (q*p) == 0:
                q *= p
            product *= q
        failures = [p for p in primes if coefficient % p]
        assert missing[n] == max(failures, default=1)
        assert full[n] == (coefficient % product == 0)

def largest_small_prime_cutoff(bound, exponent):
    low, high = 1, bound + 1
    while low + 1 < high:
        mid = (low + high) // 2
        if mid ** exponent <= bound:
            low = mid
        else:
            high = mid
    return low

def summary(height, exponent, factors, missing, full):
    cutoff = largest_small_prime_cutoff(height, exponent)
    cumulative = [0]
    for v in range(1, height + 9):
        cumulative.append(cumulative[-1] + sum(p > cutoff for p, _ in factors[v]))
    passed = exact = gap = largest = 0
    examples = []
    for m in range(9, height):
        weak = max(missing[m], missing[m+9]) <= cutoff
        strong = full[m] and full[m+9]
        assert not strong or weak
        passed += weak
        exact += strong
        gap += weak and not strong
        if weak and len(examples) < 12:
            examples.append(m)
        if m + 9 <= height:
            count = cumulative[m + 9] - cumulative[m - 9]
            largest = max(largest, count)
    assert largest <= 18 * (exponent - 1)
    return dict(height=height, exponent=exponent, largest_allowed_small_factor=cutoff,
                eligible_starts=height-9, radical_pass=passed, full_pass=exact,
                excess=gap, first_radical_pass=examples, most_candidates_interior=largest)

def main():
    factors = factor_rows(max(PREFIXES) + 8)
    missing, full = endpoints(factors)
    direct_check(factors, missing, full, 1025)
    data = [summary(n, d, factors, missing, full) for n in PREFIXES for d in EXPONENTS]
    output = Path(__file__).with_name('paired-window-counts.json')
    output.write_text(json.dumps({'direct_binomial_cross_check_endpoints':1016, 'rows':data},indent=2)+'\n')
    for row in data:
        print(row['height'],row['exponent'],row['radical_pass'],row['full_pass'],
              row['most_candidates_interior'])

if __name__ == '__main__':
    main()

