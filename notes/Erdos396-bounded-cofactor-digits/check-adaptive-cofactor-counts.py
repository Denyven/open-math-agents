"""Compare endpoint digits, Legendre's formula and shortened screens on finite prefixes."""
from math import factorial, isqrt, lcm, prod
from pathlib import Path
import json
import sys


def primes_up_to(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p::p] = bytes((limit - p * p) // p + 1)
    return [p for p in range(2, limit + 1) if flags[p]]


def high_digit(quotient, prime):
    while quotient:
        quotient, digit = divmod(quotient, prime)
        if 2 * digit >= prime:
            return True
    return False


def legendre_carries(endpoint, prime):
    double = 2 * endpoint
    valuation = 0
    while double:
        endpoint //= prime
        double //= prime
        valuation += double - 2 * endpoint
    return valuation


def measure(length, count, depths):
    modulus = lcm(factorial(length), lcm(*range(1, length + 1))
                  * prod(primes_up_to(2 * length)))
    scale = count * modulus
    primes = primes_up_to(isqrt(scale))
    largest_failure = [0] * count
    tests = {d: [0] * count for d in depths}
    simple_tests = 0
    top_failure = bytearray(count)
    cube_failure = bytearray(count)
    cube_tests = 0

    def record(t, p):
        nonlocal simple_tests, cube_tests
        n = modulus * (t + 1) - 1
        quotient = n // p
        assert n % p < length and quotient == (n - n % p) // p
        simple_tests += 1
        passes = high_digit(quotient, p)
        assert passes == (legendre_carries(n, p) > 0)
        if n < p * p:
            assert passes == (p <= 2 * quotient)
            assert passes == (p * p <= 2 * n)
            if not passes:
                top_failure[t] = 1
        if 2 * n < p ** 3:
            cube_tests += 1
            assert passes == (p <= 2 * (quotient % p))
            if not passes:
                cube_failure[t] = 1
        if not passes:
            largest_failure[t] = max(largest_failure[t], p)
        for d in depths:
            if scale < p ** d:
                assert quotient < p ** (d - 1)
                tests[d][t] += 1

    for offset in range(1, length + 1):
        remaining = [modulus * (t + 1) - offset for t in range(count)]
        for p in primes:
            if modulus % p == 0:
                if offset % p:
                    continue
                first, stride = 0, 1
            else:
                first, stride = (offset * pow(modulus, -1, p) - 1) % p, p
            for t in range(first, count, stride):
                residual, remainder = divmod(remaining[t], p)
                assert remainder == 0
                simple = residual % p != 0
                while residual % p == 0:
                    residual //= p
                remaining[t] = residual
                if p > 2 * length and simple:
                    record(t, p)
        for t, p in enumerate(remaining):
            if p > 2 * length:
                record(t, p)

    counts = []
    for d in depths:
        max_tests = max(tests[d])
        bound = length * (d - 1)
        assert max_tests <= bound
        counts.append({"d": d, "passing": sum(p ** d <= scale for p in largest_failure),
                       "tests": sum(tests[d]), "maximum_tests_per_start": max_tests,
                       "proved_maximum_per_start": bound})
    return {"length": length, "starts": count, "period": modulus, "scale": scale,
            "simple_prime_tests": simple_tests, "all_simple_tests_pass": largest_failure.count(0),
            "starts_failing_a_one_digit_cofactor": sum(top_failure),
            "tests_above_cube_root_of_double_endpoint": cube_tests,
            "starts_failing_above_cube_root_of_double_endpoint": sum(cube_failure), "shortened": counts}


if __name__ == "__main__":
    total = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    lengths = [int(arg) for arg in sys.argv[2:]] or [2, 3, 4, 5]
    assert total > 0 and all(length > 0 for length in lengths)
    results = [measure(length, total, [2, 3, 4, 5, 8]) for length in lengths]
    directory = Path(__file__).resolve().parent
    previous = directory / ("rank-cofactor-window-counts-" + str(total) + ".json")
    if previous.is_file():
        reference = {r["s"]: r for r in json.loads(previous.read_text())}
        for row in results:
            if row["length"] in reference:
                assert row["all_simple_tests_pass"] == reference[row["length"]]["simple_cofactor_pass"]
    output = directory / ("rank-adaptive-cofactor-counts-" + str(total) + ".json")
    output.write_text(json.dumps(results, indent=2) + "\n")
    for row in results:
        print(row["length"], row["all_simple_tests_pass"], row["starts_failing_a_one_digit_cofactor"],
              [(r["d"], r["passing"]) for r in row["shortened"]])
