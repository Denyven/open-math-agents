"""Verify a lower bound for simple odd primes when none are 2 modulo 3.

Run with Python 3. The default of nine anchors compares all 384 feasible
membership patterns for 7, 13, 19, 31, 37, 43, 61, 67, and 73.

For fixed simple anchors q, at most one simple prime p may satisfy q | p+1.
A binary contribution or a different chosen anchor may already use that
allowance. Replace each remaining exceptional donor by the smallest eligible
donor of an anchor that it hits. No two donors can be assigned to the same q.
Every other donor is an unrestricted prime in the 1 mod 3 class. Thus the
sorted list below bounds each multiplier from above, even if two anchor
slots have the same smallest donor. The decision comparisons use integers.
"""
from itertools import combinations
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
import argparse
import json

folder = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("anchor_count", type=int, nargs="?", default=9)
count = parser.parse_args().anchor_count
if not 0 <= count <= 20:
    parser.error("choose between zero and twenty anchors")

sieve_limit = 100_000
sieve = bytearray(b"\x01") * (sieve_limit + 1)
sieve[:2] = b"\x00\x00"
for divisor in range(2, isqrt(sieve_limit) + 1):
    if sieve[divisor]:
        start = divisor * divisor
        sieve[start::divisor] = b"\x00" * ((sieve_limit - start) // divisor + 1)

primes = [p for p in range(7, sieve_limit, 3) if sieve[p]]
anchors = primes[:count]
tail = primes[count:]
binary_primes = {
    19, 163, 1459, 17497, 52489, 87211, 135433, 139483,
    1220347, 5419387, 6049243, 28934011, 227862073, 272010961,
}
multipliers = {p: (p * (p + 1), p * p + 1) for p in primes}
coefficient = Fraction(2**19 + 1, 2**19) * Fraction(1217, 1000) * Fraction(9, 10) * Fraction(3**10 + 1, 3**10)
assert coefficient == Fraction(251182840351, 229323571200)
for q in set(anchors).intersection(binary_primes):
    assert pow(2, 3**9, q) == q - 1


def compare(chosen):
    used = {
        q: int(q in binary_primes) + sum((p + 1) % q == 0 for p in chosen)
        for q in chosen
    }
    if any(number > 1 for number in used.values()):
        return None

    regular = []
    smallest_donor = {}
    for p in tail:
        hits = [q for q in chosen if (p + 1) % q == 0]
        if any(used[q] for q in hits):
            continue
        if not hits:
            regular.append(p)
        else:
            for q in hits:
                smallest_donor.setdefault(q, p)
    for q in chosen:
        if not used[q] and q not in smallest_donor:
            raise ValueError(f"Increase the sieve ceiling for the missing donor of {q}")

    candidates = sorted(regular + list(smallest_donor.values()))
    numerator = coefficient.numerator * prod(multipliers[p][0] for p in chosen)
    denominator = coefficient.denominator * prod(multipliers[p][1] for p in chosen)
    for extra_count, p in enumerate(candidates, start=1):
        assert numerator < 2 * denominator
        previous = numerator, denominator
        numerator *= multipliers[p][0]
        denominator *= multipliers[p][1]
        if numerator >= 2 * denominator:
            return {
                "anchors": list(chosen), "lower": len(chosen) + extra_count,
                "cut": p, "previous_upper": previous[0] / previous[1],
                "previous_gap_trillionths": (2 * previous[1] - previous[0]) * 10**12 // previous[1],
                "exceptions": smallest_donor,
            }

    return {
        "anchors": list(chosen), "lower": len(chosen) + len(candidates) + 1,
        "cut": sieve_limit, "previous_upper": numerator / denominator,
        "previous_gap_trillionths": (2 * denominator - numerator) * 10**12 // denominator,
        "exceptions": smallest_donor, "truncated": True,
    }


rows = []
for cardinality in range(len(anchors) + 1):
    for chosen in combinations(anchors, cardinality):
        result = compare(chosen)
        if result is not None:
            rows.append(result)
minimum = min(row["lower"] for row in rows)
extremal = [row for row in rows if row["lower"] == minimum]
answer = {
    "anchors": anchors, "lower": minimum, "compared": len(rows),
    "sieve_limit": sieve_limit, "extremal": extremal, "cases": rows,
}
if count == 9:
    assert minimum == 1001 and len(rows) == 384
    # If e3 is 3 modulo 6, seven divides 3^e3+1. A simple 13 would
    # contribute another seven through 13+1, so 7 and 13 cannot both
    # be simple. In the zero-carry regime e3=k+1.
    without_pair = [row for row in rows if not {7, 13}.issubset(row["anchors"])]
    conditional = min(row["lower"] for row in without_pair)
    assert conditional == 3195
    answer["e3_three_mod_six"] = {
        "lower": conditional, "compared": len(without_pair),
        "extremal": [row for row in without_pair if row["lower"] == conditional],
    }
(folder / f"odd-zero-anchors-{count}.json").write_text(json.dumps(answer, indent=1) + "\n")
print(minimum, len(rows), [(r["anchors"], r["cut"], r["previous_upper"]) for r in extremal])

