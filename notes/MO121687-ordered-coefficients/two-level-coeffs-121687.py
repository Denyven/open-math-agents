"""Exact two-variable coefficient search for MathOverflow 121687.

Keep only the first increment y_1 and y_(r+1), then set y_1=1. The
partial sums x have r copies of 1 and s=n-r copies of z=1+y_(r+1).
Homogeneity makes every negative coefficient an exact counterexample.
"""
from collections import defaultdict
from math import comb
from pathlib import Path
import json
import sys


def weights(n, r):
    s = n - r
    power = 2 * n - 2
    terms = defaultdict(int)
    for j in range(power + 1):
        terms[n*j] += 2**n * comb(power, j) * r**(power-j) * s**j
    for a in range(r + 1):
        for b in range(s + 1):
            degree = 2*s*(s-1) + 2*s*a + 2*r*b
            terms[degree] -= n**power * comb(r, a) * comb(s, b)
    return {degree: weight for degree, weight in terms.items() if weight}


def original_value(n, r, z):
    x = [1]*r + [z]*(n-r)
    power = 2*n-2
    product = 1
    for k in range(n):
        other = 1
        for j, value in enumerate(x):
            if k != j:
                other *= value
        product *= x[k]**power + other**2
    return 2**n * sum(value**n for value in x)**power - n**power * product


def run(limit):
    search = []
    for n in range(3, limit + 1):
        examined = 0
        zeros = 0
        smallest_order = None
        negative = None
        for r in range(1, n):
            terms = weights(n, r)
            assert sum(terms.values()) == 0
            for z in (0, 2, 3):
                assert sum(c*z**k for k,c in terms.items()) == original_value(n, r, z)
            degree = n*(2*n-2)
            coeff = [0]*(degree+1)
            for k,c in terms.items():
                choose = 1
                for m in range(k + 1):
                    coeff[m] += choose*c
                    choose = choose*(k-m)//(m+1)
            assert coeff[0] == coeff[1] == 0
            assert sum(coeff) == original_value(n, r, 2)
            examined += len(coeff)
            zeros += coeff.count(0)
            first_positive = next((m for m,c in enumerate(coeff) if c > 0), None)
            if first_positive is not None:
                smallest_order = min(smallest_order or first_positive, first_positive)
            for m,c in enumerate(coeff):
                if c < 0:
                    negative = {"n": n, "r": r, "power_second_increment": m, "scaled_coefficient": str(c)}
                    break
            if negative:
                break
        search.append({"n": n, "coefficients_checked": examined, "zero_coefficients": zeros,
                       "least_positive_degree": smallest_order, "counterexample": negative})
        if negative:
            break
    return search


if __name__ == "__main__":
    limit = int(sys.argv[1]) if len(sys.argv)>1 else 16
    results = run(limit)
    path = Path(__file__).resolve().parent / ("rank-mo-121687-two-level-" + str(limit) + ".json")
    path.write_text(json.dumps(results, indent=2) + "\n")
    print("Exact coefficients",sum(row["coefficients_checked"] for row in results),
          "negative witness",results[-1]["counterexample"])
