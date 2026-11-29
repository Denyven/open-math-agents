"""Verify every coefficient at a fixed dimension, using exact integers.

Process x_j=x_(j-1)+y_j from the last variable backwards. Prefixes of
the exponent vector stay fixed. A subtree whose coefficients in the
remaining x variables are already nonnegative needs no further expansion.
Storage depends on sparse prefix states, not on the number of final monomials.
"""
from collections import defaultdict
from math import comb
from pathlib import Path
import json
import sys
import time


def original_weights(n):
    power = 2*n-2
    weights = defaultdict(int)

    def distribute(prefix, slots, remaining, ways):
        if slots == 1:
            weights[tuple(prefix)] += 2**n * ways
            return
        for amount in range(remaining+1):
            distribute([*prefix, n*amount], slots-1, remaining-amount, ways*comb(remaining,amount))

    distribute([], n, power, 1)
    for mask in range(1 << n):
        small = 2*(n-mask.bit_count()-1)
        prefix = tuple(small+2*n*((mask >> i)&1) for i in range(n-1))
        weights[prefix] -= n**power
    return {prefix: value for prefix,value in weights.items() if value}


def direct_value(n, x):
    power = 2*n-2
    rhs = 1
    for i, v in enumerate(x):
        others = 1
        for j,w in enumerate(x):
            if j != i:
                others *= w
        rhs *= v**power + others**2
    return 2**n * sum(v**n for v in x)**power - n**power * rhs


def direct_coefficient(n, weights, exponents):
    degree = n*(2*n-2)
    total = 0
    for prefix,weight in weights.items():
        power = (*prefix, degree-sum(prefix))
        slots = 0
        choices = 1
        for a,m in zip(reversed(power),reversed(exponents)):
            slots += a
            if slots < m:
                choices = 0
                break
            choices *= comb(slots,m)
            slots -= m
        total += weight*choices
    return total


def verify(n, tail_bounds=False):
    degree = n*(2*n-2)
    weights = original_weights(n)
    choose = [[comb(a,m) for m in range(a+1)] for a in range(degree+1)]
    integer_powers = [[b**a for a in range(degree+1)] for b in range(n+1)]
    result = {"n": n, "degree": degree, "initial_monomials": len(weights), "covered": 0,
              "positive_subtrees": 0, "evaluated_coefficients": 0, "counterexample": None}
    if tail_bounds:
        result["tail_certificates"] = 0
    sum_tails = {}
    expected = comb(degree+n-1,n-1)
    start = time.monotonic()

    def evaluated_tail(j, remaining, rows, m):
        total = 0
        for prefix,w in rows.items():
            k = remaining-sum(prefix)
            if k<m or not w:
                continue
            key = (j,k,m)
            if key not in sum_tails:
                sum_tails[key] = sum(choose[k][i] * integer_powers[j-1][k-i] for i in range(m,k+1))
            value = sum_tails[key]
            for i,a in enumerate(prefix,1):
                value *= integer_powers[i][a]
            total += value*w
        return total

    def expand(j, remaining, rows, tail):
        if not any(w < 0 for w in rows.values()):
            result["positive_subtrees"] += 1
            result["covered"] += comb(remaining+j-1,j-1)
            total = 0
            for prefix,w in rows.items():
                value = integer_powers[j][remaining-sum(prefix)]
                for i,a in enumerate(prefix,1):
                    value *= integer_powers[i][a]
                total += value*w
            return total
        arrays = [(prefix[:-1],w,choose[remaining-sum(prefix)]) for prefix,w in rows.items()]
        signed_groups = {}
        if tail_bounds:
            groups = defaultdict(list)
            for key,w,b in arrays:
                if w:
                    groups[key].append((len(b)-1,w,b))
            signed_groups = {key: sorted(values,reverse=True) for key,values in groups.items()
                             if any(w<0 for _,w,_ in values)}

        def certifies_tail(m):
            for entries in signed_groups.values():
                cumulative = 0
                for k,w,b in entries:
                    if k < m:
                        break
                    cumulative += w*b[m]
                    if cumulative < 0:
                        return False
            return True

        subtotal = 0
        for m in range(remaining+1):
            # For l >= m, C(k,l)/C(k,m) = C(k-m,l-m)/C(l,m) is increasing
            # in k. Nonnegative upper sums for the signed weights w*C(k,m)
            # therefore imply a nonnegative new coefficient for every l >= m.
            if tail_bounds and (m<4 or not m & (m-1)) and certifies_tail(m):
                result["tail_certificates"] += 1
                result["covered"] += comb(remaining-m+j-1,j-1)
                return subtotal+evaluated_tail(j,remaining,rows,m)
            if j == 2:
                value = sum(w*b[m] for _,w,b in arrays if m < len(b))
                result["covered"] += 1
                result["evaluated_coefficients"] += 1
                if value < 0:
                    exponents = (remaining-m,m,*tail)
                    assert value == direct_coefficient(n,weights,exponents)
                    result["counterexample"] = {"exponents": exponents,"scaled_coefficient": str(value)}
                    raise ArithmeticError("verified negative coefficient")
                subtotal += value
            else:
                child = defaultdict(int)
                for prefix,w,b in arrays:
                    if m < len(b):
                        child[prefix] += w*b[m]
                subtotal += expand(j-1,remaining-m,child,(m,*tail))
        return subtotal

    try:
        total = expand(n,degree,weights,())
        assert result["covered"] == expected
        assert total == direct_value(n, range(1,n+1))
        result["sum_at_unit_increments"] = str(total)
    except ArithmeticError:
        if result["counterexample"] is None:
            raise
    result["total_possible"] = expected
    result["seconds"] = round(time.monotonic()-start,2)
    return result


if __name__ == "__main__":
    tail_bounds = "--tail" in sys.argv[1:]
    dimensions = [int(arg) for arg in sys.argv[1:] if arg != "--tail"] or [3,4,5,6]
    folder = Path(__file__).resolve().parent
    for n in dimensions:
        assert n >= 3
        row = verify(n,tail_bounds)
        print(json.dumps(row), flush=True)
        suffix = "-tail" if tail_bounds else ""
        path = folder / ("rank-mo-121687-all-coefficients-" + str(n) + suffix + ".json")
        path.write_text(json.dumps(row,indent=2) + "\n")
        if row["counterexample"]:
            break
