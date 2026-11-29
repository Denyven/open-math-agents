"""Check the finite prime-power window count against direct residue tests."""
from itertools import product
from math import prod


def passes(n, p, k, length):
    modulus = p ** (length + 1)
    for offset in range(k + 1):
        shifted = (n - offset) % modulus
        if shifted % p:
            continue
        m = shifted // p
        if m % p == 0:
            return False
        if all(2 * (m % p**j) < p**j for j in range(1, length + 1)):
            return False
    return True


def predicted_good(p, k, length):
    assert p % 2 == 1 and 2 * k < p and length >= 1
    h = (p - 1) // 2
    failed_words = p ** (length - 1) + h * (h + 1) ** (length - 1)
    return p ** (length + 1) - (k + 1) * failed_words


if __name__ == '__main__':
    cases = 0
    residues = 0
    for p, length in product((3, 5, 7, 11), range(1, 5)):
        for k in range((p + 1) // 2):
            modulus = p ** (length + 1)
            good = sum(passes(n, p, k, length) for n in range(modulus))
            assert good == predicted_good(p, k, length), (p, k, length, good)
            cases += 1
            residues += modulus
    print(f'Checked {cases} single-prime windows over {residues:,} residues.')
    for k, length, primes in [(1, 2, (3, 5)), (2, 2, (5, 7)), (3, 1, (7, 11, 13))]:
        modulus = prod(p ** (length + 1) for p in primes)
        good = sum(all(passes(n, p, k, length) for p in primes) for n in range(modulus))
        assert good == prod(predicted_good(p, k, length) for p in primes)
        print(f'k={k}, L={length}, p={primes}: {good:,}/{modulus:,} residues pass.')
