"""Finite exact checks of word distances and of the constants argument."""

from fractions import Fraction
from itertools import product


def update(rule, bits):
    return tuple((rule >> (4*a + 2*b + c)) & 1 for a, b, c in zip(bits, bits[1:], bits[2:]))


def check_word_distances():
    comparisons = 0
    for rule in range(256):
        for n in range(3):
            width = 2*n + 3
            counts = []
            for padding in (0, 1):
                mismatches = 0
                for word in product((0, 1), repeat=width + 2*padding):
                    row = word
                    for _ in range(n):
                        row = update(rule, row)
                    before = row[len(row)//2]
                    after = update(rule, row)
                    mismatches += before != after[len(after)//2]
                counts.append(Fraction(mismatches, 2**(width+2*padding)))
            assert counts[0] == counts[1]
            if n == 0:
                expected = Fraction(sum(((rule >> k) & 1) != ((k >> 1) & 1) for k in range(8)), 8)
                assert counts[0] == expected
            comparisons += 1
    print(f"Common-window and padded-window distances agree in {comparisons} exact rule/time cases.")


def check_segment():
    grid = {Fraction(j, 128) for j in range(65)}
    valid = []
    for zero, one in product((0, 1), repeat=2):
        image = {(1-p)*zero + p*one for p in grid}
        if image == grid:
            valid.append((zero, one))
    assert valid == [(0, 1)]
    print("Of four maps on constant configurations, only the identity preserves the grid onto itself.")


if __name__ == "__main__":
    check_word_distances()
    check_segment()
