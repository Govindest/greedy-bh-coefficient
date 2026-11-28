#!/usr/bin/env python3
"""Exact finite checks for the sign-word bijection and rejection conventions."""

from fractions import Fraction
from itertools import accumulate, combinations, combinations_with_replacement
from math import comb, factorial


def check_ballot(h):
    d = 2*h - 1
    images = set()
    for minus in combinations(range(d), h-1):
        signs = [-1 if i in minus else 1 for i in range(d)]
        first_negative = next((i for i, s in enumerate(accumulate(signs)) if s < 0), None)
        if first_negative is None:
            continue
        image = tuple(-v if i <= first_negative else v for i, v in enumerate(signs))
        assert sum(image) == 3 and image not in images
        first_positive = next(i for i, s in enumerate(accumulate(image)) if s > 0)
        assert first_positive == first_negative
        assert tuple(-v if i <= first_positive else v for i, v in enumerate(image)) == tuple(signs)
        images.add(image)
    assert len(images) == comb(d, h-2)
    assert Fraction(len(images), factorial(d)) == Fraction(1, factorial(h-2)*factorial(h+1))


def sorted_sums(terms, h):
    return [sum(word) for word in combinations_with_replacement(terms, h)]


def check_greedy(h):
    terms = [0]
    x = 1
    while len(terms) < 6:
        candidate = sorted_sums([*terms, x], h)
        if len(candidate) == len(set(candidate)):
            terms.append(x)
        else:
            upper = set(sorted_sums(terms, h))
            possible = any(
                r*x + lower in upper
                for r in range(1, h+1)
                for lower in sorted_sums(terms, h-r)
            )
            assert possible
        x += 1
    # O'Bryant's Lemma 6 through the fourth positive mark.
    assert terms[1:5] == [1, h+1, h*h+h+1, ((h+3)//2)*h*h+(3*h+2)//2]
    return terms


def check_marked_box(h):
    n = 4*h
    q, r = n//4, n//2
    marks = [2**i for i in range(n+1)]
    assert (h-1)*marks[q] < marks[r]
    slots = set()
    for early in combinations(range(1, q+1), h):
        for late in combinations(range(r+1, n+1), h-1):
            support = early+late
            for plus in late:
                signs = (-1,)+(1,)*(h-1)+tuple(1 if j == plus else -1 for j in late)
                assert (support, signs) not in slots
                slots.add((support, signs))
                assert sum(s*marks[j] for s, j in zip(signs, support)) < marks[plus]
    assert len(slots) == (h-1)*comb(q, h)*comb(n-r, h-1)


if __name__ == "__main__":
    for h in range(2, 11):
        check_ballot(h)
    for h in range(2, 6):
        print(h, check_greedy(h))
        if h >= 3:
            check_marked_box(h)
    for h in range(3, 100):
        assert h*(h-1) < 2**(2*h-3)
        d = 2*h-1
        c = Fraction(1, factorial(h-2)*factorial(h+1))
        saving = Fraction(h-1, 4**h*2**(h-1)*factorial(h)*factorial(h-1))
        assert saving/c == Fraction(h+1, 2**(3*h-1))
        assert 0 < saving/c <= Fraction(1, 2**(d+1))
        assert c*(1-Fraction(1, 2**d)+Fraction(h*(h-1), 4**d)) < c-saving
        if h == 3:
            assert c-saving == Fraction(21, 512)
    print("Finite ballot, rejection and coefficient checks passed.")
