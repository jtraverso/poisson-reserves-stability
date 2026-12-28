"""Data for the overload figure of Paper 1 (draft), in exact rational arithmetic.

Reproduces `bound` from review/2026-12-16-091755/verificar-sobrecarga-091755.py
(48-block cycle, d = 191, rescue at lambda = 1, threshold k = 26) and tabulates
the factorial-moment Markov bound for every degree 1 <= j <= 26 under the three
profiles of the paper: no reserve, 1/(91 s) and 18351/(200000 s).

Usage:  python -I gen_overload_data.py ../01_manuscript/figures/overload.dat
"""
from fractions import Fraction
from math import prod
import sys


def bound(mean, threshold, gamma, degree):
    profile = prod(1 - a * gamma for a in range(degree))
    falling = prod(threshold - a for a in range(degree))
    return mean**degree * profile / falling


def main(path):
    s, k, d = 48, 26, 191
    p = Fraction(2, 9) - Fraction(5, 72 * d) - Fraction(1, 48 * d * (d - 2))
    mean = s * p
    assert mean == Fraction(384425, 36099)
    gammas = (('poisson', Fraction(0)),
              ('r020', Fraction(1, 91 * s)),
              ('atlas', Fraction(18351, 200000 * s)))
    table = [(j, [bound(mean, k, g, j) for _, g in gammas]) for j in range(1, k + 1)]
    for col in range(3):
        j_min = min(table, key=lambda row: row[1][col])[0]
        assert j_min == 16, (gammas[col][0], j_min)
    with open(path, 'w', encoding='ascii', newline='\n') as out:
        out.write('j poisson r020 atlas\n')
        for j, values in table:
            out.write('%d %s\n' % (j, ' '.join('%.9e' % float(v) for v in values)))
    j16 = table[15][1]
    print('minimizing degree 16:', ['%.12f' % float(v) for v in j16])


if __name__ == '__main__':
    main(sys.argv[1])
