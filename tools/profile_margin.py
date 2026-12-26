#!/usr/bin/env python3
"""Decode the minor-arc profile tapes and report how the certified price
moves if the lower bound `a` on log N is changed.

Each ProfileG<g>R<r>N<k> file certifies one or more rows
    profilePrice a b c q0 Q m h W l r <= 0.315
(ProfileFormula.lean).  The last node of a row's tape is an upper bound for
the whole price.  The `min 0.096 ...` and `0.003` terms do not depend on a;
the box profile does not either, so the price at another a is
    small + factor(a) * box,  factor(a) = min(c a^3, sqrt(Q) a) / exp(a/2)
(capped by 1/(c a sqrt l) when l > 0).

Usage: python3 tools/profile_margin.py [repo_dir]
"""
import glob, math, os, re, sys

SCALE = 9134385233318143238773030204476768872849578393600000000000000000000  # ScaledData.scale


def rows(repo):
    out = []
    for f in sorted(glob.glob(os.path.join(repo, 'ProfileG*.lean'))):
        g = re.search(r'ProfileG(\d)R', f)
        if not g:
            continue
        s = open(f).read()
        for m in re.finditer(r'def args(\d+) : Array Int := #\[([^\]]*)\]', s):
            r = int(m.group(1))
            args = [int(x) / SCALE for x in m.group(2).split(',')]
            parts = re.findall(r'def w%dP(\d+) : Array Entry := scaledEntries%% "([^"]*)"' % r, s)
            if not parts:
                continue
            parts.sort(key=lambda t: int(t[0]))
            last = parts[-1][1].split(';')[-1].split(',')
            out.append((int(g.group(1)), r, args, int(last[2]) / SCALE))
    return out


def twist(t):
    return math.sqrt(1 + (2 * math.pi * t) ** 2)


def factor(a, c, Q, l):
    ini = min(c * a ** 3, math.sqrt(Q) * a) / math.exp(a / 2)
    return ini if l == 0 else min(ini, 1 / (c * a * math.sqrt(l)))


def main():
    repo = sys.argv[1] if len(sys.argv) > 1 else '.'
    rs = rows(repo)
    print(f'{len(rs)} tape rows decoded')
    model = []
    for g, r, (a, b, c, q0, Q, h, W, l, rr), tot in rs:
        small = min(0.096, b * math.sqrt(2 / q0) / twist(l)) + 0.003
        model.append((g, small, (tot - small) / factor(a, c, Q, l), c, Q, l, tot))
    for g in sorted({m[0] for m in model}):
        print(f'group {g}: max certified price {max(m[6] for m in model if m[0] == g):.6f}')
    low = [m for m in model if m[0] in (0, 1)]  # the log N in [44.44, 46.052] band

    def worst(a):
        return max(s + factor(a, c, Q, l) * box for _, s, box, c, Q, l, _ in low)

    for a in (44.44, 44.3, 44.0, 43.5, 43.29, 42.78):
        print(f'a = {a:6.2f}  (N = {math.exp(a):.3e}): worst price {worst(a):.4f}')
    for cap in (0.315, 0.334):
        lo, hi = 40.0, 44.44
        for _ in range(60):
            mid = (lo + hi) / 2
            lo, hi = (lo, mid) if worst(mid) <= cap else (mid, hi)
        print(f'cap {cap}: lowest log N {hi:.4f}, H = {math.exp(hi):.4e}')


if __name__ == '__main__':
    main()
