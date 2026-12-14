"""Reproduce the finite checks and the mixed construction. Python 3.9+, no dependencies."""
import argparse
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PAIRS = tuple(combinations(range(5), 2))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(name):
    text = (ROOT / 'data' / (name + '.txt')).read_text(encoding='ascii')
    return [tuple(map(int, line.split())) for line in text.splitlines()]


def matrix(rows, p):
    require(len(rows) == p and p % 2 == 1 and all(len(r) == 5 for r in rows), 'matrix size')
    u = p // 2
    target = list(range(-u, u + 1))
    for i, j in PAIRS:
        require(sorted(r[j] - r[i] for r in rows) == target, f'matrix {p}, pair {i},{j}')


def check(rows, n, bound, omit=None, output=None):
    # Enumerate all pairs directly. Separately count the six distances from the proof.
    seen = bytearray(bound + 1)
    six = bytearray(6*n + 1)
    count = total = largest = 0
    for row in rows:
        count += 1
        require(len(row) == 5 and row[0] == 0 and row[-1] <= bound, f'bad ruler {count}')
        for i, j in PAIRS:
            d = row[j] - row[i]
            if d <= 0 or d > bound or seen[d]:
                raise ValueError(f'invalid or repeated distance {d} at row {count}')
            seen[d] = 1
        if omit is None:
            _, a, b, c, f = row
            for d in (a, b-a, c-b, f-c, b, f-b):
                require(d <= 6*n and six[d] == 0, f'six-distance condition at {count}')
                six[d] = 1
        if output is not None:
            print(*row, file=output)
        total += row[-1]
        largest = max(largest, row[-1])
    require(count == n, f'expected {n} rulers')
    if omit is None:
        require(sum(seen) == largest == bound == 10*n, 'scope')
        require(sum(six) == 6*n and 2*total == 18*n*n+3*n, 'length')
        print(f'n={n:,}   D={largest:,}   S={total:,}   PASS')
    else:
        require(all(seen[d] == (d % omit != 0) for d in range(1, bound+1)), 'relative cover')


def inputs():
    for p in (41, 61):
        rows = read(f'M{p}')
        matrix(rows, p)
        f = 16 if p == 41 else 23
        require(rows[0] == (f, f, f, f, 0), 'fixed column')
        for i in range(1, p, 4):
            x, y, z, w, _ = rows[i]
            orbit = [(x,y,z,w,0),(y,x,w,z,0),(z,w,x,y,0),(w,z,y,x,0)]
            require(rows[i:i+4] == orbit, 'orbit expansion')
        check(read(f'A{p}'), 2*(p-1)//5, 4*p, p)
        print(f'A{p} and M{p}   PASS')
    for n in (10, 12, 20):
        check(read('B10' if n == 10 else f'F{n}'), n, 10*n)


def split(y, h):
    # No sorting between steps. Coordinate indices refer to labels.
    for b in range(5):
        yield (y[b-1], y[(b+1)%5], 2*h+y[b], 4*h+y[b-2], 4*h+y[(b+2)%5])


def extend(p, columns, old):
    h = 4*p*len(columns)
    for row, col in product(read(f'A{p}'), columns):
        y = tuple(x+8*p*m for x, m in zip(row, col))
        for u in split(y, h):
            for v in split(u, 5*h):
                low = min(v)
                yield tuple(x-low for x in sorted(v))
    for row in old:
        yield tuple(p*x for x in row)


def build(word):
    # The matrix for the last step's output is unnecessary.
    s, columns, family = 1, [(0,)*5], read('B10')
    for i, p in enumerate(word):
        family = extend(p, columns, family)
        s *= p
        if i < len(word)-1:
            columns = [tuple(u+p*v for u,v in zip(x,y))
                       for x,y in product(read(f'M{p}'), columns)]
            matrix(columns, s)
    return s, family


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('factors', type=int, nargs='*', help='sequence of 41 and 61')
    parser.add_argument('--out', type=Path, help='write one family to a new file')
    args = parser.parse_args()
    if args.out and not args.factors:
        parser.error('--out requires explicit factors')
    inputs()
    for word in ([args.factors] if args.factors else [(41,), (61,), (41,41), (41,61), (61,41), (61,61)]):
        size = 10
        for p in word:
            require(p in (41,61), 'choose 41 or 61')
            size *= p
        require(size <= 3000000, 'example exceeds the 3,000,000 row resource guard')
        s, family = build(word)
        if args.out:
            with args.out.open('x', encoding='ascii') as fp:
                check(family, 10*s, 100*s, output=fp)
        else:
            check(family, 10*s, 100*s)


if __name__ == '__main__':
    main()
