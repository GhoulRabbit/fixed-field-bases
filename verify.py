"""Local finite checks for sections 2--4 and 6. Python 3.10 or later, standard library.

These computations do not use or establish any choice principle. Run with
    python verify.py
"""
from collections import Counter
from itertools import permutations, product


def labels():
    # Exhaust all binary labels on orderings of a pair and a triple.
    # Test against the full table, not merely agreement at one ordering.
    P = list(product(permutations(range(2)), permutations(range(3))))
    def mul(a,b):
        return tuple(tuple(u[t] for t in v) for u,v in zip(a,b))
    table = [[P.index(mul(a,b)) for b in P] for a in P]
    masks = range(1 << len(P))
    fixed = Counter()
    weak = 0
    for mask in masks:
        bit = [(mask >> i) & 1 for i in range(len(P))]
        stabilizer = [g for g,row in enumerate(table)
                      if all(bit[j]==bit[k] for j,k in enumerate(row))]
        fixed[len(stabilizer)] += 1
        tables = [tuple(bit[k] for k in row) for row in table]
        # Quotient by equality of right-composition tables.
        for t in range(len(P)):
            assert {table[g][t] for g in stabilizer} == {
                j for j in range(len(P)) if tables[j] == tables[t]}
        for block in range(2):
            codes = [{(P[t][block].index(x),tables[t]) for t in range(len(P))}
                     for x in range(block+2)]
            for x,y in product(range(block+2),repeat=2):
                same = any(P[g][block][x]==y for g in stabilizer)
                assert same == bool(codes[x] & codes[y])
        if any(bit[0]==bit[g] and g not in stabilizer for g in range(len(P))):
            weak += 1
    print('Binary labels:',len(masks),'stabilizer order histogram:',sorted(fixed.items()))
    print('Single-value test admits a spurious permutation:',weak)


def group_shadows():
    # C2 x C2 x C2 and S3 x C2. Enumerate all subgroup pairs H <= G in
    # each group. Project to prefixes and test the constant-index assertion.
    for sizes in [(2,2,2),(3,2)]:
        P = list(product(*(permutations(range(m)) for m in sizes)))
        def mul(a,b):
            return tuple(tuple(u[t] for t in v) for u,v in zip(a,b))
        multiplication = {(a,b):mul(a,b) for a,b in product(P,repeat=2)}
        def subgroup(m):
            return frozenset(u for i,u in enumerate(P) if m >> i & 1)
        groups = []
        for mask in range(1,1 << len(P),2):
            S = subgroup(mask)
            if all(multiplication[a,b] in S for a,b in product(S,repeat=2)):
                groups.append(S)
        # Every such S contains the identity and is closed under products.
        stats = Counter()
        for H,G in product(groups,repeat=2):
            if not H<=G:
                continue
            h,g = {()}, {()}
            for n in range(1,len(sizes)+1):
                hh,gg = {x[:n] for x in H},{x[:n] for x in G}
                old,new = len(g)//len(h),len(gg)//len(hh)
                assert old<=new
                preimage = {x for x in gg if x[:-1] in h}
                assert (old == new) == (preimage == hh)
                if len(gg)>len(g) and old==new:
                    kernel = {x for x in gg if x[:-1]==P[0][:n-1]}
                    assert kernel<=hh
                    for p in (2,3,5,7):
                        # Compare invariant solutions of the two systems
                        # on a free orbit of N. Constants are all invariants.
                        aug = [v for v in range(p) if len(kernel)*v%p==0]
                        norm = [v for v in range(p) if len(kernel)*v%p==1]
                        assert bool(norm)==(len(aug)==1)
                        stats['invertible' if norm else 'modular'] += 1
                stats['equal' if old==new else 'strict'] += 1
                h,g = hh,gg
        print('Block sizes:',sizes,'subgroups:',len(groups),'tests:',sorted(stats.items()))


def code_sets(p,m):
    # Product of monic linear factors over F_p, computed as a formal
    # polynomial, not a function on the finite field.
    points = list(product(range(p),repeat=m))
    one = {(0,)*(m+1):1}
    def multiply(f,x):
        g = Counter()
        for ex,a in f.items():
            for j,b in enumerate((1,)+tuple(-t for t in x)):
                key = ex[:j]+(ex[j]+1,)+ex[j+1:]
                g[key] += a*b
        return {k:v%p for k,v in g.items() if v%p}
    codes = set()
    for mask in range(1<<len(points)):
        f=one
        for i,x in enumerate(points):
            if mask >> i & 1:
                f=multiply(f,x)
        key = frozenset(f.items())
        assert key not in codes
        codes.add(key)
    print('Subsets of F_%d^%d:'%(p,m),len(codes),'distinct formal codes')


def graphs():
    # Enumerate all directed graphs with 1 to 3 vertices and all choices
    # of individually distinguished vertices. Verify the stable relation
    # against every partition satisfying (3), independently of iteration.
    stats = Counter()
    for n in (1,2,3):
        nodes = tuple(range(n))
        parts = [c for c in product(nodes,repeat=n)
                 if all(c[i] <= 1+max(c[:i],default=-1) for i in nodes)]
        def equivalent(c):
            return frozenset((i,j) for i,j in product(nodes,repeat=2) if c[i]==c[j])
        diagonal = equivalent(nodes)
        for edges in range(1 << (n*n)):
            succ = [frozenset(j for j in nodes if (edges >> (i*n+j))&1) for i in nodes]
            for marks in range(1 << n):
                plain = {i for i in nodes if not (marks >> i)&1}
                def image(c,i):
                    return frozenset(c[j] for j in succ[i])
                def compatible(c):
                    return all(i==j or i in plain and j in plain and
                               image(c,i)==image(c,j) for i,j in equivalent(c))
                c = tuple(i if i not in plain else -1 for i in nodes)
                for step in range(n+1):
                    sig = [(c[i],image(c,i)) for i in nodes]
                    nxt = tuple(sig.index(s) for s in sig)
                    if equivalent(c) == equivalent(nxt):
                        break
                    c=nxt
                else:
                    raise AssertionError('Unexpectedly long chain')
                assert compatible(c)
                valid = [d for d in parts if compatible(d)]
                assert all(equivalent(d)<=equivalent(c) for d in valid)
                if len(set(map(succ.__getitem__,plain)))==len(plain):
                    remaining = set(plain)
                    while remaining:
                        minima = {i for i in remaining if not succ[i]&remaining}
                        if not minima:
                            break
                        remaining-=minima
                    if not remaining:
                        assert equivalent(c)==diagonal
                        stats['relative foundation and extensionality']+=1
                stats['discrete' if equivalent(c)==diagonal else 'nontrivial']+=1
    print('Marked graphs:',sorted(stats.items()))


if __name__ == '__main__':
    labels()
    group_shadows()
    for p,m in [(2,3),(3,2),(5,1)]:
        code_sets(p,m)
    graphs()


# The two estimates use the same record, comprising an independent set
# of differences and a linear form. Work throughout in prime fields.
def matrix_rank(rows, p):
    pivots = {}
    for row in rows:
        x = list(row)
        for j in range(len(x)):
            t = x[j] % p
            if not t:
                continue
            if j not in pivots:
                inv = pow(t, -1, p)
                pivots[j] = tuple((v * inv) % p for v in x)
                break
            x = [(v - t * b) % p for v, b in zip(x, pivots[j])]
    return len(pivots)


def partial_records(p):
    # Two binary levels have three cells. Work in the three difference
    # coordinates. Weights on the two members of a cell are (a,1-a).
    from itertools import combinations
    vectors = list(product(range(p), repeat=3))
    flips = list(product(range(2), repeat=2))

    def move(x, g, scalar):
        i, j = g
        a, b, c = x
        if i:
            a = (scalar - a) % p
            b, c = c, b
        if j:
            b, c = (scalar - b) % p, (scalar - c) % p
        return (a, b, c)

    by_vector = [{x: move(x, g, 0) for x in vectors} for g in flips]
    by_weight = [{x: move(x, g, 1) for x in vectors} for g in flips]
    examples, mixed, equality = 0, 0, 0
    for size in range(4):
        for B in combinations(vectors[1:], size):
            if matrix_rank(B, p) != size:
                continue
            at_one = sum(x[1:] == (0, 0) for x in B)
            # Two successive passages occur precisely when the first
            # stage is covered there and level two adds a new vector.
            k = 2 if at_one and size > 1 else int(size > 0)
            shifted = [frozenset(f[x] for x in B) for f in by_vector]
            for w in vectors:
                orbit = {(v, f[w]) for v, f in zip(shifted, by_weight)}
                h = sum((v, f[w]) == (shifted[0], w)
                        for v, f in zip(shifted, by_weight))
                assert h * len(orbit) == 4
                assert len(orbit) >= 2 ** k
                assert h <= 1 + (3 - size)
                if size == 3:
                    assert h == 1
                    mixed += int(not at_one)
                elif size:
                    equality += int(h == 1 + (3 - size))
                examples += 1
    print("Two binary levels, p =", p, "records:", examples,
          "full with empty first slice:", mixed,
          "nonempty proper equality cases:", equality)


def three_point_block(p):
    # A regular action on the six enumerations of a three-point block.
    permutations3 = list(permutations(range(3)))
    n = len(permutations3)
    mul = [[permutations3.index(tuple(x[t] for t in y)) for y in permutations3]
           for x in permutations3]
    J = [0, permutations3.index((1, 0, 2))] if p != 2 else [
        0, permutations3.index((1, 2, 0)), permutations3.index((2, 0, 1))]
    d = len(J)
    weights = tuple(pow(d, -1, p) if i in J else 0 for i in range(n))
    assert sum(weights) % p == 1
    visited, B = set(J), []
    for q in range(n):
        if q in visited:
            continue
        for u in J:
            t = mul[u][q]
            visited.add(t)
            B.append(tuple((int(i == t) - int(i == u)) % p for i in range(n)))
    assert len(visited) == n
    assert all(sum(x) % p == 0 for x in B)
    assert matrix_rank(B, p) == len(B) == n - d > 0
    records = []
    for g in range(n):
        def translate(x):
            return tuple(x[mul[g].index(i)] for i in range(n))
        records.append((frozenset(map(translate, B)), translate(weights)))
    assert {i for i in range(n) if records[i] == records[0]} == set(J)
    c = n - 1 - len(B)
    assert (1 + c) * len(set(records)) == n
    print("One three-point block, p =", p, "codimension:", c,
          "stabilizer:", d, "orbit:", len(set(records)))


def regular_binary():
    # For one three-point block G = S3 acts regularly on six positions.
    # Even binary words are vectors in the augmentation space. Odd
    # words record all normalized weights. Count their joint stabilizers.
    perms = list(permutations(range(3)))
    left = [[perms.index(tuple(x[t] for t in y)) for y in perms] for x in perms]
    action = [[sum(1 << g[j] for j in range(6) if x & (1 << j))
               for x in range(64)] for g in left]
    weights = Counter(tuple(i for i, go in enumerate(action) if go[w] == w)
                      for w in range(64) if w.bit_count() % 2)
    vectors = tuple(x for x in range(1, 64) if not x.bit_count() % 2)
    tested = sorted(set().union(*weights))
    hist = Counter()

    def visit(start, B, span):
        vfix = tuple(i for i in tested if all(action[i][x] in B for x in B))
        hist[len(B), vfix] += 1
        if len(B) == 5:
            return
        for j in range(start, len(vectors)):
            x = vectors[j]
            if x not in span:
                visit(j + 1, B + (x,), span + tuple(x ^ y for y in span))

    visit(0, (), (0,))
    grouped = Counter()
    for (size, vfix), sets in hist.items():
        c = 5 - size
        for wfix, count in weights.items():
            h = len(set(vfix) & set(wfix))
            assert h in (1, 3)
            if h == 3:
                assert c >= 2 and c != 3
            grouped[c, h] += sets * count
    assert sum(grouped.values()) == 3654560
    order_three = sorted((c, n) for (c, h), n in grouped.items() if h == 3)
    assert order_three == [(2, 10), (4, 2), (5, 2)]
    print("S3 over F2, records:", sum(grouped.values()),
          "order-three stabilizers by codimension:", order_three)


def indices():
    # Recover subgroup indices from the first twelve values
    # of the codimension parameter, including the minimal value 11.
    cyclic = [[(i + j) % 12 for j in range(12)] for i in range(12)]
    alternating = [x for x in permutations(range(4))
                   if sum(x[i] > x[j] for i in range(4)
                          for j in range(i + 1, 4)) % 2 == 0]
    assert len(alternating) == 12
    a4 = [[alternating.index(tuple(x[t] for t in y)) for y in alternating]
          for x in alternating]
    for name, mul in (("C12", cyclic), ("A4", a4)):
        ds = set()
        for mask in range(1, 1 << 12, 2):
            H = {j for j in range(12) if mask & (1 << j)}
            if all(mul[i][j] in H for i in H for j in H):
                ds.add(12 // len(H))
        gen = {12} | {12 - d for d in ds}
        spectrum = {11}
        for c in range(12, 23):
            if any(c - d in spectrum for d in gen):
                spectrum.add(c)
        assert {23 - c for c in spectrum} == ds
        assert (21 in spectrum) == (name == "C12")
        print(name, "subgroup indices:", sorted(ds), "codimensions below 23:", sorted(spectrum))


if __name__ == "__main__":
    for prime in (2, 3):
        partial_records(prime)
        three_point_block(prime)
    regular_binary()
    indices()
