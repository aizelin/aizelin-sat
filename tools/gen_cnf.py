#!/usr/bin/env python3
"""Générateurs CNF déterministes (DIMACS sur la sortie standard).

usage : gen_cnf.py rand3 N RATIO SEED     3-SAT aléatoire, round(RATIO*N) clauses
        gen_cnf.py php M N                M pigeons dans N trous (insatisfiable si M > N)
        gen_cnf.py mixed SEED [NMAX]      petite CNF à largeurs variées (doublons, tautologies, clause vide)
"""
import random
import sys


def rand3(n, ratio, seed):
    r = random.Random(f"rand3 {n} {ratio} {seed}")
    cls = []
    for _ in range(round(ratio * n)):
        vs = r.sample(range(1, n + 1), 3)
        cls.append([v if r.getrandbits(1) else -v for v in vs])
    return n, cls


def php(m, n):
    def var(p, h):
        return p * n + h + 1

    cls = [[var(p, h) for h in range(n)] for p in range(m)]
    for h in range(n):
        for p in range(m):
            for q in range(p + 1, m):
                cls.append([-var(p, h), -var(q, h)])
    return m * n, cls


def mixed(seed, nmax=14):
    r = random.Random(f"mixed {seed} {nmax}")
    n = r.randint(1, nmax)
    cls = []
    # Peu de clauses unitaires, sinon presque tout est insatisfiable dès la propagation.
    for _ in range(r.randint(0, 5 * n)):
        w = r.choices([1, 2, 3, 4], weights=[1, 8, 16, 5])[0]
        c = [r.randint(1, n) * r.choice((1, -1)) for _ in range(w)]
        cls.append(c)
    if cls and r.random() < 0.03:
        cls[r.randrange(len(cls))] = []
    return n, cls


def dimacs(n, cls):
    lines = [f"p cnf {n} {len(cls)}"]
    lines += [" ".join(map(str, c + [0])) for c in cls]
    return "\n".join(lines) + "\n"


def main(argv):
    try:
        kind = argv[0]
        if kind == "rand3":
            inst = rand3(int(argv[1]), float(argv[2]), int(argv[3]))
        elif kind == "php":
            inst = php(int(argv[1]), int(argv[2]))
        elif kind == "mixed":
            inst = mixed(int(argv[1]), *(int(a) for a in argv[2:3]))
        else:
            raise ValueError
    except (IndexError, ValueError):
        sys.exit(__doc__)
    sys.stdout.write(dimacs(*inst))


if __name__ == "__main__":
    main(sys.argv[1:])
