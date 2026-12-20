#!/usr/bin/env python3
"""Génère des instances insatisfiables (DIMACS) et leurs certificats LRAT (RUP) par un DPLL à arbre de
décisions, plus le fichier Rocq spec/TestInstances.v qui les embarque.

Preuve produite : pour chaque noeud D (liste de décisions) refuté, la clause (non D) est ajoutée avec
pour indices la chaîne de propagation unitaire jusqu'au conflit ; un noeud interne se déduit de ses deux
fils ; les clauses des fils sont ensuite supprimées.
Usage : python3 tools/gen_lrat.py   (depuis la racine du dépôt)
"""
import itertools
import os
import random
import sys

sys.setrecursionlimit(10000)


def php(pigeons, holes):
    """pigeons -> trous : chaque pigeon dans un trou, au plus un pigeon par trou."""
    var = lambda i, j: i * holes + j + 1
    cls = [[var(i, j) for j in range(holes)] for i in range(pigeons)]
    for j in range(holes):
        for i1, i2 in itertools.combinations(range(pigeons), 2):
            cls.append([-var(i1, j), -var(i2, j)])
    return pigeons * holes, cls


def rand3(nvars, ncl, seed):
    rng = random.Random(seed)
    cls = []
    for _ in range(ncl):
        vs = rng.sample(range(1, nvars + 1), 3)
        cls.append([v if rng.random() < 0.5 else -v for v in vs])
    return nvars, cls


class Prover:
    def __init__(self, nvars, clauses):
        self.nvars = nvars
        self.db = {i + 1: list(c) for i, c in enumerate(clauses)}  # clauses actives
        self.next_id = len(clauses) + 1
        self.out = []

    def propagate(self, decisions):
        """Retourne (hints, conflit?) ; hints = clauses unitaires dans l'ordre puis clause falsifiée."""
        asg = {abs(d): d > 0 for d in decisions}
        hints = []
        changed = True
        while changed:
            changed = False
            for cid in sorted(self.db):
                free, sat = [], False
                for l in self.db[cid]:
                    a = asg.get(abs(l))
                    if a is None:
                        free.append(l)
                    elif a == (l > 0):
                        sat = True
                        break
                if sat:
                    continue
                if not free:
                    return hints + [cid], True, asg
                if len(free) == 1:
                    asg[abs(free[0])] = free[0] > 0
                    hints.append(cid)
                    changed = True
        return hints, False, asg

    def new_clause(self, lits, hints):
        cid = self.next_id
        self.next_id += 1
        self.db[cid] = lits
        self.out.append("%d %s0 %s0" % (cid, "".join("%d " % l for l in lits), "".join("%d " % h for h in hints)))
        return cid

    def solve(self, decisions):
        """Réfute le noeud ; retourne l'indice de la clause (non decisions)."""
        hints, conflict, asg = self.propagate(decisions)
        lits = [-d for d in decisions]
        if conflict:
            return self.new_clause(lits, hints)
        # variable de branchement : première variable libre d'une clause active
        x = next((abs(l) for cid in sorted(self.db) for l in self.db[cid] if abs(l) not in asg), None)
        if x is None:
            raise ValueError("formule satisfiable")
        a = self.solve(decisions + [x])
        b = self.solve(decisions + [-x])
        cid = self.new_clause(lits, [a, b])
        self.out.append("%d d %d %d 0" % (cid, a, b))
        del self.db[a], self.db[b]
        return cid


def dimacs(nvars, cls):
    return "p cnf %d %d\n" % (nvars, len(cls)) + "".join(" ".join(map(str, c)) + " 0\n" for c in cls)


def prove(nvars, cls):
    p = Prover(nvars, cls)
    p.solve([])
    return "\n".join(p.out) + "\n"


def main():
    root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
    insts = [("php32",) + php(3, 2), ("php43",) + php(4, 3), ("php54",) + php(5, 4)]
    seed = 1
    while True:  # première instance 3-SAT aléatoire insatisfiable
        n, cls = rand3(12, 70, seed)
        try:
            prove(n, cls)
            seed += 1
        except ValueError:
            seed += 1
            continue
        break
    # (seed courant n'est pas gardé : on relit l'instance trouvée)
    n, cls = rand3(12, 70, seed - 1)
    insts.append(("rand12", n, cls))
    os.makedirs(os.path.join(root, "tests"), exist_ok=True)
    rocq = ["(** Instances et certificats engendrés par tools/gen_lrat.py (ne pas éditer). *)\n",
            "From Stdlib Require Import String.\n\n"]
    for name, n, cls in insts:
        d, l = dimacs(n, cls), prove(n, cls)
        open(os.path.join(root, "tests", name + ".cnf"), "w", newline="\n").write(d)
        open(os.path.join(root, "tests", name + ".lrat"), "w", newline="\n").write(l)
        rocq.append('Definition %s_cnf := "%s"%%string.\n' % (name, d))
        rocq.append('Definition %s_lrat := "%s"%%string.\n\n' % (name, l))
        print(name, "vars", n, "clauses", len(cls), "pas LRAT", l.count("\n"))
    open(os.path.join(root, "spec", "TestInstances.v"), "w", newline="\n").write("".join(rocq))


if __name__ == "__main__":
    main()
