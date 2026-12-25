#!/usr/bin/env python3
"""Teste build/bin/aizelin-sat, aizelin-check et aizelin-liar (appelé par scripts/test-solver.sh).

usage : test_solver.py [--solver fast|core|ref] [--small]
Avec fast (défaut), tout refus du noyau opposé à l'oracle (compteur [rejects]) est un échec.
La suppression de clauses est éteinte par défaut (aucune suppression attendue) ; [deletion] couvre --delete-clauses.
--small : jeu réduit, pour core et ref.

Réponses comparées à la force brute (n <= 20) ou à la réponse connue ; chaque modèle est évalué sur la formule ;
chaque certificat UNSAT passe par aizelin-check ; des certificats faux doivent être refusés.
Avec fast, aizelin-liar oppose ensuite au noyau des oracles menteurs : mêmes exigences sur les réponses, et le
compteur de refus doit être non nul.
"""
import os
import random
import resource
import subprocess
import sys

sys.dont_write_bytecode = True
import gen_cnf  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SOLVER = os.path.join(ROOT, "build", "bin", "aizelin-sat")
CHECK = os.path.join(ROOT, "build", "bin", "aizelin-check")
LIAR = os.path.join(ROOT, "build", "bin", "aizelin-liar")
INST = os.path.join(ROOT, "build", "inst", "test")
TIMEOUT = 120
BIG_TIMEOUT = 1800  # formules à 20 000 variables avec core et ref

SOLVER_KIND = "fast"
SMALL = False

done = 0
rejects = 0
failed = []
counts = {"SAT": 0, "UNSAT": 0}


def brute(n, cls):
    """Force brute en parallèle sur les bits : le bit a d'un entier = valeur sous l'affectation a."""
    size = 1 << n
    full = (1 << size) - 1
    tables = []
    for v in range(n):
        half = 1 << v
        t = ((1 << half) - 1) << half
        width = 2 * half
        while width < size:
            t |= t << width
            width *= 2
        tables.append(t)
    models = full
    for c in cls:
        s = 0
        for l in c:
            s |= tables[l - 1] if l > 0 else full ^ tables[-l - 1]
        models &= s
    return "SAT" if models else "UNSAT"


def run(cmd):
    return subprocess.run(cmd, capture_output=True, text=True, timeout=TIMEOUT)


def write(path, text):
    with open(path, "w", newline="\n") as f:
        f.write(text)


def result(name, problem):
    global done
    done += 1
    if problem:
        failed.append(f"{name} : {problem}")


def solver_cmd(cnf, proof):
    return [SOLVER, cnf, "--proof", proof, "--stats", "--solver", SOLVER_KIND]


def solve_and_check(name, n, cls, expected):
    global rejects
    cnf = os.path.join(INST, name + ".cnf")
    proof = os.path.join(INST, name + ".lrat")
    write(cnf, gen_cnf.dimacs(n, cls))
    if os.path.exists(proof):
        os.remove(proof)
    try:
        r = run(solver_cmd(cnf, proof))
        answer = {10: "SAT", 20: "UNSAT"}.get(r.returncode)
        if answer is None:
            return result(name, f"code {r.returncode} {r.stderr.strip()[:200]}")
        lines = r.stdout.splitlines()
        status = "s SATISFIABLE" if answer == "SAT" else "s UNSATISFIABLE"
        if status not in lines:
            return result(name, f"ligne '{status}' absente")
        if SOLVER_KIND == "fast":
            stats = dict(l.split()[1:3] for l in lines if l.startswith("c "))
            if "rejects" not in stats:
                return result(name, "compteur rejects absent")
            rejects += int(stats["rejects"])
            if stats["rejects"] != "0":
                return result(name, f"{stats['rejects']} réponses de l'oracle refusées")
        if expected and answer != expected:
            return result(name, f"réponse {answer}, attendu {expected}")
        counts[answer] += 1
        return result(name, check_answer(answer, lines, cnf, proof, n, cls))
    except subprocess.TimeoutExpired:
        return result(name, f"délai de {TIMEOUT} s dépassé")


def check_answer(answer, lines, cnf, proof, n, cls):
    """Modèle évalué sur la formule, ou certificat accepté par aizelin-check ; None si tout va bien."""
    if answer == "SAT":
        toks = [int(t) for l in lines if l.startswith("v ") for t in l[2:].split()]
        if not toks or toks[-1] != 0 or sorted(map(abs, toks[:-1])) != list(range(1, n + 1)):
            return "ligne v mal formée"
        model = set(toks[:-1])
        if not all(any(l in model for l in c) for c in cls):
            return "modèle faux"
        if os.path.exists(proof):
            return "certificat écrit pour une réponse SAT"
    else:
        k = run([CHECK, cnf, proof])
        if k.returncode != 0:
            return f"certificat refusé (code {k.returncode})"
    return None


def short(seed):
    """Petite CNF riche en clauses unitaires et binaires, avec doublons."""
    r = random.Random(f"short {seed}")
    n = r.randint(1, 10)
    cls = []
    for _ in range(r.randint(1, 2 * n + 2)):
        c = [r.randint(1, n) * r.choice((1, -1)) for _ in range(r.choices([1, 2, 3], weights=[3, 5, 2])[0])]
        cls.append(c)
        if r.random() < 0.1:
            cls.append(list(c))
    return n, cls


def liars():
    """Le noyau contre des oracles menteurs : la réponse reste celle de la force brute, preuves comprises."""
    instances = [(f"mixed{s}", gen_cnf.mixed(s)) for s in range(150)]
    instances += [(f"short{s}", short(s)) for s in range(50)]
    instances += [(f"r14_{s}", gen_cnf.rand3(14, 4.3, s)) for s in range(30)]
    instances += [(f"r20_{s}", gen_cnf.rand3(20, 4.3, s)) for s in range(20)]
    instances += [(f"php{m}_{n}", gen_cnf.php(m, n)) for m, n in [(3, 2), (4, 3), (5, 4), (4, 4)]]
    for mode in ("learnt", "mix", "empty", "delete"):
        lies = refused = dels = 0
        got = {"SAT": 0, "UNSAT": 0}
        for seed, (iname, (n, cls)) in enumerate(instances):
            name = f"menteur_{mode}_{iname}"
            cnf = os.path.join(INST, "liar.cnf")
            proof = os.path.join(INST, "liar.lrat")
            write(cnf, gen_cnf.dimacs(n, cls))
            if os.path.exists(proof):
                os.remove(proof)
            try:
                r = run([LIAR, mode, str(seed), cnf, proof])
            except subprocess.TimeoutExpired:
                result(name, f"délai de {TIMEOUT} s dépassé")
                continue
            answer = {10: "SAT", 20: "UNSAT"}.get(r.returncode)
            if answer is None:
                result(name, f"code {r.returncode} {r.stderr.strip()[:200]}")
                continue
            lines = r.stdout.splitlines()
            stats = dict(l.split()[1:3] for l in lines if l.startswith("c "))
            lies += int(stats["lies"])
            refused += int(stats["rejects"])
            expected = brute(n, cls)
            if answer != expected:
                result(name, f"réponse {answer}, attendu {expected}")
                continue
            got[answer] += 1
            if answer == "UNSAT":
                dels += sum(" d " in l for l in open(proof))
            # la ligne v couvre les variables des clauses ; aizelin-liar ignore l'en-tête
            seen = max((abs(l) for c in cls for l in c), default=0)
            result(name, check_answer(answer, lines, cnf, proof, seen, cls))
        print(f"oracle menteur {mode} : {len(instances)} instances (SAT {got['SAT']}, UNSAT {got['UNSAT']}), "
              f"mensonges {lies}, refus du noyau {refused}, suppressions dans les certificats {dels}")
        result(f"menteur_{mode}_compteurs", None if lies > 0 and refused > 0 else "aucun mensonge refusé")
        if mode == "delete":
            result("menteur_delete_temoin", None if dels > 0 else "aucune suppression acceptée")


def header():
    """En-tête plus petit ou plus grand que les variables utilisées ; formules sans variable."""
    for name, text, code, width in [
        ("vide", "p cnf 0 0\n", 10, 0),
        ("clause_vide_seule", "p cnf 0 1\n0\n", 20, 0),
        ("entete_petit", "c commentaire\np cnf 1 2\n1 5 0\n-5 0\n", 10, 5),
        ("entete_grand", "p cnf 8 1\n-2 0\n", 10, 8),
        ("sans_variable_neuve", "p cnf 2 3\n1 2 0\n-1 0\n-2 0\n", 20, 0),
    ]:
        cnf = os.path.join(INST, f"{name}.cnf")
        proof = os.path.join(INST, f"{name}.lrat")
        write(cnf, text)
        r = run(solver_cmd(cnf, proof))
        if r.returncode != code:
            result(name, f"code {r.returncode}, attendu {code}")
        elif code == 20:
            expect_code(name, [CHECK, cnf, proof], (0,))
        else:
            toks = [int(t) for l in r.stdout.splitlines() if l.startswith("v ") for t in l[2:].split()]
            result(name, None if len(toks) == width + 1 else f"ligne v : {toks}")


def reading():
    """Lecture DIMACS : fins de ligne CR et CRLF, en-tête obligatoire et exact, entiers trop grands pour OCaml."""
    cnf = os.path.join(INST, "lecture.cnf")
    proof = os.path.join(INST, "lecture.lrat")
    unsat = ["p cnf 1 2", "1 0", "-1 0"]
    for name, sep, lines in [
        ("cr_seul", "\r", unsat),
        ("crlf", "\r\n", unsat),
        ("cr_satlib", "\r", unsat + ["%", "0", ""]),
        ("crlf_satlib", "\r\n", unsat + ["%", "0", ""]),
    ]:
        write(cnf, sep.join(lines) + sep)
        if os.path.exists(proof):
            os.remove(proof)
        expect_code(name, solver_cmd(cnf, proof), (20,))
        expect_code(name + "_check", [CHECK, cnf, proof], (0,))
        if os.path.exists(proof):
            text = open(proof).read()
            write(proof, text.replace("\n", sep))
            expect_code(name + "_check_lrat", [CHECK, cnf, proof], (0,))
    # commentaire en tête d'un fichier CR : la largeur du modèle vient de l'en-tête
    write(cnf, "c x\rp cnf 8 1\r-2 0\r")
    r = run(solver_cmd(cnf, proof))
    toks = [t for l in r.stdout.splitlines() if l.startswith("v ") for t in l[2:].split()]
    result("cr_entete", None if r.returncode == 10 and len(toks) == 9 else f"code {r.returncode}, ligne v {toks}")

    good = os.path.join(INST, "lecture_bon.lrat")
    write(good, "3 0 1 2 0\n")
    for name, text in [
        ("fichier_vide", ""),
        ("commentaires_seuls", "c rien\n"),
        ("sans_entete", "1 0\n-1 0\n"),
        ("tronque", "p cnf 1 2\n1 0\n"),
        ("trop_de_clauses", "p cnf 1 1\n1 0\n-1 0\n"),
        ("clause_non_terminee", "p cnf 1 2\n1 0\n-1\n"),
        ("clause_non_terminee_sans_fin_de_ligne", "p cnf 1 2\n1 0\n-1"),
        ("clause_non_terminee_satlib", "p cnf 1 2\n1 0\n-1\n%\n0\n"),
        ("deux_entetes", "p cnf 1 2\n1 0\np cnf 1 2\n-1 0\n"),
        ("entete_apres_clause", "1 0\np cnf 1 2\n-1 0\n"),
        ("entete_negatif", "p cnf -1 2\n1 0\n-1 0\n"),
        ("entete_court", "p cnf 1\n1 0\n-1 0\n"),
        ("entete_long", "p cnf 1 2 3\n1 0\n-1 0\n"),
        ("entete_dnf", "p dnf 1 2\n1 0\n-1 0\n"),
    ]:
        write(cnf, text)
        expect_code(name, solver_cmd(cnf, proof), (1,))
        expect_code(name + "_check", [CHECK, cnf, good], (2,))

    # entiers hors de la plage d'un int OCaml ou variables au-delà du maximum : refus, jamais de modèle
    big = 9223372036854775809
    for name, text in [
        ("variable_enorme", f"p cnf {big} 2\n{big} 0\n-1 0\n"),
        ("variable_enorme_petit_entete", f"p cnf 1 2\n{big} 0\n-1 0\n"),
        ("litteral_enorme", f"p cnf 1 2\n-{big} 0\n-1 0\n"),
        ("entete_enorme", f"p cnf {big} 1\n1 0\n"),
        ("max_int_plus_un", f"p cnf 1 2\n{2 ** 62} 0\n-1 0\n"),
        ("max_int", f"p cnf 1 1\n{2 ** 62 - 1} 0\n"),
        ("variable_au_dela_du_maximum", "p cnf 1 1\n100000001 0\n"),
        ("entete_au_dela_du_maximum", "p cnf 100000001 1\n1 0\n"),
    ]:
        write(cnf, text)
        r = run(solver_cmd(cnf, proof))
        ok = r.returncode == 1 and "s " not in r.stdout and "trop grand" in r.stderr
        result(name, None if ok else f"code {r.returncode} {r.stdout.strip()[:100]} {r.stderr.strip()[:100]}")
    write(cnf, f"p cnf 1 2\n{big} 0\n-1 0\n")
    r = run([LIAR, "mix", "1", cnf, proof])
    result("variable_enorme_menteur", None if r.returncode == 1 else f"code {r.returncode}")


def expect_code(name, cmd, codes):
    r = run(cmd)
    result(name, None if r.returncode in codes else f"code {r.returncode}, attendu {codes}")


def rejections():
    """Le vérificateur doit refuser : preuve pour une formule satisfaisable, preuve tronquée, texte illisible."""
    sat = os.path.join(INST, "neg_sat.cnf")
    write(sat, "p cnf 2 2\n1 2 0\n-1 2 0\n")
    for k, text in enumerate(["3 0 1 2 0\n", "3 2 0 1 2 0\n4 0 3 0\n", "", "3 0 0\n"]):
        p = os.path.join(INST, f"neg_sat{k}.lrat")
        write(p, text)
        expect_code(f"neg_sat{k}", [CHECK, sat, p], (1,))
    n, cls = gen_cnf.php(5, 4)
    cnf = os.path.join(INST, "neg_php.cnf")
    good = os.path.join(INST, "neg_php.lrat")
    write(cnf, gen_cnf.dimacs(n, cls))
    expect_code("neg_php_solve", solver_cmd(cnf, good), (20,))
    lines = open(good).read().splitlines()
    cut = os.path.join(INST, "neg_php_cut.lrat")
    write(cut, "\n".join(lines[:-1]) + "\n")
    expect_code("neg_php_cut", [CHECK, cnf, cut], (1,))
    # suppression d'une clause utilisée ensuite : la même preuve, avec un « d » inséré avant le dernier pas
    used = lines[-1].split()
    bad = os.path.join(INST, "neg_php_del.lrat")
    hint = used[used.index("0", 1) + 1]
    write(bad, "\n".join(lines[:-1] + [f"{lines[-2].split()[0]} d {hint} 0", lines[-1]]) + "\n")
    expect_code("neg_php_del", [CHECK, cnf, bad], (1,))
    junk = os.path.join(INST, "junk.cnf")
    write(junk, "p cnf 1 1\n1 x 0\n")
    expect_code("junk_solver", [SOLVER, junk, "--solver", SOLVER_KIND], (1,))
    expect_code("junk_check", [CHECK, junk, good], (2,))


def big_and_satlib():
    """Fin SATLIB « % » / « 0 » ; 20 000 variables avec une pile limitée à 8 Mio au lancement."""
    for name, text, code in [
        ("satlib_sat", "p cnf 2 2\n1 2 0\n-1 2 0\n%\n0\n\n", 10),
        ("satlib_unsat", "p cnf 1 2\n1 0\n-1 0\n%\n0\n", 20),
        ("satlib_milieu", "p cnf 2 2\n1 2 0\n%\n-1 2 0\n", 1),
    ]:
        cnf = os.path.join(INST, f"{name}.cnf")
        proof = os.path.join(INST, f"{name}.lrat")
        write(cnf, text)
        expect_code(name, solver_cmd(cnf, proof), (code,))
        if code == 20:
            expect_code(name + "_check", [CHECK, cnf, proof], (0,))

    def small_stack():
        _, hard = resource.getrlimit(resource.RLIMIT_STACK)
        resource.setrlimit(resource.RLIMIT_STACK, (8 * 1024 * 1024, hard))

    n = 20000
    env = {k: v for k, v in os.environ.items() if k != "AIZELIN_STACK"}

    def small(name, cmd, code):
        limit = TIMEOUT if SOLVER_KIND == "fast" else BIG_TIMEOUT
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=limit, preexec_fn=small_stack, env=env)
        except subprocess.TimeoutExpired:
            return result(name, f"délai de {limit} s dépassé")
        result(name, None if r.returncode == code else f"code {r.returncode} {r.stderr.strip()[:200]}, attendu {code}")

    cnf = os.path.join(INST, "big_sat.cnf")
    write(cnf, gen_cnf.dimacs(n, [[i, i + 1] for i in range(1, n)]))
    if SOLVER_KIND == "ref":
        print("non testé big_sat : ref ne répond pas en 1800 s")
    else:
        small("big_sat", [SOLVER, cnf, "--solver", SOLVER_KIND], 10)
    # UNSAT sans recherche : deux unités contraires en tête d'une longue formule
    cnf = os.path.join(INST, "big_unsat.cnf")
    proof = os.path.join(INST, "big_unsat.lrat")
    write(cnf, gen_cnf.dimacs(n, [[1], [-1]] + [[i, i + 1] for i in range(1, n)]))
    small("big_unsat", [SOLVER, cnf, "--proof", proof, "--solver", SOLVER_KIND], 20)
    small("big_unsat_check", [CHECK, cnf, proof], 0)


def solve_stats(cnf, proof, options):
    r = run(solver_cmd(cnf, proof) + options)
    return r, dict(l.split()[1:3] for l in r.stdout.splitlines() if l.startswith("c "))


def deletion():
    """Instance assez longue pour supprimer des clauses. Par défaut : aucune suppression, certificat sans « d ».
    Avec --delete-clauses : certificat avec « d », accepté."""
    n, cls = gen_cnf.php(9, 8)
    cnf = os.path.join(INST, "del_php.cnf")
    write(cnf, gen_cnf.dimacs(n, cls))
    for name, options, on in (("garde_php", [], False), ("del_php", ["--delete-clauses"], True)):
        proof = os.path.join(INST, name + ".lrat")
        if os.path.exists(proof):
            os.remove(proof)
        r, stats = solve_stats(cnf, proof, options)
        ok = r.returncode == 20 and (int(stats["deleted"]) > 0) == on and stats["rejects"] == "0"
        result(name, None if ok else f"code {r.returncode}, {stats}")
        if not os.path.exists(proof):
            result(name + "_d", "certificat absent")
            continue
        with open(proof) as f:
            found = any(" d " in l for l in f)
        result(name + "_d", None if found == on else f"suppressions dans le certificat : {found}")
        expect_code(name + "_check", [CHECK, cnf, proof], (0,))
    # réponses des deux sortes avec l'option ; [wanted] : réponse exigée, après au moins une suppression
    for n, seed, wanted in [(100, 0, None), (100, 1, None), (100, 2, None),
                            (150, 0, None), (150, 1, None), (150, 2, None), (200, 3, "SAT")]:
        name = f"del_rand3_{n}_{seed}"
        nv, cls = gen_cnf.rand3(n, 4.26, seed)
        cnf = os.path.join(INST, name + ".cnf")
        proof = os.path.join(INST, name + ".lrat")
        write(cnf, gen_cnf.dimacs(nv, cls))
        if os.path.exists(proof):
            os.remove(proof)
        r, stats = solve_stats(cnf, proof, ["--delete-clauses"])
        answer = {10: "SAT", 20: "UNSAT"}.get(r.returncode)
        if answer is None or stats.get("rejects") != "0":
            result(name, f"code {r.returncode}, {stats}")
        elif wanted and (answer != wanted or int(stats["deleted"]) == 0):
            result(name, f"réponse {answer}, {stats['deleted']} suppressions ; attendu {wanted} après suppression")
        else:
            result(name, check_answer(answer, r.stdout.splitlines(), cnf, proof, nv, cls))


def main():
    global SOLVER_KIND, SMALL
    args = sys.argv[1:]
    while args:
        if args[0] == "--small":
            SMALL, args = True, args[1:]
        elif args[0] == "--solver" and len(args) > 1 and args[1] in ("fast", "core", "ref"):
            SOLVER_KIND, args = args[1], args[2:]
        else:
            sys.exit(__doc__)
    os.makedirs(INST, exist_ok=True)

    # (a) petites CNF aléatoires contre la force brute
    for seed in range(100 if SMALL else 400):
        n, cls = gen_cnf.mixed(seed)
        solve_and_check(f"mixed{seed}", n, cls, brute(n, cls))
    for seed in range(20 if SMALL else 60):
        n, cls = gen_cnf.rand3(14, 4.3, seed)
        solve_and_check(f"small3_{seed}", n, cls, brute(n, cls))
    for seed in range(100 if SMALL else 600):
        n, cls = short(seed)
        solve_and_check(f"short{seed}", n, cls, brute(n, cls))
    if SOLVER_KIND == "fast" and not SMALL:
        for seed in range(400, 2000):
            n, cls = gen_cnf.mixed(seed)
            solve_and_check(f"mixed{seed}", n, cls, brute(n, cls))
    small = done

    # variables absentes des clauses, variables au-delà de l'en-tête, tautologies à doublons
    solve_and_check("gaps_sat", 9, [[2, -5], [5], [-2, 7]], "SAT")
    solve_and_check("gaps_unsat", 9, [[2, 5], [-2, 5], [2, -5], [-2, -5]], "UNSAT")
    solve_and_check("taut_only", 3, [[1, 1, -1], [2], [3, -3]], "SAT")
    solve_and_check("no_clause", 3, [], "SAT")

    # (b) pigeons et 3-SAT de taille moyenne
    for m, n in [(3, 2), (4, 3), (5, 4), (6, 5), (4, 4), (6, 6), (8, 8)]:
        solve_and_check(f"php{m}_{n}", *gen_cnf.php(m, n), "UNSAT" if m > n else "SAT")
    for n in (30, 50) if SMALL else (30, 50, 75):
        for seed in range(6):
            solve_and_check(f"rand3_{n}_{seed}", *gen_cnf.rand3(n, 4.26, seed), None)

    # (c) instances plus grandes (apprentissage, redémarrages, renormalisation des activités)
    if SOLVER_KIND == "fast" and not SMALL:
        for m, n in [(7, 6), (8, 7), (9, 8)]:
            solve_and_check(f"php{m}_{n}", *gen_cnf.php(m, n), "UNSAT")
        for n in (100, 125, 150, 175):
            for seed in range(6):
                solve_and_check(f"rand3_{n}_{seed}", *gen_cnf.rand3(n, 4.26, seed), None)

    # certificats déjà suivis dans tests/
    for name in ("php32", "php43", "php54", "rand12"):
        base = os.path.join(ROOT, "tests", name)
        expect_code(f"tests/{name}", [CHECK, base + ".cnf", base + ".lrat"], (0,))

    rejections()
    header()
    reading()
    big_and_satlib()
    if SOLVER_KIND == "fast":
        liars()
        deletion()

    for line in failed[:20]:
        print("ECHEC", line)
    print(f"force brute : {small} instances ; réponses vérifiées : SAT {counts['SAT']}, UNSAT {counts['UNSAT']}")
    if SOLVER_KIND == "fast":
        print(f"refus du noyau opposés à l'oracle : {rejects}")
    print(f"{'FAIL' if failed else 'PASS'} {done - len(failed)}/{done} (solveur {SOLVER_KIND})")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
