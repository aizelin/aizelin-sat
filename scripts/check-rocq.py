#!/usr/bin/env python3
"""Contrôle des preuves Rocq pour les scripts de compilation (code 0 si tout est conforme, 1 sinon).

  check-rocq.py sources F.v...            aucun Admitted, admit, give_up, axiome déclaré (Axiom, Parameter, Conjecture,
                                          Symbol, Primitive, Rewrite Rule, Declare Instance / Module / Morphism, ou
                                          Variable, Hypothesis, Context hors d'une section), ni vérification désactivée ; ni commande qui charge ou défait des phrases (Load, Reset, Back,
                                          BackTo, Undo), qui fausserait ce contrôle ;
                                          les mots sont refusés où qu'ils soient dans la phrase, quel que soit le préfixe ;
                                          commentaires et chaînes sont ignorés.
  check-rocq.py sortie F.v SORTIE [AXIOME...]
                                          SORTIE est la sortie standard de la compilation de F.v : autant de réponses que de
                                          commandes Print Assumptions dans F.v, et aucun axiome hors de la liste AXIOME.
"""
import re
import sys

# préfixes de commande : ne sert qu'à reconnaître le début d'une phrase (Section, Module, Print Assumptions)
ATTR = re.compile(r"^(?:[\s\-+*{}]|#\[[^\]]*\]|(?:Local|Global|Export|Polymorphic|Monomorphic|Cumulative|NonCumulative|"
                  r"Private|Program|Time|Instructions|Profile|Redirect|Fail|Succeed)\b|Timeout\s+\d+)*")
AXIOM = re.compile(r"\b(?:Axioms?|Parameters?|Conjectures?|Symbols?|Primitive(?!\s+Projections\b)|Rewrite\s+Rules?|"
                   r"Declare\s+(?:Instance|(?:ML\s+)?Module|Morphism))\b")
LOCAL = re.compile(r"\b(?:Variables?|Hypothes[ie]s|Context)\b")
HOLE = re.compile(r"\b(?:Admitted|admit|give_up|bypass_check)\b")
UNSAFE = re.compile(r"Unset\s+(?:Guard|Positivity|Universe)\s+Checking\b|Set\s+Type\s+In\s+Type\b|Set\s+Definitional\s+UIP\b|Admit\s+Obligations\b")

# en tête de commande seulement : Load ou Back sont aussi des noms usuels (constructeurs, variables)
REPLAY = re.compile(r"(?:Load|Reset|Back|BackTo|Undo)\b")


def strip(text):
    """Remplace commentaires (imbriqués) et chaînes par des blancs, en gardant les fins de ligne."""
    out, i, depth, string = [], 0, 0, False
    while i < len(text):
        c, two = text[i], text[i:i + 2]
        if string:
            string = c != '"'
        elif c == '"':
            string = True
        elif two == "(*":
            depth += 1
            out.append("  ")
            i += 2
            continue
        elif two == "*)" and depth:
            depth -= 1
            out.append("  ")
            i += 2
            continue
        elif not depth:
            out.append(c)
            i += 1
            continue
        out.append("\n" if c == "\n" else " ")
        i += 1
    return "".join(out)


def sentences(path):
    """(ligne, phrase sans ses préfixes, phrase entière) de chaque phrase de F.v."""
    with open(path, encoding="utf-8", errors="replace") as h:
        text = strip(h.read())
    pos = 0
    for end in [m.start() for m in re.finditer(r"\.(?=\s|$)", text)] + [len(text)]:
        raw = text[pos:end]
        body = raw[ATTR.match(raw).end():]
        yield text.count("\n", 0, end - len(body)) + 1, body, raw
        pos = end + 1


def sources(paths):
    errors = []
    for path in paths:
        blocks = []
        for line, s, raw in sentences(path):
            prefix = raw[:len(raw) - len(s)]
            opening = re.match(r"(Section|Module(?:\s+Type)?)\s+(?:(?:Import|Export)\s+)?[\w']+", s)
            # fermeture reconnue partout, ouverture seulement en tête et hors Fail/Succeed : dans le doute, hors section
            if re.search(r"\bEnd\s+[\w']+", raw):
                if blocks and not re.search(r"\b(?:Fail|Succeed)\b", prefix):
                    blocks.pop()
            elif opening and not re.search(r"\b(?:Fail|Succeed)\b", prefix) and (opening[1] == "Section" or ":=" not in s):
                blocks.append(opening[1])
            hit = AXIOM.search(raw) or HOLE.search(raw) or UNSAFE.search(raw) or REPLAY.match(s) or ("Section" not in blocks and LOCAL.search(raw))
            if hit:
                errors.append(f"{path}:{line} : {' '.join(hit[0].split())}")
    return errors


def output(path, log, allowed):
    want = sum(bool(re.match(r"Print\s+Assumptions\b", s)) for _, s, _ in sentences(path))
    got, listing, errors = 0, False, []
    for line in open(log, encoding="utf-8", errors="replace").read().split("\n"):
        if line.startswith(("Closed under the global context", "Axioms:")):
            got += 1
            listing = line.startswith("Axioms:")
        elif listing and line and not line[0].isspace():
            name = re.split(r"[\s:]", line, maxsplit=1)[0]
            if name not in allowed or "relies on" in line or "assumed" in line:
                errors.append(f"{path} : axiome non prévu : {line}")
    if got != want:
        errors.append(f"{path} : {want} Print Assumptions, {got} réponses")
    return errors


def main():
    if len(sys.argv) < 3 or sys.argv[1] not in ("sources", "sortie") or (sys.argv[1] == "sortie" and len(sys.argv) < 4):
        sys.exit(__doc__)
    found = sources(sys.argv[2:]) if sys.argv[1] == "sources" else output(sys.argv[2], sys.argv[3], sys.argv[4:])
    for e in found:
        print("REFUS", e)
    sys.exit(1 if found else 0)


if __name__ == "__main__":
    main()
