#!/usr/bin/env python3
"""Write the theorems of palomar/Snaq/Challenge.lean and palomar/Snaq/Solution.lean from the library.

Each theorem of THEOREMS is copied from its module of the library, docstring and statement, into
the Challenge (with a `sorry` proof, in the namespace `SnaqChallenge`) and into the Solution (with
the proof `Snaq.<name> …`). A theorem `Snaq.Net.foo` restates on the Challenge's networks a result
`Snaq.foo` that the library states on the networks of `Phylogenetics`; it is copied as
`SnaqChallenge.foo`, under the name of the result. The shared definitions of the Challenge are
copied separately, by scripts/sync_challenge_defs.py. Run from the repository root:

    python3 scripts/gen_palomar.py           # rewrite both files
    python3 scripts/gen_palomar.py --check   # exit 1 if either differs
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
THEOREMS = [
    ('Snaq/Quartets/QuartetTree.lean', 'quartetTree_quartetCF_all'),
    ('Snaq/Quartets/Network1.lean', 'network1_quartetCF'),
    ('Snaq/Quartets/Network3.lean', 'network3_quartetCF'),
    ('Snaq/Identifiability/FourTaxa.lean', 'network1_treelike_iff'),
    ('Snaq/Identifiability/FourTaxa.lean', 'network1_not_treelike'),
    ('Snaq/Bridge/Statements.lean', 'Net.twoCycle_not_detectable'),
    ('Snaq/Bridge/Statements.lean', 'Net.threeCycle_hybridSingle_not_detectable'),
    ('Snaq/Bridge/Statements.lean', 'Net.threeCycle_hybridLarge_detectable'),
    ('Snaq/Bridge/Statements.lean', 'threeCycle_hybridLarge_instance'),
    ('Snaq/Bridge/Statements.lean', 'Net.threeCycle_detectable'),
    ('Snaq/Bridge/Statements.lean', 'Net.cycle_detectable'),
    ('Snaq/Bridge/Statements.lean', 'Net.cycle_identifiable'),
    ('Snaq/Bridge/Statements.lean', 'Net.fourCycle_identifiable'),
    ('Snaq/Bridge/Statements.lean', 'Net.fourCycle_identifiable_of_opposite'),
    ('Snaq/Bridge/Statements.lean', 'Net.diamondD_null'),
    ('Snaq/Bridge/Statements.lean', 'Net.fourCycle_not_identifiable_of_diamondD'),
    ('Snaq/Bridge/Statements.lean', 'Net.threeCycle_not_identifiable'),
    ('Snaq/Bridge/Statements.lean', 'Net.badDiamond1_identifiable'),
    ('Snaq/Bridge/Statements.lean', 'Net.badDiamond1_not_identifiable'),
    ('Snaq/Bridge/Statements.lean', 'Net.badDiamond2_not_identifiable'),
    ('Snaq/Bridge/Statements.lean', 'Net.goodTriangle_not_identifiable'),
    ('Snaq/Bridge/Statements.lean', 'network1_cycle'),
    ('Snaq/Bridge/Statements.lean', 'network3_cycle'),
    ('Snaq/Bridge/Statements.lean', 'goodTriangle6_cycle'),
    ('Snaq/Bridge/Statements.lean', 'network3_A1_iff'),
    ('Snaq/Bridge/Statements.lean', 'Net.pairSep_tree'),
    ('Snaq/Bridge/Statements.lean', 'Net.rootPairSep_cherry'),
]


def extract(path: str, name: str) -> tuple[str, str, list[str]]:
    """The docstring, the statement (binders and type) and the binder names of `name`."""
    text = (ROOT / path).read_text()
    # the statement ends at the first `:=` that ends its line (`:= by` or `:=`), so that a `let`
    # inside the statement is kept
    m = re.search(r'(/-- (?:(?!-/).)*?-/)\n(theorem ' + re.escape(name) + r'\b(.*?):=(?: by)?\n)',
                  text, re.S)
    if not m:
        sys.exit(f'{path}: theorem {name} not found')
    doc = m.group(1)
    stmt = m.group(2)
    stmt = stmt[:stmt.rindex(':=')].rstrip()
    head = stmt[len('theorem ' + name):]
    # the explicit binders, in order
    names = []
    depth = 0
    i = 0
    while i < len(head):
        c = head[i]
        if c == '(' and depth == 0:
            j = i + 1
            depth = 1
            while depth:
                if head[j] == '(':
                    depth += 1
                elif head[j] == ')':
                    depth -= 1
                j += 1
            inner = head[i + 1:j - 1]
            if ':' in inner:
                names += inner.split(':')[0].split()
            i = j
            continue
        if c in '{[':
            close = '}' if c == '{' else ']'
            j = head.index(close, i)
            i = j + 1
            continue
        if c == ':' and depth == 0:
            break
        i += 1
    return doc, stmt, names


def build() -> tuple[str, str]:
    chal_path = ROOT / 'palomar/Snaq/Challenge.lean'
    sol_path = ROOT / 'palomar/Snaq/Solution.lean'
    chal = chal_path.read_text()
    end_defs = '-- END SHARED DEFINITIONS\n'
    head = chal[:chal.index(end_defs) + len(end_defs)]
    cbody, sbody = [], []
    for path, name in THEOREMS:
        doc, stmt, names = extract(path, name)
        # the Challenge's name of `Net.foo` is `foo`
        stmt = 'theorem ' + name.rsplit('.', 1)[-1] + stmt[len('theorem ' + name):]
        cbody.append(f'{doc}\n{stmt} := by\n  sorry\n')
        proof = ' '.join([f'Snaq.{name}'] + names)
        sbody.append(f'{doc}\n{stmt} :=\n  {proof}\n')
    chal_new = head + '\nnamespace SnaqChallenge\n\nopen Snaq Real\n\n' + '\n'.join(cbody) + \
        '\nend SnaqChallenge\n'
    sol = sol_path.read_text()
    sol_head = sol[:sol.index('namespace SnaqChallenge')] if 'namespace SnaqChallenge' in sol else sol
    sol_new = sol_head.rstrip() + '\n\nnamespace SnaqChallenge\n\nopen Snaq Real\n\n' + \
        '\n'.join(sbody) + '\nend SnaqChallenge\n'
    return chal_new, sol_new


def main() -> None:
    check = '--check' in sys.argv
    chal_new, sol_new = build()
    chal_path = ROOT / 'palomar/Snaq/Challenge.lean'
    sol_path = ROOT / 'palomar/Snaq/Solution.lean'
    if check:
        ok = chal_path.read_text() == chal_new and sol_path.read_text() == sol_new
        if not ok:
            print('the Challenge or the Solution differs from the library; run scripts/gen_palomar.py')
            sys.exit(1)
        return
    chal_path.write_text(chal_new)
    sol_path.write_text(sol_new)


if __name__ == '__main__':
    main()
