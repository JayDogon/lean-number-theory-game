#!/usr/bin/env python3
"""Render docs/LEVEL-DESIGN.md from tracked game sources; needs only Python 3.

Run in the repository root: python3 scripts/render-level-design.py > docs/LEVEL-DESIGN.md
Missing, reordered or renamed levels fail rather than silently dropping design entries.
"""
import json
from pathlib import Path
import re


def field(text, pattern):
    m = re.search(pattern, text, re.M | re.S)
    if not m:
        raise ValueError(f'Expected {pattern!r}')
    return m.group(1)


def source_link(path):
    return '../' + path.as_posix()


worlds = json.loads(Path('policy/levels.json').read_text())
root = Path('Game/Levels')
names = {w['id']: w['title'] for w in worlds['worlds']}
routes = {
    'FirstSteps': 'Read the goal, distinguish a hypothesis from a tactic, and build a divisibility witness. No Lean commands are assumed.',
    'Divisors': 'Unpack witnesses, choose the right number system, and recombine witnesses with signed coefficients.',
    'Euclid': 'Run the Euclidean algorithm backwards to obtain Bézout coefficients; use them to cancel a coprime factor.',
    'Escape': 'A prime divisor of n! + 1 escapes the proposed bound. Turn that statement into infinitude of a set.',
    'Clock': 'Permute the units modulo a prime. Use the size of the group and the order of an element to decide when −1 is a square.',
    'Progressions': 'For residues −1 modulo 4 or 6, choose the right prime factor. For residue 1 modulo 4, every prime factor of the constructed odd number works.',
    'Triples': 'Recover the parameters of a positive primitive right triangle from two coprime factors of a square; then run the construction in reverse.',
    'Lattice': 'Two points in a finite box have the same residue. Subtract them over the integers to obtain a short vector; its norm gives a representation.',
    'Cox': 'Separate finding a modular root from removing a multiplier of the prime. Do both for x² + 2y² and x² + 3y².',
}
print('''# The Prime Atlas: world map and level design script

This is the author’s guide to the 62 puzzles in the Lean 4 game. **It contains spoilers.** Each entry below gives the actual goal, the first prompt attached to the reference proof, the cards introduced on that level, and links to the full script and its proof tests. A level file contains the introduction, goal-dependent hints, alternate proof branches where supplied, complete Lean solution, and closing explanation. The player does not see the reference solution when starting a level.

## Player progression

The player starts in Typewriter mode. The first screen explains `n : ℕ`, the turnstile in `⊢ n = n`, where to enter `rfl`, and what changes when a proof closes. In the second level the player can submit a wrong name and repair the same line. In the third, `intro h` turns `⊢ P → P` into `h : P ⊢ P`, so the player sees a tactic change the goal before solving it. By the end of the world the player constructs a divisibility witness. A boss asks the player to combine tools already learned; it does not prescribe one tactic sequence. For example, `Eq.symm hk` and `hk.symm` are both valid ways to use an equality backwards.

Worlds unlock along the arrows below. Levels within a world follow numerical order. The progressions excursion is not a prerequisite for the quadratic-form ending.

```mermaid
flowchart TD''')
for w in worlds['worlds']:
    print(f'  {w["id"]}["{w["title"]} ({len(w["levels"])})"]')
for a, b in worlds['edges']:
    print(f'  {a} --> {b}')
print('```\n\n| World | Requires | Purpose |\n|---|---|---|')
for w in worlds['worlds']:
    k = w['id']; ps = [names[a] for a,b in worlds['edges'] if b == k]
    print(f'| [{names[k]}](#{k.lower()}) | {", ".join(ps) or "None"} | {routes[k]} |')
print('''
## Reading or changing a script

- `Statement` is the exact theorem the player must prove. For a named level, finishing it earns a theorem for use in later levels. `Hint` matches the current goal and hypotheses; `Hint (hidden := true)` supplies help on request. `Branch` lets an author attach a hint to a legitimate different route. The first prompt below preserves the engine’s `{variable}` substitution syntax.
- `NewTactic`, `NewTheorem` and `NewDefinition` add cards. An empty list of new cards does **not** mean an empty inventory: prior levels still supply their tools. Strict mode distinguishes using a legitimate earlier result from importing a ready-made answer. Each linked JSON fixture contains player-input steps used in testing, not merely the theorem declaration.
- Keep world IDs, level numbers and theorem names stable: a returning player’s progress refers to those identities. Change the goal, hints and fixtures together. [Game.lean](../Game.lean) assembles the worlds, [the level manifest](../policy/levels.json) records stable identities and edges, and [the verification script](../verify.sh) checks a release. Regenerate this guide after an edit with `python3 scripts/render-level-design.py > docs/LEVEL-DESIGN.md` from the repo root.
''')
count = 0
for wi,w in enumerate(worlds['worlds'],1):
    k=w['id']; files=sorted((root/k).glob('L[0-9][0-9]_*.lean'))
    assert len(files)==len(w['levels']), k
    print(f'\n<a id="{k.lower()}"></a>\n\n## {wi}. {names[k]}\n\n{routes[k]}')
    for i,(path,stmt) in enumerate(zip(files,w['levels']),1):
        text=path.read_text(); name=stmt.removeprefix('NTGame.')
        assert re.search(rf'^World "{k}"$',text,re.M) and re.search(rf'^Level {i}$',text,re.M),path
        assert path.name==f'L{i:02d}_{name}.lean',path
        goal=field(text,rf'^Statement ({name}\b.*?)(?=\s*:= by\b)').strip()
        title=field(text,r'^Title "([^"\n]+)"'); hint=field(text,r'^\s*Hint(?:\s*\([^\n]*?\))?\s*"((?:[^"\\]|\\.)*)"')
        hint=' '.join(hint.split()).replace('\\"','"').replace('\\\\','\\')
        cards=[]
        for cm in re.finditer(r'^(NewTactic|NewTheorem|NewDefinition)[ \t]+([^\n]+(?:\n[ \t]+[^\n]+)*)',text,re.M):
            category={'NewTactic':'tactics','NewTheorem':'theorems','NewDefinition':'definitions'}[cm[1]]
            items=' '.join(part.split('--')[0].strip() for part in cm[2].splitlines()).split()
            cards.append(f'{category}: '+', '.join('`'+x.strip('«»')+'`' for x in items))
        fx=Path('tests/fixtures')/k/f'{i:02d}.json'; data=json.loads(fx.read_text());assert data['statement']==stmt and data['positive'],fx
        print(f'\n### {wi}.{i} · {title}\n\n```lean\n{goal}\n```\n\n**First prompt:** {hint}\n\n**New cards:** '+('; '.join(cards) if cards else 'No new cards.')+f'\n\n[Full level script]({source_link(path)}) · [Player proof examples and checks]({source_link(fx)})')
        count+=1
assert count==62 and len(names)==9 and len(worlds['edges'])==10
