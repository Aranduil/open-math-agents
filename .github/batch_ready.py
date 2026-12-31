#!/usr/bin/env python3
"""Which open batches of one shard can land something now: they go first in a pass of the loop (tools/batch_pr.sh --loop,
BATCH_READY_FIRST=1; .github/workflows/batch-pr.yml).

29 Dec: of 11,829 open batches, 3,564 at least hold nothing that main does not have, and a shard checked 13 batches in a
run of over three hours. A batch is ready when it is small (MOST files) and, by the pass's own map of the open batches
and main's file names (no read of GitHub),
  - at least one of its files is not on main, is held by no earlier open batch of another author and, for a reduction, has
    no proof of its target or of an ancestor on main;
  - no such file waits for a statement or a reduction that is neither on main nor in the batch itself;
  - no earlier open batch of another author has a file main lacks in the same problem's tree: it is never overtaken there.
This is an order and nothing else: every check, the filing order file by file included, is made on each batch as before.
At most PER_PROBLEM of one problem's tree are put first in a pass (628 open batches are of one problem, minutes each).

Usage: batch_ready.py <order> <map> <dead> <main's file names> <blockers> <shards> <shard> <sweep alone> <most files>
Prints the rows of <order>, after its first <blockers>, that are this shard's and ready, oldest first, one per author.
"""
import json
import re
import sys
from pathlib import Path

PER_PROBLEM = 2
FILE = re.compile(r"(proofs|reductions|statements)/([A-Za-z0-9_.'-]+)\.lean")
STEP = re.compile(r"(.+)\.R[1-9][0-9]*")
PART = re.compile(r"(.+\.R[1-9][0-9]*)\.H[1-9][0-9]*")
try:        # (one problem under two ids, tools/lint.py: a proof of either ends the other's, so the two are one tree here)
    with open(Path(__file__).resolve().parents[1] / "data/twins.json", encoding="utf-8") as _pairs:
        TWIN = {max(pair): min(pair) for pair in json.load(_pairs)["pairs"]}
except (OSError, ValueError, KeyError, TypeError):
    TWIN = {}


def target(kind, name):
    """The problem a file is about: a reduction's own name without its last .R<n>."""
    if kind != "reductions":
        return name
    step = STEP.fullmatch(name)
    return step[1] if step else None


def ancestors(problem):
    """The problem, then each one above it: X.R1.H2.R3.H1, X.R1.H2, X."""
    while problem:
        yield problem
        part = PART.fullmatch(problem)
        problem = STEP.fullmatch(part[1])[1] if part else None


def needed(kind, name):
    """The one file of the repository that this one rests on (a statement may be of the catalogue: then no file)."""
    problem = None if kind == "statements" else target(kind, name)
    if not problem:
        return None
    part = PART.fullmatch(problem)
    return f"reductions/{part[1]}.lean" if part else f"statements/{problem}.lean"


def ready(number, author, files, holders, main):
    mine, lands = set(files), False
    for path in files:
        match = FILE.fullmatch(path)
        if not match:
            return False
        if path in main:
            continue
        kind, name = match.groups()
        problem = target(kind, name)
        if not problem:
            return False
        if any(other < number and who != author for other, who in holders[path]):
            continue
        if kind == "reductions" and any(f"proofs/{above}.lean" in main for above in ancestors(problem)):
            continue
        base = needed(kind, name)
        if base and base not in main and base not in mine and (base.startswith("reductions/") or base in holders):
            return False
        lands = True
    return lands


def root(path):
    """The problem at the top of a file's tree: proofs/X.R1.H2.lean, reductions/X.R3.lean and statements/X.lean: X."""
    match = FILE.fullmatch(path)
    problem = re.split(r"\.R[1-9]", match[2])[0] if match else None
    return TWIN.get(problem, problem)


def oldest_by_tree(files, holders, main):
    """Each problem tree's oldest open batch with a file main does not have, and the oldest one of any other author."""
    trees = {}
    for path, who in holders.items():
        if path not in main and root(path):
            trees.setdefault(root(path), set()).update(who)
    first = {}
    for tree, who in trees.items():
        number, author = min(who)
        first[tree] = number, author, min((n for n, other in who if other != author), default=None)
    return first


def overtakes(number, author, roots, first):
    """An earlier open batch of another author has a file of one of these trees: this batch keeps its place."""
    for tree in roots:
        oldest, owner, other = first.get(tree, (number, author, None))
        if owner != author and oldest < number or owner == author and other is not None and other < number:
            return True
    return False


def pick(rows, held, dead, main, blockers, shards, shard, sweep, most):
    if sweep and shards > 1:        # (shard 0 only sweeps: tools/batch_pr.sh takes)
        if shard == 0:
            return []
        shards, shard = shards - 1, shard - 1
    files, holders = {}, {}
    for line in held:
        fields = line.rstrip("\n").split("\t")
        if len(fields) < 3 or not fields[1].isdigit():
            continue
        files.setdefault(int(fields[1]), set()).add(fields[0])
        holders.setdefault(fields[0], set()).add((int(fields[1]), fields[2].lower()))
    found = {}
    for row in rows[blockers:]:
        fields = row.split()
        if len(fields) < 2 or not fields[0].isdigit():
            continue
        number, author = int(fields[0]), fields[1].lower()
        mine = files.get(number, ())
        if number % shards == shard and number not in dead and 0 < len(mine) <= most:
            found[number] = author, mine, row
    chosen, authors, problems = [], set(), {}
    first = oldest_by_tree(files, holders, main)
    for number in sorted(found):
        author, mine, row = found[number]
        if author in authors or not ready(number, author, mine, holders, main):
            continue
        roots = {root(path) for path in mine}
        if overtakes(number, author, roots, first) or any(problems.get(tree, 0) >= PER_PROBLEM for tree in roots):
            continue
        for tree in roots:
            problems[tree] = problems.get(tree, 0) + 1
        authors.add(author)
        chosen.append(row)
    return chosen


def lines(path):
    with open(path, encoding="utf-8", errors="replace") as source:
        return source.readlines()


def main(order, held, dead, names, *numbers):
    blockers, shards, shard, sweep, most = map(int, numbers)
    there = {line.rstrip("\n") for line in lines(names)}
    if not there or not 0 <= shard < shards:
        return 1        # (main's names not read: nothing is put first)
    gone = {int(line.split()[0]) for line in lines(dead) if line.split() and line.split()[0].isdigit()}
    sys.stdout.writelines(pick(lines(order), lines(held), gone, there, blockers, shards, shard, sweep, most))
    return 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
