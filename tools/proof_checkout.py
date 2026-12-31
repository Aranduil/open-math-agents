#!/usr/bin/env python3
"""Materialize lint prerequisites from the individual check's exact merge."""

import os
from pathlib import Path
import re
import subprocess
import sys


def restore(paths, revision):
    if not paths:
        return
    command = ["git", "--literal-pathspecs"]
    listed = subprocess.check_output(
        command + ["ls-tree", "-z", "--name-only", revision, "--", *paths]
    )
    present = [name for name in listed.decode("ascii").split("\0") if name]
    if present:
        subprocess.run(command + [
            "restore", "--ignore-skip-worktree-bits", f"--source={revision}",
            "--worktree", "--", *present
        ], check=True)


def catalogue_paths(target, *, statement=False):
    # A literal -cN listing takes precedence. Otherwise lint needs the one-suffix base too.
    ids = [target]
    if edition := re.fullmatch(r"([a-z0-9][a-z0-9-]{4,70})-c([2-9]|[1-9][0-9])", target):
        ids.append(edition[1])
        # A literal previous id cannot count as the highest correction in correction_issues.
        if statement and int(edition[2]) > 2:
            ids.append(f"{edition[1]}-c{int(edition[2]) - 1}")
    return [f"{folder}/{pid}.json" for pid in ids for folder in ("content/proposals", "content/physics/problems")]


def lint_prerequisites(submission):
    match = re.fullmatch(r"(proofs|reductions|statements)/([A-Za-z0-9_.'-]+)\.lean", submission)
    if not match:
        raise ValueError(f"invalid submission path: {submission}")
    kind, target = match.groups()
    if kind == "statements":
        paths = catalogue_paths(target, statement=True)
        # A correction <base>-c<k> (tools/lint.py correction_id) needs its parent and the editions before it. The
        # name alone cannot tell a correction from a problem whose own id ends in -c<k>: a file main lacks is skipped.
        if edition := re.fullmatch(r"(.+)-c([2-9]|[1-9][0-9])", target):
            base, k = edition[1], int(edition[2])
            paths.append(f"statements/{base}.lean")
            paths.extend(f"statements/{base}-c{n}.lean" for n in range(2, k))
        return paths
    if kind == "reductions":
        reduction = re.fullmatch(r"(.+)\.R[0-9]{1,2}", target)
        if not reduction:
            return []  # The linter will reject the filename.
        target = reduction[1]
    paths = [f"statements/{target}.lean"]
    while step := re.fullmatch(r"(.+)\.(R[0-9]{1,2})\.H[1-4]", target):
        target, reduction = step.groups()
        paths.extend((f"reductions/{target}.{reduction}.lean", f"statements/{target}.lean"))
    # what makes the root an extra problem for lint: an accepted proposal, or a physics problem with the Lean contract
    paths.extend(catalogue_paths(target))
    return paths


def prefetch(*sources):
    # A sparse restore can fetch each missing blob separately. Keep the index
    # and sparse patterns intact and skip any blobs already staged for lint.
    if subprocess.run(["git", "config", "--bool", "remote.origin.promisor"],
                      stdout=subprocess.PIPE).stdout.strip() != b"true":
        return
    objects = set()
    for rev, names in sources:
        if not names:
            continue
        entries = subprocess.check_output([
            "git", "--literal-pathspecs", "ls-tree", "-r", "--format=%(objecttype) %(objectname)",
            rev, "--", *names
        ])
        objects.update(line[5:] for line in entries.splitlines() if line.startswith(b"blob "))
    if len(objects) < 2:
        return  # A single lazy read already takes just one fetch.
    local = subprocess.check_output(
        ["git", "--no-lazy-fetch", "cat-file", "--batch-check=%(objectname)"],
        input=b"\n".join(objects) + b"\n"
    )
    objects.difference_update(local.splitlines())  # Missing entries have a " missing" suffix.
    if len(objects) < 2:
        return
    # Match Git's own lazy fetch. Negotiating commits can omit blobs we lack.
    subprocess.run([
        os.environ.get("OMA_PREFETCH_GIT") or "git", "-c", "fetch.negotiationAlgorithm=noop",
        "fetch", "origin",
        "--no-tags", "--no-write-fetch-head", "--recurse-submodules=no",
        "--filter=blob:none", "--stdin"
    ], input=b"\n".join(objects) + b"\n", check=True)


if __name__ == "__main__":
    if sys.argv[1] == "--prerequisites":
        _, submission = sys.argv[1:]
        print("\n".join(lint_prerequisites(submission)))
    elif sys.argv[1] == "--prefetch":
        _, submission = sys.argv[1:]
        prefetch(("HEAD", [submission]), ("HEAD^1", lint_prerequisites(submission)))
    elif sys.argv[1] == "--full":
        _, submission = sys.argv[1:]
        # The caller may be in the Formal Conjectures project.
        os.chdir(Path(__file__).resolve().parents[1])
        submitted = Path(submission)
        blob = submitted.read_bytes()
        libraries = ["reductions", "statements"]
        prefetch(("HEAD", libraries))
        restore(libraries, "HEAD")
        submitted.unlink()
        submitted.write_bytes(blob)
    else:
        submission, = sys.argv[1:]
        restore(lint_prerequisites(submission), "HEAD^1")
