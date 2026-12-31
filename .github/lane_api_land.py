"""Put one site lane's landing commit on main with GitHub's REST Git calls, for tools/site_batch.sh (api_land_send), after a
Git push of main timed out or met a server error.

  lane_api_land.py <git dir> <main> <commit> <seconds> <until, epoch seconds>
      <commit>: the "[site]" commit the lane made and was about to push: one parent, <main>; its change only files of
      proofs/, reductions/ and statements/, new or replaced.
The same commit is made on GitHub: its tree from <main>'s and the files' text, then the commit with the same words, names
and dates. Another id than ours ends it. Then main is read again and, when it is still <main>, updated to <commit>, never
forced. So what lands is what the push would have landed, and a push whose answer was late can only land the same commit.
Prints one word:
  landed   main is <commit>
  moved    main is another one, nothing of ours is on it
  lost     the update has no answer: only a read of main tells
  unsent   not done in the time, or not a commit this may send: main was not asked to change
  hour     this lane's calls of the hour (OMA_CONTENT_HOUR) are made: main was not asked to change
  refused  GitHub does not take the tree or the commit: main was not asked to change
  limit    a limit of GitHub's: main was not changed
  stop     another id than ours, or an unexpected refusal: main was not changed
A landing is one call for each CHUNK of text (nearly always one), one for the commit and one for main: about 3 of the 500
or so an hour that GitHub allows for requests that create content, whatever the number of files.
No answer of GitHub's is printed, only its status.
"""
import os
import re
import sys
import time

# (kept out of tools/: a new file there makes every review slot copy main again, tools/merger_workers.sh review_tools_rev)
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
from api_land import End, Land, person  # noqa: E402
from api_objects import BAD, OID, ZERO, NoAnswer, git, number, oid_of  # noqa: E402
from rest_merge import PATH, PAUSE, content_left  # noqa: E402

CHUNK = 3_000_000   # bytes of text in one request


def read_commit(directory, main, commit):
    """(its tree, what makes it, [the files' entries]). NoAnswer for anything but a lane's landing on <main>."""
    data = git(directory, "cat-file", "commit", commit)
    top, _, message = data.decode("utf-8").partition("\n\n")
    lines = [line.split(" ", 1) for line in top.split("\n")]
    if [line[0] for line in lines] != ["tree", "parent", "author", "committer"] or oid_of("commit", data) != commit:
        raise NoAnswer("commit")
    if lines[1][1] != main or not re.match(r"\[site\] [0-9]+ files \(claim ", message):
        raise NoAnswer("not a lane's landing on this main")
    rows = git(directory, "diff-tree", "-r", "--no-renames", "--raw", "--no-abbrev", "-z", main, commit).decode("utf-8").split("\0")
    if rows.pop() != "" or not rows or len(rows) % 2:
        raise NoAnswer("change")
    entries = []
    for meta, path in zip(rows[::2], rows[1::2]):
        _, mode, _, blob, status = meta.split()
        if not PATH.fullmatch(path) or mode != "100644" or status not in ("A", "M") or blob == ZERO:
            raise NoAnswer("change")
        raw = git(directory, "cat-file", "blob", blob)
        text = raw.decode("utf-8")   # (not UTF-8: a ValueError, so a push)
        if "\0" in text or oid_of("blob", raw) != blob:
            raise NoAnswer("text")
        entries.append(({"path": path, "mode": "100644", "type": "blob", "content": text}, len(raw)))
    return lines[0][1], {"message": message, "tree": lines[0][1], "parents": [main], "author": person(lines[2][1]),
                         "committer": person(lines[3][1])}, entries


def chunks(entries):
    parts, size = [[]], 0
    for entry, length in entries:
        if parts[-1] and size + length > CHUNK:
            parts.append([])
            size = 0
        parts[-1].append(entry)
        size += length
    return parts


class LaneLand(Land):
    def post(self, path, body):
        """The id GitHub gives what it made."""
        for again in range(3):
            if again and content_left(number("OMA_CONTENT_HOUR", 24)) < 1:
                raise End("hour")
            status, answer, limited = self.send("POST", path, body)
            if limited:
                raise End("limit")
            if status in (200, 201):
                if not OID.fullmatch(str(answer.get("sha", ""))):
                    raise End("stop")
                return answer["sha"]
            if 400 <= status < 500 and status not in (408, 409):
                raise End("stop" if status == 401 else "refused")
            time.sleep(PAUSE * (again + 1))
        raise End("unsent")


def land(work, directory, main, commit, until):
    api = work.api
    tree, body, entries = read_commit(directory, main, commit)
    now = api.main()
    if now == commit:   # (the push before this one landed after all)
        return
    if now != main:
        raise End("moved")
    parts = chunks(entries)
    if content_left(number("OMA_CONTENT_HOUR", 24)) < len(parts) + 2:
        raise End("hour")
    base = git(directory, "rev-parse", f"{main}^{{tree}}").decode().strip()
    for part in parts:
        base = work.post("git/trees", {"base_tree": base, "tree": part})
    if base != tree or work.post("git/commits", body) != commit:
        raise End("stop")
    for _ in (0, 1):   # (the same update twice changes main once)
        if api.end - time.monotonic() < 10 or time.time() >= until:
            raise End("unsent")
        now = api.main()
        if now == commit:
            return
        if now != main:
            raise End("moved")
        before, work.unsure = work.unsure, True
        status, answer, limited = work.send("PATCH", "git/refs/heads/main", {"sha": commit, "force": False})
        if status == 200 and answer["object"]["sha"] == commit:
            return
        plain = 400 <= status < 500 and status not in (408, 409)
        if plain:   # (this one changed nothing)
            work.unsure = before
        if limited:
            raise End("limit")
        if plain:
            raise End("moved" if status == 422 and api.main() != main else "stop")
        time.sleep(PAUSE)
    raise End("unsent")


def run(args):
    directory, main, commit, seconds, until = args
    if not OID.fullmatch(main) or not OID.fullmatch(commit):
        raise NoAnswer("arguments")
    work = LaneLand(os.environ["REPO"], int(seconds))
    try:
        land(work, directory, main, commit, int(until))
        said = "landed"
    except End as end:
        said = "lost" if work.unsure else end.args[0]
    except BAD as error:
        print(f"lane api land: ended ({type(error).__name__}: {str(error)[:60] if isinstance(error, NoAnswer) else '-'})", file=sys.stderr)
        said = "lost" if work.unsure else "unsent"
    answers = ",".join(f"{status}:{n}" for status, n in sorted(work.answers.items()))
    print(f"lane api land: {said} calls={work.made} answers={answers or '-'}", file=sys.stderr)
    print(said, flush=True)
    return 0 if said == "landed" else 1


if __name__ == "__main__":
    sys.exit(run(sys.argv[1:]))
