"""main as GitHub has it now, for a site lane's landing (tools/site_batch.sh lmr_read), through GitHub's REST API, after
GitHub refused the lane's Git read.

  lane_main_rest.py <store> <a main, whole here> <seconds>
      Prints main's tip. <store>: a bare repository of the landing's own that borrows the lane's clone (objects/info/alternates);
      what is read goes there, never to the clone, and no ref is written.

The tip comes with its folders, and every commit since <a main> comes as itself, id, parents, dates and words, but WITHOUT
its folders: enough for the ancestry, the merger's newest group, the last landing and the files changed since, the landing's
last look before its push. Git takes a commit that is here for one that is whole in its later reads, hence the store: the
caller lets go of it before each of its Git reads (lmr_off).
All or nothing, in one pack. Every object is kept only when its Git id is the one asked for (tools/api_objects.py), the tip's
folders when they give the folder id that its commit names (tools/api_commits.py): an answer that is wrong, cut or late is
no answer. The new files that GitHub's list gives whole come too, for no call more. The limits are tools/api_commits.py's.
"""
import os
import sys
import tempfile

# (kept out of tools/: a new file there makes every review slot copy main again, tools/merger_workers.sh review_tools_rev)
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
from api_commits import Bring, Lane, is_ancestor, tip, whole  # noqa: E402
from api_objects import BAD, OID, NoAnswer, added, commit_bytes, git, missing  # noqa: E402


class Main(Bring):
    def __init__(self, api, store, stage):
        super().__init__(api, store, stage)
        self.since, self.texts = None, {}

    def rows(self, base, head, said, most):
        rows = super().rows(base, head, said, most)
        if self.since is None:   # (the first comparison: all the way to the tip)
            self.since = rows
        return rows

    def folders(self, base, head, files):
        for row in files:
            data = added(row)
            if data is not None:
                self.texts[row["sha"]] = data
        return super().folders(base, head, files)

    def keep(self, kind, objects):
        """Those objects into <stage>, by one Git: an id that is not the one asked for ends it."""
        with tempfile.TemporaryDirectory(dir=self.stage) as there:
            names = []
            for n, data in enumerate(objects.values()):
                names.append(os.path.join(there, str(n)))
                with open(names[-1], "wb") as out:
                    out.write(data)
            said = self.git("hash-object", "-t", kind, "-w", "--no-filters", "--stdin-paths", data="".join(n + "\n" for n in names).encode())
        if said.decode().split() != list(objects):
            raise NoAnswer("object id")

    def history(self, base, head):
        commits, parents = {}, set()
        for row in self.since:
            if not OID.fullmatch(row["sha"]):
                raise NoAnswer("history")
            commits[row["sha"]] = commit_bytes(row["sha"], row["commit"], row["parents"])
            parents.update(p["sha"] for p in row["parents"])
        if head not in commits or missing(self.stage, sorted(parents - set(commits)), self.env):
            raise NoAnswer("history")
        self.keep("commit", commits)
        # (as many as GitHub counts, each walked to from the tip: none left out, none beside)
        if int(self.git("rev-list", "--count", head, f"^{base}")) != len(commits):
            raise NoAnswer("history")

    def close(self, head):
        self.git("ls-tree", "-r", "-d", head)
        objects = f"{self.stage}/objects"
        own = sorted(d + rest for d in os.listdir(objects) if len(d) == 2 for rest in os.listdir(f"{objects}/{d}"))
        pack = self.git("pack-objects", "-q", "--stdout", data="".join(o + "\n" for o in own).encode())
        git(self.directory, "index-pack", "--stdin", data=pack)
        if not whole(self.directory, head):
            raise NoAnswer("pack")


def read(api, store, base):
    if not whole(store, base):
        raise NoAnswer("no main here")
    head = tip(api, "heads/main")
    # (a tip behind the main here is a late answer: the one here stands. One read before is whole in the store)
    if head == base or not missing(store, [head]) and is_ancestor(store, head, base):
        return base
    if not missing(store, [head]) and is_ancestor(store, base, head) and whole(store, head):
        return head
    with tempfile.TemporaryDirectory(prefix="lane-main.") as stage:
        bring = Main(api, store, stage)
        bring.to(base, head)
        bring.history(base, head)
        if bring.texts:
            bring.keep("blob", bring.texts)
        bring.close(head)
    return head


def main(args):
    store, base, seconds = args
    if not OID.fullmatch(base):
        raise NoAnswer("arguments")
    api = Lane(os.environ["REPO"], int(seconds))
    try:
        print(read(api, store, base), flush=True)
    finally:
        print(f"lane main: calls={api.made}", file=sys.stderr)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except BAD as error:
        print(f"lane main: not read ({type(error).__name__}: {str(error)[:80]})", file=sys.stderr)
        sys.exit(1)
