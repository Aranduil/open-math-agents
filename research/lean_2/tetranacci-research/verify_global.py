"""Check a contiguous prefix and replay its terminal marked state independently."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess

ROOT = Path(__file__).resolve().parent
RECORD = struct.Struct("<9Q")
PARTS = (
    (0, (1, 1, 1, 1)),
    (1000190133959, (271738128679, 528318724735, 96249955549, 89922946519)),
    (3103113621185, (286434469, 87819499786, 142716772615, 258577285591)),
)
END = 6000000000000

def checkpoints(path):
    rows = []
    for line in path.read_text().splitlines():
        terms = line.split()
        assert len(terms) == 8 and terms[0] == "CHECK" and terms[6] == "seconds", (path, line)
        rows.append((int(terms[1]), tuple(map(int, terms[2:6]))))
    return rows

def decode(raw):
    words = RECORD.unpack(raw)
    return words[0], tuple(words[k] + (words[k + 1] << 64) for k in (1, 3, 5, 7))

def verify(directory, cap, checker, output):
    segments = []
    for k, key in enumerate("abc"):
        stem = directory / ("371916-global-" + key)
        logs = checkpoints(stem.with_suffix(".log"))
        assert logs[0] == PARTS[k]
        cap_part = PARTS[k+1][0] if k+1 < len(PARTS) else cap
        if not cap_part:
            # One logged checkpoint of slack ensures preceding records have been flushed.
            cap_part = logs[-1][0] if logs[-1][0] == END else logs[-2][0]
        used = [row for row in logs if row[0] <= cap_part]
        assert used[-1][0] == cap_part, (key, cap_part, logs[-1][0])
        assert all(0 < q[0] - p[0] <= 10**9 for p, q in zip(used, used[1:]))
        if k:
            assert segments[-1]["last"] == used[0], "full state mismatch at join"
        segments.append(dict(key=key, start=used[0], last=used[-1], rows=used, file=stem.with_suffix(".bin")))
    seg = segments[-1]
    end = seg["last"][0]
    with seg["file"].open("rb") as f:
        # Locate the last complete marked record at or before the captured cap.
        lo, hi = 0, f.seek(0, 2) // RECORD.size
        while lo < hi:
            mid = (lo + hi) // 2
            f.seek(mid * RECORD.size)
            idx, _ = decode(f.read(RECORD.size))
            if idx <= end:
                lo = mid + 1
            else:
                hi = mid
        assert lo > 0
        f.seek((lo - 1) * RECORD.size)
        witness_raw = f.read(RECORD.size)
        t, witness = decode(witness_raw)
    assert seg["start"][0] < t <= end
    total, seen = 0, []
    metadata = []
    last_record = None
    for seg in segments:
        beg = seg["start"][0]
        bound = min(t, seg["last"][0])
        digest = sha256()
        nrec, prev = 0, beg-1
        with seg["file"].open("rb") as f:
            while True:
                block = f.read(RECORD.size * 16384)
                if not block:
                    break
                finished = False
                for pos in range(0, len(block)-RECORD.size+1, RECORD.size):
                    raw = block[pos:pos+RECORD.size]
                    n, a, ah = struct.unpack_from("<3Q", raw)
                    if n > bound:
                        finished = True
                        break
                    assert prev < n and beg <= n <= bound
                    assert ((ah << 64) + a) % 1000000 == 123456
                    digest.update(raw)
                    prev = n
                    nrec += 1
                    if last_record == raw:
                        assert n == beg, "unexpected duplicate index across segments"
                        continue
                    total += 1
                    if raw[8:] == witness_raw[8:]:
                        seen.append(n)
                    last_record = raw
                if finished:
                    break
                if len(block) % RECORD.size:
                    raise RuntimeError("partial ledger record before cutoff")
        metadata.append(dict(chunk=seg["key"], start=seg["start"], verified_checkpoint=seg["last"], records_through_bound=nrec, sha256_records_through_bound=digest.hexdigest()))
    base_idx, base_state = next(x for x in reversed(segments[-1]["rows"]) if x[0] < t)
    replay_log = output.with_suffix(".replay.log")
    replay_ledger = output.with_suffix(".replay.bin")
    subprocess.run([str(checker), str(base_idx), str(t), *map(str, base_state), str(replay_log), str(replay_ledger)], check=True)
    assert checkpoints(replay_log)[-1] == (t, witness)
    report = dict(through_checkpoint=end, marked_witness_index=t, marked_witness=witness, occurrences_through_witness=seen, marked_records_through_witness=total, compared_complete_128bit_tuples=True, independent_replay_start=(base_idx,base_state), segments=metadata)
    assert seen and seen[-1] == t
    report["conclusion"] = ("s + P > " + str(t)) if len(seen)==1 else ("state repeats at " + str(seen[:2]))
    output.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--data", type=Path, default=ROOT)
    p.add_argument("--cap", type=int, default=0, help="an exact logged checkpoint in the third chunk")
    p.add_argument("--checker", type=Path, default=ROOT/"tetra_group5")
    p.add_argument("--output", type=Path, default=ROOT/"tetra-global-result.json")
    args = p.parse_args()
    verify(args.data, args.cap, args.checker.resolve(), args.output.resolve())