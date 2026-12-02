# Zeroless tetranacci research, 2 December 2026

The original eventual-periodicity question remains open. Let S(n) be the quartet beginning at index n, and let s and P be a preperiod and a positive period.

## Verified computation

The run beginning at the published checkpoint L = 3,103,113,621,185 reaches 4,469,113,621,185. The terminal marked quartet at t = 4,469,112,716,977 is (1558123456, 11732686423, 2977936351, 38598937). Its four exact coordinates occur once among 1,113,255 complete records marked by first coordinate congruent to 123456 modulo one million. The second decimal implementation reproduced the quartet from 4,468,113,621,185.

Every quartet on [L,t] is distinct. An equal pair would propagate to an earlier occurrence of the marked endpoint. Therefore max(s,L) + P > 4,469,112,716,977. In particular P > 1,365,999,095,792 whenever s ≤ L. TetraCensus.lean proves the mathematical implication in Lean.

The other run begins with (1,1,1,1). Its join exactly matches the published four-tuple at 1,000,190,133,959 and it reaches 2,364,190,133,959. The marked quartet at 2,364,190,045,162 occurs once among 1,930,742 exact records. An independent integer implementation verified every one of the first 1,144,190,133,959 transitions, all intervening billion-step endpoints and 933,255 marker quartets. The two ranges have a gap, leaving the published unconditional bound of 3,103,113,621,185 in place. The owner ended the run before the six-trillion target.

The checkpoint logs, final-partial-result.json and final-independent.json give exact bounds, candidate tuples, independent replay seeds and SHA-256 digests. Large binary ledgers are retained separately in the local tetranacci-evidence directory. Each 72-byte little-endian record stores one uint64 index followed by four unsigned 128-bit coordinates. The marker verifier compares all four coordinates. The resumptions replayed a complete billion-step overlap from immutable pre-interruption logs.

## Formal results

TetraDrift.lean reduces eventual periodicity to bounded event-to-event increase at sufficiently high raw heights plus an event in every 32 additions. The official checker accepted it and Tetra32.lean, which discharges the latter condition.

TetraMild.lean proves that five clean additions followed by a sum containing at most one zero strictly raise the raw height through the next deletion. TetraObstruction.lean gives arbitrarily large growing consecutive events on local states matching the initial residues mod nine and admitting a clean preceding step. TetraThreshold50000.lean kernel-replays the canonical orbit to index 40,553 and proves that a valid drift threshold must be at least 4,768,528,230,455,437. The separately replicated computational witness in tetra-drift-general.json raises this necessary bound to 883,792,896,487,108,819. The trillions of numerical transitions were checked outside Lean.

## Reproduction

Compile tetranacci_bcd.cpp with a C++20 compiler at -O3 -march=native on an x86-64 CPU with BMI2. Its arguments are start, end, four decimal coordinates, checkpoint filename and ledger filename. Replay these three independent spans, naming outputs 371916-global-a, -b and -c with .log and .bin suffixes.

| Span | Start | End | Four starting coordinates |
|---|---:|---:|---|
| a | 0 | 1000190133959 | 1, 1, 1, 1 |
| b | 1000190133959 | 2364190133959 | 271738128679, 528318724735, 96249955549, 89922946519 |
| c | 3103113621185 | 4469113621185 | 286434469, 87819499786, 142716772615, 258577285591 |

Build tetranacci_groups.cpp as tetra_group5 with -std=c++20 -O3. With the full .bin files present, verify_partial.py checks both completed ranges and independently replays the final witnesses. The native_bcd.cpp, native_integer.cpp and native_group5.cpp variants compile with MSVC 2022. The ordinary-integer checker uses decimal table arithmetic instead of the packed-BCD update. The six-trillion verification helpers are included as supporting source. The interrupted run's final authoritative output is final-partial-result.json.

Published starting data and earlier unconditional bound: https://github.com/Brean0/open-math-agents/blob/40599bbb7a16fb66cb9de36f2fc5d96bd85abd0a/research/a371916/3103b/README.md
