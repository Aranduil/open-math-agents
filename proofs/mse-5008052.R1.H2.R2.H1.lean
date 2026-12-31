import OMAReductions.R_mse_5008052_R1_H2_R2

-- Credit: @ordinarybob

/-!
# Proof of mse-5008052.R1.H2.R2.H1

Every prime `p` with `30000 < p ≤ 10000000` satisfies `(p : ℤ) = n^2 - q` for an integer `n`
and a prime `q`.

We work in odd indices `j = (p - 1) / 2 ∈ [15000, 5000000)` using pure-kernel `Nat` bitset
arithmetic:
1. `buildPRev` constructs a reversed odd-prime bitmask for odd `q ∈ [3, 1499999]` via binary-doubling
   arithmetic-progression sieve masks over the 199 odd primes `≤ 1223`.
2. Partitioning `[15000, 5000000)` into 20 chunks (4 groups of 5), each chunk is covered by the
   bitwise OR of:
   - `covChunk`: shifts of `buildPRev` corresponding to representations `p = (2 * k)^2 - q`,
   - `sqMask`: odd squares `(2 * u + 1)^2` in the chunk,
   - `excMask`: the 33 primes in `(30000, 10000000]` needing `q > 1499999`, each with an
     explicit witness `(p, k)` whose `q = 4 * k^2 - p` is certified prime by trial division over
     odd primes `≤ 1659`,
   - `compMask`: the 108 remaining uncovered odd composites with explicit nontrivial divisors.
3. Soundness lemmas translate the kernel bitmask certificates into the theorem for all primes
   `30000 < p ≤ 10000000`.
-/

namespace OMA.P_mse_5008052_R1_H2_R2_H1

private inductive Tree (α : Type) where
  | nil : Tree α
  | leaf : α → Tree α
  | node : Tree α → Tree α → Tree α

private def Tree.Mem (x : α) : Tree α → Prop
  | .nil => False
  | .leaf a => x = a
  | .node l r => l.Mem x ∨ r.Mem x

private def treeOr (f : α → Nat) : Tree α → Nat
  | .nil => 0
  | .leaf a => f a
  | .node l r => treeOr f l ||| treeOr f r

private def treeMemB (x : Nat) : Tree Nat → Bool
  | .nil => false
  | .leaf a => x == a
  | .node l r => treeMemB x l || treeMemB x r

private def treeAll (p : α → Bool) : Tree α → Bool
  | .nil => true
  | .leaf a => p a
  | .node l r => treeAll p l && treeAll p r

private def rangeOr (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, lo, len =>
    if len = 0 then 0
    else if len = 1 then f lo
    else
      let h := len / 2
      rangeOr f fuel lo h ||| rangeOr f fuel (lo + h) (len - h)

private def rangeAll (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, lo, len =>
    if len = 0 then true
    else if len = 1 then p lo
    else
      let h := len / 2
      rangeAll p fuel lo h && rangeAll p fuel (lo + h) (len - h)

private def repMaskAux (r : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 then 0
    else if n = 1 then 1
    else
      let h := n / 2
      let m := repMaskAux r fuel h
      if n % 2 = 0 then m ||| (m <<< (h * r))
      else 1 ||| ((m ||| (m <<< (h * r))) <<< r)

private def repMaskFast (r n : Nat) : Nat := repMaskAux r 25 n

private abbrev Chunk := Nat × Nat × Nat × Nat × Nat × Nat

private def oddPrimesQTree : Tree Nat := (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 3) (Tree.node (Tree.leaf 5) (Tree.leaf 7))) (Tree.node (Tree.leaf 11) (Tree.node (Tree.leaf 13) (Tree.leaf 17)))) (Tree.node (Tree.node (Tree.leaf 19) (Tree.node (Tree.leaf 23) (Tree.leaf 29))) (Tree.node (Tree.leaf 31) (Tree.node (Tree.leaf 37) (Tree.leaf 41))))) (Tree.node (Tree.node (Tree.node (Tree.leaf 43) (Tree.node (Tree.leaf 47) (Tree.leaf 53))) (Tree.node (Tree.leaf 59) (Tree.node (Tree.leaf 61) (Tree.leaf 67)))) (Tree.node (Tree.node (Tree.leaf 71) (Tree.node (Tree.leaf 73) (Tree.leaf 79))) (Tree.node (Tree.leaf 83) (Tree.node (Tree.leaf 89) (Tree.leaf 97)))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 101) (Tree.node (Tree.leaf 103) (Tree.leaf 107))) (Tree.node (Tree.leaf 109) (Tree.node (Tree.leaf 113) (Tree.leaf 127)))) (Tree.node (Tree.node (Tree.leaf 131) (Tree.node (Tree.leaf 137) (Tree.leaf 139))) (Tree.node (Tree.leaf 149) (Tree.node (Tree.leaf 151) (Tree.leaf 157))))) (Tree.node (Tree.node (Tree.node (Tree.leaf 163) (Tree.node (Tree.leaf 167) (Tree.leaf 173))) (Tree.node (Tree.leaf 179) (Tree.node (Tree.leaf 181) (Tree.leaf 191)))) (Tree.node (Tree.node (Tree.leaf 193) (Tree.node (Tree.leaf 197) (Tree.leaf 199))) (Tree.node (Tree.node (Tree.leaf 211) (Tree.leaf 223)) (Tree.node (Tree.leaf 227) (Tree.leaf 229))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 233) (Tree.node (Tree.leaf 239) (Tree.leaf 241))) (Tree.node (Tree.leaf 251) (Tree.node (Tree.leaf 257) (Tree.leaf 263)))) (Tree.node (Tree.node (Tree.leaf 269) (Tree.node (Tree.leaf 271) (Tree.leaf 277))) (Tree.node (Tree.leaf 281) (Tree.node (Tree.leaf 283) (Tree.leaf 293))))) (Tree.node (Tree.node (Tree.node (Tree.leaf 307) (Tree.node (Tree.leaf 311) (Tree.leaf 313))) (Tree.node (Tree.leaf 317) (Tree.node (Tree.leaf 331) (Tree.leaf 337)))) (Tree.node (Tree.node (Tree.leaf 347) (Tree.node (Tree.leaf 349) (Tree.leaf 353))) (Tree.node (Tree.node (Tree.leaf 359) (Tree.leaf 367)) (Tree.node (Tree.leaf 373) (Tree.leaf 379)))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 383) (Tree.node (Tree.leaf 389) (Tree.leaf 397))) (Tree.node (Tree.leaf 401) (Tree.node (Tree.leaf 409) (Tree.leaf 419)))) (Tree.node (Tree.node (Tree.leaf 421) (Tree.node (Tree.leaf 431) (Tree.leaf 433))) (Tree.node (Tree.leaf 439) (Tree.node (Tree.leaf 443) (Tree.leaf 449))))) (Tree.node (Tree.node (Tree.node (Tree.leaf 457) (Tree.node (Tree.leaf 461) (Tree.leaf 463))) (Tree.node (Tree.leaf 467) (Tree.node (Tree.leaf 479) (Tree.leaf 487)))) (Tree.node (Tree.node (Tree.leaf 491) (Tree.node (Tree.leaf 499) (Tree.leaf 503))) (Tree.node (Tree.node (Tree.leaf 509) (Tree.leaf 521)) (Tree.node (Tree.leaf 523) (Tree.leaf 541)))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 547) (Tree.node (Tree.leaf 557) (Tree.leaf 563))) (Tree.node (Tree.leaf 569) (Tree.node (Tree.leaf 571) (Tree.leaf 577)))) (Tree.node (Tree.node (Tree.leaf 587) (Tree.node (Tree.leaf 593) (Tree.leaf 599))) (Tree.node (Tree.leaf 601) (Tree.node (Tree.leaf 607) (Tree.leaf 613))))) (Tree.node (Tree.node (Tree.node (Tree.leaf 617) (Tree.node (Tree.leaf 619) (Tree.leaf 631))) (Tree.node (Tree.leaf 641) (Tree.node (Tree.leaf 643) (Tree.leaf 647)))) (Tree.node (Tree.node (Tree.leaf 653) (Tree.node (Tree.leaf 659) (Tree.leaf 661))) (Tree.node (Tree.node (Tree.leaf 673) (Tree.leaf 677)) (Tree.node (Tree.leaf 683) (Tree.leaf 691)))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 701) (Tree.node (Tree.leaf 709) (Tree.leaf 719))) (Tree.node (Tree.leaf 727) (Tree.node (Tree.leaf 733) (Tree.leaf 739)))) (Tree.node (Tree.node (Tree.leaf 743) (Tree.node (Tree.leaf 751) (Tree.leaf 757))) (Tree.node (Tree.leaf 761) (Tree.node (Tree.leaf 769) (Tree.leaf 773))))) (Tree.node (Tree.node (Tree.node (Tree.leaf 787) (Tree.node (Tree.leaf 797) (Tree.leaf 809))) (Tree.node (Tree.leaf 811) (Tree.node (Tree.leaf 821) (Tree.leaf 823)))) (Tree.node (Tree.node (Tree.leaf 827) (Tree.node (Tree.leaf 829) (Tree.leaf 839))) (Tree.node (Tree.node (Tree.leaf 853) (Tree.leaf 857)) (Tree.node (Tree.leaf 859) (Tree.leaf 863))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 877) (Tree.node (Tree.leaf 881) (Tree.leaf 883))) (Tree.node (Tree.leaf 887) (Tree.node (Tree.leaf 907) (Tree.leaf 911)))) (Tree.node (Tree.node (Tree.leaf 919) (Tree.node (Tree.leaf 929) (Tree.leaf 937))) (Tree.node (Tree.leaf 941) (Tree.node (Tree.leaf 947) (Tree.leaf 953))))) (Tree.node (Tree.node (Tree.node (Tree.leaf 967) (Tree.node (Tree.leaf 971) (Tree.leaf 977))) (Tree.node (Tree.leaf 983) (Tree.node (Tree.leaf 991) (Tree.leaf 997)))) (Tree.node (Tree.node (Tree.leaf 1009) (Tree.node (Tree.leaf 1013) (Tree.leaf 1019))) (Tree.node (Tree.node (Tree.leaf 1021) (Tree.leaf 1031)) (Tree.node (Tree.leaf 1033) (Tree.leaf 1039)))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 1049) (Tree.node (Tree.leaf 1051) (Tree.leaf 1061))) (Tree.node (Tree.leaf 1063) (Tree.node (Tree.leaf 1069) (Tree.leaf 1087)))) (Tree.node (Tree.node (Tree.leaf 1091) (Tree.node (Tree.leaf 1093) (Tree.leaf 1097))) (Tree.node (Tree.leaf 1103) (Tree.node (Tree.leaf 1109) (Tree.leaf 1117))))) (Tree.node (Tree.node (Tree.node (Tree.leaf 1123) (Tree.node (Tree.leaf 1129) (Tree.leaf 1151))) (Tree.node (Tree.leaf 1153) (Tree.node (Tree.leaf 1163) (Tree.leaf 1171)))) (Tree.node (Tree.node (Tree.leaf 1181) (Tree.node (Tree.leaf 1187) (Tree.leaf 1193))) (Tree.node (Tree.node (Tree.leaf 1201) (Tree.leaf 1213)) (Tree.node (Tree.leaf 1217) (Tree.leaf 1223)))))))))
private def oddPrimesExcTree : Tree Nat := (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 3) (Tree.leaf 5)) (Tree.node (Tree.leaf 7) (Tree.leaf 11))) (Tree.node (Tree.node (Tree.leaf 13) (Tree.leaf 17)) (Tree.node (Tree.leaf 19) (Tree.leaf 23)))) (Tree.node (Tree.node (Tree.node (Tree.leaf 29) (Tree.leaf 31)) (Tree.node (Tree.leaf 37) (Tree.leaf 41))) (Tree.node (Tree.node (Tree.leaf 43) (Tree.leaf 47)) (Tree.node (Tree.leaf 53) (Tree.leaf 59))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 61) (Tree.leaf 67)) (Tree.node (Tree.leaf 71) (Tree.leaf 73))) (Tree.node (Tree.node (Tree.leaf 79) (Tree.leaf 83)) (Tree.node (Tree.leaf 89) (Tree.leaf 97)))) (Tree.node (Tree.node (Tree.node (Tree.leaf 101) (Tree.leaf 103)) (Tree.node (Tree.leaf 107) (Tree.leaf 109))) (Tree.node (Tree.node (Tree.leaf 113) (Tree.leaf 127)) (Tree.node (Tree.leaf 131) (Tree.leaf 137)))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 139) (Tree.leaf 149)) (Tree.node (Tree.leaf 151) (Tree.leaf 157))) (Tree.node (Tree.node (Tree.leaf 163) (Tree.leaf 167)) (Tree.node (Tree.leaf 173) (Tree.leaf 179)))) (Tree.node (Tree.node (Tree.node (Tree.leaf 181) (Tree.leaf 191)) (Tree.node (Tree.leaf 193) (Tree.leaf 197))) (Tree.node (Tree.node (Tree.leaf 199) (Tree.leaf 211)) (Tree.node (Tree.leaf 223) (Tree.leaf 227))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 229) (Tree.leaf 233)) (Tree.node (Tree.leaf 239) (Tree.leaf 241))) (Tree.node (Tree.node (Tree.leaf 251) (Tree.leaf 257)) (Tree.node (Tree.leaf 263) (Tree.leaf 269)))) (Tree.node (Tree.node (Tree.node (Tree.leaf 271) (Tree.leaf 277)) (Tree.node (Tree.leaf 281) (Tree.leaf 283))) (Tree.node (Tree.node (Tree.leaf 293) (Tree.leaf 307)) (Tree.node (Tree.leaf 311) (Tree.leaf 313))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 317) (Tree.leaf 331)) (Tree.node (Tree.leaf 337) (Tree.leaf 347))) (Tree.node (Tree.node (Tree.leaf 349) (Tree.leaf 353)) (Tree.node (Tree.leaf 359) (Tree.leaf 367)))) (Tree.node (Tree.node (Tree.node (Tree.leaf 373) (Tree.leaf 379)) (Tree.node (Tree.leaf 383) (Tree.leaf 389))) (Tree.node (Tree.node (Tree.leaf 397) (Tree.leaf 401)) (Tree.node (Tree.leaf 409) (Tree.leaf 419))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 421) (Tree.leaf 431)) (Tree.node (Tree.leaf 433) (Tree.leaf 439))) (Tree.node (Tree.node (Tree.leaf 443) (Tree.leaf 449)) (Tree.node (Tree.leaf 457) (Tree.leaf 461)))) (Tree.node (Tree.node (Tree.node (Tree.leaf 463) (Tree.leaf 467)) (Tree.node (Tree.leaf 479) (Tree.leaf 487))) (Tree.node (Tree.node (Tree.leaf 491) (Tree.leaf 499)) (Tree.node (Tree.leaf 503) (Tree.leaf 509)))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 521) (Tree.leaf 523)) (Tree.node (Tree.leaf 541) (Tree.leaf 547))) (Tree.node (Tree.node (Tree.leaf 557) (Tree.leaf 563)) (Tree.node (Tree.leaf 569) (Tree.leaf 571)))) (Tree.node (Tree.node (Tree.node (Tree.leaf 577) (Tree.leaf 587)) (Tree.node (Tree.leaf 593) (Tree.leaf 599))) (Tree.node (Tree.node (Tree.leaf 601) (Tree.leaf 607)) (Tree.node (Tree.leaf 613) (Tree.leaf 617))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 619) (Tree.leaf 631)) (Tree.node (Tree.leaf 641) (Tree.leaf 643))) (Tree.node (Tree.node (Tree.leaf 647) (Tree.leaf 653)) (Tree.node (Tree.leaf 659) (Tree.leaf 661)))) (Tree.node (Tree.node (Tree.node (Tree.leaf 673) (Tree.leaf 677)) (Tree.node (Tree.leaf 683) (Tree.leaf 691))) (Tree.node (Tree.node (Tree.leaf 701) (Tree.leaf 709)) (Tree.node (Tree.leaf 719) (Tree.node (Tree.leaf 727) (Tree.leaf 733))))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 739) (Tree.leaf 743)) (Tree.node (Tree.leaf 751) (Tree.leaf 757))) (Tree.node (Tree.node (Tree.leaf 761) (Tree.leaf 769)) (Tree.node (Tree.leaf 773) (Tree.leaf 787)))) (Tree.node (Tree.node (Tree.node (Tree.leaf 797) (Tree.leaf 809)) (Tree.node (Tree.leaf 811) (Tree.leaf 821))) (Tree.node (Tree.node (Tree.leaf 823) (Tree.leaf 827)) (Tree.node (Tree.leaf 829) (Tree.leaf 839))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 853) (Tree.leaf 857)) (Tree.node (Tree.leaf 859) (Tree.leaf 863))) (Tree.node (Tree.node (Tree.leaf 877) (Tree.leaf 881)) (Tree.node (Tree.leaf 883) (Tree.leaf 887)))) (Tree.node (Tree.node (Tree.node (Tree.leaf 907) (Tree.leaf 911)) (Tree.node (Tree.leaf 919) (Tree.leaf 929))) (Tree.node (Tree.node (Tree.leaf 937) (Tree.leaf 941)) (Tree.node (Tree.leaf 947) (Tree.leaf 953)))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 967) (Tree.leaf 971)) (Tree.node (Tree.leaf 977) (Tree.leaf 983))) (Tree.node (Tree.node (Tree.leaf 991) (Tree.leaf 997)) (Tree.node (Tree.leaf 1009) (Tree.leaf 1013)))) (Tree.node (Tree.node (Tree.node (Tree.leaf 1019) (Tree.leaf 1021)) (Tree.node (Tree.leaf 1031) (Tree.leaf 1033))) (Tree.node (Tree.node (Tree.leaf 1039) (Tree.leaf 1049)) (Tree.node (Tree.leaf 1051) (Tree.leaf 1061))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 1063) (Tree.leaf 1069)) (Tree.node (Tree.leaf 1087) (Tree.leaf 1091))) (Tree.node (Tree.node (Tree.leaf 1093) (Tree.leaf 1097)) (Tree.node (Tree.leaf 1103) (Tree.leaf 1109)))) (Tree.node (Tree.node (Tree.node (Tree.leaf 1117) (Tree.leaf 1123)) (Tree.node (Tree.leaf 1129) (Tree.leaf 1151))) (Tree.node (Tree.node (Tree.leaf 1153) (Tree.leaf 1163)) (Tree.node (Tree.leaf 1171) (Tree.node (Tree.leaf 1181) (Tree.leaf 1187)))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 1193) (Tree.leaf 1201)) (Tree.node (Tree.leaf 1213) (Tree.leaf 1217))) (Tree.node (Tree.node (Tree.leaf 1223) (Tree.leaf 1229)) (Tree.node (Tree.leaf 1231) (Tree.leaf 1237)))) (Tree.node (Tree.node (Tree.node (Tree.leaf 1249) (Tree.leaf 1259)) (Tree.node (Tree.leaf 1277) (Tree.leaf 1279))) (Tree.node (Tree.node (Tree.leaf 1283) (Tree.leaf 1289)) (Tree.node (Tree.leaf 1291) (Tree.leaf 1297))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 1301) (Tree.leaf 1303)) (Tree.node (Tree.leaf 1307) (Tree.leaf 1319))) (Tree.node (Tree.node (Tree.leaf 1321) (Tree.leaf 1327)) (Tree.node (Tree.leaf 1361) (Tree.leaf 1367)))) (Tree.node (Tree.node (Tree.node (Tree.leaf 1373) (Tree.leaf 1381)) (Tree.node (Tree.leaf 1399) (Tree.leaf 1409))) (Tree.node (Tree.node (Tree.leaf 1423) (Tree.leaf 1427)) (Tree.node (Tree.leaf 1429) (Tree.leaf 1433)))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 1439) (Tree.leaf 1447)) (Tree.node (Tree.leaf 1451) (Tree.leaf 1453))) (Tree.node (Tree.node (Tree.leaf 1459) (Tree.leaf 1471)) (Tree.node (Tree.leaf 1481) (Tree.leaf 1483)))) (Tree.node (Tree.node (Tree.node (Tree.leaf 1487) (Tree.leaf 1489)) (Tree.node (Tree.leaf 1493) (Tree.leaf 1499))) (Tree.node (Tree.node (Tree.leaf 1511) (Tree.leaf 1523)) (Tree.node (Tree.leaf 1531) (Tree.leaf 1543))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf 1549) (Tree.leaf 1553)) (Tree.node (Tree.leaf 1559) (Tree.leaf 1567))) (Tree.node (Tree.node (Tree.leaf 1571) (Tree.leaf 1579)) (Tree.node (Tree.leaf 1583) (Tree.leaf 1597)))) (Tree.node (Tree.node (Tree.node (Tree.leaf 1601) (Tree.leaf 1607)) (Tree.node (Tree.leaf 1609) (Tree.leaf 1613))) (Tree.node (Tree.node (Tree.leaf 1619) (Tree.leaf 1621)) (Tree.node (Tree.leaf 1627) (Tree.node (Tree.leaf 1637) (Tree.leaf 1657))))))))))
private def excTree : Tree (Nat × Nat) := (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf (5719921, 1365)) (Tree.leaf (5823409, 1362))) (Tree.node (Tree.leaf (6199099, 1398)) (Tree.leaf (6296371, 1416)))) (Tree.node (Tree.node (Tree.leaf (6777241, 1449)) (Tree.leaf (6868999, 1467))) (Tree.node (Tree.leaf (7026079, 1473)) (Tree.leaf (7077079, 1488))))) (Tree.node (Tree.node (Tree.node (Tree.leaf (7167469, 1482)) (Tree.leaf (7339249, 1500))) (Tree.node (Tree.leaf (7364569, 1512)) (Tree.leaf (7568059, 1512)))) (Tree.node (Tree.node (Tree.leaf (7643959, 1533)) (Tree.leaf (7823071, 1605))) (Tree.node (Tree.leaf (7982101, 1575)) (Tree.leaf (8010181, 1551)))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf (8113711, 1551)) (Tree.leaf (8405329, 1590))) (Tree.node (Tree.leaf (8413549, 1575)) (Tree.leaf (8701081, 1599)))) (Tree.node (Tree.node (Tree.leaf (8719831, 1605)) (Tree.leaf (8788861, 1650))) (Tree.node (Tree.leaf (9141421, 1635)) (Tree.leaf (9151279, 1638))))) (Tree.node (Tree.node (Tree.node (Tree.leaf (9400999, 1662)) (Tree.leaf (9525499, 1668))) (Tree.node (Tree.leaf (9568309, 1677)) (Tree.leaf (9751141, 1686)))) (Tree.node (Tree.node (Tree.leaf (9767671, 1731)) (Tree.leaf (9780499, 1770))) (Tree.node (Tree.leaf (9871471, 1695)) (Tree.node (Tree.leaf (9878191, 1689)) (Tree.leaf (9893209, 1698))))))))
private def compTree : Tree (Nat × Nat) := (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf (882319, 163)) (Tree.node (Tree.leaf (1512151, 163)) (Tree.leaf (2940991, 19)))) (Tree.node (Tree.leaf (3019249, 163)) (Tree.node (Tree.leaf (3285591, 3)) (Tree.leaf (3841579, 7))))) (Tree.node (Tree.node (Tree.leaf (4782079, 1493)) (Tree.node (Tree.leaf (4803451, 37)) (Tree.leaf (4807111, 83)))) (Tree.node (Tree.node (Tree.leaf (4824829, 103)) (Tree.leaf (4970359, 163))) (Tree.node (Tree.leaf (5334235, 5)) (Tree.leaf (5456749, 863)))))) (Tree.node (Tree.node (Tree.node (Tree.leaf (5473339, 239)) (Tree.node (Tree.leaf (5496019, 541)) (Tree.leaf (5533921, 19)))) (Tree.node (Tree.node (Tree.leaf (5550931, 1259)) (Tree.leaf (5588851, 29))) (Tree.node (Tree.leaf (5905159, 13)) (Tree.leaf (5913709, 29))))) (Tree.node (Tree.node (Tree.leaf (6257749, 137)) (Tree.node (Tree.leaf (6512221, 43)) (Tree.leaf (6537001, 31)))) (Tree.node (Tree.node (Tree.leaf (6560989, 29)) (Tree.leaf (6561919, 7))) (Tree.node (Tree.leaf (6574759, 31)) (Tree.leaf (6634741, 23))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf (6688291, 353)) (Tree.node (Tree.leaf (6695731, 7)) (Tree.leaf (6865639, 11)))) (Tree.node (Tree.leaf (6870109, 487)) (Tree.node (Tree.leaf (6932755, 5)) (Tree.leaf (6996031, 7))))) (Tree.node (Tree.node (Tree.leaf (6997831, 71)) (Tree.node (Tree.leaf (7066591, 7)) (Tree.leaf (7363591, 379)))) (Tree.node (Tree.node (Tree.leaf (7420501, 11)) (Tree.leaf (7491511, 2549))) (Tree.node (Tree.leaf (7525879, 2083)) (Tree.leaf (7526281, 7)))))) (Tree.node (Tree.node (Tree.node (Tree.leaf (7664419, 7)) (Tree.node (Tree.leaf (7768231, 263)) (Tree.leaf (7791289, 11)))) (Tree.node (Tree.node (Tree.leaf (7794931, 229)) (Tree.leaf (7893601, 79))) (Tree.node (Tree.leaf (7970911, 13)) (Tree.leaf (7978315, 5))))) (Tree.node (Tree.node (Tree.leaf (8075929, 97)) (Tree.node (Tree.leaf (8137321, 571)) (Tree.leaf (8138839, 53)))) (Tree.node (Tree.node (Tree.leaf (8141701, 23)) (Tree.leaf (8157811, 41))) (Tree.node (Tree.leaf (8207599, 37)) (Tree.leaf (8273269, 47)))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf (8315059, 269)) (Tree.node (Tree.leaf (8407501, 41)) (Tree.leaf (8456101, 73)))) (Tree.node (Tree.leaf (8471359, 13)) (Tree.node (Tree.leaf (8513569, 1669)) (Tree.leaf (8520499, 13))))) (Tree.node (Tree.node (Tree.leaf (8574307, 7)) (Tree.node (Tree.leaf (8575711, 23)) (Tree.leaf (8587219, 29)))) (Tree.node (Tree.node (Tree.leaf (8646031, 29)) (Tree.leaf (8656741, 79))) (Tree.node (Tree.leaf (8685139, 197)) (Tree.leaf (8688691, 11)))))) (Tree.node (Tree.node (Tree.node (Tree.leaf (8782471, 53)) (Tree.node (Tree.leaf (8801881, 11)) (Tree.leaf (8816131, 593)))) (Tree.node (Tree.node (Tree.leaf (8897281, 113)) (Tree.leaf (8925151, 269))) (Tree.node (Tree.leaf (8988121, 17)) (Tree.leaf (9142081, 13))))) (Tree.node (Tree.node (Tree.leaf (9142771, 11)) (Tree.node (Tree.leaf (9210289, 11)) (Tree.leaf (9218521, 13)))) (Tree.node (Tree.node (Tree.leaf (9238219, 227)) (Tree.leaf (9247039, 1031))) (Tree.node (Tree.leaf (9249619, 881)) (Tree.leaf (9255229, 587))))))) (Tree.node (Tree.node (Tree.node (Tree.node (Tree.leaf (9260791, 101)) (Tree.node (Tree.leaf (9286411, 23)) (Tree.leaf (9324379, 1559)))) (Tree.node (Tree.leaf (9345379, 1697)) (Tree.node (Tree.leaf (9429151, 701)) (Tree.leaf (9545929, 1237))))) (Tree.node (Tree.node (Tree.leaf (9551221, 859)) (Tree.node (Tree.leaf (9575479, 401)) (Tree.leaf (9646939, 17)))) (Tree.node (Tree.node (Tree.leaf (9661771, 7)) (Tree.leaf (9687379, 13))) (Tree.node (Tree.leaf (9696325, 5)) (Tree.leaf (9708169, 53)))))) (Tree.node (Tree.node (Tree.node (Tree.leaf (9713749, 17)) (Tree.node (Tree.leaf (9781489, 73)) (Tree.leaf (9815509, 11)))) (Tree.node (Tree.node (Tree.leaf (9816661, 151)) (Tree.leaf (9850309, 7))) (Tree.node (Tree.leaf (9865189, 43)) (Tree.leaf (9890461, 7))))) (Tree.node (Tree.node (Tree.leaf (9907489, 271)) (Tree.node (Tree.leaf (9937981, 29)) (Tree.leaf (9956101, 17)))) (Tree.node (Tree.node (Tree.leaf (9956629, 181)) (Tree.leaf (9974479, 23))) (Tree.node (Tree.leaf (9987541, 251)) (Tree.leaf (9989989, 1571)))))))))

private def chunkGroup0 : List Chunk := [(15000, 250000, 87, 712, 87, 363), (265000, 250000, 365, 795, 364, 506), (515000, 250000, 508, 870, 507, 617), (765000, 250000, 619, 939, 618, 711), (1015000, 250000, 713, 1003, 712, 794)]
private def chunkGroup1 : List Chunk := [(1265000, 250000, 796, 1064, 795, 869), (1515000, 250000, 871, 1121, 870, 938), (1765000, 250000, 940, 1175, 939, 1003), (2015000, 250000, 1004, 1227, 1004, 1063), (2265000, 250000, 1065, 1277, 1064, 1120)]
private def chunkGroup2 : List Chunk := [(2515000, 250000, 1122, 1325, 1121, 1175), (2765000, 250000, 1176, 1372, 1176, 1227), (3015000, 250000, 1228, 1416, 1228, 1277), (3265000, 250000, 1278, 1460, 1278, 1325), (3515000, 250000, 1326, 1502, 1326, 1371)]
private def chunkGroup3 : List Chunk := [(3765000, 250000, 1373, 1543, 1372, 1416), (4015000, 250000, 1417, 1583, 1417, 1459), (4265000, 250000, 1461, 1622, 1460, 1501), (4515000, 250000, 1503, 1660, 1502, 1543), (4765000, 235000, 1544, 1695, 1544, 1580)]

private def QHalf : Nat := 750000
private def qTop : Nat := 2 * QHalf - 1

/-- Necessary condition for an odd prime `3 ≤ r`: either `r` is one of the odd primes `≤ 41`,
or `r` is not divisible by any prime `≤ 41`. -/
private def maybeOddPrimeSmall (r : Nat) : Bool :=
  r == 3 || r == 5 || r == 7 || r == 11 || r == 13 || r == 17 || r == 19 ||
  r == 23 || r == 29 || r == 31 || r == 37 || r == 41 ||
  (3 ≤ r && r % 2 != 0 && r % 3 != 0 && r % 5 != 0 && r % 7 != 0 && r % 11 != 0 &&
   r % 13 != 0 && r % 17 != 0 && r % 19 != 0 && r % 23 != 0 && r % 29 != 0 &&
   r % 31 != 0 && r % 37 != 0 && r % 41 != 0)

private def primesQPred (r : Nat) : Bool :=
  !maybeOddPrimeSmall r || treeMemB r oddPrimesQTree

private def primesExcPred (r : Nat) : Bool :=
  !maybeOddPrimeSmall r || treeMemB r oddPrimesExcTree

private def excPred (pk : Nat × Nat) : Bool :=
  let q := 4 * pk.2 * pk.2 - pk.1
  pk.1 % 2 == 1 && pk.1 < 4 * pk.2 * pk.2 && 3 ≤ q && q < 1660 * 1660 &&
    q % 2 == 1 && treeAll (fun r => q % r != 0) oddPrimesExcTree

private def compPred (md : Nat × Nat) : Bool :=
  md.1 % 2 == 1 && 1 < md.2 && md.2 < md.1 && md.1 % md.2 == 0

private def revCompOne (r : Nat) : Nat :=
  let rem := qTop % r
  let b0 := if rem % 2 = 0 then rem / 2 else (rem + r) / 2
  let bLast := (qTop - r) / 2
  if b0 < bLast then
    let cnt := (bLast - 1 - b0) / r + 1
    (repMaskFast r cnt) <<< b0
  else 0

private def buildPRev : Nat :=
  let comp := treeOr revCompOne oddPrimesQTree
  let mask := (1 <<< (QHalf - 1)) - 1
  mask ^^^ (comp &&& mask)

private def covOne (pRev j0 W k : Nat) : Nat :=
  let s2 := 2 * k * k
  if s2 ≥ j0 + QHalf then
    let sh := s2 - (j0 + QHalf)
    if sh < W then pRev <<< sh else 0
  else
    let sh := (j0 + QHalf) - s2
    pRev >>> sh

private def covChunk (pRev j0 W kLo kHi : Nat) : Nat :=
  rangeOr (covOne pRev j0 W) 12 kLo (kHi - kLo + 1)

private def sqOne (j0 W u : Nat) : Nat :=
  let j := 2 * u * (u + 1)
  if j0 ≤ j && j < j0 + W then 1 <<< (j - j0) else 0

private def sqMask (j0 W uLo uHi : Nat) : Nat :=
  rangeOr (sqOne j0 W) 10 uLo (uHi - uLo + 1)

private def pairBit (j0 W : Nat) (pk : Nat × Nat) : Nat :=
  let j := (pk.1 - 1) / 2
  if j0 ≤ j && j < j0 + W then 1 <<< (j - j0) else 0

private def excMask (j0 W : Nat) : Nat :=
  treeOr (pairBit j0 W) excTree

private def compMask (j0 W : Nat) : Nat :=
  treeOr (pairBit j0 W) compTree

private def checkChunk (pRev : Nat) (c : Chunk) : Bool :=
  let (j0, W, kLo, kHi, uLo, uHi) := c
  let mask := (1 <<< W) - 1
  let cov := covChunk pRev j0 W kLo kHi
  let sq := sqMask j0 W uLo uHi
  let exc := excMask j0 W
  let cmp := compMask j0 W
  ((cov ||| sq ||| exc ||| cmp) &&& mask) == mask

-- ==================== Kernel verifications ====================

private theorem check_primes_Q :
    rangeAll primesQPred 12 0 1225 = true := by
  decide +kernel

private theorem check_primes_exc :
    rangeAll primesExcPred 12 0 1660 = true := by
  decide +kernel

private theorem check_exc :
    treeAll excPred excTree = true := by
  decide +kernel

private theorem check_comp :
    treeAll compPred compTree = true := by
  decide +kernel

private theorem check_group_0 :
    (let pRev := buildPRev; chunkGroup0.all (checkChunk pRev)) = true := by
  decide +kernel
private theorem check_group_1 :
    (let pRev := buildPRev; chunkGroup1.all (checkChunk pRev)) = true := by
  decide +kernel
private theorem check_group_2 :
    (let pRev := buildPRev; chunkGroup2.all (checkChunk pRev)) = true := by
  decide +kernel
private theorem check_group_3 :
    (let pRev := buildPRev; chunkGroup3.all (checkChunk pRev)) = true := by
  decide +kernel

-- ==================== Structural bitset lemmas ====================

private lemma testBit_mask_iff (n b : Nat) :
    ((1 <<< n) - 1).testBit b = decide (b < n) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

private lemma testBit_treeOr {α : Type} (f : α → Nat) (T : Tree α) (t : Nat) :
    (treeOr f T).testBit t = true → ∃ a, T.Mem a ∧ (f a).testBit t = true := by
  induction T with
  | nil => simp [treeOr]
  | leaf a =>
    intro h
    exact ⟨a, rfl, h⟩
  | node l r ihl ihr =>
    intro h
    simp only [treeOr, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hl | hr
    · obtain ⟨a, ha, hfa⟩ := ihl hl
      exact ⟨a, Or.inl ha, hfa⟩
    · obtain ⟨a, ha, hfa⟩ := ihr hr
      exact ⟨a, Or.inr ha, hfa⟩

private lemma testBit_treeOr_of_mem {α : Type} (f : α → Nat) (T : Tree α) (a : α) (t : Nat)
    (hmem : T.Mem a) (hf : (f a).testBit t = true) :
    (treeOr f T).testBit t = true := by
  induction T with
  | nil => exact False.elim hmem
  | leaf b =>
    cases hmem
    exact hf
  | node l r ihl ihr =>
    simp only [treeOr, Nat.testBit_or, Bool.or_eq_true]
    rcases hmem with hl | hr
    · exact Or.inl (ihl hl)
    · exact Or.inr (ihr hr)

private lemma treeMem_of_treeMemB (x : Nat) (T : Tree Nat) :
    treeMemB x T = true → T.Mem x := by
  induction T with
  | nil => simp [treeMemB]
  | leaf a =>
    intro h
    simp only [treeMemB, beq_iff_eq] at h
    exact h
  | node l r ihl ihr =>
    intro h
    simp only [treeMemB, Bool.or_eq_true] at h
    rcases h with hl | hr
    · exact Or.inl (ihl hl)
    · exact Or.inr (ihr hr)

private lemma treeAll_spec {α : Type} (p : α → Bool) (T : Tree α) (a : α)
    (hall : treeAll p T = true) (hmem : T.Mem a) : p a = true := by
  induction T with
  | nil => exact False.elim hmem
  | leaf b =>
    cases hmem
    exact hall
  | node l r ihl ihr =>
    simp only [treeAll, Bool.and_eq_true] at hall
    rcases hmem with hl | hr
    · exact ihl hall.1 hl
    · exact ihr hall.2 hr

private lemma testBit_rangeOr (f : Nat → Nat) (fuel lo len t : Nat) :
    (rangeOr f fuel lo len).testBit t = true → ∃ k, (f k).testBit t = true := by
  induction fuel generalizing lo len with
  | zero => simp [rangeOr]
  | succ fuel ih =>
    intro h
    unfold rangeOr at h
    split_ifs at h with h0 h1
    · simp at h
    · exact ⟨lo, h⟩
    · simp only [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with hl | hr
      · exact ih lo (len / 2) hl
      · exact ih (lo + len / 2) (len - len / 2) hr

private lemma rangeAll_spec (p : Nat → Bool) (fuel lo len x : Nat)
    (hpos : 1 ≤ fuel) (hfuel : len ≤ 2 ^ (fuel - 1)) (hall : rangeAll p fuel lo len = true)
    (hlo : lo ≤ x) (hhi : x < lo + len) : p x = true := by
  induction fuel generalizing lo len with
  | zero => omega
  | succ fuel ih =>
    unfold rangeAll at hall
    split_ifs at hall with h0 h1
    · omega
    · have : x = lo := by omega
      subst this
      exact hall
    · simp only [Bool.and_eq_true] at hall
      have hfuel' : len ≤ 2 ^ fuel := by simpa using hfuel
      have hfp : 1 ≤ fuel := by
        by_contra h
        have hf0 : fuel = 0 := by omega
        subst hf0
        simp at hfuel'
        omega
      have hpow : 2 ^ fuel = 2 * 2 ^ (fuel - 1) := by
        cases fuel with
        | zero => omega
        | succ k => simp [Nat.pow_succ, Nat.mul_comm]
      by_cases hx : x < lo + len / 2
      · exact ih lo (len / 2) hfp (by omega) hall.1 hlo hx
      · exact ih (lo + len / 2) (len - len / 2) hfp (by omega) hall.2 (by omega) (by omega)

private lemma maybeOddPrimeSmall_of_prime (r : Nat) (hrp : r.Prime) (hr3 : 3 ≤ r) :
    maybeOddPrimeSmall r = true := by
  have hd : ∀ d : Nat, 2 ≤ d → d < r → r % d ≠ 0 := by
    intro d hd2 hdl h0
    rcases hrp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h1 | hs <;> omega
  by_cases h41 : r ≤ 41
  · interval_cases r <;> first | decide | exact absurd hrp (by decide)
  · unfold maybeOddPrimeSmall
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
    right
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr3, hd 2 (by omega) (by omega)⟩, hd 3 (by omega) (by omega)⟩,
      hd 5 (by omega) (by omega)⟩, hd 7 (by omega) (by omega)⟩, hd 11 (by omega) (by omega)⟩,
      hd 13 (by omega) (by omega)⟩, hd 17 (by omega) (by omega)⟩, hd 19 (by omega) (by omega)⟩,
      hd 23 (by omega) (by omega)⟩, hd 29 (by omega) (by omega)⟩, hd 31 (by omega) (by omega)⟩,
      hd 37 (by omega) (by omega)⟩, hd 41 (by omega) (by omega)⟩

private lemma testBit_repMaskAux_complete (r : Nat) (fuel n m : Nat)
    (hfuel : n < 2 ^ fuel) (hm : m < n) :
    (repMaskAux r fuel n).testBit (m * r) = true := by
  induction fuel generalizing n m with
  | zero =>
    simp at hfuel
    omega
  | succ fuel ih =>
    unfold repMaskAux
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
    split_ifs with h0 h1 h2
    · omega
    · have hm0 : m = 0 := by omega
      subst hm0
      simp
    · simp only [Nat.testBit_or, Bool.or_eq_true]
      by_cases hmh : m < n / 2
      · exact Or.inl (ih (n / 2) m (by omega) hmh)
      · right
        rw [Nat.testBit_shiftLeft]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨Nat.mul_le_mul_right r (by omega), ?_⟩
        have hsub : m * r - n / 2 * r = (m - n / 2) * r := (Nat.sub_mul m (n / 2) r).symm
        rw [hsub]
        exact ih (n / 2) (m - n / 2) (by omega) (by omega)
    · simp only [Nat.testBit_or, Bool.or_eq_true]
      by_cases hm0 : m = 0
      · subst hm0
        left
        simp
      · right
        rw [Nat.testBit_shiftLeft]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨Nat.le_mul_of_pos_left r (by omega), ?_⟩
        have hsub1 : m * r - r = (m - 1) * r := by
          have : m * r - 1 * r = (m - 1) * r := (Nat.sub_mul m 1 r).symm
          simpa using this
        rw [hsub1]
        simp only [Nat.testBit_or, Bool.or_eq_true]
        by_cases hmh : m - 1 < n / 2
        · exact Or.inl (ih (n / 2) (m - 1) (by omega) hmh)
        · right
          rw [Nat.testBit_shiftLeft]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨Nat.mul_le_mul_right r (by omega), ?_⟩
          have hsub2 : (m - 1) * r - n / 2 * r = (m - 1 - n / 2) * r :=
            (Nat.sub_mul (m - 1) (n / 2) r).symm
          rw [hsub2]
          exact ih (n / 2) (m - 1 - n / 2) (by omega) (by omega)

-- ==================== Soundness of buildPRev ====================

private lemma revCompOne_complete (r b : Nat) (hr3 : 3 ≤ r) (hrodd : r % 2 = 1)
    (hb : b < QHalf - 1) (hdvd : r ∣ (qTop - 2 * b)) (hlt : r < qTop - 2 * b) :
    (revCompOne r).testBit b = true := by
  unfold revCompOne
  dsimp only
  set rem := qTop % r
  set b0 := if rem % 2 = 0 then rem / 2 else (rem + r) / 2
  set bLast := (qTop - r) / 2
  have h2b_le : 2 * b ≤ qTop := by unfold qTop QHalf at *; omega
  have hb_lt_last : b < bLast := by
    have hgap : r + 2 ≤ qTop - 2 * b := by unfold qTop QHalf at *; omega
    unfold bLast qTop QHalf at *
    omega
  have hb0_lt_r : b0 < r := by
    have hrem : rem < r := Nat.mod_lt _ (by omega)
    dsimp only [b0]
    split_ifs <;> omega
  have h2b0_mod : (2 * b0) % r = qTop % r := by
    dsimp only [b0, rem]
    split_ifs with hev
    · have : 2 * (qTop % r / 2) = qTop % r := by omega
      rw [this, Nat.mod_mod]
    · have : 2 * ((qTop % r + r) / 2) = qTop % r + r := by omega
      rw [this, Nat.add_mod_right, Nat.mod_mod]
  have h2b_mod : (2 * b) % r = qTop % r := by
    obtain ⟨u, hu⟩ := hdvd
    have hq : qTop = 2 * b + r * u := by omega
    rw [hq, Nat.add_mul_mod_self_left]
  have hb_mod : b % r = b0 := by
    have hcop : Nat.Coprime 2 r := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hrodd)
    have heq : 2 * b ≡ 2 * b0 [MOD r] := by
      change (2 * b) % r = (2 * b0) % r
      rw [h2b_mod, h2b0_mod]
    have hmod : b ≡ b0 [MOD r] := Nat.ModEq.cancel_left_of_coprime hcop.symm heq
    change b % r = b0 % r at hmod
    rw [hmod, Nat.mod_eq_of_lt hb0_lt_r]
  have hb0_le_b : b0 ≤ b := by
    have : b % r ≤ b := Nat.mod_le b r
    omega
  have hb0_lt_last : b0 < bLast := lt_of_le_of_lt hb0_le_b hb_lt_last
  rw [if_pos hb0_lt_last]
  rw [Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hb0_le_b, ?_⟩
  set m := (b - b0) / r
  have hbm : b - b0 = m * r := by
    have hd : (b - b0) % r = 0 := by
      have h1 : b = r * (b / r) + b0 := by
        have := Nat.div_add_mod b r
        omega
      have h2 : b - b0 = r * (b / r) := by omega
      rw [h2, Nat.mul_mod_right]
    have hdm := Nat.div_add_mod (b - b0) r
    rw [hd, add_zero, Nat.mul_comm] at hdm
    exact hdm.symm
  rw [hbm]
  set cnt := (bLast - 1 - b0) / r + 1
  have hcnt_lt : cnt < 2 ^ 25 := by
    have hbl : bLast ≤ QHalf := by unfold bLast qTop QHalf; omega
    have hdiv : (bLast - 1 - b0) / r ≤ bLast := Nat.le_trans (Nat.div_le_self _ _) (by omega)
    unfold cnt QHalf at *
    omega
  have hm_lt : m < cnt := by
    have : (b - b0) / r ≤ (bLast - 1 - b0) / r := Nat.div_le_div_right (by omega)
    omega
  exact testBit_repMaskAux_complete r 25 cnt m hcnt_lt hm_lt

private lemma buildPRev_sound (b : Nat) (hb : buildPRev.testBit b = true) :
    b < QHalf - 1 ∧ (qTop - 2 * b).Prime := by
  unfold buildPRev at hb
  dsimp only at hb
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_mask_iff] at hb
  have hbit_lt : decide (b < QHalf - 1) = true := by
    cases hd : decide (b < QHalf - 1)
    · simp [hd] at hb
    · rfl
  have hb_lt : b < QHalf - 1 := of_decide_eq_true hbit_lt
  have hcomp_f : (treeOr revCompOne oddPrimesQTree).testBit b = false := by
    rw [hbit_lt] at hb
    cases hc : (treeOr revCompOne oddPrimesQTree).testBit b
    · rfl
    · simp [hc] at hb
  refine ⟨hb_lt, ?_⟩
  set q := qTop - 2 * b
  have hq3 : 3 ≤ q := by unfold q qTop QHalf at *; omega
  have hqodd : q % 2 = 1 := by unfold q qTop QHalf at *; omega
  by_contra hnp
  set r := q.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrdvd : r ∣ q := Nat.minFac_dvd q
  have hrsq : r * r ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hr_ne2 : r ≠ 2 := by
    intro h2
    rw [h2] at hrdvd
    omega
  have hr3 : 3 ≤ r := by
    have := hrp.two_le
    omega
  have hrodd : r % 2 = 1 := by
    rcases hrp.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hr_ne2
    · exact hodd
  have hr_lt_1225 : r < 1225 := by
    have : r * r ≤ 1499999 := le_trans hrsq (by unfold q qTop QHalf; omega)
    nlinarith
  have hrmemB : treeMemB r oddPrimesQTree = true := by
    have hall := rangeAll_spec primesQPred 12 0 1225 r (by decide) (by decide) check_primes_Q (by omega) (by omega)
    unfold primesQPred at hall
    have hms := maybeOddPrimeSmall_of_prime r hrp hr3
    simp [hms] at hall
    exact hall
  have hrmem : oddPrimesQTree.Mem r := treeMem_of_treeMemB r oddPrimesQTree hrmemB
  have hrlt : r < q := by nlinarith
  have hrev_t : (revCompOne r).testBit b = true :=
    revCompOne_complete r b hr3 hrodd hb_lt hrdvd hrlt
  have hcomp_t : (treeOr revCompOne oddPrimesQTree).testBit b = true :=
    testBit_treeOr_of_mem revCompOne oddPrimesQTree r b hrmem hrev_t
  rw [hcomp_f] at hcomp_t
  exact Bool.false_ne_true hcomp_t

-- ==================== Soundness of covChunk, sqMask, excMask, compMask ====================

private lemma pairBit_spec (j0 W t : Nat) (pk : Nat × Nat)
    (h : (pairBit j0 W pk).testBit t = true) :
    (pk.1 - 1) / 2 = j0 + t := by
  unfold pairBit at h
  dsimp only at h
  split_ifs at h with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h
    omega
  · simp at h

private lemma sqMask_not_prime (j0 W uLo uHi t : Nat) (hj0 : 15000 ≤ j0)
    (ht : (sqMask j0 W uLo uHi).testBit t = true) :
    ¬ (2 * (j0 + t) + 1).Prime := by
  obtain ⟨u, hu⟩ := testBit_rangeOr (sqOne j0 W) 10 uLo (uHi - uLo + 1) t ht
  unfold sqOne at hu
  dsimp only at hu
  split_ifs at hu with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hu
    have heq : 2 * (j0 + t) + 1 = (2 * u + 1) * (2 * u + 1) := by
      have : j0 + t = 2 * u * (u + 1) := by omega
      nlinarith
    intro hp
    have hdvd : (2 * u + 1) ∣ (2 * (j0 + t) + 1) := ⟨2 * u + 1, heq⟩
    rcases hp.eq_one_or_self_of_dvd (2 * u + 1) hdvd with h1 | hself
    · have : u = 0 := by omega
      rw [this] at heq
      omega
    · nlinarith
  · simp at hu

private lemma compMask_not_prime (j0 W t : Nat)
    (ht : (compMask j0 W).testBit t = true) :
    ¬ (2 * (j0 + t) + 1).Prime := by
  obtain ⟨md, hmem, hbit⟩ := testBit_treeOr (pairBit j0 W) compTree t ht
  have heq := pairBit_spec j0 W t md hbit
  have hok := treeAll_spec compPred compTree md check_comp hmem
  unfold compPred at hok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hodd, hd1⟩, hdlt⟩, hdvd0⟩ := hok
  have hm_eq : md.1 = 2 * (j0 + t) + 1 := by omega
  have hdvd : md.2 ∣ (2 * (j0 + t) + 1) := by
    rw [← hm_eq]
    exact Nat.dvd_of_mod_eq_zero hdvd0
  intro hp
  rcases hp.eq_one_or_self_of_dvd md.2 hdvd with h1 | hself <;> omega

private lemma prime_of_exc_trial (q : Nat) (hq3 : 3 ≤ q) (hqlt : q < 1660 * 1660)
    (hqodd : q % 2 = 1) (htrial : treeAll (fun r => q % r != 0) oddPrimesExcTree = true) :
    q.Prime := by
  by_contra hnp
  set r := q.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrdvd : r ∣ q := Nat.minFac_dvd q
  have hrsq : r * r ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hr_ne2 : r ≠ 2 := by
    intro h2
    rw [h2] at hrdvd
    omega
  have hr3 : 3 ≤ r := by
    have := hrp.two_le
    omega
  have hr_lt : r < 1660 := by nlinarith
  have hrmemB : treeMemB r oddPrimesExcTree = true := by
    have hall := rangeAll_spec primesExcPred 12 0 1660 r (by decide) (by decide) check_primes_exc (by omega) (by omega)
    unfold primesExcPred at hall
    have hms := maybeOddPrimeSmall_of_prime r hrp hr3
    simp [hms] at hall
    exact hall
  have hrmem : oddPrimesExcTree.Mem r := treeMem_of_treeMemB r oddPrimesExcTree hrmemB
  have hndvd := treeAll_spec (fun x => q % x != 0) oddPrimesExcTree r htrial hrmem
  simp only [bne_iff_ne] at hndvd
  exact hndvd (Nat.mod_eq_zero_of_dvd hrdvd)

private lemma excMask_spec (j0 W t : Nat) (ht : (excMask j0 W).testBit t = true) :
    ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ ((2 * (j0 + t) + 1 : ℕ) : ℤ) = n ^ 2 - q := by
  obtain ⟨pk, hmem, hbit⟩ := testBit_treeOr (pairBit j0 W) excTree t ht
  have heq := pairBit_spec j0 W t pk hbit
  have hok := treeAll_spec excPred excTree pk check_exc hmem
  unfold excPred at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hodd, hlt⟩, hq3⟩, hqlt⟩, hqodd⟩, htrial⟩ := hok
  have hqp : (4 * pk.2 * pk.2 - pk.1).Prime :=
    prime_of_exc_trial _ hq3 hqlt hqodd htrial
  have hp_eq : pk.1 = 2 * (j0 + t) + 1 := by omega
  refine ⟨(2 * pk.2 : ℕ), 4 * pk.2 * pk.2 - pk.1, hqp, ?_⟩
  have hnat : (2 * (j0 + t) + 1) + (4 * pk.2 * pk.2 - pk.1) = (2 * pk.2) ^ 2 := by
    have : (2 * pk.2) ^ 2 = 4 * pk.2 * pk.2 := by ring
    omega
  have hz : ((2 * (j0 + t) + 1 : ℕ) : ℤ) + ((4 * pk.2 * pk.2 - pk.1 : ℕ) : ℤ) =
      ((2 * pk.2 : ℕ) : ℤ) ^ 2 := by
    exact_mod_cast hnat
  linarith

private lemma covChunk_spec (j0 W kLo kHi t : Nat)
    (ht : (covChunk buildPRev j0 W kLo kHi).testBit t = true) :
    ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ ((2 * (j0 + t) + 1 : ℕ) : ℤ) = n ^ 2 - q := by
  obtain ⟨k, hk⟩ := testBit_rangeOr (covOne buildPRev j0 W) 12 kLo (kHi - kLo + 1) t ht
  unfold covOne at hk
  dsimp only at hk
  have hb_ex : ∃ b : Nat, buildPRev.testBit b = true ∧ (j0 + t) + QHalf = 2 * k * k + b := by
    split_ifs at hk with hge hsh
    · rw [Nat.testBit_shiftLeft] at hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      exact ⟨t - (2 * k * k - (j0 + QHalf)), hk.2, by omega⟩
    · simp at hk
    · rw [Nat.testBit_shiftRight] at hk
      exact ⟨(j0 + QHalf - 2 * k * k) + t, hk, by omega⟩
  obtain ⟨b, hbrev, hjeq⟩ := hb_ex
  obtain ⟨hb_lt, hq_prime⟩ := buildPRev_sound b hbrev
  refine ⟨(2 * k : ℕ), qTop - 2 * b, hq_prime, ?_⟩
  have hnat : (2 * (j0 + t) + 1) + (qTop - 2 * b) = (2 * k) ^ 2 := by
    have hsq : (2 * k) ^ 2 = 2 * (2 * k * k) := by ring
    unfold qTop QHalf at *
    omega
  have hz : ((2 * (j0 + t) + 1 : ℕ) : ℤ) + ((qTop - 2 * b : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) ^ 2 := by
    exact_mod_cast hnat
  linarith

private lemma checkChunk_spec (c : Chunk) (j : Nat)
    (hj0 : 15000 ≤ c.1) (hlo : c.1 ≤ j) (hhi : j < c.1 + c.2.1)
    (hchk : checkChunk buildPRev c = true)
    (hp : (2 * j + 1).Prime) :
    ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ ((2 * j + 1 : ℕ) : ℤ) = n ^ 2 - q := by
  rcases c with ⟨j0, W, kLo, kHi, uLo, uHi⟩
  dsimp only at hj0 hlo hhi
  unfold checkChunk at hchk
  simp only [beq_iff_eq] at hchk
  set t := j - j0
  have hjt : j0 + t = j := by omega
  have htW : t < W := by omega
  have hbit : (((covChunk buildPRev j0 W kLo kHi ||| sqMask j0 W uLo uHi |||
      excMask j0 W ||| compMask j0 W) &&& ((1 <<< W) - 1)).testBit t) = true := by
    rw [hchk, testBit_mask_iff]
    exact decide_eq_true htW
  simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at hbit
  rcases hbit.1 with ((hcov | hsq) | hexc) | hcmp
  · rw [← hjt]
    exact covChunk_spec j0 W kLo kHi t hcov
  · rw [← hjt] at hp
    exact False.elim (sqMask_not_prime j0 W uLo uHi t hj0 hsq hp)
  · rw [← hjt]
    exact excMask_spec j0 W t hexc
  · rw [← hjt] at hp
    exact False.elim (compMask_not_prime j0 W t hcmp hp)

private lemma exists_checked_chunk (j : Nat) (hlo : 15000 ≤ j) (hhi : j < 5000000) :
    ∃ c : Chunk, 15000 ≤ c.1 ∧ c.1 ≤ j ∧ j < c.1 + c.2.1 ∧ checkChunk buildPRev c = true := by
  by_cases hg0 : j < 1265000
  · have hmem : ∃ c ∈ chunkGroup0, 15000 ≤ c.1 ∧ c.1 ≤ j ∧ j < c.1 + c.2.1 := by
      unfold chunkGroup0
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases h1 : j < 265000
      · exact ⟨_, Or.inl rfl, by omega, by omega, by omega⟩
      by_cases h2 : j < 515000
      · exact ⟨_, Or.inr (Or.inl rfl), by omega, by omega, by omega⟩
      by_cases h3 : j < 765000
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by omega, by omega, by omega⟩
      by_cases h4 : j < 1015000
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by omega, by omega, by omega⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by omega, by omega, by omega⟩
    obtain ⟨c, hc, h1, h2, h3⟩ := hmem
    exact ⟨c, h1, h2, h3, List.all_eq_true.mp check_group_0 c hc⟩
  by_cases hg1 : j < 2515000
  · have hmem : ∃ c ∈ chunkGroup1, 15000 ≤ c.1 ∧ c.1 ≤ j ∧ j < c.1 + c.2.1 := by
      unfold chunkGroup1
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases h1 : j < 1515000
      · exact ⟨_, Or.inl rfl, by omega, by omega, by omega⟩
      by_cases h2 : j < 1765000
      · exact ⟨_, Or.inr (Or.inl rfl), by omega, by omega, by omega⟩
      by_cases h3 : j < 2015000
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by omega, by omega, by omega⟩
      by_cases h4 : j < 2265000
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by omega, by omega, by omega⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by omega, by omega, by omega⟩
    obtain ⟨c, hc, h1, h2, h3⟩ := hmem
    exact ⟨c, h1, h2, h3, List.all_eq_true.mp check_group_1 c hc⟩
  by_cases hg2 : j < 3765000
  · have hmem : ∃ c ∈ chunkGroup2, 15000 ≤ c.1 ∧ c.1 ≤ j ∧ j < c.1 + c.2.1 := by
      unfold chunkGroup2
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases h1 : j < 2765000
      · exact ⟨_, Or.inl rfl, by omega, by omega, by omega⟩
      by_cases h2 : j < 3015000
      · exact ⟨_, Or.inr (Or.inl rfl), by omega, by omega, by omega⟩
      by_cases h3 : j < 3265000
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by omega, by omega, by omega⟩
      by_cases h4 : j < 3515000
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by omega, by omega, by omega⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by omega, by omega, by omega⟩
    obtain ⟨c, hc, h1, h2, h3⟩ := hmem
    exact ⟨c, h1, h2, h3, List.all_eq_true.mp check_group_2 c hc⟩
  · have hmem : ∃ c ∈ chunkGroup3, 15000 ≤ c.1 ∧ c.1 ≤ j ∧ j < c.1 + c.2.1 := by
      unfold chunkGroup3
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases h1 : j < 4015000
      · exact ⟨_, Or.inl rfl, by omega, by omega, by omega⟩
      by_cases h2 : j < 4265000
      · exact ⟨_, Or.inr (Or.inl rfl), by omega, by omega, by omega⟩
      by_cases h3 : j < 4515000
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by omega, by omega, by omega⟩
      by_cases h4 : j < 4765000
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by omega, by omega, by omega⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by omega, by omega, by omega⟩
    obtain ⟨c, hc, h1, h2, h3⟩ := hmem
    exact ⟨c, h1, h2, h3, List.all_eq_true.mp check_group_3 c hc⟩

end OMA.P_mse_5008052_R1_H2_R2_H1

theorem OMA.solution : OMA.R_mse_5008052_R1_H2_R2.H1 := by
  intro p hp hlo hhi
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  set j := (p - 1) / 2
  have hp_eq : p = 2 * j + 1 := by omega
  obtain ⟨c, hj0, hle, hlt, hchk⟩ :=
    OMA.P_mse_5008052_R1_H2_R2_H1.exists_checked_chunk j (by omega) (by omega)
  rw [hp_eq] at hp ⊢
  exact OMA.P_mse_5008052_R1_H2_R2_H1.checkChunk_spec c j hj0 hle hlt hchk hp
