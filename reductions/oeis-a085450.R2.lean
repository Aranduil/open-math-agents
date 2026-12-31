import OMAStatements.S_oeis_a085450

/-! Periodic witnesses for power sums of the first primes. The period method and several initial witnesses are recorded in the OEIS A085450 entry by Paul W. Dyson. The two residual problems concern the uncovered odd and even exponents. -/
namespace OMA.R_oeis_a085450_R2

open OMA.S_oeis_a085450 Finset

private def primeSet (b : ℕ) := (range b).filter Nat.Prime

theorem prime_sum {m b : ℕ} {A : Type*} [AddCommMonoid A] (hc : Nat.count Nat.Prime b = m) (f : ℕ → A) :
    ∑ k ∈ Icc 1 m, f (pr k) = ∑ q ∈ primeSet b, f q := by
  classical
  apply Finset.sum_bij' (fun k _ => pr k) (fun q _ => Nat.count Nat.Prime q + 1)
  · intro k hk
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hk
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (Nat.nth_lt_of_lt_count (by omega)),Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩
  · intro q hq
    obtain ⟨sm,qp⟩ := mem_filter.mp hq
    have low := (Nat.count_lt_count_succ_iff.mpr qp).trans_le
      (Nat.count_monotone Nat.Prime (Nat.succ_le_iff.mpr (mem_range.mp sm)))
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro k hk
    have low := (mem_Icc.mp hk).1
    simpa [pr, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] using (show k-1+1=k by omega)
  · intro q hq
    simpa [pr] using Nat.nth_count (mem_filter.mp hq).2
  · intro _ _; rfl

theorem pow_step {A : Type*} [Monoid A] {x : A} {s d : ℕ}
    (step : x^(s+d)=x^s) (r t : ℕ) : x^(s+r+t*d)=x^(s+r) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul]
    calc
      _ = x^(s+r+t*d)*x^d := by rw [← pow_add]; congr 1; omega
      _ = x^(s+d)*x^r := by rw [ih]; rw [← pow_add,← pow_add]; congr 1; omega
      _ = _ := by rw [step,← pow_add]

private def zeroAt (m b r : ℕ) : Prop := ∑ q ∈ primeSet b, (q:ZMod m)^r = 0

theorem period_witness {m b n s d : ℕ} (hc : Nat.count Nat.Prime b = m)
    (period : ∀ q ∈ primeSet b, (q:ZMod m)^(s+d)=(q:ZMod m)^s)
    (low : s ≤ n) (base : zeroAt m b (s+(n-s)%d)) : m ∣ ∑ k ∈ Icc 1 m, pr k^n := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [prime_sum hc (fun q => (q:ZMod m)^n)]
  apply Eq.trans _ base
  apply sum_congr rfl
  intro q hq
  have parts : s+(n-s)%d+(n-s)/d*d = n := by have := Nat.mod_add_div (n-s) d; rw [Nat.mul_comm] at this; omega
  have e := pow_step (period q hq) ((n-s)%d) ((n-s)/d)
  rw [parts] at e
  exact e



open Finset OMA.S_oeis_a085450

private def primeBlock (b k : ℕ) : List ℕ := (List.range' b k).filter fun q => decide q.Prime

theorem primeBlock_append (a b : ℕ) : primeBlock 0 (a+b) = primeBlock 0 a ++ primeBlock a b := by
  simpa only [primeBlock,← List.filter_append] using
    congrArg (List.filter fun q : ℕ => decide q.Prime) (by simpa using (List.range'_append_1 (s:=0) (m:=a) (n:=b)).symm)

theorem primeBlock_set (b : ℕ) : (primeBlock 0 b).toFinset = primeSet b := by
  ext q; simp [primeBlock,primeSet,← List.range_eq_range']

theorem primeBlock_nodup (b : ℕ) : (primeBlock 0 b).Nodup := by
  simpa [primeBlock,← List.range_eq_range'] using
    (List.nodup_range (n:=b)).filter (fun q => decide q.Prime)

private def natSum (xs : List ℕ) (m e : ℕ) : ℕ := (xs.map (fun q => q^e%m)).sum

theorem natSum_cast (xs : List ℕ) (m e : ℕ) :
    (natSum xs m e : ZMod m) = (xs.map (fun q : ℕ => (q:ZMod m)^e)).sum := by
  induction xs with
  | nil => simp [natSum]
  | cons q xs ih =>
    simp only [natSum,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    rw [ih]; simp

theorem certifyList {m b n s d : ℕ} {xs rs : List ℕ}
    (repr : primeBlock 0 b = xs) (len : xs.length = m)
    (period : xs.all (fun q => decide (q^(s+d)%m = q^s%m)) = true)
    (zeros : rs.all (fun r => decide (natSum xs m (s+r)%m=0)) = true)
    (lo : s≤n) (hit : (n-s)%d ∈ rs) : m ∣ ∑ k ∈ Icc 1 m, pr k^n := by
  have nd := repr ▸ primeBlock_nodup b
  have spec : xs.toFinset = primeSet b := repr ▸ primeBlock_set b
  refine period_witness (b:=b) (s:=s) (d:=d) ?_ ?_ lo ?_
  · rw [Nat.count_eq_card_filter_range, ← len]
    change (primeSet b).card = _
    rw [← spec,List.toFinset_card_of_nodup nd]
  · intro q hq
    have mem : q ∈ xs := by simpa [←spec] using hq
    have md : Nat.ModEq m (q^(s+d)) (q^s) := of_decide_eq_true (List.all_eq_true.mp period q mem)
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff ..).mpr md
  · have md := of_decide_eq_true (List.all_eq_true.mp zeros _ hit)
    unfold zeroAt
    rw [←spec,List.sum_toFinset _ nd,←natSum_cast xs m (s+(n-s)%d)]
    exact (ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_of_mod_eq_zero md)
private def trialPrime (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range' 2 (Nat.sqrt q - 1)).all (fun d => q % d != 0)

theorem trialPrime_spec (q : ℕ) : trialPrime q = true ↔ q.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne]
  apply and_congr_right
  intro hq
  constructor
  · intro h d hd hu dvd
    apply h d _ (Nat.mod_eq_zero_of_dvd dvd)
    simp only [List.mem_range'_1]
    omega
  · intro h d hd hz
    simp only [List.mem_range'_1] at hd
    exact h d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hz)

theorem trialBlock_eq (b k : ℕ) :
    primeBlock b k = (List.range' b k).filter trialPrime := by
  unfold primeBlock
  congr 1
  funext q
  exact Bool.eq_iff_iff.mpr (by simp [trialPrime_spec])

private def pre0 : List ℕ := []
private theorem ok0 : primeBlock 0 0 = pre0 := rfl
private def block68 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]
private def pre68 := pre0 ++ block68
private theorem ok68 : primeBlock 0 68=pre68 := by
  have eq : primeBlock 0 68=block68 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 0 68).trans (congrArg₂ List.append ok0 eq)
private def block80 : List ℕ := [71, 73, 79]
private def pre80 := pre68 ++ block80
private theorem ok80 : primeBlock 0 80=pre80 := by
  have eq : primeBlock 68 12=block80 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 68 12).trans (congrArg₂ List.append ok68 eq)
private def block84 : List ℕ := [83]
private def pre84 := pre80 ++ block84
private theorem ok84 : primeBlock 0 84=pre84 := by
  have eq : primeBlock 80 4=block84 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 80 4).trans (congrArg₂ List.append ok80 eq)
private def block98 : List ℕ := [89, 97]
private def pre98 := pre84 ++ block98
private theorem ok98 : primeBlock 0 98=pre98 := by
  have eq : primeBlock 84 14=block98 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 84 14).trans (congrArg₂ List.append ok84 eq)
private def block158 : List ℕ := [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]
private def pre158 := pre98 ++ block158
private theorem ok158 : primeBlock 0 158=pre158 := by
  have eq : primeBlock 98 60=block158 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 98 60).trans (congrArg₂ List.append ok98 eq)
private def block160 : List ℕ := []
private def pre160 := pre158 ++ block160
private theorem ok160 : primeBlock 0 160=pre160 := by
  have eq : primeBlock 158 2=block160 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 158 2).trans (congrArg₂ List.append ok158 eq)
private def block180 : List ℕ := [163, 167, 173, 179]
private def pre180 := pre160 ++ block180
private theorem ok180 : primeBlock 0 180=pre180 := by
  have eq : primeBlock 160 20=block180 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 160 20).trans (congrArg₂ List.append ok160 eq)
private def block192 : List ℕ := [181, 191]
private def pre192 := pre180 ++ block192
private theorem ok192 : primeBlock 0 192=pre192 := by
  have eq : primeBlock 180 12=block192 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 180 12).trans (congrArg₂ List.append ok180 eq)
private def block240 : List ℕ := [193, 197, 199, 211, 223, 227, 229, 233, 239]
private def pre240 := pre192 ++ block240
private theorem ok240 : primeBlock 0 240=pre240 := by
  have eq : primeBlock 192 48=block240 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 192 48).trans (congrArg₂ List.append ok192 eq)
private def block284 : List ℕ := [241, 251, 257, 263, 269, 271, 277, 281, 283]
private def pre284 := pre240 ++ block284
private theorem ok284 : primeBlock 0 284=pre284 := by
  have eq : primeBlock 240 44=block284 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 240 44).trans (congrArg₂ List.append ok240 eq)
private def block320 : List ℕ := [293, 307, 311, 313, 317]
private def pre320 := pre284 ++ block320
private theorem ok320 : primeBlock 0 320=pre320 := by
  have eq : primeBlock 284 36=block320 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 284 36).trans (congrArg₂ List.append ok284 eq)
private def block400 : List ℕ := [331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397]
private def pre400 := pre320 ++ block400
private theorem ok400 : primeBlock 0 400=pre400 := by
  have eq : primeBlock 320 80=block400 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 320 80).trans (congrArg₂ List.append ok320 eq)
private def block462 : List ℕ := [401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461]
private def pre462 := pre400 ++ block462
private theorem ok462 : primeBlock 0 462=pre462 := by
  have eq : primeBlock 400 62=block462 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 400 62).trans (congrArg₂ List.append ok400 eq)
private def block480 : List ℕ := [463, 467, 479]
private def pre480 := pre462 ++ block480
private theorem ok480 : primeBlock 0 480=pre480 := by
  have eq : primeBlock 462 18=block480 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 462 18).trans (congrArg₂ List.append ok462 eq)
private def block560 : List ℕ := [487, 491, 499, 503, 509, 521, 523, 541, 547, 557]
private def pre560 := pre480 ++ block560
private theorem ok560 : primeBlock 0 560=pre560 := by
  have eq : primeBlock 480 80=block560 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 480 80).trans (congrArg₂ List.append ok480 eq)
private def block618 : List ℕ := [563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617]
private def pre618 := pre560 ++ block618
private theorem ok618 : primeBlock 0 618=pre618 := by
  have eq : primeBlock 560 58=block618 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 560 58).trans (congrArg₂ List.append ok560 eq)
private def block640 : List ℕ := [619, 631]
private def pre640 := pre618 ++ block640
private theorem ok640 : primeBlock 0 640=pre640 := by
  have eq : primeBlock 618 22=block640 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 618 22).trans (congrArg₂ List.append ok618 eq)
private def block720 : List ℕ := [641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]
private def pre720 := pre640 ++ block720
private theorem ok720 : primeBlock 0 720=pre720 := by
  have eq : primeBlock 640 80=block720 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 640 80).trans (congrArg₂ List.append ok640 eq)
private def block800 : List ℕ := [727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797]
private def pre800 := pre720 ++ block800
private theorem ok800 : primeBlock 0 800=pre800 := by
  have eq : primeBlock 720 80=block800 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 720 80).trans (congrArg₂ List.append ok720 eq)
private def block880 : List ℕ := [809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877]
private def pre880 := pre800 ++ block880
private theorem ok880 : primeBlock 0 880=pre880 := by
  have eq : primeBlock 800 80=block880 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 800 80).trans (congrArg₂ List.append ok800 eq)
private def block908 : List ℕ := [881, 883, 887, 907]
private def pre908 := pre880 ++ block908
private theorem ok908 : primeBlock 0 908=pre908 := by
  have eq : primeBlock 880 28=block908 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 880 28).trans (congrArg₂ List.append ok880 eq)
private def block948 : List ℕ := [911, 919, 929, 937, 941, 947]
private def pre948 := pre908 ++ block948
private theorem ok948 : primeBlock 0 948=pre948 := by
  have eq : primeBlock 908 40=block948 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 908 40).trans (congrArg₂ List.append ok908 eq)
private def block960 : List ℕ := [953]
private def pre960 := pre948 ++ block960
private theorem ok960 : primeBlock 0 960=pre960 := by
  have eq : primeBlock 948 12=block960 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 948 12).trans (congrArg₂ List.append ok948 eq)
private def block1040 : List ℕ := [967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039]
private def pre1040 := pre960 ++ block1040
private theorem ok1040 : primeBlock 0 1040=pre1040 := by
  have eq : primeBlock 960 80=block1040 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 960 80).trans (congrArg₂ List.append ok960 eq)
private def block1120 : List ℕ := [1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117]
private def pre1120 := pre1040 ++ block1120
private theorem ok1120 : primeBlock 0 1120=pre1120 := by
  have eq : primeBlock 1040 80=block1120 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 1040 80).trans (congrArg₂ List.append ok1040 eq)
private def block1200 : List ℕ := [1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193]
private def pre1200 := pre1120 ++ block1200
private theorem ok1200 : primeBlock 0 1200=pre1200 := by
  have eq : primeBlock 1120 80=block1200 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 1120 80).trans (congrArg₂ List.append ok1120 eq)
private def block1280 : List ℕ := [1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279]
private def pre1280 := pre1200 ++ block1280
private theorem ok1280 : primeBlock 0 1280=pre1280 := by
  have eq : primeBlock 1200 80=block1280 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 1200 80).trans (congrArg₂ List.append ok1200 eq)
private def block1360 : List ℕ := [1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327]
private def pre1360 := pre1280 ++ block1360
private theorem ok1360 : primeBlock 0 1360=pre1360 := by
  have eq : primeBlock 1280 80=block1360 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 1280 80).trans (congrArg₂ List.append ok1280 eq)
private def block1440 : List ℕ := [1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439]
private def pre1440 := pre1360 ++ block1440
private theorem ok1440 : primeBlock 0 1440=pre1440 := by
  have eq : primeBlock 1360 80=block1440 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 1360 80).trans (congrArg₂ List.append ok1360 eq)
private def block1520 : List ℕ := [1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511]
private def pre1520 := pre1440 ++ block1520
private theorem ok1520 : primeBlock 0 1520=pre1520 := by
  have eq : primeBlock 1440 80=block1520 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 1440 80).trans (congrArg₂ List.append ok1440 eq)
private def block1600 : List ℕ := [1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597]
private def pre1600 := pre1520 ++ block1600
private theorem ok1600 : primeBlock 0 1600=pre1600 := by
  have eq : primeBlock 1520 80=block1600 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 1520 80).trans (congrArg₂ List.append ok1520 eq)
private def block1608 : List ℕ := [1601, 1607]
private def pre1608 := pre1600 ++ block1608
private theorem ok1608 : primeBlock 0 1608=pre1608 := by
  have eq : primeBlock 1600 8=block1608 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 1600 8).trans (congrArg₂ List.append ok1600 eq)
private def block1680 : List ℕ := [1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669]
private def pre1680 := pre1608 ++ block1680
private theorem ok1680 : primeBlock 0 1680=pre1680 := by
  have eq : primeBlock 1608 72=block1680 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 1608 72).trans (congrArg₂ List.append ok1608 eq)
private def block1760 : List ℕ := [1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759]
private def pre1760 := pre1680 ++ block1760
private theorem ok1760 : primeBlock 0 1760=pre1760 := by
  have eq : primeBlock 1680 80=block1760 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 1680 80).trans (congrArg₂ List.append ok1680 eq)
private def block1840 : List ℕ := [1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831]
private def pre1840 := pre1760 ++ block1840
private theorem ok1840 : primeBlock 0 1840=pre1840 := by
  have eq : primeBlock 1760 80=block1840 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 1760 80).trans (congrArg₂ List.append ok1760 eq)
private def block1920 : List ℕ := [1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913]
private def pre1920 := pre1840 ++ block1920
private theorem ok1920 : primeBlock 0 1920=pre1920 := by
  have eq : primeBlock 1840 80=block1920 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 1840 80).trans (congrArg₂ List.append ok1840 eq)
private def block1952 : List ℕ := [1931, 1933, 1949, 1951]
private def pre1952 := pre1920 ++ block1952
private theorem ok1952 : primeBlock 0 1952=pre1952 := by
  have eq : primeBlock 1920 32=block1952 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 1920 32).trans (congrArg₂ List.append ok1920 eq)
private def block1980 : List ℕ := [1973, 1979]
private def pre1980 := pre1952 ++ block1980
private theorem ok1980 : primeBlock 0 1980=pre1980 := by
  have eq : primeBlock 1952 28=block1980 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 1952 28).trans (congrArg₂ List.append ok1952 eq)
private def block1994 : List ℕ := [1987, 1993]
private def pre1994 := pre1980 ++ block1994
private theorem ok1994 : primeBlock 0 1994=pre1994 := by
  have eq : primeBlock 1980 14=block1994 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 1980 14).trans (congrArg₂ List.append ok1980 eq)
private def block2000 : List ℕ := [1997, 1999]
private def pre2000 := pre1994 ++ block2000
private theorem ok2000 : primeBlock 0 2000=pre2000 := by
  have eq : primeBlock 1994 6=block2000 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 1994 6).trans (congrArg₂ List.append ok1994 eq)
private def block2080 : List ℕ := [2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069]
private def pre2080 := pre2000 ++ block2080
private theorem ok2080 : primeBlock 0 2080=pre2080 := by
  have eq : primeBlock 2000 80=block2080 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 2000 80).trans (congrArg₂ List.append ok2000 eq)
private def block2154 : List ℕ := [2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153]
private def pre2154 := pre2080 ++ block2154
private theorem ok2154 : primeBlock 0 2154=pre2154 := by
  have eq : primeBlock 2080 74=block2154 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 2080 74).trans (congrArg₂ List.append ok2080 eq)
private def block2160 : List ℕ := []
private def pre2160 := pre2154 ++ block2160
private theorem ok2160 : primeBlock 0 2160=pre2160 := by
  have eq : primeBlock 2154 6=block2160 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 2154 6).trans (congrArg₂ List.append ok2154 eq)
private def block2240 : List ℕ := [2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239]
private def pre2240 := pre2160 ++ block2240
private theorem ok2240 : primeBlock 0 2240=pre2240 := by
  have eq : primeBlock 2160 80=block2240 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 2160 80).trans (congrArg₂ List.append ok2160 eq)
private def block2320 : List ℕ := [2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311]
private def pre2320 := pre2240 ++ block2320
private theorem ok2320 : primeBlock 0 2320=pre2320 := by
  have eq : primeBlock 2240 80=block2320 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 2240 80).trans (congrArg₂ List.append ok2240 eq)
private def block2400 : List ℕ := [2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399]
private def pre2400 := pre2320 ++ block2400
private theorem ok2400 : primeBlock 0 2400=pre2400 := by
  have eq : primeBlock 2320 80=block2400 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 2320 80).trans (congrArg₂ List.append ok2320 eq)
private def block2480 : List ℕ := [2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477]
private def pre2480 := pre2400 ++ block2480
private theorem ok2480 : primeBlock 0 2480=pre2480 := by
  have eq : primeBlock 2400 80=block2480 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 2400 80).trans (congrArg₂ List.append ok2400 eq)
private def block2560 : List ℕ := [2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557]
private def pre2560 := pre2480 ++ block2560
private theorem ok2560 : primeBlock 0 2560=pre2560 := by
  have eq : primeBlock 2480 80=block2560 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 2480 80).trans (congrArg₂ List.append ok2480 eq)
private def block2640 : List ℕ := [2579, 2591, 2593, 2609, 2617, 2621, 2633]
private def pre2640 := pre2560 ++ block2640
private theorem ok2640 : primeBlock 0 2640=pre2640 := by
  have eq : primeBlock 2560 80=block2640 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 2560 80).trans (congrArg₂ List.append ok2560 eq)
private def block2720 : List ℕ := [2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719]
private def pre2720 := pre2640 ++ block2720
private theorem ok2720 : primeBlock 0 2720=pre2720 := by
  have eq : primeBlock 2640 80=block2720 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 2640 80).trans (congrArg₂ List.append ok2640 eq)
private def block2800 : List ℕ := [2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797]
private def pre2800 := pre2720 ++ block2800
private theorem ok2800 : primeBlock 0 2800=pre2800 := by
  have eq : primeBlock 2720 80=block2800 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 2720 80).trans (congrArg₂ List.append ok2720 eq)
private def block2880 : List ℕ := [2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879]
private def pre2880 := pre2800 ++ block2880
private theorem ok2880 : primeBlock 0 2880=pre2880 := by
  have eq : primeBlock 2800 80=block2880 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 2800 80).trans (congrArg₂ List.append ok2800 eq)
private def block2960 : List ℕ := [2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957]
private def pre2960 := pre2880 ++ block2960
private theorem ok2960 : primeBlock 0 2960=pre2960 := by
  have eq : primeBlock 2880 80=block2960 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 2880 80).trans (congrArg₂ List.append ok2880 eq)
private def block3040 : List ℕ := [2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037]
private def pre3040 := pre2960 ++ block3040
private theorem ok3040 : primeBlock 0 3040=pre3040 := by
  have eq : primeBlock 2960 80=block3040 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 2960 80).trans (congrArg₂ List.append ok2960 eq)
private def block3120 : List ℕ := [3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119]
private def pre3120 := pre3040 ++ block3120
private theorem ok3120 : primeBlock 0 3120=pre3120 := by
  have eq : primeBlock 3040 80=block3120 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 3040 80).trans (congrArg₂ List.append ok3040 eq)
private def block3200 : List ℕ := [3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191]
private def pre3200 := pre3120 ++ block3200
private theorem ok3200 : primeBlock 0 3200=pre3200 := by
  have eq : primeBlock 3120 80=block3200 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 3120 80).trans (congrArg₂ List.append ok3120 eq)
private def block3218 : List ℕ := [3203, 3209, 3217]
private def pre3218 := pre3200 ++ block3218
private theorem ok3218 : primeBlock 0 3218=pre3218 := by
  have eq : primeBlock 3200 18=block3218 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 3200 18).trans (congrArg₂ List.append ok3200 eq)
private def block3280 : List ℕ := [3221, 3229, 3251, 3253, 3257, 3259, 3271]
private def pre3280 := pre3218 ++ block3280
private theorem ok3280 : primeBlock 0 3280=pre3280 := by
  have eq : primeBlock 3218 62=block3280 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 3218 62).trans (congrArg₂ List.append ok3218 eq)
private def block3360 : List ℕ := [3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359]
private def pre3360 := pre3280 ++ block3360
private theorem ok3360 : primeBlock 0 3360=pre3360 := by
  have eq : primeBlock 3280 80=block3360 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 3280 80).trans (congrArg₂ List.append ok3280 eq)
private def block3440 : List ℕ := [3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433]
private def pre3440 := pre3360 ++ block3440
private theorem ok3440 : primeBlock 0 3440=pre3440 := by
  have eq : primeBlock 3360 80=block3440 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 3360 80).trans (congrArg₂ List.append ok3360 eq)
private def block3520 : List ℕ := [3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517]
private def pre3520 := pre3440 ++ block3520
private theorem ok3520 : primeBlock 0 3520=pre3520 := by
  have eq : primeBlock 3440 80=block3520 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 3440 80).trans (congrArg₂ List.append ok3440 eq)
private def block3600 : List ℕ := [3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593]
private def pre3600 := pre3520 ++ block3600
private theorem ok3600 : primeBlock 0 3600=pre3600 := by
  have eq : primeBlock 3520 80=block3600 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 3520 80).trans (congrArg₂ List.append ok3520 eq)
private def block3660 : List ℕ := [3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659]
private def pre3660 := pre3600 ++ block3660
private theorem ok3660 : primeBlock 0 3660=pre3660 := by
  have eq : primeBlock 3600 60=block3660 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 3600 60).trans (congrArg₂ List.append ok3600 eq)
private def block3680 : List ℕ := [3671, 3673, 3677]
private def pre3680 := pre3660 ++ block3680
private theorem ok3680 : primeBlock 0 3680=pre3680 := by
  have eq : primeBlock 3660 20=block3680 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 3660 20).trans (congrArg₂ List.append ok3660 eq)
private def block3760 : List ℕ := [3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739]
private def pre3760 := pre3680 ++ block3760
private theorem ok3760 : primeBlock 0 3760=pre3760 := by
  have eq : primeBlock 3680 80=block3760 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 3680 80).trans (congrArg₂ List.append ok3680 eq)
private def block3794 : List ℕ := [3761, 3767, 3769, 3779, 3793]
private def pre3794 := pre3760 ++ block3794
private theorem ok3794 : primeBlock 0 3794=pre3794 := by
  have eq : primeBlock 3760 34=block3794 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 3760 34).trans (congrArg₂ List.append ok3760 eq)
private def block3840 : List ℕ := [3797, 3803, 3821, 3823, 3833]
private def pre3840 := pre3794 ++ block3840
private theorem ok3840 : primeBlock 0 3840=pre3840 := by
  have eq : primeBlock 3794 46=block3840 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 3794 46).trans (congrArg₂ List.append ok3794 eq)
private def block3920 : List ℕ := [3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919]
private def pre3920 := pre3840 ++ block3920
private theorem ok3920 : primeBlock 0 3920=pre3920 := by
  have eq : primeBlock 3840 80=block3920 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 3840 80).trans (congrArg₂ List.append ok3840 eq)
private def block4000 : List ℕ := [3923, 3929, 3931, 3943, 3947, 3967, 3989]
private def pre4000 := pre3920 ++ block4000
private theorem ok4000 : primeBlock 0 4000=pre4000 := by
  have eq : primeBlock 3920 80=block4000 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 3920 80).trans (congrArg₂ List.append ok3920 eq)
private def block4080 : List ℕ := [4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079]
private def pre4080 := pre4000 ++ block4080
private theorem ok4080 : primeBlock 0 4080=pre4080 := by
  have eq : primeBlock 4000 80=block4080 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 4000 80).trans (congrArg₂ List.append ok4000 eq)
private def block4100 : List ℕ := [4091, 4093, 4099]
private def pre4100 := pre4080 ++ block4100
private theorem ok4100 : primeBlock 0 4100=pre4100 := by
  have eq : primeBlock 4080 20=block4100 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 4080 20).trans (congrArg₂ List.append ok4080 eq)
private def block4160 : List ℕ := [4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159]
private def pre4160 := pre4100 ++ block4160
private theorem ok4160 : primeBlock 0 4160=pre4160 := by
  have eq : primeBlock 4100 60=block4160 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 4100 60).trans (congrArg₂ List.append ok4100 eq)
private def block4240 : List ℕ := [4177, 4201, 4211, 4217, 4219, 4229, 4231]
private def pre4240 := pre4160 ++ block4240
private theorem ok4240 : primeBlock 0 4240=pre4240 := by
  have eq : primeBlock 4160 80=block4240 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 4160 80).trans (congrArg₂ List.append ok4160 eq)
private def block4320 : List ℕ := [4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297]
private def pre4320 := pre4240 ++ block4320
private theorem ok4320 : primeBlock 0 4320=pre4320 := by
  have eq : primeBlock 4240 80=block4320 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 4240 80).trans (congrArg₂ List.append ok4240 eq)
private def block4400 : List ℕ := [4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397]
private def pre4400 := pre4320 ++ block4400
private theorem ok4400 : primeBlock 0 4400=pre4400 := by
  have eq : primeBlock 4320 80=block4400 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 4320 80).trans (congrArg₂ List.append ok4320 eq)
private def block4480 : List ℕ := [4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463]
private def pre4480 := pre4400 ++ block4480
private theorem ok4480 : primeBlock 0 4480=pre4480 := by
  have eq : primeBlock 4400 80=block4480 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 4400 80).trans (congrArg₂ List.append ok4400 eq)
private def block4560 : List ℕ := [4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549]
private def pre4560 := pre4480 ++ block4560
private theorem ok4560 : primeBlock 0 4560=pre4560 := by
  have eq : primeBlock 4480 80=block4560 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 4480 80).trans (congrArg₂ List.append ok4480 eq)
private def block4640 : List ℕ := [4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639]
private def pre4640 := pre4560 ++ block4640
private theorem ok4640 : primeBlock 0 4640=pre4640 := by
  have eq : primeBlock 4560 80=block4640 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 4560 80).trans (congrArg₂ List.append ok4560 eq)
private def block4720 : List ℕ := [4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703]
private def pre4720 := pre4640 ++ block4720
private theorem ok4720 : primeBlock 0 4720=pre4720 := by
  have eq : primeBlock 4640 80=block4720 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 4640 80).trans (congrArg₂ List.append ok4640 eq)
private def block4800 : List ℕ := [4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799]
private def pre4800 := pre4720 ++ block4800
private theorem ok4800 : primeBlock 0 4800=pre4800 := by
  have eq : primeBlock 4720 80=block4800 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 4720 80).trans (congrArg₂ List.append ok4720 eq)
private def block4880 : List ℕ := [4801, 4813, 4817, 4831, 4861, 4871, 4877]
private def pre4880 := pre4800 ++ block4880
private theorem ok4880 : primeBlock 0 4880=pre4880 := by
  have eq : primeBlock 4800 80=block4880 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 4800 80).trans (congrArg₂ List.append ok4800 eq)
private def block4960 : List ℕ := [4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957]
private def pre4960 := pre4880 ++ block4960
private theorem ok4960 : primeBlock 0 4960=pre4960 := by
  have eq : primeBlock 4880 80=block4960 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 4880 80).trans (congrArg₂ List.append ok4880 eq)
private def block5040 : List ℕ := [4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039]
private def pre5040 := pre4960 ++ block5040
private theorem ok5040 : primeBlock 0 5040=pre5040 := by
  have eq : primeBlock 4960 80=block5040 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 4960 80).trans (congrArg₂ List.append ok4960 eq)
private def block5120 : List ℕ := [5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119]
private def pre5120 := pre5040 ++ block5120
private theorem ok5120 : primeBlock 0 5120=pre5120 := by
  have eq : primeBlock 5040 80=block5120 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 5040 80).trans (congrArg₂ List.append ok5040 eq)
private def block5200 : List ℕ := [5147, 5153, 5167, 5171, 5179, 5189, 5197]
private def pre5200 := pre5120 ++ block5200
private theorem ok5200 : primeBlock 0 5200=pre5200 := by
  have eq : primeBlock 5120 80=block5200 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 5120 80).trans (congrArg₂ List.append ok5120 eq)
private def block5280 : List ℕ := [5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279]
private def pre5280 := pre5200 ++ block5280
private theorem ok5280 : primeBlock 0 5280=pre5280 := by
  have eq : primeBlock 5200 80=block5280 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 5200 80).trans (congrArg₂ List.append ok5200 eq)
private def block5360 : List ℕ := [5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351]
private def pre5360 := pre5280 ++ block5360
private theorem ok5360 : primeBlock 0 5360=pre5360 := by
  have eq : primeBlock 5280 80=block5360 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 5280 80).trans (congrArg₂ List.append ok5280 eq)
private def block5440 : List ℕ := [5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437]
private def pre5440 := pre5360 ++ block5440
private theorem ok5440 : primeBlock 0 5440=pre5440 := by
  have eq : primeBlock 5360 80=block5440 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 5360 80).trans (congrArg₂ List.append ok5360 eq)
private def block5520 : List ℕ := [5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519]
private def pre5520 := pre5440 ++ block5520
private theorem ok5520 : primeBlock 0 5520=pre5520 := by
  have eq : primeBlock 5440 80=block5520 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 5440 80).trans (congrArg₂ List.append ok5440 eq)
private def block5600 : List ℕ := [5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591]
private def pre5600 := pre5520 ++ block5600
private theorem ok5600 : primeBlock 0 5600=pre5600 := by
  have eq : primeBlock 5520 80=block5600 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 5520 80).trans (congrArg₂ List.append ok5520 eq)
private def block5680 : List ℕ := [5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669]
private def pre5680 := pre5600 ++ block5680
private theorem ok5680 : primeBlock 0 5680=pre5680 := by
  have eq : primeBlock 5600 80=block5680 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 5600 80).trans (congrArg₂ List.append ok5600 eq)
private def block5760 : List ℕ := [5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749]
private def pre5760 := pre5680 ++ block5760
private theorem ok5760 : primeBlock 0 5760=pre5760 := by
  have eq : primeBlock 5680 80=block5760 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 5680 80).trans (congrArg₂ List.append ok5680 eq)
private def block5840 : List ℕ := [5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839]
private def pre5840 := pre5760 ++ block5840
private theorem ok5840 : primeBlock 0 5840=pre5840 := by
  have eq : primeBlock 5760 80=block5840 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 5760 80).trans (congrArg₂ List.append ok5760 eq)
private def block5920 : List ℕ := [5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903]
private def pre5920 := pre5840 ++ block5920
private theorem ok5920 : primeBlock 0 5920=pre5920 := by
  have eq : primeBlock 5840 80=block5920 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 5840 80).trans (congrArg₂ List.append ok5840 eq)
private def block6000 : List ℕ := [5923, 5927, 5939, 5953, 5981, 5987]
private def pre6000 := pre5920 ++ block6000
private theorem ok6000 : primeBlock 0 6000=pre6000 := by
  have eq : primeBlock 5920 80=block6000 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 5920 80).trans (congrArg₂ List.append ok5920 eq)
private def block6080 : List ℕ := [6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079]
private def pre6080 := pre6000 ++ block6080
private theorem ok6080 : primeBlock 0 6080=pre6080 := by
  have eq : primeBlock 6000 80=block6080 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 6000 80).trans (congrArg₂ List.append ok6000 eq)
private def block6160 : List ℕ := [6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151]
private def pre6160 := pre6080 ++ block6160
private theorem ok6160 : primeBlock 0 6160=pre6160 := by
  have eq : primeBlock 6080 80=block6160 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 6080 80).trans (congrArg₂ List.append ok6080 eq)
private def block6240 : List ℕ := [6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229]
private def pre6240 := pre6160 ++ block6240
private theorem ok6240 : primeBlock 0 6240=pre6240 := by
  have eq : primeBlock 6160 80=block6240 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 6160 80).trans (congrArg₂ List.append ok6160 eq)
private def block6320 : List ℕ := [6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317]
private def pre6320 := pre6240 ++ block6320
private theorem ok6320 : primeBlock 0 6320=pre6320 := by
  have eq : primeBlock 6240 80=block6320 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 6240 80).trans (congrArg₂ List.append ok6240 eq)
private def block6400 : List ℕ := [6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397]
private def pre6400 := pre6320 ++ block6400
private theorem ok6400 : primeBlock 0 6400=pre6400 := by
  have eq : primeBlock 6320 80=block6400 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 6320 80).trans (congrArg₂ List.append ok6320 eq)
private def block6480 : List ℕ := [6421, 6427, 6449, 6451, 6469, 6473]
private def pre6480 := pre6400 ++ block6480
private theorem ok6480 : primeBlock 0 6480=pre6480 := by
  have eq : primeBlock 6400 80=block6480 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 6400 80).trans (congrArg₂ List.append ok6400 eq)
private def block6560 : List ℕ := [6481, 6491, 6521, 6529, 6547, 6551, 6553]
private def pre6560 := pre6480 ++ block6560
private theorem ok6560 : primeBlock 0 6560=pre6560 := by
  have eq : primeBlock 6480 80=block6560 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 6480 80).trans (congrArg₂ List.append ok6480 eq)
private def block6578 : List ℕ := [6563, 6569, 6571, 6577]
private def pre6578 := pre6560 ++ block6578
private theorem ok6578 : primeBlock 0 6578=pre6578 := by
  have eq : primeBlock 6560 18=block6578 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 6560 18).trans (congrArg₂ List.append ok6560 eq)
private def block6640 : List ℕ := [6581, 6599, 6607, 6619, 6637]
private def pre6640 := pre6578 ++ block6640
private theorem ok6640 : primeBlock 0 6640=pre6640 := by
  have eq : primeBlock 6578 62=block6640 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 6578 62).trans (congrArg₂ List.append ok6578 eq)
private def block6720 : List ℕ := [6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719]
private def pre6720 := pre6640 ++ block6720
private theorem ok6720 : primeBlock 0 6720=pre6720 := by
  have eq : primeBlock 6640 80=block6720 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 6640 80).trans (congrArg₂ List.append ok6640 eq)
private def block6800 : List ℕ := [6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793]
private def pre6800 := pre6720 ++ block6800
private theorem ok6800 : primeBlock 0 6800=pre6800 := by
  have eq : primeBlock 6720 80=block6800 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 6720 80).trans (congrArg₂ List.append ok6720 eq)
private def block6880 : List ℕ := [6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871]
private def pre6880 := pre6800 ++ block6880
private theorem ok6880 : primeBlock 0 6880=pre6880 := by
  have eq : primeBlock 6800 80=block6880 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 6800 80).trans (congrArg₂ List.append ok6800 eq)
private def block6960 : List ℕ := [6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959]
private def pre6960 := pre6880 ++ block6960
private theorem ok6960 : primeBlock 0 6960=pre6960 := by
  have eq : primeBlock 6880 80=block6960 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 6880 80).trans (congrArg₂ List.append ok6880 eq)
private def block7040 : List ℕ := [6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039]
private def pre7040 := pre6960 ++ block7040
private theorem ok7040 : primeBlock 0 7040=pre7040 := by
  have eq : primeBlock 6960 80=block7040 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 6960 80).trans (congrArg₂ List.append ok6960 eq)
private def block7120 : List ℕ := [7043, 7057, 7069, 7079, 7103, 7109]
private def pre7120 := pre7040 ++ block7120
private theorem ok7120 : primeBlock 0 7120=pre7120 := by
  have eq : primeBlock 7040 80=block7120 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 7040 80).trans (congrArg₂ List.append ok7040 eq)
private def block7200 : List ℕ := [7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193]
private def pre7200 := pre7120 ++ block7200
private theorem ok7200 : primeBlock 0 7200=pre7200 := by
  have eq : primeBlock 7120 80=block7200 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 7120 80).trans (congrArg₂ List.append ok7120 eq)
private def block7220 : List ℕ := [7207, 7211, 7213, 7219]
private def pre7220 := pre7200 ++ block7220
private theorem ok7220 : primeBlock 0 7220=pre7220 := by
  have eq : primeBlock 7200 20=block7220 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 7200 20).trans (congrArg₂ List.append ok7200 eq)
private def block7280 : List ℕ := [7229, 7237, 7243, 7247, 7253]
private def pre7280 := pre7220 ++ block7280
private theorem ok7280 : primeBlock 0 7280=pre7280 := by
  have eq : primeBlock 7220 60=block7280 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 7220 60).trans (congrArg₂ List.append ok7220 eq)
private def block7360 : List ℕ := [7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351]
private def pre7360 := pre7280 ++ block7360
private theorem ok7360 : primeBlock 0 7360=pre7360 := by
  have eq : primeBlock 7280 80=block7360 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 7280 80).trans (congrArg₂ List.append ok7280 eq)
private def block7440 : List ℕ := [7369, 7393, 7411, 7417, 7433]
private def pre7440 := pre7360 ++ block7440
private theorem ok7440 : primeBlock 0 7440=pre7440 := by
  have eq : primeBlock 7360 80=block7440 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 7360 80).trans (congrArg₂ List.append ok7360 eq)
private def block7520 : List ℕ := [7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517]
private def pre7520 := pre7440 ++ block7520
private theorem ok7520 : primeBlock 0 7520=pre7520 := by
  have eq : primeBlock 7440 80=block7520 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 7440 80).trans (congrArg₂ List.append ok7440 eq)
private def block7600 : List ℕ := [7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591]
private def pre7600 := pre7520 ++ block7600
private theorem ok7600 : primeBlock 0 7600=pre7600 := by
  have eq : primeBlock 7520 80=block7600 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 7520 80).trans (congrArg₂ List.append ok7520 eq)
private def block7680 : List ℕ := [7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673]
private def pre7680 := pre7600 ++ block7680
private theorem ok7680 : primeBlock 0 7680=pre7680 := by
  have eq : primeBlock 7600 80=block7680 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 7600 80).trans (congrArg₂ List.append ok7600 eq)
private def block7760 : List ℕ := [7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759]
private def pre7760 := pre7680 ++ block7760
private theorem ok7760 : primeBlock 0 7760=pre7760 := by
  have eq : primeBlock 7680 80=block7760 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 7680 80).trans (congrArg₂ List.append ok7680 eq)
private def block7840 : List ℕ := [7789, 7793, 7817, 7823, 7829]
private def pre7840 := pre7760 ++ block7840
private theorem ok7840 : primeBlock 0 7840=pre7840 := by
  have eq : primeBlock 7760 80=block7840 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 7760 80).trans (congrArg₂ List.append ok7760 eq)
private def block7920 : List ℕ := [7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919]
private def pre7920 := pre7840 ++ block7920
private theorem ok7920 : primeBlock 0 7920=pre7920 := by
  have eq : primeBlock 7840 80=block7920 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 7840 80).trans (congrArg₂ List.append ok7840 eq)
private def block8000 : List ℕ := [7927, 7933, 7937, 7949, 7951, 7963, 7993]
private def pre8000 := pre7920 ++ block8000
private theorem ok8000 : primeBlock 0 8000=pre8000 := by
  have eq : primeBlock 7920 80=block8000 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 7920 80).trans (congrArg₂ List.append ok7920 eq)
private def block8080 : List ℕ := [8009, 8011, 8017, 8039, 8053, 8059, 8069]
private def pre8080 := pre8000 ++ block8080
private theorem ok8080 : primeBlock 0 8080=pre8080 := by
  have eq : primeBlock 8000 80=block8080 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 8000 80).trans (congrArg₂ List.append ok8000 eq)
private def block8160 : List ℕ := [8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147]
private def pre8160 := pre8080 ++ block8160
private theorem ok8160 : primeBlock 0 8160=pre8160 := by
  have eq : primeBlock 8080 80=block8160 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 8080 80).trans (congrArg₂ List.append ok8080 eq)
private def block8240 : List ℕ := [8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237]
private def pre8240 := pre8160 ++ block8240
private theorem ok8240 : primeBlock 0 8240=pre8240 := by
  have eq : primeBlock 8160 80=block8240 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 8160 80).trans (congrArg₂ List.append ok8160 eq)
private def block8320 : List ℕ := [8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317]
private def pre8320 := pre8240 ++ block8320
private theorem ok8320 : primeBlock 0 8320=pre8320 := by
  have eq : primeBlock 8240 80=block8320 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 8240 80).trans (congrArg₂ List.append ok8240 eq)
private def block8400 : List ℕ := [8329, 8353, 8363, 8369, 8377, 8387, 8389]
private def pre8400 := pre8320 ++ block8400
private theorem ok8400 : primeBlock 0 8400=pre8400 := by
  have eq : primeBlock 8320 80=block8400 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 8320 80).trans (congrArg₂ List.append ok8320 eq)
private def block8480 : List ℕ := [8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467]
private def pre8480 := pre8400 ++ block8480
private theorem ok8480 : primeBlock 0 8480=pre8480 := by
  have eq : primeBlock 8400 80=block8480 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 8400 80).trans (congrArg₂ List.append ok8400 eq)
private def block8540 : List ℕ := [8501, 8513, 8521, 8527, 8537, 8539]
private def pre8540 := pre8480 ++ block8540
private theorem ok8540 : primeBlock 0 8540=pre8540 := by
  have eq : primeBlock 8480 60=block8540 := by rw [trialBlock_eq]; decide +kernel
  exact (primeBlock_append 8480 60).trans (congrArg₂ List.append ok8480 eq)
private def rs25 : List ℕ := [1, 3, 5, 9, 13, 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert25 (n : ℕ) (low : 2 ≤ n) (hit : (n-2)%20 ∈ rs25) :
    25 ∣ ∑ k ∈ Icc 1 25, pr k^n := by
  refine certifyList (m:=25) ok98 (by decide +kernel) (d:=20) (s:=2) (rs:=rs25) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs37 : List ℕ := [1, 11, 17, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert37 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%36 ∈ rs37) :
    37 ∣ ∑ k ∈ Icc 1 37, pr k^n := by
  refine certifyList (m:=37) ok158 (by decide +kernel) (d:=36) (s:=1) (rs:=rs37) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs455 : List ℕ := [1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert455 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%12 ∈ rs455) :
    455 ∣ ∑ k ∈ Icc 1 455, pr k^n := by
  refine certifyList (m:=455) ok3218 (by decide +kernel) (d:=12) (s:=1) (rs:=rs455) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs23 : List ℕ := [0, 12]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert23 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%22 ∈ rs23) :
    23 ∣ ∑ k ∈ Icc 1 23, pr k^n := by
  refine certifyList (m:=23) ok84 (by decide +kernel) (d:=22) (s:=1) (rs:=rs23) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs19 : List ℕ := [1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert19 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%18 ∈ rs19) :
    19 ∣ ∑ k ∈ Icc 1 19, pr k^n := by
  refine certifyList (m:=19) ok68 (by decide +kernel) (d:=18) (s:=1) (rs:=rs19) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs301 : List ℕ := [39]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert301 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%42 ∈ rs301) :
    301 ∣ ∑ k ∈ Icc 1 301, pr k^n := by
  refine certifyList (m:=301) ok1994 (by decide +kernel) (d:=42) (s:=1) (rs:=rs301) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs299 : List ℕ := [12, 24, 48, 60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert299 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%132 ∈ rs299) :
    299 ∣ ∑ k ∈ Icc 1 299, pr k^n := by
  refine certifyList (m:=299) ok1980 (by decide +kernel) (d:=132) (s:=1) (rs:=rs299) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs41 : List ℕ := [27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert41 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%40 ∈ rs41) :
    41 ∣ ∑ k ∈ Icc 1 41, pr k^n := by
  refine certifyList (m:=41) ok180 (by decide +kernel) (d:=40) (s:=1) (rs:=rs41) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs155 : List ℕ := [57]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert155 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%60 ∈ rs155) :
    155 ∣ ∑ k ∈ Icc 1 155, pr k^n := by
  refine certifyList (m:=155) ok908 (by decide +kernel) (d:=60) (s:=1) (rs:=rs155) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs325 : List ℕ := [44, 49]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert325 (n : ℕ) (low : 2 ≤ n) (hit : (n-2)%60 ∈ rs325) :
    325 ∣ ∑ k ∈ Icc 1 325, pr k^n := by
  refine certifyList (m:=325) ok2154 (by decide +kernel) (d:=60) (s:=2) (rs:=rs325) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs43 : List ℕ := [7, 30]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert43 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%42 ∈ rs43) :
    43 ∣ ∑ k ∈ Icc 1 43, pr k^n := by
  refine certifyList (m:=43) ok192 (by decide +kernel) (d:=42) (s:=1) (rs:=rs43) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs61 : List ℕ := [29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert61 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%60 ∈ rs61) :
    61 ∣ ∑ k ∈ Icc 1 61, pr k^n := by
  refine certifyList (m:=61) ok284 (by decide +kernel) (d:=60) (s:=1) (rs:=rs61) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs511 : List ℕ := [31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert511 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%72 ∈ rs511) :
    511 ∣ ∑ k ∈ Icc 1 511, pr k^n := by
  refine certifyList (m:=511) ok3660 (by decide +kernel) (d:=72) (s:=1) (rs:=rs511) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs161 : List ℕ := [45]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert161 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%66 ∈ rs161) :
    161 ∣ ∑ k ∈ Icc 1 161, pr k^n := by
  refine certifyList (m:=161) ok948 (by decide +kernel) (d:=66) (s:=1) (rs:=rs161) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs89 : List ℕ := [68]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert89 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%88 ∈ rs89) :
    89 ∣ ∑ k ∈ Icc 1 89, pr k^n := by
  refine certifyList (m:=89) ok462 (by decide +kernel) (d:=88) (s:=1) (rs:=rs89) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs113 : List ℕ := [55]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert113 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%112 ∈ rs113) :
    113 ∣ ∑ k ∈ Icc 1 113, pr k^n := by
  refine certifyList (m:=113) ok618 (by decide +kernel) (d:=112) (s:=1) (rs:=rs113) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs527 : List ℕ := [43, 163]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert527 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%240 ∈ rs527) :
    527 ∣ ∑ k ∈ Icc 1 527, pr k^n := by
  refine certifyList (m:=527) ok3794 (by decide +kernel) (d:=240) (s:=1) (rs:=rs527) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs253 : List ℕ := [58]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert253 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%110 ∈ rs253) :
    253 ∣ ∑ k ∈ Icc 1 253, pr k^n := by
  refine certifyList (m:=253) ok1608 (by decide +kernel) (d:=110) (s:=1) (rs:=rs253) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs297 : List ℕ := [68]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert297 (n : ℕ) (low : 3 ≤ n) (hit : (n-3)%90 ∈ rs297) :
    297 ∣ ∑ k ∈ Icc 1 297, pr k^n := by
  refine certifyList (m:=297) ok1952 (by decide +kernel) (d:=90) (s:=3) (rs:=rs297) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs1065 : List ℕ := [52]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert1065 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%140 ∈ rs1065) :
    1065 ∣ ∑ k ∈ Icc 1 1065, pr k^n := by
  refine certifyList (m:=1065) ok8540 (by decide +kernel) (d:=140) (s:=1) (rs:=rs1065) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs565 : List ℕ := [65]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert565 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%112 ∈ rs565) :
    565 ∣ ∑ k ∈ Icc 1 565, pr k^n := by
  refine certifyList (m:=565) ok4100 (by decide +kernel) (d:=112) (s:=1) (rs:=rs565) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs851 : List ℕ := [121, 187, 265, 331]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert851 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%396 ∈ rs851) :
    851 ∣ ∑ k ∈ Icc 1 851, pr k^n := by
  refine certifyList (m:=851) ok6578 (by decide +kernel) (d:=396) (s:=1) (rs:=rs851) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs207 : List ℕ := [45]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert207 (n : ℕ) (low : 2 ≤ n) (hit : (n-2)%66 ∈ rs207) :
    207 ∣ ∑ k ∈ Icc 1 207, pr k^n := by
  refine certifyList (m:=207) ok1280 (by decide +kernel) (d:=66) (s:=2) (rs:=rs207) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def rs923 : List ℕ := [171, 267]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert923 (n : ℕ) (low : 1 ≤ n) (hit : (n-1)%420 ∈ rs923) :
    923 ∣ ∑ k ∈ Icc 1 923, pr k^n := by
  refine certifyList (m:=923) ok7220 (by decide +kernel) (d:=420) (s:=1) (rs:=rs923) ?_ ?_ low hit
  · decide +kernel
  · decide +kernel
private def Covered (n : ℕ) : Prop :=
  (2 ≤ n ∧ (n-2)%20 ∈ rs25) ∨
  (1 ≤ n ∧ (n-1)%36 ∈ rs37) ∨
  (1 ≤ n ∧ (n-1)%12 ∈ rs455) ∨
  (1 ≤ n ∧ (n-1)%22 ∈ rs23) ∨
  (1 ≤ n ∧ (n-1)%18 ∈ rs19) ∨
  (1 ≤ n ∧ (n-1)%42 ∈ rs301) ∨
  (1 ≤ n ∧ (n-1)%132 ∈ rs299) ∨
  (1 ≤ n ∧ (n-1)%40 ∈ rs41) ∨
  (1 ≤ n ∧ (n-1)%60 ∈ rs155) ∨
  (2 ≤ n ∧ (n-2)%60 ∈ rs325) ∨
  (1 ≤ n ∧ (n-1)%42 ∈ rs43) ∨
  (1 ≤ n ∧ (n-1)%60 ∈ rs61) ∨
  (1 ≤ n ∧ (n-1)%72 ∈ rs511) ∨
  (1 ≤ n ∧ (n-1)%66 ∈ rs161) ∨
  (1 ≤ n ∧ (n-1)%88 ∈ rs89) ∨
  (1 ≤ n ∧ (n-1)%112 ∈ rs113) ∨
  (1 ≤ n ∧ (n-1)%240 ∈ rs527) ∨
  (1 ≤ n ∧ (n-1)%110 ∈ rs253) ∨
  (3 ≤ n ∧ (n-3)%90 ∈ rs297) ∨
  (1 ≤ n ∧ (n-1)%140 ∈ rs1065) ∨
  (1 ≤ n ∧ (n-1)%112 ∈ rs565) ∨
  (1 ≤ n ∧ (n-1)%396 ∈ rs851) ∨
  (2 ≤ n ∧ (n-2)%66 ∈ rs207) ∨
  (1 ≤ n ∧ (n-1)%420 ∈ rs923)

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n % 2 = 1 → ¬Covered n → ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Icc 1 m, pr k^n
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n % 2 = 0 → ¬Covered n → ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Icc 1 m, pr k^n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085450.main := by
  intro odd even n hn
  by_cases covered : Covered n
  · unfold Covered at covered
    rcases covered with h25 | h37 | h455 | h23 | h19 | h301 | h299 | h41 | h155 | h325 | h43 | h61 | h511 | h161 | h89 | h113 | h527 | h253 | h297 | h1065 | h565 | h851 | h207 | h923
    · exact ⟨25, by decide, cert25 n h25.1 h25.2⟩
    · exact ⟨37, by decide, cert37 n h37.1 h37.2⟩
    · exact ⟨455, by decide, cert455 n h455.1 h455.2⟩
    · exact ⟨23, by decide, cert23 n h23.1 h23.2⟩
    · exact ⟨19, by decide, cert19 n h19.1 h19.2⟩
    · exact ⟨301, by decide, cert301 n h301.1 h301.2⟩
    · exact ⟨299, by decide, cert299 n h299.1 h299.2⟩
    · exact ⟨41, by decide, cert41 n h41.1 h41.2⟩
    · exact ⟨155, by decide, cert155 n h155.1 h155.2⟩
    · exact ⟨325, by decide, cert325 n h325.1 h325.2⟩
    · exact ⟨43, by decide, cert43 n h43.1 h43.2⟩
    · exact ⟨61, by decide, cert61 n h61.1 h61.2⟩
    · exact ⟨511, by decide, cert511 n h511.1 h511.2⟩
    · exact ⟨161, by decide, cert161 n h161.1 h161.2⟩
    · exact ⟨89, by decide, cert89 n h89.1 h89.2⟩
    · exact ⟨113, by decide, cert113 n h113.1 h113.2⟩
    · exact ⟨527, by decide, cert527 n h527.1 h527.2⟩
    · exact ⟨253, by decide, cert253 n h253.1 h253.2⟩
    · exact ⟨297, by decide, cert297 n h297.1 h297.2⟩
    · exact ⟨1065, by decide, cert1065 n h1065.1 h1065.2⟩
    · exact ⟨565, by decide, cert565 n h565.1 h565.2⟩
    · exact ⟨851, by decide, cert851 n h851.1 h851.2⟩
    · exact ⟨207, by decide, cert207 n h207.1 h207.2⟩
    · exact ⟨923, by decide, cert923 n h923.1 h923.2⟩
  · by_cases e : n%2=0
    · exact even n hn e covered
    · exact odd n hn (by omega) covered
end OMA.R_oeis_a085450_R2
