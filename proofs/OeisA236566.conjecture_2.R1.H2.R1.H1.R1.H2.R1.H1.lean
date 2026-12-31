import OMAReductions.R_OeisA236566_conjecture_2_R1_H2_R1_H1_R1_H2_R1
/-!
For prime targets between 10003 and 20001 we can use just 35 choices of p.
We certify their indices by counting primes in blocks, then check the
remaining summand for each target. The primality test uses the fact that
every composite in this range has a divisor between 2 and 142.
-/

namespace IndexedWitnesses

private def test (n : ℕ) : Bool :=
  decide (2 ≤ n) && (n.gcd (min 142 (n-1)).factorial == 1)

private lemma test_iff (n : ℕ) (hn : n ≤ 20001) : test n = true ↔ n.Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨h2, hg⟩
    by_contra h
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) h
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hlo := hp.two_le
    have hle : n.minFac ≤ 142 := by nlinarith
    have hlt : n.minFac < n := by nlinarith
    have hd := Nat.dvd_factorial hp.pos (show n.minFac ≤ min 142 (n-1) by omega)
    have hdiv := Nat.dvd_gcd (Nat.minFac_dvd n) hd
    rw [hg] at hdiv
    exact hp.not_dvd_one hdiv
  · intro h
    exact ⟨h.two_le, h.coprime_factorial_of_lt (by have := h.two_le; omega)⟩

private def subtotal (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => subtotal a k + if test (a+k) then 1 else 0

private lemma subtotal_ok (a k : ℕ) (h : a+k ≤ 20001) :
    Nat.count Nat.Prime a + subtotal a k = Nat.count Nat.Prime (a+k) := by
  induction k with
  | zero => simp [subtotal]
  | succ k ih =>
    rw [subtotal, ← Nat.add_assoc, ih (by omega), ← Nat.add_assoc, Nat.count_succ]
    simp only [test_iff (a+k) (by omega)]

private def blocks : ℕ → ℕ
  | 0 => 0
  | j+1 => blocks j + subtotal (j*100) 100

private lemma blocks_ok (j : ℕ) (h : j*100 ≤ 20001) :
    blocks j = Nat.count Nat.Prime (j*100) := by
  induction j with
  | zero => simp [blocks]
  | succ j ih =>
    rw [blocks, ih (by omega), subtotal_ok _ _ (by omega), Nat.succ_mul]

private def below (m : ℕ) : ℕ :=
  blocks (m/100) + subtotal (m/100*100) (m%100)

private lemma below_ok (m : ℕ) (h : m ≤ 20001) :
    below m = Nat.count Nat.Prime m := by
  unfold below
  rw [blocks_ok _ (by omega), subtotal_ok _ _ (by omega), show m/100*100+m%100 = m by omega]

private def table : List (ℕ × ℕ) :=
  [(31, 137), (41, 191), (43, 197), (47, 227), (67, 347),
    (79, 419), (107, 599), (199, 1229), (223, 1427), (251, 1607),
    (263, 1697), (311, 2081), (313, 2087), (461, 3299), (467, 3329),
    (499, 3581), (577, 4229), (599, 4421), (641, 4787), (727, 5519),
    (743, 5657), (797, 6131), (911, 7127), (919, 7211), (929, 7307),
    (1277, 10457), (1303, 10709), (1429, 11939), (1447, 12107), (1619, 13709),
    (1621, 13721), (1783, 15287), (1789, 15329), (1831, 15731), (1867, 16067)]

private def valid (w : ℕ × ℕ) : Bool :=
  let p := w.1
  let m := w.2
  decide (13 ≤ p) && decide (p ≤ 1867) && decide (m ≤ 16067) &&
    test p && test m && test (m+2) && (below m == p+1)

set_option maxHeartbeats 2000000 in
private theorem indices : table.all valid = true := by decide +kernel

private lemma valid_entry {p m : ℕ} (hw : (p,m) ∈ table) :
    13 ≤ p ∧ p ≤ 1867 ∧ p.Prime ∧ (Nat.nth Nat.Prime (p+1) + 2).Prime := by
  have v := List.all_eq_true.mp indices (p,m) hw
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at v
  obtain ⟨⟨⟨⟨⟨⟨hp, hmax⟩, hm⟩, hpp⟩, hpm⟩, hpt⟩, hc⟩ := v
  rw [below_ok m (by omega)] at hc
  have he : Nat.nth Nat.Prime (p+1) = m := by
    rw [← hc]
    exact Nat.nth_count ((test_iff m (by omega)).mp hpm)
  rw [he]
  exact ⟨hp, hmax, (test_iff p (by omega)).mp hpp, (test_iff (m+2) (by omega)).mp hpt⟩

private def covered (n : ℕ) : Bool :=
  !(test (2*n+1)) || table.any (fun w => test (2*n+1-2*w.1))

private def sweep (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => sweep f a k && f (a+k)

private lemma sweep_ok {f : ℕ → Bool} {a k i : ℕ}
    (hs : sweep f a k = true) (hi : i < k) : f (a+i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sweep, Bool.and_eq_true] at hs
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h | h
    · exact h.symm ▸ hs.2
    · exact ih hs.1 h

set_option maxHeartbeats 2000000 in
private theorem checked :
    sweep (fun j => sweep covered (5001 + j*100) 100) 0 50 = true := by
  decide +kernel

lemma cover {n : ℕ} (lo : 5000 < n) (hi : n ≤ 10000) (hpr : (2*n+1).Prime) :
    ∃ p : ℕ, 13 ≤ p ∧ p+3 ≤ n ∧ p.Prime ∧
      (Nat.nth Nat.Prime (p+1)+2).Prime ∧ (2*n+1-2*p).Prime := by
  have blk := sweep_ok checked (i := (n-5001)/100) (by omega)
  have atn := sweep_ok blk (i := (n-5001)%100) (by omega)
  rw [show 5001 + (0+(n-5001)/100)*100 + (n-5001)%100 = n by omega] at atn
  have t := (test_iff (2*n+1) (by omega)).mpr hpr
  simp only [covered, t, Bool.not_true, Bool.false_or, List.any_eq_true] at atn
  obtain ⟨⟨p,m⟩, hw, hq⟩ := atn
  obtain ⟨hp, hmax, hpp, ht⟩ := valid_entry hw
  exact ⟨p, hp, by omega, hpp, ht, (test_iff (2*n+1-2*p) (by omega)).mp hq⟩

end IndexedWitnesses

theorem OMA.solution : OMA.R_OeisA236566_conjecture_2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hpr _ _
  obtain ⟨p,hp,room,pp,pt,pq⟩ := IndexedWitnesses.cover hlo hhi hpr
  exact ⟨p,hp,room,pp,pt,(OMA.IndexedTwinTail.sieve_iff n p room).mp pq⟩
