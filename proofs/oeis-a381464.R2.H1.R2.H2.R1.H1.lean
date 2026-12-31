import OMAReductions.R_oeis_a381464_R2_H1_R2_H2_R1

-- Step oeis-a381464.R2.H1.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a381464.R2.H1.R2.H2.R1
-- Credit: @PythonProgrammer77

-- Uses the history lemmas from @MBimrose's reduction of A381464.
open OMA.S_oeis_a381464 OMA.R_oeis_a381464_R2

namespace ShiftTWO

/- A forced value r = m*q comes from a preimage m of q. If m itself was
forced, then q = i*m with i < m. Thus one only needs to test small divisors
of q and the two possible shifts at a free m. -/

private abbrev gap (q r : ℕ) := (q * r^2 + 1).sqrt ^ 2 ≠ q * r^2 + 1

private abbrev row (q : ℕ) :=
  (q ≠ 3 → gap q (q+1)) ∧ gap q (q+2) ∧
  (3 ≤ q → gap q ((q-1)*q)) ∧ (4 ≤ q → gap q ((q-2)*q)) ∧
  (∀ i : Fin (q.sqrt+1), 2 ≤ i.val → i.val ∣ q → gap q ((q / i.val)*q))

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private lemma checked : ∀ x : Fin 2047, row (x.val+2) := by decide +kernel

/-- This part of the argument works at every index. Two preimages
suffice, with no hypothesis of injectivity or correctness of the writes. -/
theorem shapes {q r : ℕ} (hq : 2 ≤ q) (hit : a q = r)
    (earlier : ∀ i, 2 ≤ i → i ≤ q → st (i-2) i = 0 → a i < i+3) :
    (st (q-2) q = 0 ∧ (r = q+1 ∨ r = q+2)) ∨
    (3 ≤ q ∧ r = (q-1)*q) ∨ (4 ≤ q ∧ r = (q-2)*q) ∨
    ∃ i, 2 ≤ i ∧ i ≤ q.sqrt ∧ i ∣ q ∧ r = (q/i)*q := by
  by_cases h : st (q-2) q = 0
  · have gt := choice_gt hq
    rw [choice_eq_a hq] at gt
    have := earlier q hq le_rfl h
    exact Or.inl ⟨h, by omega⟩
  right
  obtain ⟨m, hm, lt, am, aq⟩ := forced_value hq h
  rw [hit] at aq
  by_cases f : st (m-2) m = 0
  · have small := earlier m hm lt.le f
    rcases (show m = q-1 ∨ m = q-2 by omega) with he | he
    · exact Or.inl ⟨by omega, by rw [aq, he]⟩
    · exact Or.inr (Or.inl ⟨by omega, by rw [aq, he]⟩)
  obtain ⟨i, hi, im, _, e⟩ := forced_value hm f
  rw [am] at e
  refine Or.inr (Or.inr ⟨i, hi, Nat.le_sqrt.mpr ?_, ⟨m, e⟩, ?_⟩)
  · rw [e]
    exact Nat.mul_le_mul_left i im.le
  · have div : q / i = m := by rw [e, Nat.mul_div_cancel_left _ (by omega)]
    rw [div, aq]

/-- An unbounded obstruction. Every odd prime power in q*r^2 must fit on
one side of the product t*(t+2). In particular r cannot be an odd prime
power if t+2 < q*r and q < r. -/
theorem primePowerBound {q r t p n : ℕ} (ht : 0 < t)
    (sq : (t+1)^2 = q*r^2 + 1) (hp : p.Prime) (odd : p ≠ 2)
    (dvd : p^n ∣ q*r^2) : p^n ≤ t+2 := by
  have prod : q*r^2 = t*(t+2) := by nlinarith only [sq]
  rw [prod] at dvd
  by_cases h : p ∣ t
  · have no : ¬ p ∣ t+2 := by
      intro he
      have h1 : p ∣ 2 := (Nat.dvd_add_iff_right h).mpr he
      exact odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h1)
    exact (Nat.le_of_dvd ht (hp.prime.pow_dvd_of_dvd_mul_right n no dvd)).trans
      (by omega)
  · exact Nat.le_of_dvd (by omega) (hp.prime.pow_dvd_of_dvd_mul_left n h dvd)

theorem notPrimePower {q r t p n : ℕ} (ht : 0 < t) (qr : q < r) (lt : t+2 < q*r)
    (sq : (t+1)^2 = q*r^2 + 1) (hp : p.Prime) (odd : p ≠ 2) : r ≠ p^n := by
  intro e
  have d : p^(n*2) ∣ q*r^2 := by rw [pow_mul, ← e]; exact dvd_mul_left _ _
  have b := primePowerBound ht sq hp odd d
  rw [pow_mul, ← e, pow_two] at b
  exact (Nat.not_lt.mpr (Nat.mul_le_mul_right r qr.le)) (b.trans_lt lt)

/-- The arithmetic exception at q = 3 is impossible since the very first
write, made by the free index 2, occupies position 3. -/
theorem threeOccupied : st (3-2) 3 ≠ 0 := by
  have free : st (2-2) 2 = 0 := by simp [st]
  obtain ⟨u, pos, _, val, least⟩ := choice_free_spec free
  have le : u ≤ 1 := by
    by_contra! bigger
    exact least 1 le_rfl bigger (by simp [st])
  have two : fill (st (2-2)) 2 2 = 3 := val.trans (by omega)
  change st (0+1) 3 ≠ 0
  rw [st_step, two, Function.update_self]
  decide

/-- Square exclusion without a bound on the proposed root or any
non-square hypothesis on q. -/
theorem exclude {q r : ℕ} (hq : 2 ≤ q) (bound : q ≤ 2048) (hit : a q = r)
    (earlier : ∀ i, 2 ≤ i → i ≤ q → st (i-2) i = 0 → a i < i+3) :
    ∀ y : ℕ, y^2 ≠ q * r^2 + 1 := by
  have cert : row q := by
    simpa only [Nat.sub_add_cancel hq] using checked ⟨q-2, by omega⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := cert
  suffices ok : gap q r from fun y e => ok (by rw [← e, Nat.sqrt_eq'])
  rcases shapes hq hit earlier with ⟨f, e|e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨i, hi, le, dv, e⟩
  · rw [e]
    apply g1
    intro he
    rw [he] at f
    exact threeOccupied f
  · rw [e]
    exact g2
  · rw [e]
    exact g3 h
  · rw [e]
    exact g4 h
  · rw [e]
    exact g5 ⟨i, by omega⟩ hi dv

end ShiftTWO

theorem OMA.solution : OMA.R_oeis_a381464_R2_H1_R2_H2_R1.H1 := by
  rintro q r t bound hq qr rt hit _ _ earlier _ _ ⟨_, _, sq⟩
  exact ShiftTWO.exclude hq (by omega) hit
    (fun i hi le => earlier i hi (by omega)) _ sq

