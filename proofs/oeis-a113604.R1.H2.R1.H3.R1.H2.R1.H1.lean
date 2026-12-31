import OMAReductions.R_oeis_a113604_R1_H2_R1_H3_R1_H2_R1

/-!
For positive starts below 9848 not divisible by 3, 29 iterations suffice.
The only starts needing all 29 are 2896 and 2905. Their paths meet at 2921.
The next start 9848 takes 32 iterations. Candidate primality is checked
by coprimality with a factorial, with an exact fallback outside its range.
-/

namespace PrimeHops
open OMA.S_oeis_a113604

-- Between b and b² one gcd tests all possible small prime factors.
private lemma window {b n : ℕ} (hb : 1 ≤ b) (lo : b < n) (hi : n ≤ b*b) :
    n.gcd b.factorial = 1 ↔ n.Prime := by
  constructor
  · intro h
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    rw [sq] at hsq
    have hle : n.minFac ≤ b := by
      by_contra! big
      exact (Nat.not_lt_of_ge (hsq.trans hi)) (Nat.mul_self_lt_mul_self big)
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hp.pos hle)
    rw [h] at hd
    exact hp.not_dvd_one hd
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => lo.not_ge (hp.dvd_factorial.mp h))

private def test (x : ℕ) : Bool :=
  if 120 < x ∧ x ≤ 14400 then Nat.beq (x.gcd (Nat.factorial 120)) 1 else decide x.Prime

private lemma prime_iff (x : ℕ) : test x = true ↔ x.Prime := by
  unfold test
  split
  next h => rw [Nat.beq_eq]; exact window (b := 120) (by decide) h.1 h.2
  next => exact decide_eq_true_iff

private def digits : ℕ → ℕ → ℕ
  | 0,x => (Nat.digits 10 x).sum
  | k+1,x => x%10 + digits k (x/10)

private lemma digits_eq (k x : ℕ) : digits k x = (Nat.digits 10 x).sum := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [digits, ih]
    by_cases h : x = 0
    · simp [h]
    · rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < x), List.sum_cons]

-- The budget counts tested entries, including the starting value.
private def run : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1,x => test x || run k (x+digits 5 x)

private theorem within (k x : ℕ) :
    run k x = true ↔ ∃ i < k, (f^[i] x).Prime := by
  induction k generalizing x with
  | zero => simp [run]
  | succ k ih =>
    rw [run, Bool.or_eq_true, prime_iff, digits_eq,
        show x+(Nat.digits 10 x).sum = f x by rfl, ih]
    constructor
    · rintro (h|⟨i,hi,hp⟩)
      · exact ⟨0, by omega, h⟩
      · exact ⟨i+1, by omega, by rwa [Function.iterate_succ_apply]⟩
    · rintro ⟨_|i,hi,hp⟩
      · exact Or.inl hp
      · exact Or.inr ⟨i, by omega, by rwa [Function.iterate_succ_apply] at hp⟩

private def good (n : ℕ) : Bool :=
  Nat.beq (n%3) 0 || Nat.beq n 2896 || Nat.beq n 2905 || run 29 n

private def band (a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => good (a+k) && band a k

private lemma block {a k n : ℕ} (h : band a k = true) (lo : a ≤ n)
    (hi : n < a+k) : good n = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [band, Bool.and_eq_true] at h
    by_cases e : n = a+k
    · rw [e]; exact h.1
    · exact ih h.2 (by omega)

private def pages : ℕ → Bool
  | 0 => true
  | r+1 => band (512*r) 512 && pages r

private lemma readPages {k n : ℕ} (h : pages k = true) (hi : n < 512*k) :
    good n = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [pages, Bool.and_eq_true] at h
    by_cases ht : n < 512*k
    · exact ih h.2 ht
    · exact block h.1 (by omega) (by omega)

set_option maxHeartbeats 3000000 in
private theorem table : pages 19 = true := by decide +kernel

private theorem tailBand : band 9728 120 = true := by decide +kernel

private theorem tough : run 29 2896 = false ∧ run 30 2896 = true ∧
    run 29 2905 = false ∧ run 30 2905 = true ∧
    run 32 9848 = false ∧ run 33 9848 = true := by decide +kernel

private lemma first {n k : ℕ} (h : run k n = false) (h' : run (k+1) n = true) :
    IsLeast {i : ℕ | (f^[i] n).Prime} k := by
  have low : ∀ i, (f^[i] n).Prime → k ≤ i := by
    intro i hi
    by_contra! e
    have err := (within _ _).mpr ⟨i,e,hi⟩
    rw [h] at err
    exact (by decide : false ≠ true) err
  obtain ⟨i,hi,pr⟩ := (within _ _).mp h'
  have : i = k := le_antisymm (by omega) (low i pr)
  exact ⟨this ▸ pr, fun j hj => low j hj⟩

theorem extreme :
    IsLeast {i : ℕ | (f^[i] 2896).Prime} 29 ∧
    IsLeast {i : ℕ | (f^[i] 2905).Prime} 29 ∧
    IsLeast {i : ℕ | (f^[i] 9848).Prime} 32 := by
  obtain ⟨a,b,c,d,e,g⟩ := tough
  exact ⟨first a b, first c d, first e g⟩

theorem fast {n : ℕ} (hn : ¬ 3 ∣ n) (hi : n < 9848)
    (h₁ : n ≠ 2896) (h₂ : n ≠ 2905) : ∃ i ≤ 28, (f^[i] n).Prime := by
  have h : good n = true := by
    by_cases h : n < 9728
    · exact readPages table h
    · exact block tailBand (by omega) hi
  simp only [good, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with ((h|h)|h)|h
  · exact False.elim (hn (Nat.dvd_of_mod_eq_zero h))
  · contradiction
  · contradiction
  · obtain ⟨i,hit,pp⟩ := (within _ _).mp h
    exact ⟨i,by omega,pp⟩

theorem bounded {n : ℕ} (hn : ¬ 3 ∣ n) (hi : n < 9848) :
    ∃ i ≤ 29, (f^[i] n).Prime := by
  by_cases h : n = 2896
  · subst n
    exact ⟨29,le_rfl,extreme.1.1⟩
  by_cases e : n = 2905
  · subst n
    exact ⟨29,le_rfl,extreme.2.1.1⟩
  obtain ⟨i,he,hp⟩ := fast hn hi h e
  exact ⟨i,by omega,hp⟩

end PrimeHops

theorem OMA.solution : OMA.R_oeis_a113604_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n _ hi h
  have hn : ¬ 3 ∣ n := (h 0).1
  obtain ⟨i, _, hp⟩ := PrimeHops.bounded hn (by omega)
  exact ⟨i,hp⟩
