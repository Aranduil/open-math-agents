import OMAReductions.R_oeis_a303255_R1_H2_R1_H2_R1

-- Credit: @atx-xxb
-- Source: https://oeis.org/A303255

/-!
Every starting point from 1 to 100000 reaches 1. For any nontrivial cycle,
a ten-step affine sieve restricts the least element to 64 classes
modulo 1024, and a separate argument excludes multiples of 3.
-/

namespace OMA.R_oeis_a303255_R1_H2_R1_H2_R1_H2_R1
open Function OMA.S_oeis_a303255

/- For n ≡ 3 (mod 4), test the iterates numbered 0 through 220.
The ten blocks keep kernel memory usage bounded. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
lemma small_descent (n : ℕ) (hr : n % 4 = 3) (hn : n ≤ 100000) :
    ∃ i : ℕ, collatz^[i] n < n := by
  let check (b : ℕ) := Nat.rec (motive := fun _ => ℕ → Bool)
    (fun _ => false) (fun _ recStep x => decide (x < b) || recStep (collatz x))
  have cert : ∀ (k : Fin 10) (i : Fin 25) (j : Fin 100),
      let b := 4 * (2500 * k.val + 100 * i.val + j.val) + 3
      check b 221 b = true := by
    unfold check
    intro k
    fin_cases k <;> decide +kernel
  have sound (d x : ℕ) (h : check n d x = true) : ∃ i : ℕ, collatz^[i] x < n := by
    induction d generalizing x with
    | zero => contradiction
    | succ d ih =>
      change (decide (x < n) || check n d (collatz x)) = true at h
      rcases Bool.or_eq_true_iff.mp h with lt | step
      · exact ⟨0, of_decide_eq_true lt⟩
      obtain ⟨i, hi⟩ := ih _ step
      exact ⟨i + 1, hi⟩
  have h := cert ⟨n / 10000, by omega⟩ ⟨n / 400 % 25, by omega⟩ ⟨n / 4 % 100, by omega⟩
  change check (4 * (2500 * (n / 10000) + 100 * (n / 400 % 25) + n / 4 % 100) + 3) 221 _ = true at h
  rw [show 4 * (2500 * (n / 10000) + 100 * (n / 400 % 25) + n / 4 % 100) + 3 = n by omega] at h
  exact sound 221 n h

/-- A drop, even after a long excursion above the bound, suffices for strong induction. -/
lemma reaches_one (n : ℕ) (pos : 1 ≤ n) (bound : n ≤ 100000) :
    ∃ i : ℕ, collatz^[i] n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases base : n = 1
    · exact ⟨0, base⟩
    have drop : ∃ j : ℕ, collatz^[j] n < n := by
      by_cases even : n % 2 = 0
      · refine ⟨1, ?_⟩
        simp only [iterate_one, collatz, if_pos even]
        omega
      by_cases hr : n % 4 = 3
      · exact small_descent n hr bound
      refine ⟨3, ?_⟩
      change collatz (collatz (collatz n)) < n
      have h₁ : (3*n+1)%2 = 0 := by omega
      have h₂ : (3*n+1)/2%2 = 0 := by omega
      simp only [collatz, if_neg even, if_pos h₁, if_pos h₂]
      omega
    have positive (j : ℕ) : 1 ≤ collatz^[j] n := by
      induction j with
      | zero => exact pos
      | succ j hj =>
        rw [iterate_succ_apply', collatz]
        split <;> omega
    obtain ⟨j, hj⟩ := drop
    obtain ⟨k, hk⟩ := ih _ hj (positive j) (hj.le.trans bound)
    exact ⟨k+j, by rw [iterate_add_apply, hk]⟩

/-- Each periodic orbit above the standard cycle has a least element.
It is odd, is not a multiple of three, and is 3 modulo 4. -/
lemma cycle_minimum {m p : ℕ} (hm : 4 < m) (hp : 1 ≤ p)
    (h : IsPeriodicPt collatz p m) :
    ∃ n : ℕ, n ≤ m ∧ 1 < n ∧ n % 4 = 3 ∧ n % 3 ≠ 0 ∧
      IsPeriodicPt collatz p n ∧ ∀ i : ℕ, n ≤ collatz^[i] n := by
  classical
  have ex : ∃ n, ∃ t : ℕ, collatz^[t] m = n := ⟨m, 0, rfl⟩
  let n := Nat.find ex
  obtain ⟨t, ht⟩ := Nat.find_spec ex
  change collatz^[t] m = n at ht
  have least (i : ℕ) : n ≤ collatz^[i] m := Nat.find_min' ex ⟨i, rfl⟩
  have low (i : ℕ) : n ≤ collatz^[i] n := by
    rw [← ht, ← iterate_add_apply]
    rw [ht]
    exact least _
  have back : collatz^[p*t - t] n = m := by
    rw [← ht, ← iterate_add_apply, Nat.sub_add_cancel (by simpa using Nat.mul_le_mul_right t hp)]
    exact (h.mul_const t).eq
  have gt : 1 < n := by
    by_contra! hsmall
    have h3 : IsPeriodicPt collatz 3 n := by interval_cases n <;> decide
    have r := (h3.iterate_mod_apply (p*t-t)).trans back
    have bound : ∀ a : Fin 2, ∀ b : Fin 3, collatz^[b.val] a.val ≤ 4 := by decide
    have small := bound ⟨n, by omega⟩ ⟨(p*t-t)%3, by omega⟩
    change collatz^[(p*t-t)%3] n ≤ 4 at small
    omega
  have odd : n % 2 = 1 := by
    have h1 := low 1
    simp only [iterate_one, collatz] at h1
    split at h1 <;> omega
  have h4 : n % 4 = 3 := by
    by_contra bad
    have h3 := low 3
    change n ≤ collatz (collatz (collatz n)) at h3
    have ha : (3*n+1)%2 = 0 := by omega
    have hb : (3*n+1)/2%2 = 0 := by omega
    simp [collatz, odd, ha, hb] at h3
    omega
  have per : IsPeriodicPt collatz p n := ht ▸ h.apply_iterate t
  have nonzero (j : ℕ) : collatz^[j+1] n % 3 ≠ 0 := by
    induction j with
    | zero => simp [collatz, odd]
    | succ j ih =>
      rw [iterate_succ_apply']
      rw [collatz]
      split <;> omega
  have hmod := nonzero (p-1)
  rw [Nat.sub_add_cancel hp, per.eq] at hmod
  exact ⟨n, least 0, gt, h4, hmod, per, low⟩

/- Test the first ten halving steps on affine progressions of stride 1024. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma sieve (n : ℕ) (big : 1024 ≤ n) (hr : n % 4 = 3)
    (least : ∀ i : ℕ, n ≤ collatz^[i] n) :
    n % 1024 ∈ [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] := by
  let T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
  have orbit (i : ℕ) : ∃ k : ℕ, T^[i] n = collatz^[k] n := by
    induction i with
    | zero => exact ⟨0, rfl⟩
    | succ i ih =>
      obtain ⟨k, hk⟩ := ih
      rw [iterate_succ_apply', hk]
      by_cases h : collatz^[k] n % 2 = 0
      · exact ⟨k+1, by rw [iterate_succ_apply']; simp [T, collatz, h]⟩
      · refine ⟨(k+1)+1, ?_⟩
        rw [iterate_succ_apply', iterate_succ_apply']
        have he : (3 * collatz^[k] n + 1) % 2 = 0 := by omega
        simp [T, collatz, h, he]
  have affine (i x b : ℕ) (hb : 2^i ∣ b) :
      ∃ a : ℕ, ∀ q : ℕ, T^[i] (x+b*q) = T^[i] x + a*q := by
    induction i generalizing x b with
    | zero => exact ⟨b, fun _ => rfl⟩
    | succ i ih =>
      obtain ⟨c, hc⟩ := hb
      let d := 2^i * c
      have hd : b = 2*d := by rw [hc, pow_succ', mul_assoc]
      by_cases h : x % 2 = 0
      · obtain ⟨a, ha⟩ := ih (T x) d (dvd_mul_right _ _)
        refine ⟨a, fun q => ?_⟩
        have he : T (x+b*q) = T x + d*q := by
          rw [hd, mul_assoc]
          simp only [T, if_pos h]
          split <;> omega
        rw [iterate_succ_apply, he, ha, iterate_succ_apply]
      · obtain ⟨a, ha⟩ := ih (T x) (3*d) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
        refine ⟨a, fun q => ?_⟩
        have he : T (x+b*q) = T x + 3*d*q := by
          rw [hd, mul_assoc 2 d q, mul_assoc 3 d q]
          simp only [T, if_neg h]
          split <;> omega
        rw [iterate_succ_apply, he, ha, iterate_succ_apply]
  have cert : ∀ z : Fin 256,
      let r := 4 * z.val + 3
      r ∈ [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] ∨
      ∃ i : Fin 11, T^[i.val] r ≤ r ∧ T^[i.val] (r+1024) < T^[i.val] r + 1024 := by
    unfold T
    decide +kernel
  let r := n % 1024
  have h := cert ⟨r / 4, by dsimp [r]; omega⟩
  dsimp only at h
  rw [show 4 * (r / 4) + 3 = r by dsimp [r]; omega] at h
  rcases h with ok | ⟨i, lo, hi⟩
  · exact ok
  have hd : 2^i.val ∣ 1024 := pow_dvd_pow 2 (show i.val ≤ 10 by omega)
  obtain ⟨a, ha⟩ := affine i.val r 1024 hd
  have h1 := ha 1
  simp only [mul_one] at h1
  have small : a < 1024 := by omega
  obtain ⟨k, hk⟩ := orbit i.val
  have low : n ≤ T^[i.val] n := hk.symm ▸ least k
  have hq := ha (n / 1024)
  rw [show r + 1024 * (n / 1024) = n from Nat.mod_add_div n 1024] at hq
  have := Nat.mul_lt_mul_of_pos_right small (show 0 < n / 1024 by omega)
  dsimp [r] at *
  omega

/-- No bound on the period is needed. -/
lemma no_return (m p : ℕ) (hm : 4 < m) (bound : m ≤ 100000) (hp : 1 ≤ p) :
    collatz^[p] m ≠ m := by
  intro loop
  obtain ⟨n, le, gt, _, _, _, low⟩ := cycle_minimum hm hp loop
  obtain ⟨i, hi⟩ := reaches_one n gt.le (le.trans bound)
  exact gt.not_ge ((low i).trans_eq hi)

def H1 : Prop :=
  ∀ n p : ℕ, 100000 < n → n % 3 = 1 →
    n % 1024 ∈ [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] →
    1 ≤ p → collatz^[p] n = n → ∃ i : ℕ, collatz^[i] n < n

def H2 : Prop :=
  ∀ n p : ℕ, 100000 < n → n % 3 = 2 →
    n % 1024 ∈ [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] →
    1 ≤ p → collatz^[p] n = n → ∃ i : ℕ, collatz^[i] n < n

theorem main : H1 → H2 → OMA.R_oeis_a303255_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ m p hm _ hp loop
  obtain ⟨n, _, gt, hr, hmod, per, low⟩ := cycle_minimum (m := m) (by omega) hp loop
  have big : 100000 < n := by
    by_contra! small
    obtain ⟨i, hi⟩ := reaches_one n gt.le small
    exact gt.not_ge ((low i).trans_eq hi)
  have allowed := sieve n (by omega) hr low
  have down : ∃ i : ℕ, collatz^[i] n < n := by
    rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h
    · exact h₁ n p big h allowed hp per.eq
    · exact h₂ n p big h allowed hp per.eq
  obtain ⟨i, hi⟩ := down
  exact (low i).not_gt hi

end OMA.R_oeis_a303255_R1_H2_R1_H2_R1_H2_R1
