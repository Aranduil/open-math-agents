import OMAReductions.R_oeis_a338985_R1

/-!
# Symmetric powers of two for the oblong prime sum

We use opposite offsets of equal size to preserve the required mean.
An odd centre divisible by all small odd primes ensures that no marked
entry has a prime divisor as small as the diameter of the interval.
A sufficiently large power of two also rules out a square discriminant.

Source: https://oeis.org/A338985
Reduction by @bravehon8690:
https://github.com/lefttosolve2/open-math-agents/blob/322657970efadbab7c8c6f68d8b9d156aa86ad31/reductions/oeis-a338985.R1.lean
-/

open Finset

namespace Oblong

/-- If the discriminant on the lower side were a square, one of two
consecutive integers would absorb the full power of two. -/
private lemma nonsquare {n k z : ℕ} (hn : 1 ≤ n) (big : 2*n+1 < 2^k) :
    z^2 ≠ 1 + 8*n*2^k := by
  intro eq
  have hz : Odd z := by
    apply (Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [eq]
    exact ⟨4*n*2^k, by ring⟩
  obtain ⟨w, rfl⟩ := hz
  have E : w*(w+1) = 2*n*2^k := by nlinarith only [eq]
  have div : 2^k ∣ w*(w+1) := by rw [E]; exact dvd_mul_left _ _
  have pos : 0 < w := by
    by_contra! h
    have : 0 < 2*n*2^k := by positivity
    rw [show w = 0 by omega, zero_mul] at E
    omega
  have bound : 2^k ≤ w+1 := by
    by_cases hw : Odd w
    · have co : Nat.Coprime (2^k) w := (Nat.coprime_two_left.mpr hw).pow_left k
      exact Nat.le_of_dvd (by omega) (co.dvd_mul_left.mp div)
    · have he : Odd (w+1) := by rw [Nat.odd_iff] at hw ⊢; omega
      have co : Nat.Coprime (2^k) (w+1) := (Nat.coprime_two_left.mpr he).pow_left k
      have := Nat.le_of_dvd pos (co.dvd_mul_right.mp div)
      omega
  have h := Nat.mul_le_mul_left w bound
  rw [E] at h
  have := Nat.le_of_mul_le_mul_right h (by positivity : 0 < 2^k)
  omega

/-- A small odd prime would have to divide the offset. The prime two is
excluded by parity of the centre. -/
private lemma rough {C W s k : ℕ} (hc : Odd C) (hs : s + 2^k = C ∨ C + 2^k = s)
    (hk : 0 < k) (cover : ∀ p : ℕ, Odd p → p ≤ 2*W → p ∣ C) :
    ∀ p : ℕ, p.Prime → p ∣ s → 2*W < p := by
  intro p hp hps
  by_contra! small
  rcases hp.eq_two_or_odd with e | hodd
  · subst p
    have hev : 2 ∣ 2^k := dvd_pow_self _ hk.ne'
    rw [Nat.odd_iff] at hc
    omega
  · have d := cover p (Nat.odd_iff.mpr hodd) small
    have hdiv : p ∣ 2^k := by
      rcases hs with h | h
      · rw [show 2^k = C - s by rw [← h, Nat.add_sub_cancel_left]]
        exact Nat.dvd_sub d hps
      · rw [show 2^k = s - C by rw [← h, Nat.add_sub_cancel_left]]
        exact Nat.dvd_sub hps d
    have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdiv)
    omega

private lemma coprime_interval {C W s j : ℕ}
    (hs : s ∈ Icc (C-W) (C+W)) (hj : j ∈ Icc (C-W) (C+W)) (ne : j ≠ s)
    (rp : ∀ p : ℕ, p.Prime → p ∣ s → 2*W < p) : Nat.Coprime s j := by
  rw [mem_Icc] at hs hj
  apply Nat.coprime_of_dvd
  intro p hp dv dj
  have := rp p hp dv
  rcases lt_or_gt_of_ne ne with h | h
  · have := Nat.le_of_dvd (show 0 < s-j by omega) (Nat.dvd_sub dv dj)
    omega
  · have := Nat.le_of_dvd (show 0 < j-s by omega) (Nat.dvd_sub dj dv)
    omega

end Oblong

open Oblong

theorem OMA.solution : OMA.R_oeis_a338985_R1.H1 := by
  intro n hn
  let D (i : ℕ) : ℕ := 2^(4*n+i)
  let W := D n
  have mono : StrictMono D := by
    intro i j hij
    exact pow_lt_pow_right₀ (by decide : (1 : ℕ) < 2) (show 4*n+i < 4*n+j by omega)
  have width : 4*n ≤ 2*W := by
    unfold W D
    have := Nat.lt_two_pow_self (n := 4*n+n)
    omega
  have offsets (i : ℕ) (hi : i ∈ range n) : 2*n+1 < D i ∧ D i ≤ W := by
    refine ⟨?_, (mono (mem_range.mp hi)).le⟩
    unfold D
    have := Nat.lt_two_pow_self (n := 4*n+i)
    omega
  let t := ∏ i ∈ range (2*W+1), (2*i+1)
  have ht : Odd t := by
    unfold t
    rw [← Nat.coprime_two_left, Nat.coprime_prod_right_iff]
    intro i _
    exact Nat.coprime_two_left.mpr ⟨i, rfl⟩
  have htpos : 0 < t := prod_pos (fun i _ => by omega)
  have htd (i : ℕ) (hi : i ≤ 2*W) : 2*i+1 ∣ t :=
    dvd_prod_of_mem (fun i : ℕ => 2*i+1) (mem_range.mpr (show i < 2*W+1 by omega))
  let C := t*(2*n*t+1)
  have hC : W+2 ≤ C := by
    have := Nat.le_of_dvd htpos (htd W (by omega))
    have := Nat.le_mul_of_pos_right t (show 0 < 2*n*t+1 by omega)
    unfold C
    omega
  have oddC : Odd C := ht.mul (show Odd (2*n*t+1) from ⟨n*t, by ring⟩)
  have cover (p : ℕ) (hp : Odd p) (small : p ≤ 2*W) : p ∣ C := by
    obtain ⟨i, rfl⟩ := hp
    exact (htd i (by omega)).trans (dvd_mul_right _ _)
  let low (i : ℕ) := C - D i
  let high (i : ℕ) := C + D i
  let S := (range n).image low ∪ (range n).image high
  let U := Icc (C-W) (C+W)
  let M := ∏ j ∈ U \ S, j
  have inj : Set.InjOn low (↑(range n)) := by
    intro i hi j hj e
    have := offsets i hi
    have := offsets j hj
    apply mono.injective
    unfold low at e
    omega
  have inj' : Function.Injective high :=
    fun _ _ e => mono.injective (Nat.add_left_cancel e)
  have disj : Disjoint ((range n).image low) ((range n).image high) := by
    rw [Finset.disjoint_left]
    intro s hl hh
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hl
    obtain ⟨j, hj, e⟩ := mem_image.mp hh
    have := offsets j hj
    unfold low high at e
    omega
  have info (s : ℕ) (hs : s ∈ S) : ∃ i ∈ range n, s = low i ∨ s = high i := by
    rcases mem_union.mp hs with h | h
    · obtain ⟨i, hi, e⟩ := mem_image.mp h
      exact ⟨i, hi, Or.inl e.symm⟩
    · obtain ⟨i, hi, e⟩ := mem_image.mp h
      exact ⟨i, hi, Or.inr e.symm⟩
  have sub : S ⊆ U := by
    intro s hs
    obtain ⟨i, hi, e⟩ := info s hs
    have := offsets i hi
    unfold low high at e
    exact mem_Icc.mpr (by omega)
  have hM : 0 < M := by
    apply prod_pos
    intro j hj
    have := mem_Icc.mp (mem_sdiff.mp hj).1
    omega
  refine ⟨t, C-W, C+W, M, S, by omega, hM, sub, ?_, ?_, ?_, ?_, ?_⟩
  · unfold S
    rw [card_union_of_disjoint disj, card_image_of_injOn inj, card_image_of_injective _ inj',
      card_range, two_mul]
  · unfold S
    rw [sum_union disj, sum_image inj, sum_image inj'.injOn, ← sum_add_distrib]
    calc
      _ = ∑ _i ∈ range n, 2*C := by
        apply sum_congr rfl
        intro i hi
        have := offsets i hi
        unfold low high
        omega
      _ = 2*n*(t*(2*n*t+1)) := by
        rw [sum_const, smul_eq_mul, card_range]
        unfold C
        ring
  · intro j hj nj
    exact dvd_prod_of_mem (fun j : ℕ => j) (mem_sdiff.mpr ⟨hj, nj⟩)
  · intro s hs
    obtain ⟨i, hi, e⟩ := info s hs
    have bounds := offsets i hi
    have side : s + D i = C ∨ C + D i = s := by
      unfold low high at e
      omega
    have rp := rough (k := 4*n+i) oddC side (by omega) cover
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
    · apply Nat.coprime_of_dvd
      intro p hp dv d2
      have := rp p hp dv
      have := Nat.le_of_dvd (show 0 < 2*n by omega) d2
      omega
    · unfold M
      rw [Nat.coprime_prod_right_iff]
      intro j hj
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hj
      exact coprime_interval (C := C) (W := W) (sub hs) h1 (fun e => h2 (e.symm ▸ hs)) rp
    · apply Nat.coprime_of_dvd
      intro p hp dv df
      have := hp.dvd_factorial.mp df
      have := rp p hp dv
      omega
  · intro s hs z eq
    have identity : (4*n*t+1)^2 = 8*n*C + 1 := by unfold C; ring
    rw [identity] at eq
    obtain ⟨i, hi, e⟩ := info s hs
    have bounds := offsets i hi
    rcases e with rfl | rfl
    · unfold low at eq
      have decomp : 8*n*(C-D i) + 8*n*D i = 8*n*C := by
        rw [← mul_add, Nat.sub_add_cancel (by omega)]
      apply nonsquare (k := 4*n+i) hn bounds.1
      change z^2 = 1 + 8*n*D i
      omega
    · unfold high at eq
      rw [mul_add] at eq
      have := Nat.mul_le_mul_right (D i) (show 2 ≤ 8*n by omega)
      omega
