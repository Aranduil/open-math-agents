import OMAStatements.S_oeis_a308643

open OMA.S_oeis_a308643

private lemma teq (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) : third p q + p + q = p * q := by
  have hm : 1 ≤ (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
  unfold third; zify [show 1 ≤ p by omega, show 1 ≤ q by omega, hm]; ring

private lemma termP (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hne : p ≠ q)
    (hr : (third p q).Prime) : IsTerm (p * q * third p q) := by
  let r := third p q; change r.Prime at hr; change IsTerm (p * q * r)
  have hp3 := hp.odd_iff.mp hop; have hq3 := hq.odd_iff.mp hoq
  have he : r + p + q = p * q := teq p q hp3 hq3
  have ⟨hpr, hqr⟩ : p < r ∧ q < r := by
    have ha : 3 ≤ (p : ℤ) := by exact_mod_cast hp3
    have hb : 3 ≤ (q : ℤ) := by exact_mod_cast hq3
    zify at he hne ⊢
    have : (p : ℤ) + q ≥ 7 := by omega
    constructor <;> nlinarith
  have pcop {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (h : a ≠ b) : a.Coprime b :=
    ha.coprime_iff_not_dvd.mpr fun d => h ((hb.dvd_iff_eq ha.ne_one).mp d).symm
  have hcr : (p * q).Coprime r := Nat.coprime_mul_iff_left.mpr ⟨pcop hp hr hpr.ne, pcop hq hr hqr.ne⟩
  have hpos : 1 < p * q := by nlinarith
  refine ⟨(hop.mul hoq).mul (hr.odd_of_ne_two (by omega)),
    (Nat.squarefree_mul hcr).mpr ⟨(Nat.squarefree_mul (pcop hp hq hne)).mpr ⟨hp.squarefree, hq.squarefree⟩, hr.squarefree⟩,
    by nlinarith [hr.two_le], Nat.not_prime_mul (by omega) hr.ne_one, ?_⟩
  rw [Nat.primeFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero, Nat.primeFactors_mul hp.ne_zero hq.ne_zero,
    hp.primeFactors, hq.primeFactors, hr.primeFactors,
    show ({p} ∪ {q} ∪ {r} : Finset ℕ) = {p, q, r} by ext; simp,
    Finset.sum_insert (by simp [hne, hpr.ne]), Finset.sum_insert (by simp [hqr.ne]), Finset.sum_singleton,
    show p + (q + r) = p * q by omega]
  exact dvd_mul_right _ _

theorem OMA.solution : type_of% @OMA.S_oeis_a308643.main := by
  refine ⟨termP, fun hd p hp hop => ?_⟩
  have hp3 := hp.odd_iff.mp hop
  let a : Fin 2 → ℕ := fun i => if i = 0 then 1 else p - 1
  let b : Fin 2 → ℤ := fun i => if i = 0 then 0 else -(p : ℤ)
  have hi := hd 2 a b (fun i => by fin_cases i <;> simp [a] <;> omega) fun l hl => ⟨1, fun i => by
    have hn : ¬ (l : ℤ) ∣ (1 : ℤ) := fun h => hl.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h))
    fin_cases i
    · simpa [a, b] using hn
    · change ¬ (l : ℤ) ∣ (a 1 : ℤ) * (1 : ℤ) + b 1
      rw [show (a 1 : ℤ) * (1 : ℤ) + b 1 = -1 by simp [a, b, Nat.cast_sub (show 1 ≤ p by omega)]; ring, Int.dvd_neg]; exact hn⟩
  refine Set.infinite_of_not_bddAbove (not_bddAbove_iff.mpr fun B => ?_)
  obtain ⟨q, hq, hbig⟩ := not_bddAbove_iff.mp hi.not_bddAbove (max B (p + 2))
  have hB : B < q := (le_max_left _ _).trans_lt hbig
  have hpq : p + 2 < q := (le_max_right _ _).trans_lt hbig
  change ∀ i, (((a i : ℤ) * (q : ℤ) + b i).toNat).Prime at hq
  have hqp : q.Prime := by simpa [a, b] using hq 0
  have he := teq p q hp3 (by omega)
  have he' : (a 1 : ℤ) * (q : ℤ) + b 1 = (third p q : ℤ) := by
    simp [a, b, Nat.cast_sub (show 1 ≤ p by omega)]; zify at he; linarith
  have hr : (third p q).Prime := by have h := hq 1; rw [he'] at h; simpa using h
  have hoq := hqp.odd_iff.mpr (by omega)
  refine ⟨p * q * third p q, ⟨q, hqp, hoq, by omega, hr, rfl, termP p q hp hqp hop hoq (by omega) hr⟩, ?_⟩
  have : q ≤ p * q := by nlinarith
  have : p * q ≤ p * q * third p q := by nlinarith [hr.two_le]
  omega
