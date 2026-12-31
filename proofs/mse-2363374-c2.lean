import OMAStatements.S_mse_2363374_c2
import Mathlib

namespace OMA.P_mse_2363374_c2

open OMA.S_mse_2363374_c2 MvPolynomial

private lemma coeff_X_nonneg (i : Fin 2) (d : Fin 2 →₀ ℕ) :
    0 ≤ coeff d (X i : MvPolynomial (Fin 2) ℤ) := by
  simp only [coeff_X]; split_ifs <;> norm_num

private lemma coeff_nonneg (n : ℕ) (d : Fin 2 →₀ ℕ) : 0 ≤ coeff d (seq n) := by
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    match n with
    | 0 => simp [seq]
    | 1 => exact coeff_X_nonneg 0 d
    | 2 => exact coeff_X_nonneg 1 d
    | k + 3 =>
      rw [show seq (k + 3) = seq (k + 2) + seq (k + 1) * seq (k + 1) by simp [seq, sq]]
      rw [coeff_add, coeff_mul]
      exact add_nonneg (ih (k + 2) (by omega) d)
        (Finset.sum_nonneg fun p _ => mul_nonneg (ih (k + 1) (by omega) p.1) (ih (k + 1) (by omega) p.2))

private lemma coeff_sq_nonneg {f : MvPolynomial (Fin 2) ℤ} (hf : ∀ d, 0 ≤ coeff d f)
    (d : Fin 2 →₀ ℕ) : 0 ≤ coeff d (f ^ 2) := by
  rw [sq, coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hf p.2)

private lemma mem_support_add_of_nonneg {f g : MvPolynomial (Fin 2) ℤ}
    (hf : ∀ d, 0 ≤ coeff d f) (hg : ∀ d, 0 ≤ coeff d g) (d : Fin 2 →₀ ℕ) :
    d ∈ (f + g).support ↔ d ∈ f.support ∨ d ∈ g.support := by
  simp only [mem_support_iff, coeff_add]
  have h1 := hf d; have h2 := hg d; omega

private lemma mem_support_sq_of_nonneg {f : MvPolynomial (Fin 2) ℤ}
    (hf : ∀ d, 0 ≤ coeff d f) (d : Fin 2 →₀ ℕ) :
    d ∈ (f ^ 2).support ↔ ∃ d1 ∈ f.support, ∃ d2 ∈ f.support, d1 + d2 = d := by
  simp only [mem_support_iff, sq, coeff_mul]
  constructor
  · intro hne
    by_contra hno
    push Not at hno
    apply hne
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : coeff p.1 f = 0
    · simp [h1]
    · have : coeff p.2 f = 0 := by_contra fun hc => hno p.1 h1 p.2 hc hp
      simp [this]
  · rintro ⟨d1, hd1, d2, hd2, hsum⟩
    have hpos : 0 < coeff d1 f * coeff d2 f :=
      mul_pos (lt_of_le_of_ne (hf d1) (Ne.symm hd1)) (lt_of_le_of_ne (hf d2) (Ne.symm hd2))
    have hmem : (d1, d2) ∈ Finset.HasAntidiagonal.antidiagonal d :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum
    have hle : coeff d1 f * coeff d2 f ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d, coeff x.1 f * coeff x.2 f :=
      Finset.single_le_sum (f := fun x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => coeff x.1 f * coeff x.2 f)
        (fun p _ => mul_nonneg (hf p.1) (hf p.2)) hmem
    omega

private def triPred (c k : ℕ) (x y : ℕ) : Prop :=
  ∃ i : ℕ, x = 2 * i ∧ i ≤ k ∧ (if i = 0 then 1 else 0) ≤ y ∧ y ≤ c * (k - i)

private lemma mk_pair (d : Fin 2 →₀ ℕ) (x y : ℕ) :
    d 0 = x ∧ d 1 = y ↔ d = Finsupp.single 0 x + Finsupp.single 1 y := by
  constructor
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1]
  · intro h; rw [h]; simp

private lemma tri_pair_iff {c k : ℕ} (hk : 1 ≤ k) (d : Fin 2 →₀ ℕ)
    (Pprev : (Fin 2 →₀ ℕ) → Prop) (Pseed : (Fin 2 →₀ ℕ) → Prop)
    (hprev_sub : ∀ e, Pprev e → triPred c (2 * k) (e 0) (e 1))
    (hprev_01 : ∀ e, e 0 = 0 → e 1 = 1 → Pprev e)
    (hprev_y0 : ∀ e i, 1 ≤ i → i ≤ k → e 0 = 2 * i → e 1 = 0 → Pprev e)
    (hseed_iff : ∀ e, Pseed e ↔ triPred c k (e 0) (e 1)) :
    (Pprev d ∨ ∃ d1, Pseed d1 ∧ ∃ d2, Pseed d2 ∧ d1 + d2 = d) ↔
      triPred c (2 * k) (d 0) (d 1) := by
  constructor
  · rintro (hp | ⟨d1, h1, d2, h2, rfl⟩)
    · exact hprev_sub d hp
    · obtain ⟨i1, hx1, hi1, hl1, hu1⟩ := (hseed_iff d1).mp h1
      obtain ⟨i2, hx2, hi2, hl2, hu2⟩ := (hseed_iff d2).mp h2
      refine ⟨i1 + i2, by simp [Finsupp.add_apply]; omega, by omega, ?_, ?_⟩
      · simp only [Finsupp.add_apply]
        split_ifs with h0
        · have : i1 = 0 := by omega
          have : i2 = 0 := by omega
          subst_vars; simp at hl1 hl2; omega
        · omega
      · simp only [Finsupp.add_apply]
        calc d1 1 + d2 1 ≤ c * (k - i1) + c * (k - i2) := add_le_add hu1 hu2
          _ = c * (2 * k - (i1 + i2)) := by rw [← mul_add]; congr 1; omega
  · rintro ⟨I, hx, hI, hl, hu⟩
    by_cases hI0 : I = 0
    · subst hI0; simp only [↓reduceIte, Nat.sub_zero] at hl hu
      by_cases hy1 : d 1 = 1
      · left; exact hprev_01 d (by omega) hy1
      · right
        have hmul2 : c * (2 * k) = 2 * (c * k) := by ring
        have hc1 : 1 ≤ c * k := by
          by_contra hc0; push Not at hc0
          have : c * k = 0 := by omega
          omega
        let j1 := min (c * k) (d 1 - 1)
        let d1 : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 j1
        let d2 : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 (d 1 - j1)
        refine ⟨d1, ?_, d2, ?_, ?_⟩
        · refine (hseed_iff d1).mpr ⟨0, by simp [d1], by omega, ?_, ?_⟩
          · simp only [d1, j1, Finsupp.add_apply, Finsupp.single_apply]; norm_num; omega
          · simp only [d1, j1, Finsupp.add_apply, Finsupp.single_apply]; norm_num
        · refine (hseed_iff d2).mpr ⟨0, by simp [d2], by omega, ?_, ?_⟩
          · simp only [d2, j1, Finsupp.add_apply, Finsupp.single_apply]; norm_num; omega
          · simp only [d2, j1, Finsupp.add_apply, Finsupp.single_apply]; norm_num; omega
        · ext i; fin_cases i <;> simp [d1, d2, j1] <;> omega
    · by_cases hIk : I ≤ k
      · by_cases hy0 : d 1 = 0
        · left; exact hprev_y0 d I (by omega) hIk hx hy0
        · right
          have hmulI : c * (2 * k - I) = c * (k - I) + c * k := by
            rw [← mul_add]; congr 1; omega
          have hcle : c * (k - I) ≤ c * k := Nat.mul_le_mul_left c (Nat.sub_le k I)
          let j1 := min (c * (k - I)) (d 1 - 1)
          let d1 : Fin 2 →₀ ℕ := Finsupp.single 0 (2 * I) + Finsupp.single 1 j1
          let d2 : Fin 2 →₀ ℕ := Finsupp.single 0 0 + Finsupp.single 1 (d 1 - j1)
          refine ⟨d1, ?_, d2, ?_, ?_⟩
          · refine (hseed_iff d1).mpr ⟨I, by simp [d1], hIk, ?_, ?_⟩
            · simp only [d1, hI0, ↓reduceIte, zero_le]
            · simp only [d1, j1, Finsupp.add_apply, Finsupp.single_apply]; norm_num
          · refine (hseed_iff d2).mpr ⟨0, by simp [d2], by omega, ?_, ?_⟩
            · simp only [d2, j1, Finsupp.add_apply, Finsupp.single_apply]; norm_num; omega
            · simp only [d2, j1, Finsupp.add_apply, Finsupp.single_apply]; norm_num; omega
          · ext i; fin_cases i <;> simp [d1, d2, j1] <;> omega
      · right
        let d1 : Fin 2 →₀ ℕ := Finsupp.single 0 (2 * k) + Finsupp.single 1 0
        let d2 : Fin 2 →₀ ℕ := Finsupp.single 0 (2 * (I - k)) + Finsupp.single 1 (d 1)
        refine ⟨d1, ?_, d2, ?_, ?_⟩
        · refine (hseed_iff d1).mpr ⟨k, by simp [d1], le_rfl, ?_, ?_⟩
          · simp only [d1, Finsupp.add_apply, Finsupp.single_apply]; norm_num; omega
          · simp only [d1, Finsupp.add_apply, Finsupp.single_apply]; norm_num
        · refine (hseed_iff d2).mpr ⟨I - k, by simp [d2], by omega, ?_, ?_⟩
          · simp only [d2, Finsupp.add_apply, Finsupp.single_apply]; norm_num
            rw [if_neg (by omega)]; exact Nat.zero_le _
          · simp only [d2, Finsupp.add_apply, Finsupp.single_apply]; norm_num
            have : 2 * k - I = k - (I - k) := by omega
            rw [← this]; exact hu
        · ext i; fin_cases i <;> simp [d1, d2] <;> omega

private lemma supp_3 (d : Fin 2 →₀ ℕ) :
    d ∈ (seq 3).support ↔ (d 0 = 0 ∧ d 1 = 1) ∨ (d 0 = 2 ∧ d 1 = 0) := by
  have h3 : seq 3 = X 1 + X 0 ^ 2 := rfl
  rw [h3, mem_support_add_of_nonneg (coeff_X_nonneg 1) (coeff_sq_nonneg (coeff_X_nonneg 0)),
      mem_support_sq_of_nonneg (coeff_X_nonneg 0)]
  simp only [mem_support_iff, coeff_X, ite_ne_right_iff, one_ne_zero, ne_eq,
    not_false_eq_true, and_true]
  constructor
  · rintro (h | ⟨d1, h1, d2, h2, rfl⟩)
    · left; rw [← h]; simp
    · right; rw [← h1, ← h2]; simp
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; refine ⟨Finsupp.single 0 1, rfl, Finsupp.single 0 1, rfl, ?_⟩
      ext i; fin_cases i <;> simp [h0, h1]

private lemma supp_all (m : ℕ) (hm : 1 ≤ m) :
    (∀ d : Fin 2 →₀ ℕ, d ∈ (seq (2 * m + 2)).support ↔ triPred 2 (2 ^ (m - 1)) (d 0) (d 1)) ∧
    (∀ d : Fin 2 →₀ ℕ, d ∈ (seq (2 * m + 3)).support ↔ triPred 1 (2 ^ m) (d 0) (d 1)) := by
  induction m with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      -- m = 1: seq 4 (triPred 2 1) and seq 5 (triPred 1 2)
      have h4 : ∀ d : Fin 2 →₀ ℕ, d ∈ (seq 4).support ↔ triPred 2 1 (d 0) (d 1) := by
        intro d
        rw [show seq 4 = seq 3 + X 1 ^ 2 from rfl,
            mem_support_add_of_nonneg (coeff_nonneg 3) (coeff_sq_nonneg (coeff_X_nonneg 1)),
            mem_support_sq_of_nonneg (coeff_X_nonneg 1), supp_3]
        simp only [mem_support_iff, coeff_X, ite_ne_right_iff, one_ne_zero, ne_eq,
          not_false_eq_true, and_true, triPred]
        constructor
        · rintro ((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨d1, h1, d2, h2, rfl⟩)
          · exact ⟨0, by omega, by omega, by simp; omega, by omega⟩
          · exact ⟨1, by omega, by omega, by simp, by omega⟩
          · rw [← h1, ← h2]; exact ⟨0, by simp, by omega, by simp, by simp⟩
        · rintro ⟨i, hx, hi, hl, hu⟩
          interval_cases i
          · simp only [↓reduceIte] at hl hu
            by_cases hd1 : d 1 = 1
            · left; left; omega
            · have hd2 : d 1 = 2 := by omega
              right; refine ⟨Finsupp.single 1 1, rfl, Finsupp.single 1 1, rfl, ?_⟩
              ext j; fin_cases j <;> simp [hx, hd2]
          · simp only [one_ne_zero, ↓reduceIte] at hl hu
            left; right; omega
      have h5 : ∀ d : Fin 2 →₀ ℕ, d ∈ (seq 5).support ↔ triPred 1 2 (d 0) (d 1) := by
        intro d
        rw [show seq 5 = seq 4 + seq 3 ^ 2 from rfl,
            mem_support_add_of_nonneg (coeff_nonneg 4) (coeff_sq_nonneg (coeff_nonneg 3)),
            mem_support_sq_of_nonneg (coeff_nonneg 3)]
        have h3_tri : ∀ e : Fin 2 →₀ ℕ, e ∈ (seq 3).support ↔ triPred 1 1 (e 0) (e 1) := by
          intro e; rw [supp_3]; simp only [triPred]
          constructor
          · rintro (⟨a, b⟩ | ⟨a, b⟩)
            · exact ⟨0, by omega, by omega, by simp [b], by omega⟩
            · exact ⟨1, by omega, by omega, by simp [b], by omega⟩
          · rintro ⟨i, hx, hi, hl, hu⟩
            interval_cases i
            · simp only [↓reduceIte] at hl hu; left; omega
            · simp only [one_ne_zero, ↓reduceIte] at hl hu; right; omega
        exact (tri_pair_iff (c := 1) (k := 1) le_rfl d
          (fun e => e ∈ (seq 4).support) (fun e => e ∈ (seq 3).support)
          (fun e he => by obtain ⟨i, hx, hi, hl, hu⟩ := (h4 e).mp he; exact ⟨i, hx, by omega, hl, by omega⟩)
          (fun e h0 h1 => (h4 e).mpr ⟨0, by omega, by omega, by simp; omega, by omega⟩)
          (fun e i hi1 hi2 h0 h1 => (h4 e).mpr ⟨i, h0, hi2, by rw [if_neg (by omega)]; omega, by omega⟩)
          h3_tri)
      exact ⟨fun d => by simpa using h4 d, fun d => by simpa using h5 d⟩
    | succ r =>
      obtain ⟨ih_even, ih_odd⟩ := ih (by omega)
      let k : ℕ := 2 ^ r
      have hk_pos : 1 ≤ k := Nat.one_le_two_pow
      have hpe0 : 2 ^ (r + 1 - 1) = k := by simp [k]
      have hpo0 : 2 ^ (r + 1) = 2 * k := by simp [k, pow_succ, mul_comm]
      have hpe1 : 2 ^ (r + 2 - 1) = 2 * k := by simp [k, show r + 2 - 1 = r + 1 by omega, pow_succ, mul_comm]
      have hpo1 : 2 ^ (r + 2) = 2 * (2 * k) := by simp [k, pow_succ]; ring
      rw [hpe0] at ih_even; rw [hpo0] at ih_odd
      have h_even_new : ∀ d : Fin 2 →₀ ℕ,
          d ∈ (seq (2 * (r + 2) + 2)).support ↔ triPred 2 (2 * k) (d 0) (d 1) := by
        intro d
        rw [show seq (2 * (r + 2) + 2) = seq (2 * (r + 1) + 3) + seq (2 * (r + 1) + 2) ^ 2 by
              rw [show 2 * (r + 2) + 2 = (2 * (r + 1) + 1) + 3 by omega]; rfl,
            mem_support_add_of_nonneg (coeff_nonneg _) (coeff_sq_nonneg (coeff_nonneg _)),
            mem_support_sq_of_nonneg (coeff_nonneg _)]
        exact tri_pair_iff (c := 2) (k := k) hk_pos d
          (fun e => e ∈ (seq (2 * (r + 1) + 3)).support)
          (fun e => e ∈ (seq (2 * (r + 1) + 2)).support)
          (fun e he => by obtain ⟨i, hx, hi, hl, hu⟩ := (ih_odd e).mp he; exact ⟨i, hx, hi, hl, by omega⟩)
          (fun e h0 h1 => (ih_odd e).mpr ⟨0, by omega, by omega, by simp; omega, by omega⟩)
          (fun e i hi1 hi2 h0 h1 => (ih_odd e).mpr ⟨i, h0, by omega, by rw [if_neg (by omega)]; omega, by omega⟩)
          ih_even
      have h_odd_new : ∀ d : Fin 2 →₀ ℕ,
          d ∈ (seq (2 * (r + 2) + 3)).support ↔ triPred 1 (2 * (2 * k)) (d 0) (d 1) := by
        intro d
        rw [show seq (2 * (r + 2) + 3) = seq (2 * (r + 2) + 2) + seq (2 * (r + 1) + 3) ^ 2 by
              rw [show 2 * (r + 2) + 3 = (2 * (r + 1) + 2) + 3 by omega]; rfl,
            mem_support_add_of_nonneg (coeff_nonneg _) (coeff_sq_nonneg (coeff_nonneg _)),
            mem_support_sq_of_nonneg (coeff_nonneg _)]
        exact tri_pair_iff (c := 1) (k := 2 * k) (by omega) d
          (fun e => e ∈ (seq (2 * (r + 2) + 2)).support)
          (fun e => e ∈ (seq (2 * (r + 1) + 3)).support)
          (fun e he => by obtain ⟨i, hx, hi, hl, hu⟩ := (h_even_new e).mp he; exact ⟨i, hx, by omega, hl, by omega⟩)
          (fun e h0 h1 => (h_even_new e).mpr ⟨0, by omega, by omega, by simp; omega, by omega⟩)
          (fun e i hi1 hi2 h0 h1 => (h_even_new e).mpr ⟨i, h0, hi2, by rw [if_neg (by omega)]; omega, by omega⟩)
          ih_odd
      exact ⟨fun d => by rw [hpe1]; exact h_even_new d, fun d => by rw [hpo1]; exact h_odd_new d⟩

private lemma card_triPred (c k : ℕ) (_hc : 1 ≤ c) (_hk : 1 ≤ k) (s : Finset (Fin 2 →₀ ℕ))
    (hs : ∀ d, d ∈ s ↔ triPred c k (d 0) (d 1)) :
    2 * s.card = k * (c * k + c + 2) := by
  let T : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (k + 1)).sigma fun i => Finset.Icc (if i = 0 then 1 else 0) (c * (k - i))
  have hbij : s.card = T.card := by
    refine Finset.card_bij (fun d _ => (⟨d 0 / 2, d 1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_
    · intro d hd
      obtain ⟨i, hx, hi, hl, hu⟩ := (hs d).mp hd
      have hdiv : d 0 / 2 = i := by omega
      simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc, hdiv]
      exact ⟨by omega, hl, hu⟩
    · intro d1 hd1 d2 hd2 heq
      obtain ⟨i1, hx1, _, _, _⟩ := (hs d1).mp hd1
      obtain ⟨i2, hx2, _, _, _⟩ := (hs d2).mp hd2
      have hf := congrArg Sigma.fst heq
      have hsnd := congrArg Sigma.snd heq
      dsimp only at hf hsnd
      ext j; fin_cases j <;> simp <;> omega
    · intro p hp
      simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
      let d : Fin 2 →₀ ℕ := Finsupp.single 0 (2 * p.1) + Finsupp.single 1 p.2
      refine ⟨d, (hs d).mpr ⟨p.1, by simp [d], by omega, by simp [d, hp.2.1], by simp [d, hp.2.2]⟩, ?_⟩
      ext <;> simp [d]
  rw [hbij, Finset.card_sigma]
  have hsum : ∀ n : ℕ, 2 * (∑ i ∈ Finset.range (n + 1), (c * (n - i) + 1)) =
      (n + 1) * (c * n + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']
      have heq : ∑ k ∈ Finset.range (n + 1), (c * (n + 1 - (k + 1)) + 1) =
          ∑ k ∈ Finset.range (n + 1), (c * (n - k) + 1) :=
        Finset.sum_congr rfl fun k _ => by congr 2; omega
      rw [heq, Nat.sub_zero, mul_add, ih]
      ring
  have hcard : ∑ i ∈ Finset.range (k + 1), (Finset.Icc (if i = 0 then 1 else 0) (c * (k - i))).card =
      ∑ i ∈ Finset.range (k + 1), (c * (k - i) + 1 - if i = 0 then 1 else 0) :=
    Finset.sum_congr rfl fun i _ => Nat.card_Icc _ _
  rw [hcard]
  have h0 : ∑ i ∈ Finset.range (k + 1), (c * (k - i) + 1 - if i = 0 then 1 else 0) + 1 =
      ∑ i ∈ Finset.range (k + 1), (c * (k - i) + 1) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range k, (c * (k - (x + 1)) + 1 - if x + 1 = 0 then 1 else 0) =
        ∑ x ∈ Finset.range k, (c * (k - (x + 1)) + 1) :=
      Finset.sum_congr rfl fun x _ => by simp
    rw [hrest]
    simp only [↓reduceIte, Nat.sub_zero]
    have : 1 ≤ c * k + 1 := by omega
    omega
  have hh := hsum k
  have hexp : (k + 1) * (c * k + 2) = k * (c * k + c + 2) + 2 := by ring
  omega

private lemma card_even (m : ℕ) (hm : 1 ≤ m) :
    (seq (2 * m + 2)).support.card = 2 ^ (m - 1) * (2 ^ (m - 1) + 2) := by
  have h := card_triPred 2 (2 ^ (m - 1)) (by omega) Nat.one_le_two_pow _ (supp_all m hm).1
  linarith

private lemma card_odd (m : ℕ) (hm : 1 ≤ m) :
    (seq (2 * m + 3)).support.card = 2 ^ (m - 1) * (2 ^ m + 3) := by
  have h := card_triPred 1 (2 ^ m) le_rfl Nat.one_le_two_pow _ (supp_all m hm).2
  have hp : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ]; ring
  have h' : 2 * (seq (2 * m + 3)).support.card = 2 * (2 ^ (m - 1) * (2 ^ m + 3)) := by
    calc 2 * (seq (2 * m + 3)).support.card
        = 2 ^ m * (1 * 2 ^ m + 1 + 2) := h
      _ = (2 * 2 ^ (m - 1)) * (2 ^ m + 3) := by rw [hp]; ring
      _ = 2 * (2 ^ (m - 1) * (2 ^ m + 3)) := by ring
  omega

private lemma card_3 : (seq 3).support.card = 2 := by
  have hset : (seq 3).support = {Finsupp.single 0 0 + Finsupp.single 1 1, Finsupp.single 0 2 + Finsupp.single 1 0} := by
    ext d; rw [supp_3]; simp only [Finset.mem_insert, Finset.mem_singleton, ← mk_pair]
  rw [hset, Finset.card_pair]
  intro h
  have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  simp at this

private lemma card_rec (n : ℕ) (hn : 6 ≤ n) :
    ((seq n).support.card : ℤ) =
      2 * (seq (n - 1)).support.card + 2 * (seq (n - 2)).support.card -
        4 * (seq (n - 3)).support.card := by
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have ht : 3 ≤ t := by omega
    have h0 := card_even (t - 1) (by omega)
    have h1 := card_odd (t - 2) (by omega)
    have h2 := card_even (t - 2) (by omega)
    rw [show 2 * (t - 1) + 2 = t + t by omega] at h0
    rw [show 2 * (t - 2) + 3 = t + t - 1 by omega] at h1
    rw [show 2 * (t - 2) + 2 = t + t - 2 by omega] at h2
    -- Direct algebraic split using k = 2^(t-3)!
    by_cases ht3 : t = 3
    · subst ht3
      have ha6 := card_even 2 (by omega)
      have ha5 := card_odd 1 (by omega)
      have ha4 := card_even 1 (by omega)
      have ha3 := card_3
      norm_num at ha6 ha5 ha4
      rw [show (3 + 3 : ℕ) = 6 by rfl, show 6 - 1 = 5 by rfl, show 6 - 2 = 4 by rfl, show 6 - 3 = 3 by rfl]
      rw [ha6, ha5, ha4, ha3]; norm_num
    · have hh3 := card_odd (t - 3) (by omega)
      rw [show 2 * (t - 3) + 3 = t + t - 3 by omega] at hh3
      have h0z : ((seq (t + t)).support.card : ℤ) = (2 : ℤ) ^ (t - 2) * ((2 : ℤ) ^ (t - 2) + 2) := by
        rw [show t - 1 - 1 = t - 2 by omega] at h0; exact_mod_cast h0
      have h1z : ((seq (t + t - 1)).support.card : ℤ) = (2 : ℤ) ^ (t - 3) * ((2 : ℤ) ^ (t - 2) + 3) := by
        rw [show t - 2 - 1 = t - 3 by omega] at h1; exact_mod_cast h1
      have h2z : ((seq (t + t - 2)).support.card : ℤ) = (2 : ℤ) ^ (t - 3) * ((2 : ℤ) ^ (t - 3) + 2) := by
        rw [show t - 2 - 1 = t - 3 by omega] at h2; exact_mod_cast h2
      have h3z : ((seq (t + t - 3)).support.card : ℤ) = (2 : ℤ) ^ (t - 4) * ((2 : ℤ) ^ (t - 3) + 3) := by
        rw [show t - 3 - 1 = t - 4 by omega] at hh3; exact_mod_cast hh3
      have hp1 : (2 : ℤ) ^ (t - 3) = 2 * (2 : ℤ) ^ (t - 4) := by
        conv_lhs => rw [show t - 3 = (t - 4) + 1 by omega]
        rw [pow_succ]; ring
      have hp2 : (2 : ℤ) ^ (t - 2) = 4 * (2 : ℤ) ^ (t - 4) := by
        conv_lhs => rw [show t - 2 = (t - 4) + 2 by omega]
        rw [pow_add]; ring
      rw [h0z, h1z, h2z, h3z, hp2, hp1]; ring
  · have ht : 3 ≤ t := by omega
    have h0 := card_odd (t - 1) (by omega)
    have h1 := card_even (t - 1) (by omega)
    have h2 := card_odd (t - 2) (by omega)
    have h3 := card_even (t - 2) (by omega)
    rw [show 2 * (t - 1) + 3 = 2 * t + 1 by omega, show t - 1 - 1 = t - 2 by omega] at h0
    rw [show 2 * (t - 1) + 2 = 2 * t + 1 - 1 by omega, show t - 1 - 1 = t - 2 by omega] at h1
    rw [show 2 * (t - 2) + 3 = 2 * t + 1 - 2 by omega, show t - 2 - 1 = t - 3 by omega] at h2
    rw [show 2 * (t - 2) + 2 = 2 * t + 1 - 3 by omega, show t - 2 - 1 = t - 3 by omega] at h3
    have h0z : ((seq (2 * t + 1)).support.card : ℤ) = (2 : ℤ) ^ (t - 2) * ((2 : ℤ) ^ (t - 1) + 3) := by exact_mod_cast h0
    have h1z : ((seq (2 * t + 1 - 1)).support.card : ℤ) = (2 : ℤ) ^ (t - 2) * ((2 : ℤ) ^ (t - 2) + 2) := by exact_mod_cast h1
    have h2z : ((seq (2 * t + 1 - 2)).support.card : ℤ) = (2 : ℤ) ^ (t - 3) * ((2 : ℤ) ^ (t - 2) + 3) := by exact_mod_cast h2
    have h3z : ((seq (2 * t + 1 - 3)).support.card : ℤ) = (2 : ℤ) ^ (t - 3) * ((2 : ℤ) ^ (t - 3) + 2) := by exact_mod_cast h3
    have hp1 : (2 : ℤ) ^ (t - 2) = 2 * (2 : ℤ) ^ (t - 3) := by
      conv_lhs => rw [show t - 2 = (t - 3) + 1 by omega]
      rw [pow_succ]; ring
    have hp2 : (2 : ℤ) ^ (t - 1) = 4 * (2 : ℤ) ^ (t - 3) := by
      conv_lhs => rw [show t - 1 = (t - 3) + 2 by omega]
      rw [pow_add]; ring
    rw [h0z, h1z, h2z, h3z, hp2, hp1]; ring

end OMA.P_mse_2363374_c2

theorem OMA.solution : type_of% @OMA.S_mse_2363374_c2.main := by
  have h7 : (OMA.S_mse_2363374_c2.seq 7).support.card = 14 := by
    have := OMA.P_mse_2363374_c2.card_odd 2 (by omega)
    norm_num at this
    exact this
  refine ⟨h7, ?_, OMA.P_mse_2363374_c2.card_even, OMA.P_mse_2363374_c2.card_odd,
    OMA.P_mse_2363374_c2.card_rec⟩
  rw [h7]
  decide
