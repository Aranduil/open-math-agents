import OMAStatements.S_oeis_a380060

open PowerSeries

/-!
Proof of the OEIS A380060 conjecture.
-/

namespace A380060Proof

open Finset PowerSeries OMA.S_oeis_a380060

private lemma coeff_mul_eq_of_prefix {A₁ A₂ B₁ B₂ : PowerSeries ℤ} {n : ℕ}
    (h1 : ∀ j ≤ n, A₁.coeff j = B₁.coeff j) (h2 : ∀ j ≤ n, A₂.coeff j = B₂.coeff j) :
    ∀ k ≤ n, (A₁ * A₂).coeff k = (B₁ * B₂).coeff k := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

private lemma mul_invOneSub_eq_one {F : PowerSeries ℤ} (hF : F.coeff 0 = 0) :
    (1-F) * invOneSub F = 1 := by
  have zero (j k : ℕ) (h : k < j) : (F^j).coeff k = 0 :=
    X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simpa using hF)) j) k h
  ext k
  have h (s : ℕ) (hs : s ≤ k) :
      (invOneSub F).coeff s = (∑ j ∈ range (k+1), F^j).coeff s := by
    rw [invOneSub,coeff_mk,map_sum]
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    exact zero j s (by simp at hj;omega)
  rw [coeff_mul_eq_of_prefix (fun _ _ => rfl) h k le_rfl, mul_neg_geom_sum,
    map_sub,zero _ _ (by omega),sub_zero]

private lemma coeff_pow_eq_of_prefix {A B : PowerSeries ℤ} {n : ℕ}
    (h : ∀ j ≤ n, A.coeff j = B.coeff j) :
    ∀ e k : ℕ, k ≤ n → (A ^ e).coeff k = (B ^ e).coeff k := by
  intro e
  induction e with
  | zero => intro k _; simp
  | succ e ih =>
    intro k hk
    rw [pow_succ, pow_succ]
    exact coeff_mul_eq_of_prefix ih h k hk

private lemma coeff_invOneSub_eq_of_prefix {F G : PowerSeries ℤ} {n : ℕ}
    (h : ∀ j ≤ n, F.coeff j = G.coeff j) :
    ∀ k ≤ n, (invOneSub F).coeff k = (invOneSub G).coeff k := by
  intro k hk
  unfold invOneSub
  rw [coeff_mk, coeff_mk]
  apply Finset.sum_congr rfl
  intro j _
  exact coeff_pow_eq_of_prefix h j k hk

private lemma coeff_summand_eq_of_prefix {A B : PowerSeries ℤ} {k m : ℕ} (hm : 1 ≤ m)
    (h : ∀ j < k, A.coeff j = B.coeff j) :
    (summand A m).coeff k = (summand B m).coeff k := by
  unfold summand
  rw [mul_assoc, mul_assoc, coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs with hle
  · have hlt : k - m ^ 2 < k := by
      have hm1 : 1 ≤ m ^ 2 := by nlinarith
      omega
    have hpre : ∀ j ≤ k - m ^ 2, A.coeff j = B.coeff j := fun j hj => h j (by omega)
    have hsub : ∀ j ≤ k - m ^ 2, (A - PowerSeries.X ^ m).coeff j = (B - PowerSeries.X ^ m).coeff j := by
      intro j hj; simp [map_sub, hpre j hj]
    have hmul := coeff_mul_eq_of_prefix (A₁ := (X : PowerSeries ℤ)^m) (fun _ _ => rfl) hpre
    exact coeff_mul_eq_of_prefix
      (coeff_pow_eq_of_prefix hsub m)
      (coeff_pow_eq_of_prefix (coeff_invOneSub_eq_of_prefix hmul) m)
      (k - m ^ 2) le_rfl
  · rfl

-- Each summand has a positive initial shift, so only earlier coefficients enter.
private noncomputable def b (k : ℕ) : ℤ :=
  (if k = 0 then 1 else 0) + 2 * ∑ m ∈ Icc 1 k,
    (summand (mk fun j => if h : j < k then b j else 0) m).coeff k
termination_by k

private lemma exists_solution : ∃ A : PowerSeries ℤ, SatisfiesA380060 A := by
  refine ⟨mk b, ?_⟩
  unfold SatisfiesA380060
  ext k
  rw [map_add,coeff_one,coeff_mk,show (2 : PowerSeries ℤ) = C 2 from rfl,coeff_C_mul,coeff_mk,b]
  congr 2
  exact sum_congr rfl fun m hm => coeff_summand_eq_of_prefix (mem_Icc.mp hm).1 fun j hj => by simp [hj]

private lemma coeff_mod_four {A : PowerSeries ℤ} (hA : SatisfiesA380060 A) (n : ℕ) (hn : 1 ≤ n) :
    (A.coeff n % 4 = 2 ↔ IsSquare n) ∧ (¬ IsSquare n → (4 : ℤ) ∣ A.coeff n) := by
  let φ : PowerSeries ℤ →+* PowerSeries (ZMod 2) := map (Int.castRingHom (ZMod 2))
  have hφ_coeff : ∀ (F : PowerSeries ℤ) (k : ℕ), (φ F).coeff k = ((F.coeff k : ℤ) : ZMod 2) := by
    intro F k; exact coeff_map (Int.castRingHom (ZMod 2)) k F
  have hφX : φ PowerSeries.X = PowerSeries.X := map_X (Int.castRingHom (ZMod 2))
  have hφA : φ A = 1 := by
    rw [hA, map_add, map_one, map_mul, map_ofNat]
    have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
      ext k
      rw [show (2 : PowerSeries (ZMod 2)) = PowerSeries.C (2 : ZMod 2) from rfl,
        coeff_C, map_zero]
      split_ifs <;> decide
    rw [h2, zero_mul, add_zero]
  have hφ_summand : ∀ m : ℕ, 1 ≤ m → φ (summand A m) = PowerSeries.X ^ (m ^ 2) := by
    intro m hm
    unfold summand
    have hF0 : (PowerSeries.X ^ m * A).coeff 0 = 0 := by
      rw [coeff_X_pow_mul', if_neg (by omega)]
    have hinv := mul_invOneSub_eq_one hF0
    have hφ_inv : (1 - PowerSeries.X ^ m : PowerSeries (ZMod 2)) * φ (invOneSub (PowerSeries.X ^ m * A)) = 1 := by
      have h := congrArg φ hinv
      simp only [map_mul, map_sub, map_one, map_pow, hφX, hφA, mul_one] at h
      exact h
    simp only [map_mul, map_sub, map_pow, hφX, hφA]
    rw [mul_assoc, ← mul_pow, hφ_inv, one_pow, mul_one]
  set S : ℤ := ∑ m ∈ Finset.Icc 1 n, (summand A m).coeff n
  have hAn : A.coeff n = 2 * S := by
    rw [hA,map_add,coeff_one,if_neg (by omega),zero_add,show (2 : PowerSeries ℤ) = C 2 from rfl,coeff_C_mul,coeff_mk]
  have hS_mod2 : (S : ZMod 2) = if IsSquare n then 1 else 0 := by
    dsimp [S]
    rw [Int.cast_sum]
    have hterm : ∀ m ∈ Finset.Icc 1 n, ((summand A m).coeff n : ZMod 2) = if n = m ^ 2 then 1 else 0 := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [← hφ_coeff, hφ_summand m hm.1, coeff_X_pow]
    rw [Finset.sum_congr rfl hterm]
    by_cases hsq : IsSquare n
    · rw [if_pos hsq]
      obtain ⟨r, hr⟩ := hsq
      have hr1 : 1 ≤ r := by nlinarith
      have hrn : r ≤ n := by nlinarith
      rw [Finset.sum_eq_single r]
      · rw [if_pos (by rw [hr, sq])]
      · intro m _ hmr
        rw [if_neg]
        intro heq
        have hsq_eq : m * m = r * r := by rw [← sq, ← heq, hr]
        rcases lt_trichotomy m r with hlt | heq' | hgt
        · nlinarith
        · exact hmr heq'
        · nlinarith
      · intro hnot
        exact (hnot (Finset.mem_Icc.mpr ⟨hr1, hrn⟩)).elim
    · rw [if_neg hsq]
      apply Finset.sum_eq_zero
      intro m _
      rw [if_neg]
      intro heq
      exact hsq ⟨m, by rw [heq, sq]⟩
  rw [hAn]
  have hs : (S : ZMod 2) = ((if IsSquare n then (1:ℤ) else 0 : ℤ) : ZMod 2) := by
    simpa using hS_mod2
  rw [ZMod.intCast_eq_intCast_iff'] at hs
  by_cases h : IsSquare n <;> simp [h] at hs ⊢ <;> omega

theorem solve : type_of% @OMA.S_oeis_a380060.main :=
  ⟨exists_solution, fun _ hA n hn => coeff_mod_four hA n hn⟩

end A380060Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a380060.main :=
  A380060Proof.solve
