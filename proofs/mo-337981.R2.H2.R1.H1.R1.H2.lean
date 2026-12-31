import OMAReductions.R_mo_337981_R2_H2_R1_H1_R1

/-
Order the denominators increasingly. The ratio of the square of the
reciprocal sum to the sum of reciprocal squares strictly increases on
successive prefixes. Scaling by the product of the denominators in a
prefix turns both moments into integers. This gives a positive rational
gap and bounds the next denominator. Iterating bounds the full product.
-/

open Finset

namespace ReciprocalHeight

private def W (T : Finset ℕ) := ∑ d ∈ T, (d : ℚ)⁻¹
private def V (T : Finset ℕ) := ∑ d ∈ T, ((d : ℚ)⁻¹)^2
private def P (T : Finset ℕ) := ∏ d ∈ T, d

private theorem P_pos {T : Finset ℕ} (ht : ∀ d ∈ T, 0 < d) : 0 < P T :=
  prod_pos ht

private theorem scaled_integral {T : Finset ℕ} (ht : ∀ d ∈ T, 0 < d) :
    ∃ x y : ℕ, (P T : ℚ) * W T = x ∧ (P T : ℚ)^2 * V T = y := by
  refine ⟨∑ d ∈ T, P T / d, ∑ d ∈ T, (P T / d)^2, ?_, ?_⟩
  · rw [W,mul_sum,Nat.cast_sum]
    apply sum_congr rfl
    intro d hd
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (ht d hd).ne'
    have hdP : d ∣ P T := dvd_prod_of_mem (fun i => i) hd
    rw [Nat.cast_div hdP hd0,div_eq_mul_inv]
  · rw [V,mul_sum,Nat.cast_sum]
    apply sum_congr rfl
    intro d hd
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (ht d hd).ne'
    have hdP : d ∣ P T := dvd_prod_of_mem (fun i => i) hd
    rw [Nat.cast_pow, Nat.cast_div hdP hd0,div_eq_mul_inv,mul_pow]

private theorem gap {T : Finset ℕ} {Q : ℚ} (ht : ∀ d ∈ T, 0 < d)
    (hgap : 0 < Q * V T - (W T)^2) :
    1 ≤ (Q.den : ℚ) * (P T : ℚ)^2 * (Q * V T - (W T)^2) := by
  have hp : 0 < (P T : ℚ) := by exact_mod_cast P_pos ht
  have hv : 0 < (Q.den : ℚ) := by exact_mod_cast Q.den_pos
  obtain ⟨x,y,hx,hy⟩ := scaled_integral ht
  have hnum : (Q.num : ℚ) = Q * Q.den := (div_eq_iff hv.ne').mp Q.num_div_den
  have he :
      (Q.den : ℚ) * (P T : ℚ)^2 * (Q * V T - (W T)^2) =
        ((Q.num * y - (Q.den : ℤ) * x^2 : ℤ) : ℚ) := by
    push_cast
    rw [hnum,← hx,← hy]
    ring
  have hpos : 0 < (Q.den : ℚ) * (P T : ℚ)^2 * (Q * V T - (W T)^2) :=
    mul_pos (by positivity) hgap
  rw [he] at hpos ⊢
  have hx' : (0 : ℤ) < Q.num * y - (Q.den : ℤ) * x^2 := by exact_mod_cast hpos
  exact_mod_cast (show (1 : ℤ) ≤ Q.num * y - (Q.den : ℤ) * x^2 by omega)

private theorem prefix_gap {A B C E Q u : ℚ}
    (ha : 0 ≤ A) (hb : 0 < B) (hc : 0 < C) (he : 0 ≤ E)
    (hi : A * u ≤ B) (hj : E ≤ C * u)
    (hq : Q * (E + B) = (C + A)^2) : 0 < Q * B - A^2 := by
  have h₁ : A^2 * E ≤ A * C * B := calc
    _ ≤ A^2 * (C * u) := mul_le_mul_of_nonneg_left hj (sq_nonneg A)
    _ = A * C * (A * u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (mul_nonneg ha hc.le)
  apply pos_of_mul_pos_left _ (add_nonneg he hb.le)
  calc
    (Q * B - A^2) * (E + B) = Q * (E + B) * B - A^2 * (E + B) := by ring
    _ > 0 := by
      rw [hq]
      linarith only [h₁, mul_pos (sq_pos_of_pos hc) hb, mul_nonneg (mul_nonneg ha hc.le) hb.le]

private theorem next_gap {D T : Finset ℕ} {m : ℕ} {Q : ℚ}
    (hd : ∀ d ∈ D, 0 < d) (hq : Q * V D = (W D)^2)
    (ht : T ⊆ D) (hn : T.Nonempty) (hm : m ∈ D \ T)
    (hlo : ∀ d ∈ T, d ≤ m) (hhi : ∀ d ∈ D \ T, m ≤ d) :
    0 < Q * V T - (W T)^2 := by
  let U := D \ T
  have hu : U ⊆ D := sdiff_subset
  have hr (d : ℕ) (h : d ∈ D) : 0 < (d : ℚ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast hd d h)
  have hm0 := hd m (hu hm)
  have hb : 0 < V T := sum_pos (fun d h => sq_pos_of_pos (hr d (ht h))) hn
  have hc : 0 < W U := sum_pos (fun d h => hr d (hu h)) ⟨m,hm⟩
  have hlo' : W T * (m : ℚ)⁻¹ ≤ V T := by
    rw [W,sum_mul,V]
    apply sum_le_sum
    intro d h
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (by exact_mod_cast hd d (ht h)) (by exact_mod_cast hlo d h)) (hr d (ht h)).le
  have hhi' : V U ≤ W U * (m : ℚ)⁻¹ := by
    rw [W,sum_mul,V]
    apply sum_le_sum
    intro d h
    rw [sq]
    apply mul_le_mul_of_nonneg_left _ (hr d (hu h)).le
    exact inv_anti₀ (by exact_mod_cast hm0) (by exact_mod_cast hhi d h)
  have he : V U + V T = V D := sum_sdiff ht
  have hw : W U + W T = W D := sum_sdiff ht
  exact prefix_gap (by unfold W; positivity) hb hc (by unfold V; positivity) hlo' hhi'
    (by rw [he,hw,hq])

private theorem prefix_bound {D T : Finset ℕ} {m : ℕ} {Q : ℚ}
    (hd : ∀ d ∈ D, 0 < d) (hQ : 0 ≤ Q) (hq : Q * V D = (W D)^2)
    (ht : T ⊆ D) (hm : m ∈ D \ T) (hhi : ∀ d ∈ D \ T, m ≤ d) :
    (m : ℚ) * (Q * V T - (W T)^2) ≤ 2 * (D.card : ℚ)^2 := by
  let U := D \ T
  have hu : U ⊆ D := sdiff_subset
  have hm0 : 0 < (m : ℚ) := by exact_mod_cast hd m (hu hm)
  have hmt : (m : ℚ) * W U ≤ D.card := by
    rw [W,mul_sum]
    calc
      _ ≤ ∑ _d ∈ U, (1 : ℚ) := by
        apply sum_le_sum
        intro d h
        rw [← div_eq_mul_inv]
        exact (div_le_one (by exact_mod_cast hd d (hu h))).mpr (by exact_mod_cast hhi d h)
      _ = (U.card : ℚ) := by simp
      _ ≤ _ := by exact_mod_cast card_le_card hu
  have hW : W D ≤ D.card := by
    simpa [W] using (sum_le_sum (s := D) (f := fun d : ℕ => (d : ℚ)⁻¹) (g := fun _ => (1 : ℚ))
      (fun d hd' => inv_le_one_of_one_le₀ (by exact_mod_cast hd d hd')))
  have hw : W U + W T = W D := sum_sdiff ht
  have hv : V T ≤ V D := sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)
  have hle : Q * V T - (W T)^2 ≤ W U * (2 * W D) := by
    have he := mul_le_mul_of_nonneg_left hv hQ
    rw [hq,← hw] at he
    rw [← hw]
    linarith only [he,sq_nonneg (W U)]
  calc
    _ ≤ (m : ℚ) * (W U * (2 * W D)) := mul_le_mul_of_nonneg_left hle hm0.le
    _ = 2 * ((m : ℚ) * W U) * W D := by ring
    _ ≤ 2 * (D.card : ℚ) * D.card := mul_le_mul (by linarith only [hmt]) hW
      (by unfold W; positivity) (by positivity)
    _ = _ := by ring

private theorem next_bound {D T : Finset ℕ} {m : ℕ} {Q : ℚ}
    (hd : ∀ d ∈ D, 0 < d) (hQ : 0 ≤ Q) (hq : Q * V D = (W D)^2)
    (ht : T ⊆ D) (hn : T.Nonempty) (hm : m ∈ D \ T)
    (hlo : ∀ d ∈ T, d ≤ m) (hhi : ∀ d ∈ D \ T, m ≤ d) :
    m ≤ (2 * Q.den * D.card^2) * (P T)^2 := by
  have hl := gap (fun d h => hd d (ht h)) (next_gap hd hq ht hn hm hlo hhi)
  have hu := prefix_bound hd hQ hq ht hm hhi
  have h : (m : ℚ) ≤ (2 * (Q.den : ℚ) * (D.card : ℚ)^2) * (P T : ℚ)^2 := calc
    _ = (m : ℚ) * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m)
    _ = (Q.den : ℚ) * (P T : ℚ)^2 * (m * (Q * V T - (W T)^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring
  exact_mod_cast h

private theorem product_bound {D : Finset ℕ} {Q : ℚ}
    (hd : ∀ d ∈ D, 0 < d) (h1 : 1 ∈ D) (hQ : 0 ≤ Q) (hq : Q * V D = (W D)^2)
    (T : Finset ℕ) (ht : T ⊆ D) (hi : ∀ d ∈ T, ∀ z ∈ D \ T, d ≤ z) :
    let B := 2 * Q.den * D.card^2
    P T * B ≤ B^(3^T.card) := by
  let B := 2 * Q.den * D.card^2
  have hb : 0 < B := by
    have hv := Q.den_pos
    have ht0 := card_pos.mpr (show D.Nonempty from ⟨1,h1⟩)
    unfold B
    positivity
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    change P T * B ≤ B^(3^T.card)
    rcases T.eq_empty_or_nonempty with he | hn
    · simp [he,P]
    let m := T.max' hn
    let U := T.erase m
    have hm : m ∈ T := T.max'_mem hn
    have hu : U ⊆ D := (erase_subset _ _).trans ht
    have hmu : m ∈ D \ U := mem_sdiff.mpr ⟨ht hm, notMem_erase _ _⟩
    have hlo : ∀ d ∈ U, d ≤ m := fun d h => T.le_max' d (mem_erase.mp h).2
    have hhi : ∀ d ∈ D \ U, m ≤ d := by
      intro d h
      by_cases he : d = m
      · exact he.ge
      exact hi m hm d (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,
        fun hd' => (mem_sdiff.mp h).2 (mem_erase.mpr ⟨he,hd'⟩)⟩)
    have hrec : P U * B ≤ B^(3^U.card) :=
      ih U (erase_ssubset hm) hu (fun d h z hz => (hlo d h).trans (hhi z hz))
    have hsmall : m ≤ B * (P U)^2 := by
      rcases U.eq_empty_or_nonempty with he | hn'
      · have hle := hhi 1 (mem_sdiff.mpr ⟨h1,by simp [he]⟩)
        simpa [he,P] using hle.trans hb
      · exact next_bound hd hQ hq hu hn' hmu hlo hhi
    have heq : P U * m = P T := prod_erase_mul T (fun i => i) hm
    have hcard : T.card = U.card + 1 := (card_erase_add_one hm).symm
    calc
      P T * B = P U * m * B := by rw [heq]
      _ ≤ P U * (B * (P U)^2) * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsmall)
      _ = (P U)^3 * B^2 := by ring
      _ ≤ (P U)^3 * B^3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by decide))
      _ = (P U * B)^3 := (mul_pow _ _ _).symm
      _ ≤ (B^(3^U.card))^3 := Nat.pow_le_pow_left hrec 3
      _ = B^(3^T.card) := by rw [hcard, pow_succ 3, pow_mul]

theorem bound (D : Finset ℕ) (Q : ℚ) (hd : ∀ d ∈ D, 0 < d) (h1 : 1 ∈ D)
    (hq : Q * (∑ d ∈ D, ((d : ℚ)⁻¹)^2) = (∑ d ∈ D, (d : ℚ)⁻¹)^2)
    (a : ℕ) (ha : a ∈ D) : a ≤ (2 * Q.den * D.card^2)^(3^D.card) := by
  have hv : 0 < V D := by
    unfold V
    exact sum_pos (fun d h => sq_pos_of_pos (inv_pos.mpr (by exact_mod_cast hd d h))) ⟨1,h1⟩
  have hQ : 0 ≤ Q :=
    nonneg_of_mul_nonneg_left (by change 0 ≤ Q * V D; rw [show Q * V D = (W D)^2 from hq]; exact sq_nonneg _) hv
  have h := product_bound hd h1 hQ hq D (Subset.refl _) (by simp)
  have h0 := Q.den_pos
  have ht0 := card_pos.mpr (show D.Nonempty from ⟨1,h1⟩)
  have haP : a ≤ P D := Nat.le_of_dvd (P_pos hd) (dvd_prod_of_mem (fun i => i) ha)
  exact haP.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans h)

end ReciprocalHeight

theorem OMA.solution : OMA.R_mo_337981_R2_H2_R1_H1_R1.H2 := by
  exact ReciprocalHeight.bound
