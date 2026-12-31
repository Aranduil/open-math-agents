import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2

-- Reduction of Green68.green_68.variants.f_four_polynomial.R1.H2.R2.H4.
-- Credit: @eetswa7
-- Fractional convex relaxation of the band selection, followed by
-- general finite rounding with fourth-moment control. The relaxation
-- keeps the exact mass threshold. Independent rounding and augmentation
-- to the ceiling of the fractional mass explain the rounding conjecture;
-- no fourth-moment assumption on the unthinned whole band is made.
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1
open Finset
open scoped Classical

/-- Fractional band selection: the indicator of a subfamily is replaced by
weights in [0,1], and the weak bound by a convex fourth-power objective.
The feasible weights form a finite-dimensional convex box intersected
with a mass halfspace. -/
def H1 : Prop :=
  ∀ j : ℕ, 0 < j → ∃ L : ℕ, 0 < L ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 4 → ZMod p)),
    Green68.MeetsLinesInAtMost 2 A → 2 * (p : ℤ)^2 ≤ (A.card : ℤ) →
    let I := fun (h : (Fin 4 → ZMod p) × ZMod p) (x : Fin 4 → ZMod p) =>
      (1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0
    let D := fun h => ∑ x ∈ A, I h x
    let P := (p : ℤ)^3 * (A.card : ℤ)^2
    let R := fun t : ℤ => univ.filter fun h => t ≤ D h ∧ D h < 2*t
    let good := fun t : ℤ => 1 ≤ t ∧ t ≤ (A.card : ℤ) ∧ P ≤ 64 * ((R t).card : ℤ) * t^2
    ∀ t : ℤ, good t → (∀ u : ℤ, good u → u ≤ t) →
      (A.card : ℤ)^2 ≤ 384 * (p : ℤ)^3 * t →
      (p : ℤ) * (A.card : ℤ) ≤ 73728 * t^2 →
      ∃ w : ((Fin 4 → ZMod p) × ZMod p) → ℝ,
        (∀ h ∈ R t, 0 ≤ w h ∧ w h ≤ 1) ∧
        let μ := ∑ h ∈ R t, w h
        (P : ℝ) ≤ 96 * μ * (t : ℝ)^2 ∧
        (∑ x ∈ A, (max 0 (∑ h ∈ R t, w h * (I h x : ℝ)))^4)^j ≤
          ((L : ℝ) * (p : ℝ)^8 * μ^2)^j * (p : ℝ)

/-- A general finite rounding theorem. It has no cap or affine-incidence
hypotheses. Its error term is the size of the row set times the square
of the fractional mass and the fourth power of the entry bound. -/
def H2 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ {α β : Type} (R : Finset α) (A : Finset β)
    (w : α → ℝ) (c : α → β → ℝ) (q : ℝ), 1 ≤ q →
    (∀ h ∈ R, 0 ≤ w h ∧ w h ≤ 1) →
    (∀ h ∈ R, ∀ x ∈ A, |c h x| ≤ q) →
    let μ := ∑ h ∈ R, w h
    ∃ B ⊆ R, μ ≤ (B.card : ℝ) ∧
      (∑ x ∈ A, (max 0 (∑ h ∈ B, c h x))^4) ≤
        (K : ℝ) * ((∑ x ∈ A, (max 0 (∑ h ∈ R, w h * c h x))^4)
          + (A.card : ℝ) * q^4 * (μ+1)^2)

theorem tail_le_fourth {β : Type} (A : Finset β) (f : β → ℤ) (s : ℤ)
    (hs : 0 < s) :
    ((A.filter (fun x => s ≤ f x)).card : ℝ) * (s : ℝ)^4 ≤
      ∑ x ∈ A, (max 0 (f x : ℝ))^4 := by
  classical
  calc
    _ = ∑ x ∈ A.filter (fun x => s ≤ f x), (s : ℝ)^4 := by simp
    _ ≤ ∑ x ∈ A.filter (fun x => s ≤ f x), (max 0 (f x : ℝ))^4 := by
      apply sum_le_sum
      intro x hx
      apply pow_le_pow_left₀ (by exact_mod_cast hs.le)
      exact (show (s : ℝ) ≤ (f x : ℝ) by exact_mod_cast (mem_filter.mp hx).2).trans (le_max_right _ _)
    _ ≤ ∑ x ∈ A, (max 0 (f x : ℝ))^4 := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2.H4 := by
  classical
  intro hfrac hround j hj
  obtain ⟨L,hL,hL'⟩ := hfrac j hj
  obtain ⟨K,hK,hK'⟩ := hround
  refine ⟨8*K*(L+1),by positivity,?_⟩
  intro p hp A hcap hn
  dsimp only
  intro t ht hmax ht1 ht2
  let I := fun (h : (Fin 4 → ZMod p) × ZMod p) (x : Fin 4 → ZMod p) =>
      (1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0
  let D := fun h => ∑ x ∈ A, I h x
  let P := (p : ℤ)^3 * (A.card : ℤ)^2
  let R := (univ : Finset ((Fin 4 → ZMod p) × ZMod p)).filter fun h => t ≤ D h ∧ D h < 2*t
  obtain ⟨w,hw,hmass,hfracB⟩ := hL' p A hcap hn t ht hmax ht1 ht2
  change (∀ h ∈ R, 0 ≤ w h ∧ w h ≤ 1) at hw
  let μ : ℝ := ∑ h ∈ R, w h
  let F : ℝ := ∑ x ∈ A, (max 0 (∑ h ∈ R, w h * (I h x : ℝ)))^4
  change (P : ℝ) ≤ 96 * μ * (t : ℝ)^2 at hmass
  change F^j ≤ ((L : ℝ) * (p : ℝ)^8 * μ^2)^j * (p : ℝ) at hfracB
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hI (h) (_ : h ∈ R) (x) (_ : x ∈ A) : |(I h x : ℝ)| ≤ (p : ℝ) := by
    dsimp [I]
    split <;> simp only [Int.cast_sub,Int.cast_one,Int.cast_natCast,Int.cast_zero,sub_zero]
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hp1)]
      linarith
    · simpa using hp1
  obtain ⟨B,hBR,hBm,hB⟩ := hK' R A w (fun h x => (I h x : ℝ)) (p : ℝ) hp1 hw hI
  change μ ≤ (B.card : ℝ) at hBm
  have hμ : 0 ≤ μ := sum_nonneg (fun h hh => (hw h hh).1)
  have hPpos : 0 < (P : ℝ) := by
    have hn' : 0 < (A.card : ℝ) := by
      have h := hp.out.pos
      exact_mod_cast (show 0 < (A.card : ℤ) by nlinarith)
    dsimp [P]
    push_cast
    positivity
  have hBpos : 1 ≤ (B.card : ℝ) := by
    have hμpos : 0 < μ := by
      by_contra! h
      have hh : 96*μ*(t:ℝ)^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      linarith
    exact_mod_cast (show 1 ≤ B.card by exact Nat.one_le_iff_ne_zero.mpr (by
      intro hz
      rw [hz,Nat.cast_zero] at hBm
      linarith))
  have hmassB : (P : ℝ) ≤ 96 * (B.card : ℝ) * (t : ℝ)^2 :=
    hmass.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBm (by norm_num)) (sq_nonneg _))
  refine ⟨B,hBR,?_,?_⟩
  · exact_mod_cast hmassB
  intro s hs hscale
  let M : ℝ := (p : ℝ)^8 * (B.card : ℝ)^2
  let U : ℝ := ∑ x ∈ A, (max 0 (∑ h ∈ B, (I h x : ℝ)))^4
  change U ≤ (K : ℝ) * (F + (A.card : ℝ) * (p : ℝ)^4 * (μ+1)^2) at hB
  have hA : (A.card : ℝ) ≤ (p : ℝ)^4 := by
    have h := card_le_univ A
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card] at h
    exact_mod_cast h
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hErr : (A.card : ℝ) * (p : ℝ)^4 * (μ+1)^2 ≤ 4*M := by
    have hsq : (μ+1)^2 ≤ (2*(B.card : ℝ))^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    calc
      _ ≤ (p : ℝ)^4 * (p : ℝ)^4 * (μ+1)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (by positivity)) (sq_nonneg _)
      _ ≤ (p : ℝ)^4 * (p : ℝ)^4 * (2*(B.card : ℝ))^2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 4*M := by dsimp [M]; ring
  have hUB : U ≤ (K : ℝ)*(F+4*M) :=
    hB.trans (mul_le_mul_of_nonneg_left (add_le_add_right hErr F) (by positivity))
  have hFpow : F^j ≤ ((L : ℝ)*M)^j*(p : ℝ) := by
    apply hfracB.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    dsimp [M]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ hBm 2) (by positivity)
  have hUpow : U^j ≤ (((8*K*(L+1) : ℕ) : ℝ)*M)^j*(p : ℝ) := by
    by_cases hsmall : F ≤ 4*M
    · have hU' : U ≤ (8*K : ℝ)*M := by nlinarith
      have hconst : (8*K : ℝ)*M ≤ (((8*K*(L+1) : ℕ) : ℝ)*M) := by
        push_cast
        nlinarith [mul_nonneg (show (0:ℝ) ≤ K by positivity) (mul_nonneg (show (0:ℝ) ≤ L by positivity) hM)]
      exact (pow_le_pow_left₀ hU (hU'.trans hconst) j).trans (by
        simpa using mul_le_mul_of_nonneg_left hp1 (show 0 ≤ ((((8*K*(L+1) : ℕ) : ℝ)*M)^j) by positivity))
    · have hU' : U ≤ (2*K : ℝ)*F := by
        have hh : F+4*M ≤ 2*F := by linarith
        exact hUB.trans (by simpa [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ K by positivity))
      calc
        U^j ≤ ((2*K : ℝ)*F)^j := pow_le_pow_left₀ hU hU' j
        _ = (2*K : ℝ)^j*F^j := by rw [mul_pow]
        _ ≤ (2*K : ℝ)^j*(((L : ℝ)*M)^j*(p : ℝ)) :=
          mul_le_mul_of_nonneg_left hFpow (by positivity)
        _ = ((2*K : ℝ)*(L : ℝ)*M)^j*(p : ℝ) := by rw [mul_pow,mul_pow]; ring
        _ ≤ (((8*K*(L+1) : ℕ) : ℝ)*M)^j*(p : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply pow_le_pow_left₀ (by positivity)
          push_cast
          nlinarith [mul_nonneg (show (0:ℝ) ≤ K by positivity) (mul_nonneg (show (0:ℝ) ≤ L by positivity) hM),
            mul_nonneg (show (0:ℝ) ≤ K by positivity) hM]
  have htBound := tail_le_fourth A (fun x=>∑ h∈B,I h x) s hs
  push_cast at htBound
  change ((A.filter (fun x=>s ≤ ∑ h∈B,I h x)).card : ℝ)*(s : ℝ)^4 ≤ U at htBound
  have final := (pow_le_pow_left₀ (by positivity : 0 ≤ ((A.filter (fun x=>s ≤ ∑ h∈B,I h x)).card : ℝ)*(s : ℝ)^4) htBound j).trans hUpow
  dsimp [M] at final
  simp only [← mul_assoc] at final
  change (((A.filter (fun x=>s ≤ ∑ h∈B,I h x)).card : ℤ)*s^4)^j ≤
    (((8*K*(L+1) : ℕ) : ℤ)*(p:ℤ)^8*(B.card:ℤ)^2)^j*(p:ℤ)
  exact_mod_cast final
end OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1
