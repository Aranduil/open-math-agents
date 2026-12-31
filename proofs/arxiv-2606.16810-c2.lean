import OMAStatements.S_arxiv_2606_16810_c2
import Mathlib

open Polynomial
namespace OMA.DAN
open OMA.S_arxiv_2606_16810_c2


section riccati
variable {k : Type} [Field k] [CharZero k]

lemma cast_pos_ne {q : ℚ} (h : 0 < q) : (q : k) ≠ 0 := Rat.cast_ne_zero.mpr h.ne'

lemma coeff_of_natDegree_lt {f : k[X]} {d : ℕ} (h : f.natDegree ≤ d) {t : ℕ} (ht : d < t) : f.coeff t = 0 :=
  coeff_eq_zero_of_natDegree_lt (by omega)

/-- The coefficients of an invariant curve: no polynomial solutions. -/
lemma no_chain (g : ℕ → k[X]) (p : k[X]) (n : ℕ) (hn : 1 ≤ n) (h0 : g 0 ≠ 0) (h1 : g 1 = derivative (g 0) + p * g 0)
    (hrec : ∀ i, i + 1 < n → ((i + 2 : ℕ) : k[X]) * g (i + 2) =
      derivative (g (i + 1)) + p * g (i + 1) + ((n - i : ℕ) : k[X]) * (X * g i))
    (hfin : derivative (g n) + p * g n + X * g (n - 1) = 0) : False := by
  set j := (g 0).natDegree with hj
  set a := (g 0).coeff j with ha
  have ha0 : a ≠ 0 := by rw [ha, hj]; exact leadingCoeff_ne_zero.mpr h0
  have hg0 : ∀ t, j < t → (g 0).coeff t = 0 := fun t ht => coeff_eq_zero_of_natDegree_lt ht
  have hrec' : ∀ i, i + 1 < n → ∀ t, ((i + 2 : ℕ) : k) * (g (i + 2)).coeff t =
      (g (i + 1)).coeff (t + 1) * (t + 1) + (p * g (i + 1)).coeff t + ((n - i : ℕ) : k) * (X * g i).coeff t := by
    intro i hi t
    have := congrArg (fun f => f.coeff t) (hrec i hi)
    simpa only [coeff_natCast_mul, coeff_add, coeff_derivative] using this
  have h1' : ∀ t, (g 1).coeff t = (g 0).coeff (t + 1) * (t + 1) + (p * g 0).coeff t := fun t => by
    rw [h1, coeff_add, coeff_derivative]
  have hfin' : ∀ t, (g n).coeff (t + 1) * (t + 1) + (p * g n).coeff t + (X * g (n - 1)).coeff t = 0 := fun t => by
    have := congrArg (fun f => f.coeff t) hfin
    simpa only [coeff_add, coeff_derivative, coeff_zero] using this
  have hXs : ∀ (f : k[X]) (t : ℕ), (X * f).coeff (t + 1) = f.coeff t := fun f t => coeff_X_mul f t
  have pos2 : ∀ i : ℕ, ((i + 2 : ℕ) : k) ≠ 0 := fun i => by exact_mod_cast (by omega : i + 2 ≠ 0)
  rcases Nat.eq_zero_or_pos p.natDegree with hp | hp
  · -- constant `p`
    obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨p.coeff 0, eq_C_of_natDegree_eq_zero hp⟩
    simp only [coeff_C_mul] at hrec' h1' hfin'
    have key : ∀ i, (2 * i ≤ n → (∀ t, j + i < t → (g (2 * i)).coeff t = 0) ∧ ∃ q : ℚ, 0 < q ∧ (g (2 * i)).coeff (j + i) = q * a) ∧
        (2 * i + 1 ≤ n → (∀ t, j + i < t → (g (2 * i + 1)).coeff t = 0) ∧
          ∃ q : ℚ, 0 < q ∧ (g (2 * i + 1)).coeff (j + i) = q * c * a) := by
      intro i
      induction i with
      | zero =>
        refine ⟨fun _ => ⟨by simpa using hg0, 1, one_pos, by simp [ha]⟩, fun _ => ⟨fun t ht => ?_, 1, one_pos, ?_⟩⟩
        · simp only [mul_zero, zero_add]; rw [h1', hg0 _ (by omega), hg0 _ (by omega)]; simp
        · simp only [mul_zero, zero_add, add_zero]; rw [h1', hg0 _ (by omega)]; simp [ha]
      | succ i ih =>
        have even : 2 * (i + 1) ≤ n → (∀ t, j + (i + 1) < t → (g (2 * (i + 1))).coeff t = 0) ∧
            ∃ q : ℚ, 0 < q ∧ (g (2 * (i + 1))).coeff (j + (i + 1)) = q * a := by
          intro hi
          obtain ⟨e1, q1, hq1, e2⟩ := ih.1 (by omega)
          obtain ⟨o1, q2, hq2, o2⟩ := ih.2 (by omega)
          have R := hrec' (2 * i) (by omega)
          rw [show 2 * i + 2 = 2 * (i + 1) by ring] at R
          have nz : ((2 * (i + 1) : ℕ) : k) ≠ 0 := by exact_mod_cast (by omega : 2 * (i + 1) ≠ 0)
          refine ⟨fun t ht => ?_, ((n - 2 * i : ℕ) : ℚ) / ((2 * (i + 1) : ℕ) : ℚ) * q1, ?_, ?_⟩
          · obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
            have := R (t + 1)
            rw [hXs, o1 _ (by omega), o1 _ (by omega), e1 _ (by omega)] at this
            exact (mul_eq_zero.mp (this.trans (by simp))).resolve_left nz
          · have : 0 < n - 2 * i := by omega
            positivity
          · have := R (j + i + 1)
            rw [hXs, o1 _ (by omega), o1 _ (by omega), e2] at this
            rw [← add_assoc]
            apply mul_left_cancel₀ nz
            rw [this]
            simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
            field_simp
            ring
        refine ⟨even, fun hi => ?_⟩
        obtain ⟨e1, q1, hq1, e2⟩ := even (by omega)
        obtain ⟨o1, q2, hq2, o2⟩ := ih.2 (by omega)
        have R := hrec' (2 * i + 1) (by omega)
        rw [show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring, show 2 * i + 1 + 1 = 2 * (i + 1) by ring] at R
        have nz : ((2 * (i + 1) + 1 : ℕ) : k) ≠ 0 := by exact_mod_cast (by omega : 2 * (i + 1) + 1 ≠ 0)
        refine ⟨fun t ht => ?_, (q1 + ((n - (2 * i + 1) : ℕ) : ℚ) * q2) / ((2 * (i + 1) + 1 : ℕ) : ℚ), ?_, ?_⟩
        · obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
          have := R (t + 1)
          rw [hXs, e1 _ (by omega), e1 _ (by omega), o1 _ (by omega)] at this
          exact (mul_eq_zero.mp (this.trans (by simp))).resolve_left nz
        · positivity
        · have := R (j + i + 1)
          rw [hXs, e1 _ (by omega), add_assoc j i 1, e2, o2] at this
          apply mul_left_cancel₀ nz
          rw [this]
          simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_natCast]
          field_simp
          ring
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · obtain ⟨e1, q1, hq1, e2⟩ := (key m).1 le_rfl
      obtain ⟨m, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
      have hc : c = 0 := by
        obtain ⟨o1, q2, hq2, o2⟩ := (key m).2 (by omega)
        have := hfin' (j + m + 1)
        rw [hXs, e1 _ (by omega), add_assoc j m 1, e2, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, o2] at this
        have h2 : (((q1 + q2 : ℚ) : k) * a) * c = 0 := by push_cast; linear_combination this
        exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (cast_pos_ne (by positivity)) ha0)
      subst hc
      simp only [zero_mul, add_zero, mul_zero] at hrec' h1' hfin' key
      have key2 : ∀ i, 2 * i + 1 ≤ 2 * (m + 1) → ∀ t, t + 1 = j + i → ∃ q : ℚ, 0 ≤ q ∧ (g (2 * i + 1)).coeff t = q * a := by
        intro i
        induction i with
        | zero =>
          intro _ t ht
          refine ⟨t + 1, by positivity, ?_⟩
          simp only [mul_zero, zero_add]; rw [h1', ht]; simp [ha, mul_comm]
        | succ i ih =>
          intro hi t ht
          obtain rfl : t = j + i := by omega
          obtain ⟨-, q1, hq1, e2⟩ := (key (i + 1)).1 (by omega)
          have R := hrec' (2 * i + 1) (by omega) (j + i)
          rw [show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, add_assoc j i 1, e2] at R
          have nz : ((2 * (i + 1) + 1 : ℕ) : k) ≠ 0 := by exact_mod_cast (by omega : 2 * (i + 1) + 1 ≠ 0)
          obtain ⟨r, hr, hr'⟩ : ∃ r : ℚ, 0 ≤ r ∧ (X * g (2 * i + 1)).coeff (j + i) = r * a := by
            rcases h : j + i with _ | s
            · exact ⟨0, le_rfl, by simp⟩
            · rw [hXs]; exact ih (by omega) s h.symm
          rw [hr'] at R
          refine ⟨(q1 * (j + i + 1) + ((2 * (m + 1) - (2 * i + 1) : ℕ) : ℚ) * r) / ((2 * (i + 1) + 1 : ℕ) : ℚ), by positivity, ?_⟩
          apply mul_left_cancel₀ nz
          rw [R]
          simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
          field_simp
          push_cast
          ring
      obtain ⟨r, hr, hr'⟩ : ∃ r : ℚ, 0 ≤ r ∧ (X * g (2 * m + 1)).coeff (j + m) = r * a := by
        rcases h : j + m with _ | s
        · exact ⟨0, le_rfl, by simp⟩
        · rw [hXs]; exact key2 m (by omega) s h.symm
      have := hfin' (j + m)
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, hr', add_assoc j m 1, e2] at this
      have h2 : ((q1 * (j + m + 1) + r : ℚ) : k) * a = 0 := by push_cast at this ⊢; linear_combination this
      exact mul_ne_zero (cast_pos_ne (by positivity)) ha0 h2
    · obtain ⟨e1, q1, hq1, e2⟩ := (key m).1 (by omega)
      obtain ⟨o1, q2, hq2, o2⟩ := (key m).2 le_rfl
      have := hfin' (j + m + 1)
      rw [show 2 * m + 1 - 1 = 2 * m by omega, hXs, e2, o1 _ (by omega), o1 _ (by omega)] at this
      exact mul_ne_zero (cast_pos_ne hq1) ha0 (by simpa using this)
  · -- `p` of positive degree
    set s := p.natDegree with hs
    set c := p.coeff s with hc
    have hc0 : c ≠ 0 := by
      rw [hc, hs]; refine leadingCoeff_ne_zero.mpr fun h => ?_; simp [hs, h] at hp
    have top : ∀ (f : k[X]) (d : ℕ), (∀ t, d < t → f.coeff t = 0) →
        (∀ t, s + d < t → (p * f).coeff t = 0) ∧ (p * f).coeff (s + d) = c * f.coeff d := by
      intro f d hf
      have h2 : f.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr hf
      refine ⟨fun t ht => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le (by omega)), ?_⟩
      exact coeff_mul_add_eq_of_natDegree_le (le_of_eq hs.symm) h2
    have key : ∀ i, i ≤ n → (∀ t, j + i * s < t → (g i).coeff t = 0) ∧ ∃ q : ℚ, 0 < q ∧ (g i).coeff (j + i * s) = q * c ^ i * a := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        rcases i with _ | _ | i
        · exact ⟨by simpa using hg0, 1, one_pos, by simp [ha]⟩
        · obtain ⟨t1, t2⟩ := top (g 0) j hg0
          refine ⟨fun t ht => ?_, 1, one_pos, ?_⟩
          · simp only [zero_add, one_mul] at ht ⊢
            rw [h1', hg0 _ (by omega), t1 _ (by omega)]; simp
          · simp only [zero_add, one_mul]
            rw [h1', hg0 _ (by omega), add_comm j s, t2]; simp [ha]
        · obtain ⟨e1, q1, hq1, e2⟩ := ih (i + 1) (by omega) (by omega)
          obtain ⟨o1, q2, hq2, o2⟩ := ih i (by omega) (by omega)
          obtain ⟨t1, t2⟩ := top _ _ e1
          have R := hrec' i (by omega)
          have m1 : (i + 1) * s = i * s + s := by ring
          have m2 : (i + 1 + 1) * s = i * s + s + s := by ring
          rw [m1] at e1 e2 t1 t2
          refine ⟨fun t ht => ?_, q1 / ((i + 2 : ℕ) : ℚ), by positivity, ?_⟩
          · obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
            have := R (t + 1)
            rw [m2] at ht
            rw [hXs, e1 _ (by omega), t1 _ (by omega), o1 _ (by omega)] at this
            exact (mul_eq_zero.mp (this.trans (by simp))).resolve_left (pos2 i)
          · rw [m2]
            obtain ⟨t, ht⟩ : ∃ t, j + (i * s + s + s) = t + 1 := ⟨j + (i * s + s + s) - 1, by omega⟩
            have := R (t + 1)
            rw [hXs, e1 _ (by omega), o1 t (by omega), ← ht, show j + (i * s + s + s) = s + (j + (i * s + s)) by ring, t2, e2] at this
            rw [show j + (i * s + s + s) = s + (j + (i * s + s)) by ring]
            apply mul_left_cancel₀ (pos2 i)
            rw [this]
            simp only [Rat.cast_div, Rat.cast_natCast]
            have := pos2 i
            field_simp
            ring
    obtain ⟨e1, q1, hq1, e2⟩ := key n le_rfl
    obtain ⟨o1, q2, hq2, o2⟩ := key (n - 1) (by omega)
    obtain ⟨t1, t2⟩ := top _ _ e1
    have m1 : n * s = (n - 1) * s + s := by
      obtain ⟨n, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
      simp; ring
    obtain ⟨t, ht⟩ : ∃ t, s + (j + n * s) = t + 1 := ⟨s + (j + n * s) - 1, by omega⟩
    have := hfin' (t + 1)
    rw [hXs, e1 _ (by omega), o1 t (by omega), ← ht, t2, e2] at this
    have h3 : c * (q1 * c ^ n * a) = 0 := by simpa using this
    exact mul_ne_zero hc0 (mul_ne_zero (mul_ne_zero (cast_pos_ne hq1) (pow_ne_zero _ hc0)) ha0) h3
end riccati


section stable
variable {k : Type} [Field k]

/-- Derivative of the coefficients. -/
noncomputable def dX (P : k[X][X]) : k[X][X] := ∑ i ∈ Finset.range (P.natDegree + 1), C (derivative (P.coeff i)) * X ^ i

lemma coeff_dX (P : k[X][X]) (i : ℕ) : (dX P).coeff i = derivative (P.coeff i) := by
  rw [dX, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa using h), derivative_zero]

/-- The derivation `d/dX + (T² + X) d/dT` of `k[X][T]`. -/
noncomputable def del (P : k[X][X]) : k[X][X] := dX P + (X ^ 2 + C X) * derivative P

lemma del_add (P Q : k[X][X]) : del (P + Q) = del P + del Q := by
  have : dX (P + Q) = dX P + dX Q := by ext1 i; simp [coeff_dX]
  rw [del, del, del, this, derivative_add]; ring

lemma coeff_del_zero (P : k[X][X]) : (del P).coeff 0 = derivative (P.coeff 0) + X * P.coeff 1 := by
  rw [del, coeff_add, coeff_dX, add_mul, coeff_add, coeff_C_mul, coeff_derivative]
  simp [mul_coeff_zero]

lemma coeff_del_succ (P : k[X][X]) (i : ℕ) :
    (del P).coeff (i + 1) = derivative (P.coeff (i + 1)) + (i : k[X]) * P.coeff i + ((i + 2 : ℕ) : k[X]) * (X * P.coeff (i + 2)) := by
  have h : (X ^ 2 * derivative P).coeff (i + 1) = (i : k[X]) * P.coeff i := by
    rcases i with _ | i
    · rw [pow_two, mul_assoc]; simp
    · rw [show i + 1 + 1 = i + 2 by rfl, coeff_X_pow_mul, coeff_derivative]; push_cast; ring
  rw [del, coeff_add, coeff_dX, add_mul, coeff_add, coeff_C_mul, coeff_derivative, h]
  push_cast; ring

lemma natDegree_del (P : k[X][X]) : (del P).natDegree ≤ P.natDegree + 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro t ht
  obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [coeff_del_succ, coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
    coeff_eq_zero_of_natDegree_lt (by omega)]
  simp

/-- Nowicki's theorem: `d/dX + (T² + X) d/dT` is simple. -/
theorem nowicki [CharZero k] (J : Ideal k[X][X]) (hJ : ∀ P ∈ J, del P ∈ J) (h0 : ∃ P ∈ J, P ≠ 0) : (1 : k[X][X]) ∈ J := by
  classical
  have e1 : ∃ n, ∃ P ∈ J, P ≠ 0 ∧ P.natDegree = n := let ⟨P, h1, h2⟩ := h0; ⟨_, P, h1, h2, rfl⟩
  obtain ⟨n, hn, nmin⟩ : ∃ n, (∃ P ∈ J, P ≠ 0 ∧ P.natDegree = n) ∧ ∀ P ∈ J, P ≠ 0 → n ≤ P.natDegree :=
    ⟨Nat.find e1, Nat.find_spec e1, fun P h1 h2 => Nat.find_min' e1 ⟨P, h1, h2, rfl⟩⟩
  have e2 : ∃ d, ∃ P ∈ J, P ≠ 0 ∧ P.natDegree = n ∧ (P.coeff n).natDegree = d := let ⟨P, h1, h2, h3⟩ := hn; ⟨_, P, h1, h2, h3, rfl⟩
  obtain ⟨F, hF, F0, Fn, dmin⟩ : ∃ F ∈ J, F ≠ 0 ∧ F.natDegree = n ∧
      ∀ P ∈ J, P ≠ 0 → P.natDegree = n → (F.coeff n).natDegree ≤ (P.coeff n).natDegree := by
    obtain ⟨F, h1, h2, h3, h4⟩ := Nat.find_spec e2
    exact ⟨F, h1, h2, h3, fun P p1 p2 p3 => h4 ▸ Nat.find_min' e2 ⟨P, p1, p2, p3, rfl⟩⟩
  have ha : F.coeff n ≠ 0 := by rw [← Fn]; exact leadingCoeff_ne_zero.mpr F0
  have hbig : ∀ t, n < t → F.coeff t = 0 := fun t ht => coeff_eq_zero_of_natDegree_lt (by omega)
  -- `F` is an eigenvector
  obtain ⟨q, hq⟩ : ∃ q : k[X], del F = ((n : k[X][X]) * X + C q) * F := by
    set G := del F - (n : k[X][X]) * X * F with hG
    have GJ : G ∈ J := J.sub_mem (hJ F hF) (J.mul_mem_left _ hF)
    have hnX : ∀ t, ((n : k[X][X]) * X * F).coeff (t + 1) = (n : k[X]) * F.coeff t := fun t => by
      rw [mul_assoc, coeff_natCast_mul, coeff_X_mul]
    have Gdeg : ∀ t, n < t → G.coeff t = 0 := by
      intro t ht
      obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [hG, coeff_sub, hnX, coeff_del_succ, hbig (t + 1) (by omega), hbig (t + 2) (by omega)]
      rcases Nat.lt_or_ge n t with h | h
      · rw [hbig t h]; simp
      · obtain rfl : t = n := by omega
        simp
    set r := G.coeff n / F.coeff n with hr
    refine ⟨r, ?_⟩
    set K := G - C r * F with hK
    have KJ : K ∈ J := J.sub_mem GJ (J.mul_mem_left _ hF)
    have Kn : K.coeff n = G.coeff n % F.coeff n := by
      rw [hK, coeff_sub, coeff_C_mul, hr]
      linear_combination -(EuclideanDomain.div_add_mod (G.coeff n) (F.coeff n))
    have Kdeg : K.natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro t ht; rw [hK, coeff_sub, coeff_C_mul, Gdeg t ht, hbig t ht]; simp
    have K0 : K = 0 := by
      by_contra hne
      have h1 := le_antisymm Kdeg (nmin K KJ hne)
      have h2 := dmin K KJ hne h1
      have h3 : K.coeff n ≠ 0 := by rw [← h1]; exact leadingCoeff_ne_zero.mpr hne
      have h4 : (K.coeff n).degree < (F.coeff n).degree := by rw [Kn]; exact EuclideanDomain.mod_lt _ ha
      exact absurd (natDegree_lt_natDegree h3 h4) (by omega)
    rw [hK, hG] at K0; linear_combination K0
  have E0 : derivative (F.coeff 0) + X * F.coeff 1 = q * F.coeff 0 := by
    have := congrArg (fun f => f.coeff 0) hq
    simp only [coeff_del_zero, add_mul, coeff_add, coeff_C_mul] at this
    rw [this, mul_assoc, coeff_natCast_mul]; simp
  have E1 : ∀ e, derivative (F.coeff (e + 1)) + (e : k[X]) * F.coeff e + ((e + 2 : ℕ) : k[X]) * (X * F.coeff (e + 2)) =
      (n : k[X]) * F.coeff e + q * F.coeff (e + 1) := fun e => by
    have := congrArg (fun f => f.coeff (e + 1)) hq
    simp only [coeff_del_succ, add_mul, coeff_add, coeff_C_mul] at this
    rw [mul_assoc (n : k[X][X]), coeff_natCast_mul, coeff_X_mul] at this
    exact this
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · subst hn0
    have h1 : derivative (F.coeff 0) = 0 := by
      refine eq_zero_of_dvd_of_degree_lt (p := F.coeff 0) ⟨q, ?_⟩ (degree_derivative_lt ha)
      rw [hbig 1 (by omega)] at E0; linear_combination E0
    have h2 := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero h1)
    have h3 : F = C (C ((F.coeff 0).coeff 0)) := by
      conv_lhs => rw [eq_C_of_natDegree_eq_zero Fn, h2]
    have h4 : (F.coeff 0).coeff 0 ≠ 0 := fun h => ha (by rw [h2, h, C_0])
    have h5 : (1 : k[X][X]) = C (C ((F.coeff 0).coeff 0)⁻¹) * F := by
      conv_rhs => rw [h3]
      rw [← C_mul, ← C_mul]
      simp [h4]
    rw [h5]; exact J.mul_mem_left _ hF
  · exfalso
    refine no_chain (fun i => F.coeff (n - i)) (-q) n hn1 (by simpa using ha) ?_ ?_ ?_
    · have := E1 (n - 1)
      rw [show n - 1 + 1 = n by omega, hbig (n - 1 + 2) (by omega)] at this
      have h : ((n - 1 : ℕ) : k[X]) = n - 1 := by push_cast [Nat.cast_sub hn1]; ring
      rw [h] at this
      simp only [Nat.sub_zero]
      linear_combination -this
    · intro i hi
      obtain ⟨e, rfl⟩ : ∃ e, n = e + i + 2 := ⟨n - i - 2, by omega⟩
      have := E1 e
      simp only [show e + i + 2 - (i + 2) = e by omega, show e + i + 2 - (i + 1) = e + 1 by omega, show e + i + 2 - i = e + 2 by omega]
      push_cast at this ⊢
      linear_combination -this
    · simp only [Nat.sub_self, show n - (n - 1) = 1 by omega]
      linear_combination E0
end stable


section homog
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] (x y z : A)

/-- `x^m P(-z, -y/x)` for `P(X, T)` of degree at most `m` in `T`. -/
noncomputable def H (m : ℕ) (P : k[X][X]) : A :=
  ∑ i ∈ Finset.range (m + 1), aeval (-z) (P.coeff i) * (-y) ^ i * x ^ (m - i)

lemma H_add (m : ℕ) (P Q : k[X][X]) : H x y z m (P + Q) = H x y z m P + H x y z m Q := by
  simp only [H, coeff_add, map_add, add_mul, Finset.sum_add_distrib]

lemma H_sub (m : ℕ) (P Q : k[X][X]) : H x y z m (P - Q) = H x y z m P - H x y z m Q := by
  simp only [H, coeff_sub, map_sub, sub_mul, Finset.sum_sub_distrib]

lemma H_mono (m i : ℕ) (hi : i ≤ m) (c : k[X]) : H x y z m (C c * X ^ i) = aeval (-z) c * (-y) ^ i * x ^ (m - i) := by
  rw [H, Finset.sum_eq_single i]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro j _ hj; rw [coeff_C_mul_X_pow, if_neg hj]; simp
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma ind_deg {m : ℕ} (p : k[X][X] → Prop) (h0 : p 0) (ha : ∀ P Q, p P → p Q → p (P + Q))
    (hm : ∀ i c, i ≤ m → p (C c * X ^ i)) (P : k[X][X]) (hP : P.natDegree ≤ m) : p P := by
  rw [as_sum_range' P (m + 1) (by omega)]
  simp only [← C_mul_X_pow_eq_monomial]
  refine Finset.sum_induction _ p ha h0 fun i hi => hm i _ ?_
  have := Finset.mem_range.mp hi; omega

lemma H_zero (m : ℕ) : H x y z m (0 : k[X][X]) = 0 := by simp [H]

lemma H_mul (m n : ℕ) (P Q : k[X][X]) (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n) :
    H x y z (m + n) (P * Q) = H x y z m P * H x y z n Q := by
  revert P
  refine ind_deg _ (by simp [H_zero]) (fun P P' h h' => by rw [add_mul, H_add, H_add, h, h', add_mul]) fun i c hi => ?_
  revert Q
  refine ind_deg _ (by simp [H_zero]) (fun P P' h h' => by rw [mul_add, H_add, H_add, h, h', mul_add]) fun j d hj => ?_
  rw [show C c * X ^ i * (C d * X ^ j) = C (c * d) * X ^ (i + j) by rw [C_mul]; ring, H_mono _ _ _ _ _ (by omega),
    H_mono _ _ _ _ _ hi, H_mono _ _ _ _ _ hj, map_mul, show m + n - (i + j) = (m - i) + (n - j) by omega]
  ring

lemma H_one (m : ℕ) : H x y z m (1 : k[X][X]) = x ^ m := by
  have := H_mono x y z m 0 (Nat.zero_le _) (1 : k[X])
  simpa using this

/-- `-(T² + X)` stands for `1/x²`. -/
noncomputable def W : k[X][X] := -(X ^ 2 + C X)

lemma W_deg : (W : k[X][X]).natDegree ≤ 2 := by
  rw [W, natDegree_neg]; exact (natDegree_X_pow_add_C).le

lemma H_W (h : x ^ 2 * z = y ^ 2 + 1) : H x y z 2 (W : k[X][X]) = 1 := by
  have e : (W : k[X][X]) = C (-1) * X ^ 2 + C (-X) * X ^ 0 := by rw [W]; simp; ring
  rw [e, H_add, H_mono _ _ _ _ _ le_rfl, H_mono _ _ _ _ _ (by omega)]
  simp only [map_neg, map_one, aeval_X]
  linear_combination h

lemma H_raise (h : x ^ 2 * z = y ^ 2 + 1) (m j : ℕ) (P : k[X][X]) (hP : P.natDegree ≤ m) :
    ∃ Q : k[X][X], Q.natDegree ≤ m + 2 * j ∧ H x y z (m + 2 * j) Q = H x y z m P := by
  induction j with
  | zero => exact ⟨P, hP, rfl⟩
  | succ j ih =>
    obtain ⟨Q, h1, h2⟩ := ih
    refine ⟨Q * W, natDegree_mul_le.trans (by have := W_deg (k := k); omega), ?_⟩
    rw [show m + 2 * (j + 1) = m + 2 * j + 2 by ring, H_mul _ _ _ _ _ _ _ h1 W_deg, H_W x y z h, mul_one, h2]

/-- Elements that are homogeneous of even degree (`e = 0`) or odd degree (`e = 1`). -/
def Rep (k : Type) [Field k] [Algebra k A] (e : ℕ) (a : A) : Prop := ∃ N, ∃ P : k[X][X], P.natDegree ≤ 2 * N + e ∧ a = H x y z (2 * N + e) P

lemma rep_common (h : x ^ 2 * z = y ^ 2 + 1) {e e' : ℕ} {a b : A} (ha : Rep x y z k e a) (hb : Rep x y z k e' b) :
    ∃ N, ∃ P Q : k[X][X], P.natDegree ≤ 2 * N + e ∧ Q.natDegree ≤ 2 * N + e' ∧ a = H x y z (2 * N + e) P ∧ b = H x y z (2 * N + e') Q := by
  obtain ⟨N, P, h1, h2⟩ := ha
  obtain ⟨N', Q, h1', h2'⟩ := hb
  obtain ⟨P', p1, p2⟩ := H_raise x y z h _ N' P h1
  obtain ⟨Q', q1, q2⟩ := H_raise x y z h _ N Q h1'
  rw [show 2 * N + e + 2 * N' = 2 * (N + N') + e by ring] at p1 p2
  rw [show 2 * N' + e' + 2 * N = 2 * (N + N') + e' by ring] at q1 q2
  exact ⟨N + N', P', Q', p1, q1, h2.trans p2.symm, h2'.trans q2.symm⟩

lemma rep_add (h : x ^ 2 * z = y ^ 2 + 1) {e : ℕ} {a b : A} (ha : Rep x y z k e a) (hb : Rep x y z k e b) : Rep x y z k e (a + b) := by
  obtain ⟨N, P, Q, h1, h2, rfl, rfl⟩ := rep_common x y z h ha hb
  exact ⟨N, P + Q, (natDegree_add_le _ _).trans (max_le h1 h2), (H_add _ _ _ _ _ _).symm⟩

/-- Sums of an even and an odd element. -/
def Rep2 (k : Type) [Field k] [Algebra k A] (a : A) : Prop := ∃ b c, Rep x y z k 0 b ∧ Rep x y z k 1 c ∧ a = b + c

lemma rep2_all (h : x ^ 2 * z = y ^ 2 + 1) (hgen : ∀ a : A, a ∈ Algebra.adjoin k ({x, y, z} : Set A)) (a : A) : Rep2 x y z k a := by
  have r0 : ∀ e, Rep x y z k e (0 : A) := fun e => ⟨0, 0, by simp, (H_zero _ _ _ _).symm⟩
  have ee : ∀ a b : A, Rep x y z k 0 a → Rep x y z k 0 b → Rep x y z k 0 (a * b) := by
    rintro _ _ ⟨N, P, h1, rfl⟩ ⟨N', Q, h1', rfl⟩
    exact ⟨N + N', P * Q, natDegree_mul_le.trans (by omega), by
      rw [← H_mul _ _ _ _ _ _ _ h1 h1']; congr 1; ring⟩
  have eo : ∀ a b : A, Rep x y z k 0 a → Rep x y z k 1 b → Rep x y z k 1 (a * b) := by
    rintro _ _ ⟨N, P, h1, rfl⟩ ⟨N', Q, h1', rfl⟩
    exact ⟨N + N', P * Q, natDegree_mul_le.trans (by omega), by
      rw [← H_mul _ _ _ _ _ _ _ h1 h1']; congr 1; ring⟩
  have oo : ∀ a b : A, Rep x y z k 1 a → Rep x y z k 1 b → Rep x y z k 0 (a * b) := by
    rintro _ _ ⟨N, P, h1, rfl⟩ ⟨N', Q, h1', rfl⟩
    exact ⟨N + N' + 1, P * Q, natDegree_mul_le.trans (by omega), by
      rw [← H_mul _ _ _ _ _ _ _ h1 h1']; congr 1; ring⟩
  refine Algebra.adjoin_induction (p := fun a _ => Rep2 x y z k a) ?_ ?_ ?_ ?_ (hgen a)
  · rintro a (rfl | rfl | rfl)
    · exact ⟨0, a, r0 0, ⟨0, 1, by simp, by simp [H_one]⟩, by simp⟩
    · refine ⟨0, a, r0 0, ⟨0, C (-1) * X ^ 1, (natDegree_C_mul_X_pow_le _ _), ?_⟩, by simp⟩
      rw [H_mono _ _ _ _ _ (by omega)]; simp
    · refine ⟨a, 0, ⟨0, C (-X) * X ^ 0, (natDegree_C_mul_X_pow_le _ _), ?_⟩, r0 1, by simp⟩
      rw [H_mono _ _ _ _ _ (by omega)]; simp
  · intro r
    refine ⟨algebraMap k A r, 0, ⟨0, C (C r) * X ^ 0, (natDegree_C_mul_X_pow_le _ _), ?_⟩, r0 1, by simp⟩
    rw [H_mono _ _ _ _ _ (by omega)]; simp
  · rintro _ _ _ _ ⟨b, c, h1, h2, rfl⟩ ⟨b', c', h1', h2', rfl⟩
    exact ⟨b + b', c + c', rep_add x y z h h1 h1', rep_add x y z h h2 h2', by ring⟩
  · rintro _ _ _ _ ⟨b, c, h1, h2, rfl⟩ ⟨b', c', h1', h2', rfl⟩
    exact ⟨b * b' + c * c', b * c' + b' * c, rep_add x y z h (ee _ _ h1 h1') (oo _ _ h2 h2'), rep_add x y z h (eo _ _ h1 h2') (eo _ _ h1' h2),
      by ring⟩

/-- `1/x²` is not a square. -/
lemma W_nonsquare (P Q : k[X][X]) (h : W * P ^ 2 = Q ^ 2) : P = 0 ∧ Q = 0 := by
  by_cases hP : P = 0
  · subst hP; refine ⟨rfl, ?_⟩; simpa using h.symm
  exfalso
  have h1 := congrArg (Bivariate.swap (R := k)) h
  rw [map_mul, map_pow, map_pow] at h1
  have hW : Bivariate.swap (R := k) W = -(X + C (X ^ 2)) := by
    rw [W, map_neg, map_add, map_pow, Bivariate.swap_Y, Bivariate.swap_X, C_pow, add_comm]
  have hP' : Bivariate.swap (R := k) P ≠ 0 := fun h => hP ((map_eq_zero_iff _ (Bivariate.swap (R := k)).injective).mp h)
  have hW0 : (-(X + C (X ^ 2)) : k[X][X]) ≠ 0 := neg_ne_zero.mpr (X_add_C_ne_zero _)
  have h2 := congrArg natDegree h1
  rw [hW, natDegree_mul hW0 (pow_ne_zero _ hP'), natDegree_neg, natDegree_X_add_C, natDegree_pow, natDegree_pow] at h2
  omega

variable [CharZero k] (D : Derivation k A A)

lemma D_aeval (hz : D z = -1) (c : k[X]) : D (aeval (-z) c) = aeval (-z) (derivative c) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n a =>
    rw [aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, map_neg, hz, Derivation.map_algebraMap, derivative_monomial,
      aeval_monomial]
    simp only [nsmul_eq_mul, smul_eq_mul, map_mul, map_natCast]; ring

lemma D_H (hx : D x = y + (1 / 2 : k) • x ^ 3) (hy : D y = x * z + (1 / 2 : k) • (x ^ 2 * y)) (hz : D z = -1) (m : ℕ) (P : k[X][X])
    (hP : P.natDegree ≤ m) :
    x * D (H x y z m P) = m * (y + (1 / 2 : k) • x ^ 3) * H x y z m P + H x y z (m + 1) (del P) := by
  revert P
  have d0 : del (0 : k[X][X]) = 0 := by simp [del, dX]
  refine ind_deg _ (by simp [H_zero, d0]) (fun P P' h h' => by
    rw [H_add, map_add, mul_add, h, h', del_add, H_add]; ring) fun i c hi => ?_
  have hd : del (C c * X ^ i) = C (derivative c) * X ^ i + (C ((i : k[X]) * c) * X ^ (i + 1) + C ((i : k[X]) * (X * c)) * X ^ (i - 1)) := by
    have h1 : dX (C c * X ^ i) = C (derivative c) * X ^ i := by
      ext1 j; rw [coeff_dX, coeff_C_mul_X_pow, coeff_C_mul_X_pow]; split_ifs <;> simp
    rw [del, h1, derivative_C_mul_X_pow]
    rcases i with _ | i
    · simp
    · simp only [Nat.add_sub_cancel, C_mul, map_natCast]; push_cast; ring
  rw [hd, H_add, H_add, H_mono _ _ _ _ _ hi, H_mono _ _ _ _ _ (by omega), H_mono _ _ _ _ _ (by omega), H_mono _ _ _ _ _ (by omega),
    Derivation.leibniz, Derivation.leibniz, D_aeval z D hz, Derivation.leibniz_pow, Derivation.leibniz_pow, map_neg, hx, hy]
  simp only [map_mul, map_natCast, aeval_X, smul_eq_mul, nsmul_eq_mul]
  simp only [Algebra.smul_def]
  obtain ⟨r, rfl⟩ : ∃ r, m = i + r := ⟨m - i, by omega⟩
  rw [show i + r - i = r by omega, show i + r + 1 - i = r + 1 by omega, show i + r + 1 - (i + 1) = r by omega]
  generalize algebraMap k A (1 / 2) = u
  generalize aeval (-z) (derivative c) = c'
  generalize aeval (-z) c = c0
  rcases i with _ | i <;> rcases r with _ | r
  · push_cast; ring
  · simp only [Nat.add_sub_cancel]; push_cast; ring
  · simp only [Nat.add_sub_cancel, show i + 1 + 0 + 1 - i = 2 by omega]; push_cast; ring
  · simp only [Nat.add_sub_cancel, show i + 1 + (r + 1) + 1 - i = r + 3 by omega]; push_cast; ring

theorem simple_abs (h : x ^ 2 * z = y ^ 2 + 1) (hgen : ∀ a : A, a ∈ Algebra.adjoin k ({x, y, z} : Set A))
    (hx : D x = y + (1 / 2 : k) • x ^ 3) (hy : D y = x * z + (1 / 2 : k) • (x ^ 2 * y)) (hz : D z = -1) : IsSimpleDerivation D := by
  intro I hI
  by_cases hb : I = ⊥
  · exact Or.inl hb
  right
  -- the ideal of polynomials
  let J : Ideal k[X][X] :=
    { carrier := {P | ∃ m, P.natDegree ≤ m ∧ H x y z m P ∈ I}
      zero_mem' := ⟨0, by simp, by rw [H_zero]; exact I.zero_mem⟩
      add_mem' := by
        rintro P Q ⟨m, h1, h2⟩ ⟨n, h3, h4⟩
        refine ⟨m + n, (natDegree_add_le _ _).trans (max_le (by omega) (by omega)), ?_⟩
        rw [H_add]
        refine I.add_mem ?_ ?_
        · have := H_mul x y z m n P 1 h1 (by simp)
          rw [mul_one] at this; rw [this]; exact I.mul_mem_right _ h2
        · have := H_mul x y z m n 1 Q (by simp) h3
          rw [one_mul] at this; rw [this]; exact I.mul_mem_left _ h4
      smul_mem' := by
        rintro Q P ⟨m, h1, h2⟩
        refine ⟨Q.natDegree + m, natDegree_mul_le.trans (by omega), ?_⟩
        rw [smul_eq_mul, H_mul _ _ _ _ _ _ _ le_rfl h1]; exact I.mul_mem_left _ h2 }
  have h1 : (1 : k[X][X]) ∈ J := by
    refine nowicki J ?_ ?_
    · rintro P ⟨m, h1, h2⟩
      refine ⟨m + 1, (natDegree_del P).trans (by omega), ?_⟩
      have := D_H x y z D hx hy hz m P h1
      rw [show H x y z (m + 1) (del P) = x * D (H x y z m P) - m * (y + (1 / 2 : k) • x ^ 3) * H x y z m P by rw [this]; ring]
      exact I.sub_mem (I.mul_mem_left _ (hI _ h2)) (I.mul_mem_left _ h2)
    · obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
      obtain ⟨b, c, hb', hc', rfl⟩ := rep2_all x y z h hgen a
      obtain ⟨N, P, Q, p1, p2, p3, p4⟩ := rep_common x y z h hb' hc'
      refine ⟨W * P ^ 2 - Q ^ 2, ⟨2 * (2 * N + 1), ?_, ?_⟩, fun h0 => ?_⟩
      · have := W_deg (k := k)
        refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
        · have := natDegree_pow_le (p := P) (n := 2); omega
        · have := natDegree_pow_le (p := Q) (n := 2); omega
      · have e1 : H x y z (2 * (2 * N + 1)) (W * P ^ 2) = b ^ 2 := by
          rw [show 2 * (2 * N + 1) = 2 + ((2 * N + 0) + (2 * N + 0)) by ring, pow_two, H_mul _ _ _ _ _ _ _ W_deg (natDegree_mul_le.trans (by omega)),
            H_mul _ _ _ _ _ _ _ p1 p1, H_W x y z h, ← p3]; ring
        have e2 : H x y z (2 * (2 * N + 1)) (Q ^ 2) = c ^ 2 := by
          rw [show 2 * (2 * N + 1) = (2 * N + 1) + (2 * N + 1) by ring, pow_two, H_mul _ _ _ _ _ _ _ p2 p2, ← p4]; ring
        rw [H_sub, e1, e2, show b ^ 2 - c ^ 2 = (b - c) * (b + c) by ring]
        exact I.mul_mem_left _ ha
      · obtain ⟨rfl, rfl⟩ := W_nonsquare P Q (sub_eq_zero.mp h0)
        exact ha0 (by rw [p3, p4, H_zero, H_zero, add_zero])
  obtain ⟨m, -, hm⟩ := h1
  rw [H_one] at hm
  -- powers of `x` go down
  have unit : ∀ (r : k) (a : A), r ≠ 0 → r • a ∈ I → a ∈ I := fun r a hr ha => by
    have := I.mul_mem_left (algebraMap k A r⁻¹) ha
    rwa [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hr, one_smul] at this
  have down : ∀ m, x ^ (m + 1) ∈ I → x ^ m * y ∈ I := by
    intro m hm
    have h1 := hI _ hm
    rw [Derivation.leibniz_pow, hx, Nat.add_sub_cancel] at h1
    refine unit (m + 1 : ℕ) _ (by exact_mod_cast (by omega : m + 1 ≠ 0)) ?_
    have h2 := I.sub_mem h1 (I.mul_mem_left (((m + 1 : ℕ) : A) * algebraMap k A (1 / 2) * x ^ 2) hm)
    convert h2 using 1
    simp only [smul_eq_mul, nsmul_eq_mul]; simp only [Algebra.smul_def, map_natCast]; ring
  have key : ∀ m, x ^ m ∈ I → (1 : A) ∈ I := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases m with _ | _ | m
      · simpa using hm
      · have h2 := down 0 hm
        simp only [zero_add, pow_one, pow_zero, one_mul] at hm h2
        have := I.sub_mem (I.mul_mem_left (x * z) hm) (I.mul_mem_left y h2)
        rwa [show x * z * x - y * y = 1 by linear_combination h] at this
      · have h2 := down _ hm
        have h3 := hI _ h2
        refine ih m (by omega) (unit (m + 1 : ℕ) _ (by exact_mod_cast (by omega : m + 1 ≠ 0)) ?_)
        rw [Derivation.leibniz, Derivation.leibniz_pow, hx, hy, Nat.add_sub_cancel] at h3
        have h4 := I.sub_mem (I.add_mem (I.mul_mem_left (((m + 1 : ℕ) : A) * z + z) hm)
          (I.mul_mem_left (((m + 1 : ℕ) : A) * algebraMap k A (1 / 2) * x ^ 2 + algebraMap k A (1 / 2) * x ^ 2) h2)) h3
        convert h4 using 1
        simp only [smul_eq_mul, nsmul_eq_mul]; simp only [Algebra.smul_def, map_natCast]
        push_cast
        linear_combination (-(m + 1 : A) * x ^ m) * h
  exact I.eq_top_iff_one.mpr (key m hm)
end homog


section concrete

lemma sign_x {k A : Type} [Field k] [CommRing A] [Algebra k A] (r : k) (x y : A) : -y + r • (-x) ^ 3 = -(y + r • x ^ 3) := by
  simp only [Algebra.smul_def]; ring

lemma sign_y {k A : Type} [Field k] [CommRing A] [Algebra k A] (r : k) (x y z : A) :
    -x * z + r • ((-x) ^ 2 * -y) = -(x * z + r • (x ^ 2 * y)) := by
  simp only [Algebra.smul_def]; ring

variable (k : Type) [Field k]

/-- The algebra `k[x, y, z] / (x² z - y² - 1)`. -/
abbrev Alg : Type := DanielewskiAlgebra (X ^ 2 : k[X]) (X ^ 2 + 1 : k[X][X])

noncomputable abbrev cx : Alg k := coord (X ^ 2 : k[X]) (X ^ 2 + 1 : k[X][X]) 0
noncomputable abbrev cy : Alg k := coord (X ^ 2 : k[X]) (X ^ 2 + 1 : k[X][X]) 1
noncomputable abbrev cz : Alg k := coord (X ^ 2 : k[X]) (X ^ 2 + 1 : k[X][X]) 2

noncomputable abbrev proj : MvPolynomial (Fin 3) k →ₐ[k] Alg k := Ideal.Quotient.mkₐ k _

lemma proj_X (i : Fin 3) : proj k (MvPolynomial.X i) = coord (X ^ 2 : k[X]) (X ^ 2 + 1 : k[X][X]) i := rfl

lemma rel_eq : relation (X ^ 2 : k[X]) (X ^ 2 + 1 : k[X][X]) =
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 - (MvPolynomial.X 1 ^ 2 + 1) := by
  simp [relation]

lemma proj_zero (a : MvPolynomial (Fin 3) k) : proj k a = 0 ↔ relation (X ^ 2 : k[X]) (X ^ 2 + 1 : k[X][X]) ∣ a := by
  rw [← Ideal.mem_span_singleton]; exact Ideal.Quotient.eq_zero_iff_mem

lemma proj_surj : Function.Surjective (proj k) := Ideal.Quotient.mk_surjective

lemma base : cx k ^ 2 * cz k = cy k ^ 2 + 1 := by
  have := (congrArg (proj k) (rel_eq k)).symm.trans ((proj_zero k _).mpr (dvd_refl _))
  simp only [map_sub, map_mul, map_pow, map_add, map_one, proj_X] at this
  exact sub_eq_zero.mp this

lemma gens (a : Alg k) : a ∈ Algebra.adjoin k ({cx k, cy k, cz k} : Set (Alg k)) := by
  obtain ⟨p, rfl⟩ := proj_surj k a
  induction p using MvPolynomial.induction_on with
  | C r => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ?_)
    rw [proj_X]; fin_cases i <;> simp

noncomputable def D0 : Derivation k (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k) :=
  MvPolynomial.mkDerivation k ![MvPolynomial.X 1 + (1 / 2 : k) • MvPolynomial.X 0 ^ 3,
    MvPolynomial.X 0 * MvPolynomial.X 2 + (1 / 2 : k) • (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1), -1]

lemma D0_X (i : Fin 3) : D0 k (MvPolynomial.X i) = ![MvPolynomial.X 1 + (1 / 2 : k) • MvPolynomial.X 0 ^ 3,
    MvPolynomial.X 0 * MvPolynomial.X 2 + (1 / 2 : k) • (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1), -1] i :=
  MvPolynomial.mkDerivation_X ..

variable [CharZero k]

lemma D0_rel : D0 k (relation (X ^ 2 : k[X]) (X ^ 2 + 1 : k[X][X])) =
    MvPolynomial.X 0 ^ 2 * relation (X ^ 2 : k[X]) (X ^ 2 + 1 : k[X][X]) := by
  have h2 : (MvPolynomial.C (1 / 2 : k) : MvPolynomial (Fin 3) k) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin 3) k) = MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm, ← MvPolynomial.C_mul,
      one_div, inv_mul_cancel₀ two_ne_zero, MvPolynomial.C_1]
  rw [rel_eq]
  simp only [map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_one_eq_zero, D0_X, smul_eq_mul, nsmul_eq_mul,
    MvPolynomial.smul_eq_C_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  linear_combination (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 2 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) * h2

lemma D0_ker (a : MvPolynomial (Fin 3) k) (h : proj k a = 0) : proj k (D0 k a) = 0 := by
  rw [proj_zero] at h ⊢
  obtain ⟨b, rfl⟩ := h
  rw [Derivation.leibniz, D0_rel]
  exact dvd_add (Dvd.intro _ rfl) ((Dvd.intro_left _ rfl).mul_left b)

/-- The derivation. -/
noncomputable def Der : Derivation k (Alg k) (Alg k) := Derivation.liftOfSurjective (proj_surj k) (D0_ker k)

lemma Der_coord (i : Fin 3) : Der k (coord (X ^ 2 : k[X]) (X ^ 2 + 1 : k[X][X]) i) = proj k (D0 k (MvPolynomial.X i)) := by
  rw [← proj_X, Der]; exact Derivation.liftOfSurjective_apply (proj_surj k) (D0_ker k) _

lemma Der_x : Der k (cx k) = cy k + (1 / 2 : k) • cx k ^ 3 := by
  rw [Der_coord, D0_X]; simp only [Matrix.cons_val_zero, map_add, map_smul, map_pow, proj_X]

lemma Der_y : Der k (cy k) = cx k * cz k + (1 / 2 : k) • (cx k ^ 2 * cy k) := by
  rw [Der_coord, D0_X]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_smul, map_pow, map_mul, proj_X]

lemma Der_z : Der k (cz k) = -1 := by
  rw [Der_coord, D0_X]; simp

omit [CharZero k] in
lemma flip_ker (a : MvPolynomial (Fin 3) k) (ha : a ∈ Ideal.span {relation (X ^ 2 : k[X]) (X ^ 2 + 1 : k[X][X])}) :
    MvPolynomial.aeval ![-cx k, -cy k, cz k] a = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
  rw [map_mul]
  have : (MvPolynomial.aeval ![-cx k, -cy k, cz k]) (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 - (MvPolynomial.X 1 ^ 2 + 1) :
      MvPolynomial (Fin 3) k) = 0 := by
    simp only [map_sub, map_mul, map_pow, map_add, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination base k
  rw [(congrArg (MvPolynomial.aeval ![-cx k, -cy k, cz k]) (rel_eq k)).trans this, zero_mul]

noncomputable def flipHom : Alg k →ₐ[k] Alg k := Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![-cx k, -cy k, cz k]) (flip_ker k)

omit [CharZero k] in
lemma flipHom_coord (i : Fin 3) : flipHom k (coord (X ^ 2 : k[X]) (X ^ 2 + 1 : k[X][X]) i) = ![-cx k, -cy k, cz k] i := by
  have : flipHom k (proj k (MvPolynomial.X i)) = MvPolynomial.aeval ![-cx k, -cy k, cz k] (MvPolynomial.X i) := rfl
  rw [← proj_X, this, MvPolynomial.aeval_X]

omit [CharZero k] in
lemma flip_flip : (flipHom k).comp (flipHom k) = AlgHom.id k _ := by
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => ?_)
  show flipHom k (flipHom k (coord _ _ i)) = coord _ _ i
  rw [flipHom_coord]
  fin_cases i
  · show flipHom k (-cx k) = cx k
    rw [map_neg, flipHom_coord]; simp
  · show flipHom k (-cy k) = cy k
    rw [map_neg, flipHom_coord]; simp
  · show flipHom k (cz k) = cz k
    rw [flipHom_coord]; simp

/-- The automorphism `x ↦ -x, y ↦ -y, z ↦ z`. -/
noncomputable def flip : Alg k ≃ₐ[k] Alg k := AlgEquiv.ofAlgHom (flipHom k) (flipHom k) (flip_flip k) (flip_flip k)

omit [CharZero k] in
lemma flip_x : flip k (cx k) = -cx k := flipHom_coord k 0
omit [CharZero k] in
lemma flip_y : flip k (cy k) = -cy k := flipHom_coord k 1
omit [CharZero k] in
lemma flip_z : flip k (cz k) = cz k := flipHom_coord k 2

lemma flip_comm (a : Alg k) : flip k (Der k a) = Der k (flip k a) := by
  refine Algebra.adjoin_induction (p := fun a _ => flip k (Der k a) = Der k (flip k a)) ?_ ?_ ?_ ?_ (gens k a)
  · rintro a (rfl | rfl | rfl)
    · rw [flip_x, map_neg, Der_x, map_add, map_smul, map_pow, flip_x, flip_y]; exact sign_x _ _ _
    · rw [flip_y, map_neg, Der_y, map_add, map_smul, map_mul, map_mul, map_pow, flip_x, flip_y, flip_z]; exact sign_y _ _ _ _
    · rw [flip_z, Der_z, map_neg, map_one]
  · intro r; simp
  · intro a b _ _ ha hb; rw [map_add, map_add, map_add, map_add, ha, hb]
  · intro a b _ _ ha hb
    rw [Derivation.leibniz, map_add, map_mul (flip k) a b, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ha, hb,
      smul_eq_mul, smul_eq_mul]

lemma x_ne : cx k ≠ 0 := by
  intro h
  have h1 : proj k (MvPolynomial.X 0) = 0 := h
  rw [proj_zero, rel_eq] at h1
  obtain ⟨b, hb⟩ := h1
  have := congrArg (MvPolynomial.eval ![(1 : k), 0, 1]) hb
  simp at this

lemma flip_ne : flip k ≠ 1 := by
  intro h
  have h1 := flip_x k
  rw [h, AlgEquiv.one_apply] at h1
  have h2 : (2 : k) • cx k = 0 := by rw [two_smul]; linear_combination h1
  exact x_ne k ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

omit [CharZero k] in
lemma flip_sq : flip k * flip k = 1 := by
  ext a; exact DFunLike.congr_fun (flip_flip k) a

lemma Der_simple : IsSimpleDerivation (Der k) :=
  simple_abs (cx k) (cy k) (cz k) (Der k) (base k) (gens k) (Der_x k) (Der_y k) (Der_z k)

theorem no_question [IsAlgClosed k] :
    ¬ ∀ (c : k[X]) (q : k[X][X]), 2 ≤ c.natDegree → 2 ≤ q.natDegree → (∃ r : k, r ≠ 0 ∧ q.leadingCoeff = C r) →
        ∀ D : Derivation k (DanielewskiAlgebra c q) (DanielewskiAlgebra c q), IsSimpleDerivation D →
          ∀ σ : DanielewskiAlgebra c q ≃ₐ[k] DanielewskiAlgebra c q, (∀ a, σ (D a) = D (σ a)) → σ = 1 := by
  intro h
  have e : (X ^ 2 + 1 : k[X][X]) = X ^ 2 + C 1 := by simp
  refine flip_ne k (h (X ^ 2) (X ^ 2 + 1) (by simp) (by rw [e, natDegree_X_pow_add_C]) ⟨1, one_ne_zero, ?_⟩ (Der k) (Der_simple k)
    (flip k) (flip_comm k))
  rw [e, leadingCoeff_X_pow_add_C (by norm_num)]; simp

theorem all_parts :
    (∀ (k : Type) [Field k] [CharZero k],
      let c : k[X] := X ^ 2
      let q : k[X][X] := X ^ 2 + 1
      let x := coord c q 0
      let y := coord c q 1
      let z := coord c q 2
      ∃ (D : Derivation k (DanielewskiAlgebra c q) (DanielewskiAlgebra c q))
        (σ : DanielewskiAlgebra c q ≃ₐ[k] DanielewskiAlgebra c q),
        (D x = y + (1 / 2 : k) • x ^ 3 ∧ D y = x * z + (1 / 2 : k) • (x ^ 2 * y) ∧ D z = -1) ∧
        (σ x = -x ∧ σ y = -y ∧ σ z = z) ∧
        IsSimpleDerivation D ∧ (∀ a, σ (D a) = D (σ a)) ∧ σ ≠ 1 ∧ σ * σ = 1) ∧
    (∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
      ¬ ∀ (c : k[X]) (q : k[X][X]), 2 ≤ c.natDegree → 2 ≤ q.natDegree → (∃ r : k, r ≠ 0 ∧ q.leadingCoeff = C r) →
        ∀ D : Derivation k (DanielewskiAlgebra c q) (DanielewskiAlgebra c q), IsSimpleDerivation D →
          ∀ σ : DanielewskiAlgebra c q ≃ₐ[k] DanielewskiAlgebra c q, (∀ a, σ (D a) = D (σ a)) → σ = 1) :=
  ⟨fun k _ _ => ⟨Der k, flip k, ⟨Der_x k, Der_y k, Der_z k⟩, ⟨flip_x k, flip_y k, flip_z k⟩, Der_simple k, flip_comm k, flip_ne k, flip_sq k⟩,
    fun k _ _ _ => no_question k⟩

end concrete

end OMA.DAN


theorem OMA.solution : type_of% @OMA.S_arxiv_2606_16810_c2.main :=
  OMA.DAN.all_parts
