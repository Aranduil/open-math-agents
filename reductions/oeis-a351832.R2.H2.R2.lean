import OMAReductions.R_oeis_a351832_R2

-- Credit: @kumagi
-- Source: Zhi-Wei Sun, https://oeis.org/A351832
-- Uses the progression lemmas of @Ethant35 in the parent reduction.
/-!
Split the divisor sum of the character modulo four by removing both
short sides of the hyperbola. Compute each short side exactly over
whole periods. The two estimates are conjectural.
-/
namespace OMA.R_oeis_a351832_R2_H2_R2

open Finset ZMod Polynomial
open OMA.R_oeis_a351832_R2 (on_progression)

/-- The signed sum of local root densities has positive limsup. -/
def H1 : Prop := ∀ n c r d : ℕ,
    ((n%8 = 2 ∧ d = 8) ∨ (n%16 = 6 ∧ d = 4)) →
    ¬ (n%952 = 934 ∨ n%1544 = 1158 ∨ n%1608 = 702 ∨
        n%2856 = 2646 ∨ n%2952 = 2430 ∨ n%4824 = 1206) →
    c+n = (n+1)^6 → r < 32 → (r^6+c)%(4*d) = d →
    ∃ δ : ℚ, 0 < δ ∧ ∀ N : ℕ, ∃ D ≥ N,
      δ ≤ ∑ a ∈ Icc 1 D, (χ₄ a : ℚ) *
        ((range (d*a)).filter (fun i => d*a ∣ (32*i+r)^6+c)).card / (d*a : ℚ)

/-- A one-sided average estimate on the remaining factor pairs.
For each sufficiently large cutoff, one block of whole periods suffices. -/
def H2 : Prop := ∀ n c r d : ℕ,
    ((n%8 = 2 ∧ d = 8) ∨ (n%16 = 6 ∧ d = 4)) →
    ¬ (n%952 = 934 ∨ n%1544 = 1158 ∨ n%1608 = 702 ∨
        n%2856 = 2646 ∨ n%2952 = 2430 ∨ n%4824 = 1206) →
    c+n = (n+1)^6 → r < 32 → (r^6+c)%(4*d) = d →
    ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ D ≥ N, ∃ T : ℕ, 0 < T ∧ d*D.factorial ∣ T ∧
      let U := fun i : ℕ => ((32*(T+i)+r)^6+c)/d
      (-ε) * T ≤ ∑ i ∈ range T,
        ∑ z ∈ (U i).divisorsAntidiagonal with (D < z.1 ∧ D < z.2), (χ₄ z.1 : ℚ)

lemma even_of_mass {u : ℕ} (hu : u ≠ 0)
    (h : 0 < ∑ a ∈ u.divisors, (χ₄ a : ℚ)) (p : ℕ) (hp : p.Prime) (hr : p%4=3) :
    Even (padicValNat p u) := by
  let f : ArithmeticFunction ℚ := ⟨fun m => (χ₄ m : ℚ), by simp⟩
  have mult : f.IsMultiplicative := by
    constructor
    · simp [f]
    · intro a b _
      change (χ₄ (↑(a*b : ℕ)) : ℚ) = (χ₄ a : ℚ) * (χ₄ b : ℚ)
      rw [Nat.cast_mul, map_mul, Int.cast_mul]
  let F := f * (ArithmeticFunction.zeta : ArithmeticFunction ℚ)
  have hF : F.IsMultiplicative := mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hf : 0 < F u := by
    unfold F
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    exact h
  rw [← Nat.factorization_def u hp]
  by_contra hn
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hn
  have vanish : F (p ^ u.factorization p) = 0 := by
    unfold F
    rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    have e (i : ℕ) : f (p^i) = (-1:ℚ)^i := by
      change (χ₄ (↑(p^i : ℕ)) : ℚ) = _
      rw [Nat.cast_pow, map_pow, χ₄_nat_three_mod_four hr]
      push_cast
      rfl
    simp_rw [e]
    have eq := geom_sum_mul (-1:ℚ) (u.factorization p + 1)
    have even : Even (u.factorization p + 1) := ⟨k+1, by omega⟩
    rw [even.neg_one_pow] at eq
    linarith
  have e := hF.map_mul_of_coprime
    ((Nat.coprime_ordCompl hp hu).pow_left (u.factorization p))
  rw [Nat.ordProj_mul_ordCompl_eq_self, vanish, zero_mul] at e
  exact hf.ne' e

lemma mates {a b u : ℕ} (hu : u%4 = 1) (he : a*b = u) :
    (χ₄ a : ℚ) = (χ₄ b : ℚ) := by
  have h := χ₄_nat_one_mod_four hu
  rw [← he, Nat.cast_mul, map_mul] at h
  have hh : ∀ i j : ZMod 4, χ₄ i * χ₄ j = 1 → χ₄ i = χ₄ j := by decide
  exact_mod_cast hh _ _ h

lemma hyperbola {u D : ℕ} (hu : u%4 = 1) (hD : D^2 < u) :
    (∑ a ∈ u.divisors, (χ₄ a : ℚ)) =
    2 * (∑ a ∈ Icc 1 D, if a ∣ u then (χ₄ a : ℚ) else 0) +
      ∑ z ∈ u.divisorsAntidiagonal with (D < z.1 ∧ D < z.2), (χ₄ z.1 : ℚ) := by
  let w := fun a : ℕ => if a ≤ D then (χ₄ a : ℚ) else 0
  have short : ∑ a ∈ Icc 1 D, (if a ∣ u then (χ₄ a : ℚ) else 0) =
      ∑ a ∈ u.divisors, w a := by
    unfold w
    rw [← sum_filter, ← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext a
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    have pos : 0 < u := by omega
    exact ⟨fun h => ⟨⟨h.2, pos.ne'⟩, h.1.2⟩, fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 pos, h.2⟩, h.1.1⟩⟩
  have split : 2 * (∑ a ∈ u.divisors, w a) =
      (∑ z ∈ u.divisorsAntidiagonal, w z.1) + ∑ z ∈ u.divisorsAntidiagonal, w z.2 := by
    rw [two_mul, Nat.sum_divisorsAntidiagonal (fun a _ => w a),
      Nat.sum_divisorsAntidiagonal' (fun _ b => w b)]
  rw [short, split, sum_filter,
    ← Nat.sum_divisorsAntidiagonal (fun a _ => (χ₄ a : ℚ))]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨he, _⟩ := Nat.mem_divisorsAntidiagonal.mp hz
  by_cases ha : z.1 ≤ D
  · have hb : D < z.2 := by
      by_contra! h
      have hm := Nat.mul_le_mul ha h
      rw [he, ← sq] at hm
      omega
    simp [w, ha, hb.not_ge, ha.not_gt]
  · by_cases hb : z.2 ≤ D
    · simp only [w, if_neg ha, if_pos hb, zero_add, hb.not_gt, and_false, if_false, add_zero]
      exact mates hu he
    · simp [w, ha, hb, lt_of_not_ge ha, lt_of_not_ge hb]

lemma cycles (P : ℕ) (f : ℕ → ℚ)
    (h : ∀ k i : ℕ, P ∣ k → f (k+i) = f i) (m : ℕ) :
    ∑ i ∈ range (P*m), f i = (m : ℚ) * ∑ i ∈ range P, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [h (P*m) _ (dvd_mul_right _ _)]
    push_cast
    ring

lemma complete_sum (c r d a T : ℕ) (hd : 0 < d) (ha : 0 < a)
    (ht : d*a ∣ T) (U : ℕ → ℕ) (hu : ∀ i, (32*(T+i)+r)^6+c = d*U i) :
    (∑ i ∈ range T, if a ∣ U i then (χ₄ a : ℚ) else 0) =
      T * ((χ₄ a : ℚ) * ((range (d*a)).filter
        (fun i => d*a ∣ (32*i+r)^6+c)).card / (d*a : ℚ)) := by
  let f := fun i : ℕ => if d*a ∣ (32*i+r)^6+c then (χ₄ a : ℚ) else 0
  have per (k i : ℕ) (hk : d*a ∣ k) : f (k+i) = f i := by
    have he : k+i ≡ i [MOD d*a] := by
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hk).add_right i
    have he' := (((he.mul_left 32).add_right r).pow 6).add_right c
    unfold f
    rw [if_congr (he'.dvd_iff (dvd_refl _)) rfl rfl]
  have base : ∑ i ∈ range (d*a), f i =
      ((range (d*a)).filter (fun i => d*a ∣ (32*i+r)^6+c)).card * (χ₄ a : ℚ) := by
    unfold f
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  calc
    _ = ∑ i ∈ range T, f i := by
      refine sum_congr rfl fun i _ => ?_
      rw [← per T i ht]
      unfold f
      simp only [hu, Nat.mul_dvd_mul_iff_left hd]
    _ = _ := by
      obtain ⟨m,hm⟩ := ht
      rw [hm, cycles _ f per, base]
      push_cast
      field_simp

lemma mass_formula (c r d D T : ℕ) (hd : 0 < d) (ht : d*D.factorial ∣ T)
    (U : ℕ → ℕ) (hu : ∀ i, (32*(T+i)+r)^6+c = d*U i)
    (hm : ∀ i, U i % 4 = 1) (hl : ∀ i, D^2 < U i) :
    ∑ i ∈ range T, (∑ a ∈ (U i).divisors, (χ₄ a : ℚ)) =
    2 * (T * (∑ a ∈ Icc 1 D, (χ₄ a : ℚ) *
      ((range (d*a)).filter (fun i => d*a ∣ (32*i+r)^6+c)).card / (d*a : ℚ))) +
    ∑ i ∈ range T,
      ∑ z ∈ (U i).divisorsAntidiagonal with (D < z.1 ∧ D < z.2), (χ₄ z.1 : ℚ) := by
  simp_rw [fun i => hyperbola (hm i) (hl i)]
  rw [sum_add_distrib, ← mul_sum, sum_comm, add_left_inj]
  apply congrArg (fun t : ℚ => 2*t)
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨hp,hD⟩ := mem_Icc.mp ha
  exact complete_sum c r d a T hd hp
    ((Nat.mul_dvd_mul_left d (Nat.dvd_factorial hp hD)).trans ht) U hu

lemma large_value {D d T i r c u : ℕ} (hd : 0 < d) (hle : d ≤ 8)
    (ht : 0 < T) (hT : d*D.factorial ∣ T)
    (he : (32*(T+i)+r)^6+c = d*u) : D^2 < u := by
  have hD : D ≤ T := (Nat.self_le_factorial D).trans
    ((Nat.le_mul_of_pos_left _ hd).trans (Nat.le_of_dvd ht hT))
  have hb : (32*T)^2 ≤ (32*(T+i)+r)^6 :=
    (Nat.pow_le_pow_left (by omega) 2).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  by_contra! h
  have hu := Nat.mul_le_mul hle (h.trans (Nat.pow_le_pow_left hD 2))
  nlinarith only [he, hu, hb, Nat.zero_le c, show 0 < T^2 by positivity]

theorem main : H1 → H2 → OMA.R_oeis_a351832_R2.H2 := by
  intro h₁ h₂ n c r d P hd hx hc hr hmod hP _ _ _
  obtain ⟨δ,hδ,lo⟩ := h₁ n c r d hd hx hc hr hmod
  obtain ⟨N,tail⟩ := h₂ n c r d hd hx hc hr hmod δ hδ
  obtain ⟨D,hD,hl⟩ := lo N
  obtain ⟨T,ht,hT,htail⟩ := tail D hD
  let U := fun i : ℕ => ((32*(T+i)+r)^6+c)/d
  have hd' : 0 < d := by omega
  have repr (i : ℕ) : (32*(T+i)+r)^6+c = d*U i ∧ U i % 4 = 1 ∧
      eval (↑(T+i : ℕ)) P = (U i : ℚ) := by
    obtain ⟨u,e,h,hv⟩ := on_progression c r d (T+i) (by omega) hmod
    have eq : U i = u := by unfold U; rw [e, Nat.mul_div_cancel_left _ hd']
    rw [eq,hP]
    exact ⟨e,h,hv⟩
  have he := mass_formula c r d D T hd' hT U (fun i => (repr i).1)
    (fun i => (repr i).2.1) (fun i => large_value hd' (by omega) ht hT (repr i).1)
  have hpos : 0 < ∑ i ∈ range T, (∑ a ∈ (U i).divisors, (χ₄ a : ℚ)) := by
    rw [he]
    have hp : (0:ℚ) < T := by exact_mod_cast ht
    change -δ * T ≤ ∑ i ∈ range T,
      ∑ z ∈ (U i).divisorsAntidiagonal with (D < z.1 ∧ D < z.2), (χ₄ z.1 : ℚ) at htail
    linarith only [htail, mul_le_mul_of_nonneg_left hl hp.le, mul_pos hp hδ]
  by_contra hno
  refine hpos.not_ge (sum_nonpos ?_)
  intro i _
  by_contra! h
  have hu := (repr i).2.1
  exact hno ⟨T+i, U i, (repr i).2.2, fun p hp h3 _ => even_of_mass (by omega) h p hp h3⟩

end OMA.R_oeis_a351832_R2_H2_R2
