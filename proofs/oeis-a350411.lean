import OMAStatements.S_oeis_a350411
import Mathlib

open PowerSeries Finset

-- Sum the linear terms that multiply the new coefficient.
private theorem tel (k : ℕ) :
    (∑ i ∈ range (k+2), ((-1:ℚ)^(i^2-1)*(i:ℚ)^2)/i.factorial) = (-1:ℚ)^k/k.factorial := by
  induction k with
  | zero => norm_num [sum_range_succ]
  | succ k ih =>
    have e (j : ℕ) : (j+1)^2-1 = j+j*(j+1) := by
      rw [Nat.sub_eq_of_eq_add (by ring : (j+1)^2 = j+j*(j+1)+1)]
    rw [sum_range_succ, ih, e, pow_add, (Nat.even_mul_succ_self (k+1)).neg_one_pow,
      Nat.factorial_succ, Nat.factorial_succ, pow_succ (-1:ℚ)]
    push_cast
    field_simp [Nat.factorial_ne_zero]
    <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a350411.main := by
  intro A h₀ h₁ eq N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases N with _|n
    · exact ⟨-1,by simpa using h₀⟩
    by_cases hn : n=0
    · subst n; exact ⟨1,by simpa using h₁⟩
    have he := eq (n+1) (by omega)
    let F := A
    have h₀ : constantCoeff F = -1 := by simpa [F] using h₀
    choose z hz using ih
    let B : ℤ⟦X⟧ := mk fun j => if h : j < n+1 then z j h else 0
    let P := PowerSeries.map (Int.castRingHom ℚ) B
    have hP (j) (hj : j < n+1) : coeff j P = coeff j F := by
      unfold P B; rw [coeff_map,coeff_mk,dif_pos hj];exact (hz j hj).symm
    have p₀ : constantCoeff P = -1 := by simpa [h₀] using hP 0 (by omega)
    have diff (G : ℚ⟦X⟧) : coeff (n+1) (G*(F-P)) = constantCoeff G * coeff (n+1) F := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => coeff a G * coeff b (F-P)),sum_range_succ']
      rw [sum_eq_zero (show ∀ j ∈ range (n+1), coeff (j+1) G * coeff (n+1-(j+1)) (F-P) = 0 from
        fun j _ => by rw [map_sub,hP _ (by omega),sub_self,mul_zero])]
      simp [P,B]
    -- At the first possible difference, only the constant of the geometric sum matters.
    have powdiff (r : ℕ) : coeff (n+1) (F^r) =
        (-1:ℚ)^(r-1)*r*coeff (n+1) F + ((coeff (n+1) (B^r):ℤ):ℚ) := by
      have e : coeff (n+1) (P^r) = ((coeff (n+1) (B^r):ℤ):ℚ) := by
        unfold P; rw [← map_pow,coeff_map]; rfl
      rw [← e,← sub_eq_iff_eq_add,← map_sub,← geom_sum₂_mul,diff,map_sum]
      congr 1
      rw [mul_comm _ (r:ℚ),← nsmul_eq_mul,← card_range r,← sum_const,card_range]
      apply sum_congr rfl
      intro j hj
      simp only [map_mul,map_pow,h₀,p₀,← pow_add]
      rw [show j+(r-1-j)=r-1 by have := mem_range.mp hj; omega]
    let k := n+1
    have e : coeff (n+1) F * ((-1:ℚ)^k / k.factorial) +
        ∑ i ∈ range (k+2), ((coeff (n+1) (B^(i^2)):ℤ):ℚ) / i.factorial = 0 := by
      rw [← tel, mul_sum, ← sum_add_distrib, ← he, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [coeff_C_mul,powdiff]
      push_cast; ring
    -- The derivative supplies the extra divisor for the last summand.
    have hd : (↑(k+1) : ℤ) ∣ coeff (n+1) (B^((k+1)^2)) := by
      have d := congrArg (coeff n) (derivative_pow (R := ℤ) B ((k+1)^2))
      rw [coeff_derivative, mul_assoc, ← map_natCast C, coeff_C_mul] at d
      push_cast at d ⊢
      have h : IsCoprime ((k:ℤ)+1) ((n:ℤ)+1) := by
        exact ⟨1,-1,by simp [k]⟩
      exact h.dvd_of_dvd_mul_right (by rw [d,sq,mul_assoc]; exact dvd_mul_right _ _)
    obtain ⟨c,hc⟩ := hd
    let s : ℤ := (∑ i ∈ range (k+1), ((k.factorial/i.factorial : ℕ):ℤ)*coeff (n+1) (B^(i^2))) + c
    have hs : (k.factorial:ℚ)*(∑ i ∈ range (k+2), ((coeff (n+1) (B^(i^2)):ℤ):ℚ)/i.factorial) = s := by
      unfold s
      rw [sum_range_succ,mul_add,mul_sum,Int.cast_add,Int.cast_sum]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have h := Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (mem_range.mp hi)))
        rw [Int.cast_mul, Int.cast_natCast]
        nth_rw 1 [← h]
        push_cast
        field_simp [Nat.factorial_ne_zero]
      · rw [hc,Nat.factorial_succ k]
        push_cast
        field_simp [Nat.factorial_ne_zero]
    refine ⟨-(-1:ℤ)^k*s,?_⟩
    have u : ((-1:ℚ)^k)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    push_cast
    field_simp [Nat.factorial_ne_zero] at e
    linear_combination (-1:ℚ)^k * e - coeff (n+1) F * u - (-1:ℚ)^k * hs
