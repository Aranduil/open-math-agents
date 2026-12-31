import OMAStatements.S_mo_447876

open OMA.S_mo_447876

theorem OMA.P_mo_447876.reidx {X Y z τ : ℂ} (f g : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ)
    (h : ∀ k, summand X Y k = summand z τ (f k))
    (hl : Function.LeftInverse g f := by rintro ⟨_, _, _, _⟩; simp)
    (hr : Function.RightInverse g f := by rintro ⟨_, _, _, _⟩; simp) : theta X Y = theta z τ := by
  rw [theta, theta, ← (Equiv.mk f g hl hr).tsum_eq (summand z τ)]
  exact tsum_congr h

open OMA.P_mo_447876 in
theorem OMA.solution : type_of% @OMA.S_mo_447876.main := by
  intro z τ hz hτ
  have hz0 : z.im ≠ 0 := hz.ne'
  have hτ0 : τ.im ≠ 0 := hτ.ne'
  have hzN : z.re * z.re + z.im * z.im ≠ 0 := by nlinarith [mul_self_nonneg z.re, mul_pos hz hz]
  have hτN : τ.re * τ.re + τ.im * τ.im ≠ 0 := by nlinarith [mul_self_nonneg τ.re, mul_pos hτ hτ]
  refine ⟨reidx (fun ⟨a, b, c, d⟩ => (a, c, b, d)) (fun ⟨a, b, c, d⟩ => (a, c, b, d)) ?_,
    reidx (fun ⟨a, b, c, d⟩ => (-a, -b, c, d)) (fun ⟨a, b, c, d⟩ => (-a, -b, c, d)) ?_,
    reidx (fun ⟨a, b, c, d⟩ => (-a, b, -c, d)) (fun ⟨a, b, c, d⟩ => (-a, b, -c, d)) ?_,
    reidx (fun ⟨a, b, c, d⟩ => (a, b, a + c, b + d)) (fun ⟨a, b, c, d⟩ => (a, b, c - a, d - b)) ?_,
    reidx (fun ⟨a, b, c, d⟩ => (a, a + b, c, c + d)) (fun ⟨a, b, c, d⟩ => (a, b - a, c, d - c)) ?_,
    reidx (fun ⟨a, b, c, d⟩ => (c, d, -a, -b)) (fun ⟨a, b, c, d⟩ => (-c, -d, a, b)) ?_,
    reidx (fun ⟨a, b, c, d⟩ => (b, -a, d, -c)) (fun ⟨a, b, c, d⟩ => (-b, a, -d, c)) ?_⟩ <;>
  rintro ⟨a, b, c, d⟩ <;> simp only [summand] <;> congr 1 <;>
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
    Complex.intCast_re, Complex.intCast_im, Complex.one_re, Complex.one_im,
    Complex.inv_re, Complex.inv_im, Int.cast_neg, Int.cast_add,
    map_add, map_one] <;> field_simp <;> ring
