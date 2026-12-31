import OMAReductions.R_mo_496227_R2

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Shorter proof: @grosslynne397-ai
-- Source: https://mathoverflow.net/questions/496227
-- Euler factor identity for the reduction by @mjkang-estrella.
open Finset

private theorem sumRec (u : ℕ → ℂ) (A B : ℂ) (hs : Summable u)
    (h0 : u 0 = 1) (h1 : u 1 = A)
    (h : ∀ n, u (n+2) = A * u (n+1) - B * u n) :
    (∑' n, u n) = (1 - A + B)⁻¹ := by
  have ht : Summable (fun n => u (n+1)) := (summable_nat_add_iff 1).mpr hs
  have hS := hs.tsum_eq_zero_add
  rw [h0] at hS
  have hT := ht.tsum_eq_zero_add
  change (∑' n, u (n+1)) = u 1 + ∑' n, u (n+2) at hT
  rw [h1, tsum_congr h, (ht.mul_left A).tsum_sub (hs.mul_left B),
    tsum_mul_left, tsum_mul_left] at hT
  apply eq_inv_of_mul_eq_one_left
  linear_combination (1 - A) * hS + hT

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_mo_496227_R2.H3 := by
  intro w a ha he z S hz hs
  let f : ℕ → ℂ := fun n => a n / (n : ℂ)^z
  have h0 : f 0 = 0 := by simp [f,Complex.zero_cpow hz]
  have h1 : f 1 = 1 := by simp [f,ha]
  have mul {m n : ℕ} (h : Nat.Coprime m n) : f (m*n) = f m * f n := by
    by_cases hm : m = 0
    · simp [hm,h0]
    by_cases hn : n = 0
    · simp [hn,h0]
    have r := he m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)
    rw [h.gcd_eq_one] at r
    simp at r
    simp only [f, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, div_mul_div_comm, r]
  have summ : Summable f := hs.summable
  have ep := EulerProduct.eulerProduct_hasProd h1 mul summ.norm h0
  have ss : (∑' n, f n) = S := hs.tsum_eq
  rw [ss] at ep
  convert ep using 1
  funext q
  let p := q.val
  have hp : p.Prime := q.property
  let t := ((p : ℂ)^z)⁻¹
  have term (n : ℕ) : f (p^n) = a (p^n) * t^n := by
    simp only [f, t, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
      Complex.cpow_nat_mul, div_eq_mul_inv, inv_pow]
  symm
  apply sumRec (fun n => f (p^n)) (a p * t) ((p:ℂ)^w * t^2)
    (summ.comp_injective (show Function.Injective (fun n : ℕ => p^n) from
      (pow_right_strictMono₀ hp.one_lt).injective)) (by simpa using h1)
    (by simpa using term 1)
  intro n
  have r := he p (p^(n+1)) hp.pos (pow_pos hp.pos _)
  rw [Nat.gcd_eq_left (dvd_pow_self p (by omega : n+1 ≠ 0)), hp.divisors,
    Finset.sum_pair hp.one_lt.ne] at r
  have hdiv : p * p^(n+1) / p^2 = p^n := by
    rw [show p * p^(n+1) = p^n * p^2 by ring, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  rw [hdiv, ← pow_succ' p (n+1)] at r
  simp only [Nat.cast_one,one_pow,one_mul,Nat.div_one] at r
  rw [term,term,term]
  linear_combination -(t^(n+2)) * r
