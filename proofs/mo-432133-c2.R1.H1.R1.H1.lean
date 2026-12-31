import OMAReductions.R_mo_432133_c2_R1_H1_R1

/- Independent sampling preserves all Walsh means. Simultaneously, since
every atom is small, a union bound rules out short zero sums. -/

namespace BinarySampling
open Finset Real
open scoped Classical

variable {α : Type} [Fintype α] {p : α → ℝ} {m L n : ℕ}

lemma total (h : ∑ x, p x = 1) (m : ℕ) :
    ∑ y : Fin m → α, ∏ i, p (y i) = 1 := by
  simpa only [h, prod_const_one] using
    (Fintype.prod_sum (κ := fun _ : Fin m => α) (fun _ x => p x)).symm

lemma mag (hp : ∀ a, 0 ≤ p a) (hp' : ∑ x, p x = 1)
    (g : α → ℝ) (hg : ∀ x, |g x| ≤ 1) : |∑ x, p x * g x| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hp'.le)
  exact sum_le_sum fun x _ => by
    rw [abs_mul, abs_of_nonneg (hp x)]
    exact mul_le_of_le_one_right (hp x) (hg x)

lemma mgf (hp : ∀ a, 0 ≤ p a) (hp' : ∑ x, p x = 1)
    (f : α → ℝ) (hf : ∀ a, |f a| ≤ 2) (hz : ∑ x, p x * f x = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : 2*t ≤ 1) :
    ∑ x, p x * exp (t * f x) ≤ exp (4*t^2) := by
  refine le_trans (b := ∑ x, p x * ((4*t^2+1) + t * f x)) (sum_le_sum ?_) ?_
  · intro x _
    apply mul_le_mul_of_nonneg_left _ (hp x)
    have h : |t * f x| ≤ 2*t := by
      rw [abs_mul, abs_of_nonneg ht, mul_comm]
      exact mul_le_mul_of_nonneg_right (hf x) ht
    have hu := (abs_le.mp (abs_exp_sub_one_sub_id_le (h.trans ht'))).2
    nlinarith [sq_abs (t * f x), pow_le_pow_left₀ (abs_nonneg _) h 2]
  · simp only [mul_add (p _) (4*t^2+1), mul_left_comm (p _) t, sum_add_distrib,
      ← sum_mul, ← mul_sum, hp', hz, one_mul, mul_zero, add_zero]
    exact add_one_le_exp _

lemma mgf_prod (hp : ∀ a, 0 ≤ p a) (hp' : ∑ x, p x = 1)
    (f : α → ℝ) (hf : ∀ a, |f a| ≤ 2) (hz : ∑ x, p x * f x = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : 2*t ≤ 1) (m : ℕ) :
    ∑ y : Fin m → α, (∏ i, p (y i)) * exp (t * ∑ i, f (y i)) ≤
      exp (m * (4*t^2)) := by
  have hh := Fintype.prod_sum (κ := fun _ : Fin m => α) (fun _ x => p x * exp (t * f x))
  simp only [prod_const, card_univ, Fintype.card_fin, prod_mul_distrib, ← Real.exp_sum,
    ← mul_sum] at hh
  rw [← hh, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (hp x) (exp_pos _).le)
    (mgf hp hp' f hf hz ht ht') _

lemma tail (hp : ∀ a, 0 ≤ p a) (hp' : ∑ x, p x = 1)
    (f : α → ℝ) (hf : ∀ a, |f a| ≤ 2) (hz : ∑ x, p x * f x = 0)
    (hl : 256 ≤ L) (hm : m = L^4 * n) :
    (∑ y : Fin m → α, if (m:ℝ) / L < ∑ i, f (y i) then (∏ i, p (y i)) else 0) ≤
      exp (-4 * n) := by
  let t : ℝ := 1/(8*L)
  have hl' : (256:ℝ) ≤ L := by exact_mod_cast hl
  have hL : (0:ℝ) < L := by linarith
  have ht : 0 < t := by unfold t; positivity
  have ht' : 2*t ≤ 1 := by unfold t; field_simp; linarith
  apply le_of_mul_le_mul_right _ (exp_pos (t * (m / (L:ℝ))))
  rw [sum_mul, ← Real.exp_add]
  refine le_trans (sum_le_sum ?_) ((mgf_prod hp hp' f hf hz ht.le ht' m).trans ?_)
  · intro y _
    have h : 0 ≤ ∏ i, p (y i) := prod_nonneg fun _ _ => hp _
    split
    next hy => exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.le ht.le)) h
    next => rw [zero_mul]; exact mul_nonneg h (exp_pos _).le
  · rw [exp_le_exp, hm]
    push_cast
    unfold t
    have he : (L:ℝ)^4 * n * (4 * (1 / (8 * L)) ^ 2) =
        1 / (8 * (L:ℝ)) * ((L^4 * (n:ℝ)) / L) - L^2/16*(n:ℝ) := by
      field_simp
      ring
    rw [he]
    linarith [mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ (L:ℝ)^2/16 by nlinarith)
      (Nat.cast_nonneg (α := ℝ) n)]

lemma both_tails (hp : ∀ a, 0 ≤ p a) (hp' : ∑ x, p x = 1)
    (g : α → ℝ) (hg : ∀ x, |g x| ≤ 1) (hl : 256 ≤ L) (hm : m = L^4 * n) (hm' : 0 < m) :
    (∑ y : Fin m → α, if 1 / (L:ℝ) < |(∑ i, g (y i)) / (m:ℝ) - ∑ x, p x * g x|
      then (∏ i, p (y i)) else 0) ≤ 2 * exp (-4 * n) := by
  let c := ∑ x, p x * g x
  let f := fun x => g x - c
  have hf (x) : |f x| ≤ 2 := (abs_sub _ _).trans
    (by have hc : |c| ≤ 1 := mag hp hp' g hg; linarith [hg x])
  have hz : ∑ x, p x * f x = 0 := by
    simp only [f, mul_sub, sum_sub_distrib, ← sum_mul, hp', one_mul, c, sub_self]
  have hz' : ∑ x, p x * (-f x) = 0 := by simp [sum_neg_distrib,hz]
  have h₁ := tail hp hp' f hf hz hl hm
  have h₂ := tail hp hp' (fun x => -f x) (by simpa using hf) hz' hl hm
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have hw : 0 ≤ ∏ i, p (y i) := prod_nonneg fun _ _ => hp _
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm'
  have he : (∑ i, g (y i)) / (m:ℝ) - c = (∑ i, f (y i)) / (m:ℝ) := by
    simp only [f, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [he, abs_div, abs_of_pos hm0]
  simp only [lt_div_iff₀ hm0, show 1 / (L:ℝ) * m = (m:ℝ) / L by ring, sum_neg_distrib]
  split_ifs with h h' h'' <;> first | linarith | (rw [lt_abs] at h; rcases h with h | h <;> linarith)

lemma atom {u : ℝ} (hu : 0 ≤ u) (hh : u^2 * 2^n ≤ 1) :
    u ≤ exp (-(n:ℝ) / 3) := by
  apply (pow_le_pow_iff_left₀ hu (exp_pos _).le (show 2 ≠ (0:ℕ) by decide)).mp
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^n)
  refine hh.trans ?_
  conv_rhs => rhs; rw [← Real.exp_log (by norm_num : (0:ℝ) < 2), ← exp_nat_mul]
  rw [sq, ← exp_add, ← exp_add, Real.one_le_exp_iff]
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) n]

lemma dependency {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] {q : G → ℝ}
    (hq : ∀ a, 0 ≤ q a) (hq' : ∑ x, q x = 1) (hc : ∀ a, q a ^ 2 * 2^n ≤ 1)
    {I : Finset (Fin m)} (hI : I.Nonempty) :
    (∑ y : Fin m → G, if (∑ i ∈ I, y i) = 0 then (∏ i, q (y i)) else 0) ≤
      exp (-(n:ℝ)/3) := by
  obtain ⟨i,hi⟩ := hI
  let e := (Equiv.piSplitAt i (fun _ => G)).symm
  let f (z : {j : Fin m // j ≠ i} → G) := e (0,z)
  have he (x : G) (z : {j : Fin m // j ≠ i} → G) : e (x,z) i = x := by
    simp [e, Equiv.piSplitAt_symm_apply]
  have hother (x : G) (z : {j : Fin m // j ≠ i} → G) (j : Fin m) (hj : j ≠ i) :
      e (x,z) j = f z j := by simp [e, f, Equiv.piSplitAt_symm_apply, hj]
  have hm := total hq' m
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, sum_comm] at hm ⊢
  let b := exp (-(n:ℝ)/3)
  refine le_trans (b := b * ∑ z, ∑ x, ∏ j, q (e (x,z) j)) ?_ (by rw [hm, mul_one])
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  let w := ∏ j ∈ univ.erase i, q (f z j)
  let a := ∑ j ∈ I.erase i, f z j
  have hw : 0 ≤ w := prod_nonneg fun _ _ => hq _
  have hs (x : G) : (∑ j ∈ I, e (x,z) j) = a + x := by
    rw [← sum_erase_add _ _ hi, he]
    exact congrArg (· + x) (sum_congr rfl fun j hj => hother _ _ _ (mem_erase.mp hj).1)
  have hp (x : G) : (∏ j, q (e (x,z) j)) = w * q x := by
    rw [← prod_erase_mul _ _ (mem_univ i), he]
    exact congrArg (· * q x) (prod_congr rfl fun j hj =>
      congrArg q (hother _ _ _ (mem_erase.mp hj).1))
  have hz (x : G) : a+x = 0 ↔ x = -a := by rw [add_comm, add_eq_zero_iff_eq_neg]
  simp only [hs, hp, hz, sum_ite_eq', mem_univ, if_true, ← mul_sum, hq', mul_one]
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_left (atom (hq _) (hc _)) hw

lemma cost (hl : 256 ≤ L) :
    (L:ℝ)^4 * exp (-(L:ℝ)/6) ≤ 1/12 := by
  have hh : (256:ℝ) ≤ L := by exact_mod_cast hl
  have hL : (0:ℝ) < L := by linarith
  have e : log 256 = 8 * log 2 := by
    convert log_pow 2 8 using 1 <;> norm_num
  have h := log_le_sub_one_of_pos (show 0 < (L:ℝ) / 256 by positivity)
  rw [log_div hL.ne' (by norm_num), e] at h
  have hu : log (L:ℝ) ≤ (L:ℝ)/256 - 1 + 8 * log 2 := by linarith
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp,
    Real.log_div (by norm_num) (by norm_num), Real.log_one]
  norm_num
  linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)]

lemma few_subsets (hl : 256 ≤ L) (hm : m = L^4 * n) :
    (((univ : Finset (Fin m)).powerset.filter fun I =>
      I.Nonempty ∧ L * I.card ≤ n).card : ℝ) ≤ exp ((n:ℝ)/4) := by
  let s := (univ : Finset (Fin m)).powerset
  let T := s.filter fun I => I.Nonempty ∧ L * I.card ≤ n
  let a := exp (-(L:ℝ)/6)
  have ha : 0 ≤ a := (exp_pos _).le
  have hc : (T.card:ℝ) * exp (-(n:ℝ)/6) ≤ (1+a)^m := by
    have hh := prod_one_add (f := fun _ : Fin m => a) univ
    simp only [prod_const, card_univ, Fintype.card_fin] at hh
    rw [hh, ← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show T ⊆ s from filter_subset _ _)
      (fun I _ _ => pow_nonneg ha I.card))
    apply sum_le_sum
    intro I hI
    have h : (L:ℝ) * I.card ≤ n := by exact_mod_cast (mem_filter.mp hI).2.2
    unfold a
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    linarith
  apply le_of_mul_le_mul_right _ (exp_pos (-(n:ℝ)/6))
  refine hc.trans ((pow_le_pow_left₀ (by positivity : 0 ≤ 1+a)
    (show 1+a ≤ exp a by linarith [add_one_le_exp a]) m).trans ?_)
  rw [← exp_nat_mul, ← exp_add, exp_le_exp, hm]
  push_cast
  have hh : (L:ℝ)^4 * a ≤ 1/12 := cost hl
  linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) n)]

lemma union_lt (hn : 12 < n) :
    (2:ℝ)^n * (2 * exp (-4 * n)) + exp ((n:ℝ)/4) * exp (-(n:ℝ)/3) < 1 := by
  have hn' : (12:ℝ) < n := by exact_mod_cast hn
  have hx : exp (-1) < 1/2 := by
    rw [exp_neg, ← one_div]
    apply one_div_lt_one_div_of_lt (by norm_num)
    linarith [Real.exp_one_gt_d9]
  have h₁ : (2:ℝ)^n * (2 * exp (-4 * n)) ≤ exp (-1) := by
    calc
      _ ≤ exp 1 ^ n * (exp 1 * exp (-4 * n)) := by
        have h : (2:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
        exact mul_le_mul (pow_le_pow_left₀ (by norm_num) h _) (mul_le_mul_of_nonneg_right h
          (exp_pos _).le) (by positivity) (by positivity)
      _ ≤ _ := by rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]; linarith
  have h₂ : exp ((n:ℝ)/4) * exp (-(n:ℝ)/3) ≤ exp (-1) := by
    rw [← exp_add, exp_le_exp]
    linarith
  linarith

end BinarySampling

open BinarySampling Finset Real
open scoped Classical

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_432133_c2_R1_H1_R1.H1 := by
  intro L hL
  refine ⟨12, ?_⟩
  intro n hn p hp hp' hcap
  let m := L^4 * n
  let V := Fin n → ZMod 2
  have hm : 0 < m := by
    unfold m
    have : 0 < L := by omega
    have : 0 < n := by omega
    positivity
  let P (y : Fin m → V) := ∏ i, p (y i)
  have hnP (y : Fin m → V) : 0 ≤ P y := prod_nonneg fun _ _ => hp _
  let T := (univ : Finset (Fin m)).powerset.filter fun I => I.Nonempty ∧ L * I.card ≤ n
  let g (x z : V) := if x ⬝ᵥ z = 0 then (1:ℝ) else -1
  let D (x : V) (y : Fin m → V) := |(∑ i, g x (y i)) / (m:ℝ) - ∑ z, p z * g x z|
  let F (x : V) (y : Fin m → V) := if 1 / (L:ℝ) < D x y then P y else 0
  let G (I : Finset (Fin m)) (y : Fin m → V) := if (∑ i ∈ I, y i) = 0 then P y else 0
  have hf (x : V) : ∑ y, F x y ≤ 2 * exp (-4 * n) :=
    both_tails hp hp' (g x) (by intro a; unfold g; split <;> simp) hL rfl hm
  have hg (I) (hI : I ∈ T) : ∑ y, G I y ≤ exp (-(n:ℝ)/3) :=
    dependency hp hp' hcap (mem_filter.mp hI).2.1
  have hnf (y) (x) : 0 ≤ F x y := by unfold F; split <;> simp [hnP]
  have hng (y) (I) : 0 ≤ G I y := by unfold G; split <;> simp [hnP]
  have htot : (∑ y, ((∑ x, F x y) + ∑ I ∈ T, G I y)) < ∑ y, P y := by
    have he : ∑ y, P y = 1 := total hp' m
    rw [he, sum_add_distrib, sum_comm, sum_comm (s := univ) (t := T)]
    refine lt_of_le_of_lt (add_le_add ?_ ?_) (union_lt hn)
    · have h := sum_le_card_nsmul univ (fun x => ∑ y, F x y) _ (fun x _ => hf x)
      simpa [V, nsmul_eq_mul, ZMod.card] using h
    · have h := sum_le_card_nsmul T (fun I => ∑ y, G I y) _ hg
      rw [nsmul_eq_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_right (few_subsets hL rfl) (exp_pos _).le)
  obtain ⟨y,_,hy⟩ := exists_lt_of_sum_lt htot
  refine ⟨y, ?_, ?_⟩
  · intro I hI hi he
    have hmem : I ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hI, hi⟩
    have h := single_le_sum (f := fun J => G J y) (fun J _ => hng y J) hmem
    have he' : G I y = P y := if_pos he
    rw [he'] at h
    exact hy.not_ge (le_add_of_nonneg_of_le (sum_nonneg fun x _ => hnf y x) h)
  · intro x
    change D x y ≤ 1 / (L:ℝ)
    by_contra! h
    have hh := single_le_sum (f := fun z => F z y) (fun z _ => hnf y z) (mem_univ x)
    have he' : F x y = P y := if_pos h
    rw [he'] at hh
    exact hy.not_ge (le_add_of_le_of_nonneg hh (sum_nonneg fun I _ => hng y I))
