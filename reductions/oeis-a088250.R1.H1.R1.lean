import OMAReductions.R_oeis_a088250_R1
import Mathlib

-- Credit: @kumagi
/-!
# Removing proper powers from affine von Mangoldt correlations
Source: https://oeis.org/A088250, first conjecture.

On 4^t < m ≤ 4^(t+1), a nonprime term with nonzero von Mangoldt
weight must be a proper prime power. We bound the contribution of
all such tuples by a constant times t^(n+1) 2^t. Thus even a subsequence
with growth b^t for some b > 2 suffices, without a main term or an
asymptotic formula for the correlation.
-/

namespace OMA.R_oeis_a088250_R1_H1_R1
open Finset Filter ArithmeticFunction
open scoped Topology Classical

/-- Uniform removal of the terms that fail at one or more coordinates. -/
def H1 : Prop := ∀ n D : ℕ, 0 < D → ∀ b : ℝ, 2 < b →
    ∀ᶠ t : ℕ in atTop,
      (∑ m ∈ Ioc (4^t) (4^(t+1)) with
          ¬ (∀ r ∈ Icc 1 n, Nat.Prime (r*(D*m)+1)),
        ∏ r ∈ Icc 1 n, ArithmeticFunction.vonMangoldt (r*(D*m)+1)) < b^t

/-- The remaining analytic input. A sparse sequence of blocks suffices. -/
def H2 : Prop := ∀ n : ℕ, 7 ≤ n →
    ∃ b : ℝ, 2 < b ∧ ∃ᶠ t : ℕ in atTop,
      b^t ≤ ∑ m ∈ Ioc (4^t) (4^(t+1)),
        ∏ r ∈ Icc 1 n, ArithmeticFunction.vonMangoldt (r*(primorial n*m)+1)

/-- A count for any injective parameterization. We count all bases,
even composite ones, in the containing rectangle. -/
theorem power_count (s : Finset ℕ) (f : ℕ → ℕ) (T : ℕ) (hf : Function.Injective f)
    (hu : ∀ m ∈ s, f m ≤ 4^T) :
    (s.filter (fun m => IsPrimePow (f m) ∧ ¬ Nat.Prime (f m))).card ≤ 2^T * (2*T) := by
  let R := (Icc 1 (2^T)) ×ˢ (Icc 1 (2*T))
  let S := s.filter (fun m => IsPrimePow (f m) ∧ ¬ Nat.Prime (f m))
  have hs : S.image f ⊆ R.image (fun w : ℕ × ℕ => w.1 ^ w.2) := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨hms,hpow,hn⟩ := mem_filter.mp hm
    obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff _).mp hpow
    have hk2 : 2 ≤ k := by
      by_contra! h
      rw [show k=1 by omega,pow_one] at he
      exact hn (he ▸ hp)
    have htop : p^k ≤ 4^T := he ▸ hu m hms
    have hbase : p ≤ 2^T := by
      have hsq := (Nat.pow_le_pow_right hp.pos hk2).trans htop
      have ht : 4^T = (2^T)^2 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
      rw [ht] at hsq
      by_contra! h
      exact hsq.not_gt (Nat.pow_lt_pow_left h (by decide))
    have hexp : k ≤ 2*T := by
      have h := (Nat.pow_le_pow_left hp.two_le k).trans htop
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by rw [pow_mul]; exact h)
    exact mem_image.mpr ⟨(p,k),mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp.one_le,hbase⟩,mem_Icc.mpr ⟨hk,hexp⟩⟩,he⟩
  have h := (card_le_card hs).trans card_image_le
  rw [card_image_of_injective S hf] at h
  simpa [R, Nat.card_Icc] using h

theorem tuple_count (n D t T : ℕ) (hd : 0 < D)
    (hu : ∀ m ∈ Ioc (4^t) (4^(t+1)), ∀ r ∈ Icc 1 n, r*(D*m)+1 ≤ 4^T) :
    let s := Ioc (4^t) (4^(t+1))
    let F := fun m : ℕ => ∏ r ∈ Icc 1 n, ArithmeticFunction.vonMangoldt (r*(D*m)+1)
    (s.filter (fun m => ¬ (∀ r ∈ Icc 1 n, Nat.Prime (r*(D*m)+1)) ∧ F m ≠ 0)).card ≤
      n * (2^T * (2*T)) := by
  intro s F
  let bad := fun r => s.filter (fun m => IsPrimePow (r*(D*m)+1) ∧ ¬ Nat.Prime (r*(D*m)+1))
  have hc (r : ℕ) (hr : r ∈ Icc 1 n) : (bad r).card ≤ 2^T * (2*T) := by
    have hpos : 0 < r := (mem_Icc.mp hr).1
    apply power_count s (fun m => r*(D*m)+1) T _ (fun m hm => hu m hm r hr)
    intro a b h
    exact mul_left_cancel₀ hd.ne' (mul_left_cancel₀ hpos.ne' (Nat.add_right_cancel h))
  calc
    _ ≤ ((Icc 1 n).biUnion bad).card := by
      apply card_le_card
      intro m hm
      obtain ⟨hs,hn,hne⟩ := mem_filter.mp hm
      push Not at hn
      obtain ⟨r,hr,hp⟩ := hn
      refine mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hs,?_,hp⟩⟩
      apply vonMangoldt_ne_zero_iff.mp
      intro hzero
      exact hne (Finset.prod_eq_zero hr hzero)
    _ ≤ ∑ r ∈ Icc 1 n, (bad r).card := card_biUnion_le
    _ ≤ ∑ _r ∈ Icc 1 n, 2^T*(2*T) := sum_le_sum hc
    _ = _ := by simp [Nat.card_Icc]

theorem tuple_weight (n D m T : ℕ)
    (hu : ∀ r ∈ Icc 1 n, r*(D*m)+1 ≤ 4^T) :
    (∏ r ∈ Icc 1 n, ArithmeticFunction.vonMangoldt (r*(D*m)+1)) ≤ (4*(T:ℝ))^n := by
  calc
  _ ≤ ∏ _r ∈ Icc 1 n, 4*(T:ℝ) := by
    refine prod_le_prod (fun _ _ => vonMangoldt_nonneg) fun r hr => ?_
    apply vonMangoldt_le_log.trans
    have hh := hu r hr
    calc
      _ ≤ Real.log ((4:ℝ)^T) := Real.log_le_log (by positivity) (by exact_mod_cast hh)
      _ = (T:ℝ)*Real.log 4 := Real.log_pow _ _
      _ ≤ 4*(T:ℝ) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.log_le_self (by norm_num)) (by positivity)
  _ = _ := by simp

theorem weight_bound (n D t T : ℕ) (hd : 0 < D)
    (hu : ∀ m ∈ Ioc (4^t) (4^(t+1)), ∀ r ∈ Icc 1 n, r*(D*m)+1 ≤ 4^T) :
    (∑ m ∈ Ioc (4^t) (4^(t+1)) with
        ¬ (∀ r ∈ Icc 1 n, Nat.Prime (r*(D*m)+1)),
      ∏ r ∈ Icc 1 n, ArithmeticFunction.vonMangoldt (r*(D*m)+1)) ≤
    (n:ℝ) * (2^T * (2*T)) * (4*T)^n := by
  let F := fun m : ℕ => ∏ r ∈ Icc 1 n, ArithmeticFunction.vonMangoldt (r*(D*m)+1)
  let S := (Ioc (4^t) (4^(t+1))).filter
    (fun m => ¬ (∀ r ∈ Icc 1 n, Nat.Prime (r*(D*m)+1)))
  let A := S.filter (fun m => F m ≠ 0)
  have hc : A.card ≤ n * (2^T * (2*T)) := by
    simpa only [A,S,filter_filter] using tuple_count n D t T hd hu
  have he : ∑ m ∈ A, F m = ∑ m ∈ S, F m := by
    apply sum_subset (filter_subset _ _)
    intro m hm hn
    exact by_contra fun h => hn (mem_filter.mpr ⟨hm,h⟩)
  change ∑ m ∈ S, F m ≤ _
  rw [← he]
  calc
    _ ≤ ∑ _m ∈ A, (4*(T:ℝ))^n := by
      refine sum_le_sum fun m hm => ?_
      have hms := (mem_filter.mp (mem_filter.mp hm).1).1
      exact tuple_weight n D m T (hu m hms)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem height (n D t c : ℕ) (hc : 4*n*D+1 ≤ 4^c)
    (m : ℕ) (hm : m ∈ Ioc (4^t) (4^(t+1))) (r : ℕ) (hr : r ∈ Icc 1 n) :
    r*(D*m)+1 ≤ 4^(t+c) := by
  calc
    _ ≤ n * (D * 4^(t+1)) + 4^t :=
      Nat.add_le_add (Nat.mul_le_mul (mem_Icc.mp hr).2
        (Nat.mul_le_mul_left D (mem_Ioc.mp hm).2)) (one_le_pow₀ (by norm_num))
    _ = 4^t * (4*n*D+1) := by ring
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ hc

theorem power_removal : H1 := by
  intro n D hd b hb
  let c := 4*n*D+1
  have hc : 4*n*D+1 ≤ 4^c := (Nat.lt_pow_self (by decide : 1 < 4) (n := c)).le
  let C : ℝ := (n:ℝ) * 2^c * 4 * 8^n
  have hb0 : 0 < b := by linarith
  have ht : Tendsto (fun t : ℕ => C * ((t:ℝ)^(n+1) * (2/b)^t)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one (n+1)
      (show (0:ℝ) ≤ 2/b by positivity) ((div_lt_one hb0).mpr hb)).const_mul C
  filter_upwards [eventually_ge_atTop c,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with t htc ht1
  apply lt_of_le_of_lt (weight_bound n D t (t+c) hd (height n D t c hc))
  have hle : ((t+c : ℕ):ℝ) ≤ 2*(t:ℝ) := by exact_mod_cast (by omega : t+c ≤ 2*t)
  calc
    _ ≤ (n:ℝ) * (2^(t+c) * (2*(2*t))) * (4*(2*t))^n := by gcongr
    _ = C * ((t:ℝ)^(n+1) * (2/b)^t) * b^t := by
      unfold C
      rw [div_pow, pow_add 2 t c]
      field_simp
      ring
    _ < _ := (mul_lt_mul_of_pos_right ht1 (pow_pos hb0 t)).trans_eq (one_mul _)

theorem geometric_margin (n : ℕ) (a b c : ℝ) (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hcb : c < b) :
    ∀ᶠ t : ℕ in atTop, a^t * (8*(t:ℝ))^n + c^t < b^t := by
  have hb := ha.trans hab
  have h₁ := (tendsto_pow_const_mul_const_pow_of_lt_one n
    (show 0 ≤ a/b by positivity) ((div_lt_one hb).mpr hab)).const_mul ((8:ℝ)^n)
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ c/b by positivity) ((div_lt_one hb).mpr hcb)
  have h := (h₁.add h₂).eventually
    (gt_mem_nhds (by simp : (8:ℝ)^n * 0 + 0 < 1))
  filter_upwards [h] with t ht
  change 8^n * ((t:ℝ)^n * (a/b)^t) + (c/b)^t < 1 at ht
  apply (div_lt_one (pow_pos hb t)).mp
  rw [div_pow,div_pow] at ht
  calc
    _ = 8^n * ((t:ℝ)^n * (a^t/b^t)) + c^t/b^t := by rw [add_div,mul_pow]; ring
    _ < 1 := ht

/-- Quantitative transfer. Every exponential rate strictly below the
correlation rate is attained by the count of actual prime tuples on
arbitrarily late blocks. -/
theorem many (remove : H1) (n D : ℕ) (hd : 0 < D) (a b : ℝ)
    (ha : 0 < a) (hab : a < b) (hb : 2 < b)
    (mass : ∃ᶠ t : ℕ in atTop,
      b^t ≤ ∑ m ∈ Ioc (4^t) (4^(t+1)),
        ∏ r ∈ Icc 1 n, ArithmeticFunction.vonMangoldt (r*(D*m)+1)) :
    ∃ᶠ t : ℕ in atTop, a^t <
      (((Ioc (4^t) (4^(t+1))).filter (fun m =>
        ∀ r ∈ Icc 1 n, Nat.Prime (r*(D*m)+1))).card : ℝ) := by
  obtain ⟨c,hc,hcb⟩ := exists_between hb
  let K := 4*n*D+1
  have hK : 4*n*D+1 ≤ 4^K := (Nat.lt_pow_self (by decide : 1 < 4) (n := K)).le
  have hm := geometric_margin n a b c ha hab (by linarith) hcb
  refine (mass.and_eventually ((remove n D hd c hc).and (hm.and (eventually_ge_atTop K)))).mono ?_
  intro t ht
  obtain ⟨htop,hbad,hgap,hkt⟩ := ht
  let S := Ioc (4^t) (4^(t+1))
  let good := fun m => ∀ r ∈ Icc 1 n, Nat.Prime (r*(D*m)+1)
  let F := fun m => ∏ r ∈ Icc 1 n, ArithmeticFunction.vonMangoldt (r*(D*m)+1)
  by_contra! hsmall
  have hg : (∑ m ∈ S with good m, F m) ≤ a^t * (8*(t:ℝ))^n := by
    calc
      _ ≤ ∑ _m ∈ S.filter good, (8*(t:ℝ))^n := by
        refine sum_le_sum fun m h => ?_
        apply (tuple_weight n D m (t+K) (height n D t K hK m (mem_filter.mp h).1)).trans
        have hle : ((t+K : ℕ):ℝ) ≤ 2*(t:ℝ) := by exact_mod_cast (by omega : t+K ≤ 2*t)
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hsmall (by positivity)
  have hs : (∑ m ∈ S, F m) < b^t := by
    rw [← sum_filter_add_sum_filter_not S good F]
    exact (add_lt_add_of_le_of_lt hg hbad).trans hgap
  exact htop.not_gt hs

theorem unbounded (remove : H1) (corr : H2) (n : ℕ) (hn : 7 ≤ n) (B : ℕ) :
    ∃ m : ℕ, B < m ∧ ∀ r : ℕ, 1 ≤ r → r ≤ n → (r * (primorial n * m) + 1).Prime := by
  obtain ⟨b,hb,h⟩ := corr n hn
  have hf := many remove n (primorial n) (primorial_pos n) 2 b (by norm_num) hb hb h
  obtain ⟨t,ht,htB⟩ := (hf.and_eventually (eventually_ge_atTop B)).exists
  have hp := lt_trans (by positivity : (0:ℝ) < 2^t) ht
  obtain ⟨m,hm⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  obtain ⟨hms,hg⟩ := mem_filter.mp hm
  exact ⟨m,htB.trans_lt ((Nat.lt_pow_self (by decide : 1 < 4) (n := t)).trans
    (mem_Ioc.mp hms).1),fun r hl hu => hg r (mem_Icc.mpr ⟨hl,hu⟩)⟩

theorem main : H1 → H2 → OMA.R_oeis_a088250_R1.H1 := by
  intro h1 h2 n hn
  exact unbounded h1 h2 n hn 0

end OMA.R_oeis_a088250_R1_H1_R1
