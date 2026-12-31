import OMAReductions.R_oeis_a159803_R1

-- Reduction oeis-a159803.R1.H2.R1 of step oeis-a159803.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a159803_R1_H2_R1

open OMA.S_oeis_a159803 Finset ArithmeticFunction
open scoped ArithmeticFunction

/-
A159803, lower half of the odd-square case of Oppermann.

Write h = 2m. The interval h(h+1) < n ≤ h(h+2) has h terms, all
larger than h^2. First certify each m from 301 through 16383 by a
witness among the last 128 odd candidates. A gcd with 32768 factorial
tests all possible smallest prime divisors at once.

For larger m, expand log n = sum of the von Mangoldt weights of its
divisors d. Split n = d e. Divisors at most h+1 contribute at most
h (log h + 7/50). This uses a bound for the log of a factorial, three
rounds of the Chebyshev factorial ratio with parameters 2, 3, 5, 30,
and the coarse Mathlib psi bound on the remaining range.

If there is no prime here, the cofactor e = 1 contributes at most
h/96. Two distinct powers of the same exponent at least two cannot
both lie in the interval. There are at most sqrt h / 6 exponents to
consider, and each contributes at most log h.

It remains to bound two sums for proper divisors. For 2 ≤ e ≤ sqrt h,
average over the scaled intervals. For larger e, sum by d instead,
using a difference of floors. These are separate conjectural upper
bounds. Their sum saves 5h/32 relative to h log h. This exceeds the
two losses since 7/50 + 1/96 < 5/32.

The finite check was inspired by Oppermann.oppermann_conjecture.R1.H1.
The log-factorial expansion also occurs in
Erdos358.erdos_358.variants.prime_set_density_representation.R3.H1.
Both arguments are proved here.
-/

/-- Upper estimate for the sum of von Mangoldt weights on the scaled
intervals with small cofactors. The scale factor 1 is excluded. -/
def H1 : Prop :=
  ∀ h : ℕ, Even h → 32768 ≤ h →
    (∑ e ∈ Icc 2 h.sqrt, ∑ d ∈ Ioc (h*(h+1)/e) (h*(h+2)/e), Λ d)
      ≤ (h:ℝ) * (Real.log h / 2 - 9/32)

/-- A weighted floor sum over divisors between h+1 and about h^(3/2).
The difference of quotients is always zero or one here. -/
def H2 : Prop :=
  ∀ h : ℕ, Even h → 32768 ≤ h →
    (∑ d ∈ Ioc (h+1) (h*(h+2)/(h.sqrt+1)),
       ((h*(h+2)/d-h*(h+1)/d : ℕ) : ℝ) * Λ d)
      ≤ (h:ℝ) * (Real.log h / 2 + 1/8)

lemma witness (m p : ℕ) (hp : Nat.Prime p)
    (lo : 2*m*(2*m+1) < p) (hi : p ≤ 2*m*(2*m+2)) : 1 ≤ a m := by
  apply Finset.card_pos.mpr
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_,?_⟩,hp⟩⟩
  · rw [show (2*m+1)^2 = 2*m*(2*m+1) + 1 + 2*m by ring]
    omega
  · nlinarith

lemma gcd_cert (p b : ℕ) (hp : 1 < p) (hle : p ≤ b^2)
    (hg : Nat.gcd p (Nat.factorial b) = 1) : p.Prime := by
  by_contra h
  have hp' := Nat.minFac_prime (by omega : p ≠ 1)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) h
  have hmin : p.minFac ≤ b := by nlinarith
  exact hp'.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hp'.pos hmin))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
lemma prefix_test : (List.range' 301 16083).all (fun x : ℕ => (List.range 128).any (fun j =>
    Nat.gcd ((2*x+1)^2 - 2*(j+1)) (Nat.factorial 32768) == 1)) = true := by
  decide +kernel

lemma prefix_ok (m : ℕ) (hm : 300 < m) (hm' : m < 16384) : 1 ≤ a m := by
  have hm0 : m ∈ List.range' 301 16083 :=
    List.mem_range'.mpr ⟨m-301,by omega,by omega⟩
  have ok := List.all_eq_true.mp prefix_test m hm0
  obtain ⟨j,hj,hg⟩ := List.any_eq_true.mp ok
  have hj' := List.mem_range.mp hj
  let p := (2*m+1)^2 - 2*(j+1)
  have top : (2*m+1)^2 = 2*m*(2*m+1)+2*m+1 := by ring
  have hlo : 2*m*(2*m+1) < p := by unfold p; omega
  have hhi : p ≤ 2*m*(2*m+2) := by
    rw [show 2*m*(2*m+2) = 2*m*(2*m+1)+2*m by ring]
    unfold p
    omega
  refine witness m p ?_ hlo hhi
  have hpos : 1 < p := by nlinarith
  have hsmall : p ≤ 32768^2 := by nlinarith
  exact gcd_cert p 32768 hpos hsmall (eq_of_beq hg)

/-- Count factor pairs of integers in the open-closed interval. -/
lemma factor_pairs (x y : ℕ) :
    ∑ n ∈ Ioc x y, Real.log (n : ℝ) =
      ∑ a ∈ (Ioc x y).biUnion Nat.divisorsAntidiagonal, Λ a.1 := by
  have hd : (↑(Ioc x y) : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact hij ((Nat.mem_divisorsAntidiagonal.mp ha).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hb).1)
  rw [Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  exact (Nat.sum_divisorsAntidiagonal (fun a _ => Λ a)).trans vonMangoldt_sum |>.symm

lemma mem_pairs (x y : ℕ) (a : ℕ × ℕ) :
    a ∈ (Ioc x y).biUnion Nat.divisorsAntidiagonal ↔ x < a.1*a.2 ∧ a.1*a.2 ≤ y := by
  simp only [mem_biUnion,mem_Ioc,Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨n,hn,he,_⟩
    rwa [he]
  · rintro ⟨lo,hi⟩
    exact ⟨_,⟨lo,hi⟩,rfl,by omega⟩

/-- The contribution indexed by a divisor at most the cutoff. -/
lemma small_pairs (x y s : ℕ) :
    (∑ a ∈ (Ioc x y).biUnion Nat.divisorsAntidiagonal with a.1 ≤ s, Λ a.1) =
      ∑ d ∈ Icc 1 s, ((y/d-x/d : ℕ) : ℝ) * Λ d := by
  symm
  calc
    _ = ∑ d ∈ Icc 1 s, ∑ _e ∈ Ioc (x/d) (y/d), Λ d := by
      simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    _ = _ := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun a _ => (a.1,a.2)) ?_ ?_ ?_ (by intros; rfl)
      · rintro ⟨d,e⟩ ha
        obtain ⟨hd,he⟩ := mem_sigma.mp ha
        obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
        obtain ⟨lo,hi⟩ := mem_Ioc.mp he
        simp only [mem_filter,mem_pairs]
        exact ⟨⟨by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hd1).mp lo,
          by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd1).mp hi⟩,hd2⟩
      · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ e
        simp only [Prod.mk.injEq] at e
        rcases e with ⟨rfl,rfl⟩
        rfl
      · rintro ⟨d,e⟩ ha
        simp only [mem_filter,mem_pairs] at ha
        have hd : 0 < d := by by_contra! h; have z : d = 0 := (by omega); simp [z] at ha
        refine ⟨⟨d,e⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd,ha.2⟩, mem_Ioc.mpr ⟨?_,?_⟩⟩, rfl⟩
        · rw [Nat.div_lt_iff_lt_mul hd,mul_comm e d]
          exact ha.1.1
        · rw [Nat.le_div_iff_mul_le hd,mul_comm e d]
          exact ha.1.2

/-- Logarithm of a factorial as a sum over an enlarged divisor range. -/
lemma factorial_sum (n b : ℕ) (hn : n ≤ b) :
    (∑ a ∈ Ioc 0 n, Real.log (a:ℝ)) =
     ∑ d ∈ Icc 1 b, ((n/d:ℕ):ℝ) * Λ d := by
  rw [factor_pairs]
  have hh : ((Ioc 0 n).biUnion Nat.divisorsAntidiagonal).filter
      (fun a => a.1 ≤ b) = (Ioc 0 n).biUnion Nat.divisorsAntidiagonal := by
    apply Finset.filter_true_of_mem
    intro a ha
    obtain ⟨hl,hu⟩ := (mem_pairs _ _ _).mp ha
    have e : 1 ≤ a.2 := by by_contra! he; have z : a.2 = 0 := (by omega); simp [z] at hl
    exact (Nat.le_mul_of_pos_right _ e).trans (hu.trans hn)
  have z := small_pairs 0 n b
  rw [hh] at z
  simpa only [Nat.zero_div,Nat.sub_zero] using z

lemma factorial_fraction (n k : ℕ) :
    (∑ a ∈ Ioc 0 (n/k), Real.log (a:ℝ)) =
     ∑ d ∈ Icc 1 n, ((n/d/k:ℕ):ℝ) * Λ d := by
  rw [factorial_sum (n/k) n (Nat.div_le_self _ _)]
  apply sum_congr rfl
  intro d _
  rw [Nat.div_div_eq_div_mul, mul_comm k d, ← Nat.div_div_eq_div_mul]

lemma weight_30 (v : ℕ) (h : 0 < v) :
    v/2+v/3+v/5+(if v < 6 then 1 else 0) ≤ v+v/30 := by
  by_cases h6 : v < 6
  · rw [if_pos h6]
    interval_cases v <;> decide
  rw [if_neg h6]
  omega

/-- Chebyshev's 2,3,5,30 factorial combination counts every prime power
above n/6 with positive weight and gives no negative weights. -/
lemma cheb_floor (n : ℕ) :
    let L := fun v : ℕ => ∑ i ∈ Ioc 0 v, Real.log (i:ℝ)
    (∑ d ∈ Icc 1 n, Λ d) - (∑ d ∈ Icc 1 (n/6), Λ d) ≤
      L n - L (n/2) - L (n/3) - L (n/5) + L (n/30) := by
  intro L
  have down : (∑ d ∈ Icc 1 (n/6), Λ d) =
      ∑ d ∈ Icc 1 n, (if d ≤ n/6 then Λ d else 0) := by
    rw [← sum_filter]
    have ef : (Icc 1 n).filter (fun d => d ≤ n/6) = Icc 1 (n/6) := by
      ext d
      simp only [mem_filter,mem_Icc]
      omega
    rw [ef]
  unfold L
  rw [down, factorial_sum n n le_rfl, factorial_fraction, factorial_fraction,
    factorial_fraction, factorial_fraction, ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
  have eq : d ≤ n/6 ↔ 6 ≤ n/d := by
    rw [Nat.le_div_iff_mul_le hd1, Nat.le_div_iff_mul_le (by decide : 0 < 6), mul_comm]
  have hv : 0 < n/d := by
    apply (Nat.le_div_iff_mul_le hd1).mpr
    simpa using hd2
  have w := weight_30 _ hv
  have nonneg : 0 ≤ Λ d := vonMangoldt_nonneg
  by_cases h6 : 6 ≤ n/d
  · rw [if_neg (not_lt.mpr h6),add_zero] at w
    rw [if_pos (eq.mpr h6)]
    have w' : ((n/d/2:ℕ):ℝ)+((n/d/3:ℕ):ℝ)+((n/d/5:ℕ):ℝ) ≤
        ((n/d:ℕ):ℝ)+((n/d/30:ℕ):ℝ) := by exact_mod_cast w
    linarith [mul_le_mul_of_nonneg_right w' nonneg]
  · rw [if_pos (not_le.mp h6)] at w
    rw [if_neg (mt eq.mp h6)]
    have w' : ((n/d/2:ℕ):ℝ)+((n/d/3:ℕ):ℝ)+((n/d/5:ℕ):ℝ)+1 ≤
        ((n/d:ℕ):ℝ)+((n/d/30:ℕ):ℝ) := by exact_mod_cast w
    linarith [mul_le_mul_of_nonneg_right w' nonneg]

lemma log_support {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (Real.log x - Real.log y) ≤ x - y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hy.le
  rwa [mul_sub y (x/y), mul_div_cancel₀ _ hy.ne', mul_one] at h'

lemma logfac_bounds (n : ℕ) (hn : 1 ≤ n) :
    let L := ∑ i ∈ Ioc 0 n, Real.log (i:ℝ)
    (n:ℝ) * Real.log n - n + 1 ≤ L ∧
      L ≤ (n:ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    dsimp only at *
    rw [sum_Ioc_succ_top (Nat.zero_le n)]
    push_cast
    have p : (0:ℝ) < n := by positivity
    have q : (0:ℝ) < n + 1 := by positivity
    constructor
    · linarith [ih.1,log_support q p]
    · linarith [ih.2,log_support p q]

lemma mainterm_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x * Real.log x - x ≤ y * Real.log y - y := by
  have p : 0 < x := by linarith
  have q : 0 < y := by linarith
  linarith [log_support p q, mul_le_mul_of_nonneg_right hxy (Real.log_nonneg hx)]

lemma logfac_scaled (n k : ℕ) (hk : 2 ≤ k) (hn : k ≤ n) :
    let T := (n:ℝ) / k * (Real.log n - Real.log k) - (n:ℝ) / k + 1
    let L := ∑ i ∈ Ioc 0 (n/k), Real.log (i:ℝ)
    T - Real.log n ≤ L ∧ L ≤ T + Real.log n := by
  intro T L
  have hk0 : 0 < k := by omega
  have hq : 1 ≤ n/k := (Nat.le_div_iff_mul_le hk0).mpr (by simpa using hn)
  have hp : 0 < n := by omega
  have hq' : (1:ℝ) ≤ ↑(n/k:ℕ) := by exact_mod_cast hq
  have lo : ((n/k:ℕ):ℝ) ≤ (n:ℝ)/k := Nat.cast_div_le
  have hi : (n:ℝ)/k ≤ ((n/k:ℕ)+1:ℕ) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < k)).mpr
    have hv : n < (n/k+1)*k := (Nat.div_lt_iff_lt_mul hk0).mp (Nat.lt_succ_self _)
    exact_mod_cast hv.le
  have hx : n/k + 1 ≤ n := Nat.div_lt_self hp hk
  have hx' : ((n/k+1:ℕ):ℝ) ≤ n := by exact_mod_cast hx
  have l1 := Real.log_le_log (by positivity) hx'
  have l0 := Real.log_le_log (by linarith : (0:ℝ) < ↑(n/k:ℕ))
    (show ((n/k:ℕ):ℝ) ≤ n by exact_mod_cast Nat.div_le_self n k)
  have p1 := (logfac_bounds (n/k+1) (by omega)).1
  rw [sum_Ioc_succ_top (Nat.zero_le _)] at p1
  have p0 := (logfac_bounds (n/k) hq).2
  unfold T L
  rw [← Real.log_div (by positivity) (by positivity)]
  constructor
  · linarith [mainterm_mono (hq'.trans lo) hi]
  · linarith [mainterm_mono hq' lo]

lemma cheb_step (n : ℕ) (hn : 30 ≤ n) :
    (∑ d ∈ Icc 1 n, Λ d) ≤ (∑ d ∈ Icc 1 (n/6), Λ d) +
      (37:ℝ)/40 * n + 5 * Real.log n := by
  have a := cheb_floor n
  have b := (logfac_bounds n (by omega)).2
  have c := (logfac_scaled n 2 (by decide) (by omega)).1
  have d := (logfac_scaled n 3 (by decide) (by omega)).1
  have e := (logfac_scaled n 5 (by decide) (by omega)).1
  have f := (logfac_scaled n 30 (by decide) hn).2
  norm_num only [Nat.cast_ofNat] at c d e f
  have eq : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30:ℝ) = 2*3*5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  rw [eq] at f
  have g : Real.log 2/2 + Real.log 3/3 + Real.log 5/5 -
      (Real.log 2 + Real.log 3 + Real.log 5)/30 ≤ 37/40 := by
    linarith [Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_lt_d9]
  linarith only [a,b,c,d,e,f,mul_le_mul_of_nonneg_right g (Nat.cast_nonneg n)]

lemma coarse (n : ℕ) : (∑ d ∈ Icc 1 n, Λ d) ≤ (27:ℝ)/5*n := by
  have a := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at a
  have b : Real.log 4 + 4 ≤ 27/5 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  apply le_trans _ (a.trans (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg n)))
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hd).2⟩
  · intros
    exact vonMangoldt_nonneg

lemma log_tail (n : ℕ) (hn : 32768 ≤ n) :
    16 * Real.log n + 1 ≤ (n:ℝ)/160 := by
  have hp : (32768:ℝ) ≤ n := by exact_mod_cast hn
  have z := log_support (show (0:ℝ) < n by linarith) (show (0:ℝ) < 32768 by norm_num)
  have a : Real.log 32768 ≤ 105/10 := by
    rw [show (32768:ℝ) = 2^15 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  linarith

/-- Three rounds leave at most n/216 for the coarse estimate. -/
lemma psi_budget (n : ℕ) (hn : 32768 ≤ n) :
    (∑ d ∈ Icc 1 n, Λ d) + Real.log n + 1 ≤ (57:ℝ)/50*n := by
  have a := cheb_step n (by omega)
  have b := cheb_step (n/6) (by omega)
  have c := cheb_step (n/6/6) (by omega)
  have d := coarse (n/6/6/6)
  have e := log_tail n hn
  have a6 : ((n/6:ℕ):ℝ) ≤ (n:ℝ)/6 := by
    simpa using (Nat.cast_div_le (α := ℝ) (m := n) (n := 6))
  have a36 : ((n/6/6:ℕ):ℝ) ≤ ((n/6:ℕ):ℝ)/6 := by
    simpa using (Nat.cast_div_le (α := ℝ) (m := n/6) (n := 6))
  have a216 : ((n/6/6/6:ℕ):ℝ) ≤ ((n/6/6:ℕ):ℝ)/6 := by
    simpa using (Nat.cast_div_le (α := ℝ) (m := n/6/6) (n := 6))
  have l6 : Real.log (↑(n/6:ℕ)) ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast (show 0 < n/6 by omega))
      (by exact_mod_cast (show n/6 ≤ n by omega))
  have l36 : Real.log (↑(n/6/6:ℕ)) ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast (show 0 < n/6/6 by omega))
      (by exact_mod_cast (show n/6/6 ≤ n by omega))
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Each small divisor can give at most one additional multiple beyond
its contribution to h factorial. The potential last divisor h+1 gives none. -/
lemma small_bound (h : ℕ) (hh : 32768 ≤ h) :
    (∑ d ∈ Icc 1 (h+1), ((h*(h+2)/d-h*(h+1)/d : ℕ) : ℝ) * Λ d)
       ≤ (h:ℝ) * (Real.log h + 7/50) := by
  have drop : h*(h+2)/(h+1) - h*(h+1)/(h+1) = 0 := by
    have a : h*(h+2)/(h+1) < h+1 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < h+1)).mpr (by nlinarith)
    have b : h ≤ h*(h+1)/(h+1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < h+1)).mpr le_rfl
    omega
  rw [sum_Icc_succ_top (by omega : 1 ≤ h+1), drop, Nat.cast_zero, zero_mul,add_zero]
  have budget := psi_budget h hh
  have lg := (logfac_bounds h (by omega)).2
  rw [factorial_sum h h le_rfl] at lg
  calc
    _ ≤ (∑ d ∈ Icc 1 h, ((h/d:ℕ):ℝ) * Λ d) + ∑ d ∈ Icc 1 h, Λ d := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro d hd
      have hp := (mem_Icc.mp hd).1
      have a : h*(h+1) < (h*(h+1)/d+1)*d :=
        (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
      have b : h < (h/d+1)*d := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
      have c : h*(h+2)/d < h*(h+1)/d+h/d+2 :=
        (Nat.div_lt_iff_lt_mul hp).mpr (by nlinarith only [a,b])
      have k : h*(h+2)/d-h*(h+1)/d ≤ h/d+1 := by
        apply Nat.sub_le_iff_le_add.mpr
        rw [add_comm (h/d+1) (h*(h+1)/d),← add_assoc _ (h/d) 1]
        exact Nat.le_of_lt_succ c
      have u : ((h*(h+2)/d-h*(h+1)/d:ℕ):ℝ) ≤ ((h/d:ℕ):ℝ)+1 := by exact_mod_cast k
      simpa only [add_mul,one_mul] using
        (mul_le_mul_of_nonneg_right u (vonMangoldt_nonneg (n := d)))
    _ ≤ _ := by linarith only [budget,lg]

lemma fourth_lt_two (k : ℕ) (hk : 30 ≤ k) : (6*k)^4 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have he : 8 * (6*(k+1)) ≤ 9*(6*k) := by omega
    have he4 := Nat.pow_le_pow_left he 4
    rw [pow_succ (2 : ℕ) k]
    rw [mul_pow (8:ℕ) _ 4,mul_pow (9:ℕ) _ 4] at he4
    norm_num at he4
    omega

lemma power_bounds {h p k : ℕ} (hh : 32768 ≤ h) (hp : 2 ≤ p) (hk : 2 ≤ k)
    (hi : p^k ≤ h*(h+2)) : p ≤ h ∧ 6*k ≤ Nat.sqrt h := by
  have test {a : ℕ} (ha : a^2 ≤ h*(h+2)) : a ≤ h := by
    by_contra! hn
    have := Nat.pow_le_pow_left (show h+1 ≤ a by omega) 2
    nlinarith
  refine ⟨test ((Nat.pow_le_pow_right (by omega : 0 < p) hk).trans hi),Nat.le_sqrt'.mpr ?_⟩
  by_cases hl : 30 ≤ k
  · have he := (fourth_lt_two k hl).trans ((Nat.pow_le_pow_left hp k).trans hi)
    exact test (by rw [← pow_mul]; exact he)
  · have := Nat.pow_le_pow_left (show 6*k ≤ 180 by omega) 2
    omega

lemma power_separation {h p q k : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hk : 2 ≤ k)
    (lo : h*(h+1) < p^k) (hi : q^k ≤ h*(h+2)) : False := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  have gt : h < p^j := by
    have hd : p^(j+1) ≤ (p^j)^2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    by_contra! hc
    have := Nat.pow_le_pow_left hc 2
    nlinarith
  have inc : (p+1)*p^j ≤ q*q^j := Nat.mul_le_mul hpq (Nat.pow_le_pow_left hpq.le _)
  rw [Nat.pow_succ'] at hi lo
  nlinarith

lemma log_small {h : ℕ} (hh : 32768 ≤ h) :
    (h.sqrt : ℝ) * Real.log h ≤ (h:ℝ)/16 := by
  have hreal : (32768:ℝ) ≤ h := by exact_mod_cast hh
  have hx : (180:ℝ) ≤ Real.sqrt h := Real.le_sqrt_of_sq_le (by linarith)
  have hpos : 0 < Real.sqrt h := by linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt h / 128 by positivity)
  rw [Real.log_div hpos.ne' (by norm_num),Real.log_sqrt (by positivity),
    show (128:ℝ) = 2^7 by norm_num, Real.log_pow] at hlog
  have lt : Real.log (h:ℝ) ≤ Real.sqrt h / 16 := by
    norm_num at hlog
    linarith [Real.log_two_lt_d9]
  have le : (h.sqrt : ℝ) ≤ Real.sqrt h := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' h
  calc
    _ ≤ Real.sqrt h * (Real.sqrt h / 16) := by
      apply mul_le_mul le lt (Real.log_nonneg (by linarith)) (by positivity)
    _ = _ := by rw [← mul_div_assoc, ← sq, Real.sq_sqrt (by positivity)]

/-- Only one power per exponent fits in the interval. -/
lemma composite_weight (h : ℕ) (hh : 32768 ≤ h)
    (hcomp : ∀ n ∈ Ioc (h*(h+1)) (h*(h+2)), ¬ n.Prime) :
    (∑ n ∈ Ioc (h*(h+1)) (h*(h+2)), Λ n) ≤ (h:ℝ)/96 := by
  classical
  let T := (Ioc (h*(h+1)) (h*(h+2))).filter IsPrimePow
  have reps : ∀ n ∈ T, ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p^k = n := by
    intro n hn
    obtain ⟨hm,hp⟩ := mem_filter.mp hn
    obtain ⟨p,k,hprime,hk,hpn⟩ := (isPrimePow_nat_iff n).mp hp
    refine ⟨p,k,hprime,?_,hpn⟩
    by_contra! h1
    have one : k = 1 := by omega
    apply hcomp n hm
    simpa [← hpn,one] using hprime
  choose! p k hp hk hrep using reps
  have member (n : ℕ) (hn : n ∈ T) : h*(h+1) < p n ^ k n ∧ p n ^ k n ≤ h*(h+2) := by
    rw [hrep n hn]
    exact mem_Ioc.mp (mem_filter.mp hn).1
  have bounds (n : ℕ) (hn : n ∈ T) : p n ≤ h ∧ 6*k n ≤ h.sqrt :=
    power_bounds hh (hp n hn).two_le (hk n hn) (member n hn).2
  have inj : Set.InjOn k ↑T := by
    intro a ha b hb hab
    have ma := member a ha
    have mb := member b hb
    rw [← hab] at mb
    rcases lt_trichotomy (p a) (p b) with lt | eq | gt
    · exact (power_separation (hp a ha).two_le lt (hk a ha) ma.1 mb.2).elim
    · rw [← hrep a ha, ← hrep b hb, eq, hab]
    · exact (power_separation (hp b hb).two_le gt (hk a ha) mb.1 ma.2).elim
  have cardT : T.card ≤ h.sqrt/6 := by
    have map : Set.MapsTo k ↑T ↑(Icc 1 (h.sqrt/6)) := by
      intro n hn
      exact mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (hk n hn), by have := (bounds n hn).2; omega⟩
    simpa [Nat.card_Icc] using Finset.card_le_card_of_injOn k map inj
  have ht : (∑ n ∈ T, Λ n) = ∑ n ∈ Ioc (h*(h+1)) (h*(h+2)), Λ n := by
    apply Finset.sum_filter_of_ne
    intro n _ hn
    by_contra hnot
    exact hn (by rw [vonMangoldt_apply,if_neg hnot])
  rw [← ht]
  have hsum := Finset.sum_le_card_nsmul T (fun n => Λ n) (Real.log h) (by
    intro n hn
    rw [← hrep n hn, vonMangoldt_apply_pow (by have := hk n hn; omega),
      vonMangoldt_apply_prime (hp n hn)]
    apply Real.log_le_log
    · exact_mod_cast (hp n hn).pos
    · exact_mod_cast (bounds n hn).1)
  rw [nsmul_eq_mul] at hsum
  have hd : 6*T.card ≤ h.sqrt := by omega
  have hl : (6:ℝ)*T.card ≤ h.sqrt := by exact_mod_cast hd
  have bound := mul_le_mul_of_nonneg_right hl
    (Real.log_nonneg (show (1:ℝ) ≤ h by exact_mod_cast (show 1 ≤ h by omega)))
  linarith only [hsum,bound,log_small hh]

/-- Large first factors are indexed by a cofactor at most h.
The lower boundary is h(h+1), so there is no overlap. -/
lemma large_pairs (h : ℕ) :
    (∑ a ∈ (Ioc (h*(h+1)) (h*(h+2))).biUnion Nat.divisorsAntidiagonal with
      ¬ a.1 ≤ h+1, Λ a.1) =
      ∑ e ∈ Icc 1 h, ∑ d ∈ Ioc (h*(h+1)/e) (h*(h+2)/e), Λ d := by
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ => (a.2,a.1)) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨e,d⟩ ha
    obtain ⟨he,hd⟩ := mem_sigma.mp ha
    obtain ⟨he1,he2⟩ := mem_Icc.mp he
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hd
    have l : h*(h+1) < d*e := (Nat.div_lt_iff_lt_mul he1).mp lo
    have u : d*e ≤ h*(h+2) := (Nat.le_div_iff_mul_le he1).mp hi
    simp only [mem_filter,mem_pairs]
    refine ⟨⟨l,u⟩,?_⟩
    intro hde
    exact (not_le.mpr l) ((Nat.mul_le_mul hde he2).trans_eq (mul_comm _ _))
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ v
    simp only [Prod.mk.injEq] at v
    rcases v with ⟨rfl,rfl⟩
    rfl
  · rintro ⟨d,e⟩ ha
    simp only [mem_filter,mem_pairs] at ha
    have he : 0 < e := by by_contra! h0; have z : e = 0 := (by omega); simp [z] at ha
    have he' : e ≤ h := by
      have z : h+2 ≤ d := by omega
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < h+2)
      rw [mul_comm e]
      exact (Nat.mul_le_mul_right e z).trans ha.1.2
    refine ⟨⟨e,d⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨he,he'⟩, mem_Ioc.mpr ⟨?_,?_⟩⟩, rfl⟩
    · exact (Nat.div_lt_iff_lt_mul he).mpr ha.1.1
    · exact (Nat.le_div_iff_mul_le he).mpr ha.1.2

/-- The cofactor 1 gives the entire von Mangoldt mass of our interval.
Every term of the other two sums involves only smaller arguments. -/
lemma decompose (h : ℕ) (hh : 1 ≤ h) :
    (∑ n ∈ Ioc (h*(h+1)) (h*(h+2)), Real.log (n : ℝ)) =
      (∑ d ∈ Icc 1 (h+1), ((h*(h+2)/d-h*(h+1)/d : ℕ) : ℝ) * Λ d) +
      ((∑ n ∈ Ioc (h*(h+1)) (h*(h+2)), Λ n) +
        ∑ e ∈ Icc 2 h, ∑ d ∈ Ioc (h*(h+1)/e) (h*(h+2)/e), Λ d) := by
  have aux : Icc 1 h = insert 1 (Icc 2 h) := by
    ext e
    simp only [mem_Icc, mem_insert]
    omega
  rw [factor_pairs, ← Finset.sum_filter_add_sum_filter_not _ (fun a => a.1 ≤ h+1),
    small_pairs, large_pairs, aux, Finset.sum_insert (by simp)]
  simp only [Nat.div_one]

/-- Reindex the long cofactor range by the weighted divisor instead.
Every such divisor exceeds the length of the interval and contributes
either zero or one multiple. -/
lemma long_range (h r : ℕ) :
    (∑ e ∈ Ioc r h, ∑ d ∈ Ioc (h*(h+1)/e) (h*(h+2)/e), Λ d) =
     ∑ d ∈ Ioc (h+1) (h*(h+2)/(r+1)), ((h*(h+2)/d-h*(h+1)/d : ℕ) : ℝ) * Λ d := by
  let x := h*(h+1)
  let y := h*(h+2)
  have mem {e d : ℕ} (he : e ∈ Ioc r h) (hd : d ∈ Ioc (x/e) (y/e)) :
      d ∈ Ioc (h+1) (y/(r+1)) ∧ e ∈ Ioc (x/d) (y/d) := by
    obtain ⟨her,heh⟩ := mem_Ioc.mp he
    have he0 : 0 < e := by omega
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hd
    have hx : x < d*e := (Nat.div_lt_iff_lt_mul he0).mp lo
    have hy : d*e ≤ y := (Nat.le_div_iff_mul_le he0).mp hi
    have gt : h+1 < d := by
      by_contra! hle
      exact (not_le.mpr hx) ((Nat.mul_le_mul hle heh).trans_eq (mul_comm _ _))
    have hd0 : 0 < d := by omega
    refine ⟨mem_Ioc.mpr ⟨gt,(Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩,
      mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd0).mpr ?_,(Nat.le_div_iff_mul_le hd0).mpr ?_⟩⟩
    · exact (Nat.mul_le_mul_left d her).trans hy
    · rwa [mul_comm e d]
    · rwa [mul_comm e d]
  have back {d e : ℕ} (hd : d ∈ Ioc (h+1) (y/(r+1))) (he : e ∈ Ioc (x/d) (y/d)) :
      e ∈ Ioc r h ∧ d ∈ Ioc (x/e) (y/e) := by
    obtain ⟨hgt,hdy⟩ := mem_Ioc.mp hd
    have hd0 : 0 < d := by omega
    obtain ⟨lo,hi⟩ := mem_Ioc.mp he
    have hx : x < e*d := (Nat.div_lt_iff_lt_mul hd0).mp lo
    have hy : e*d ≤ y := (Nat.le_div_iff_mul_le hd0).mp hi
    have gt : r < e := by
      have hsmall := (Nat.le_div_iff_mul_le (by omega : 0 < r+1)).mp hdy
      by_contra! hle
      unfold x at hx
      unfold y at hsmall
      nlinarith only [hgt,hx,hsmall,Nat.mul_le_mul_right d hle]
    have he0 : 0 < e := by omega
    refine ⟨mem_Ioc.mpr ⟨gt,?_⟩,
      mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul he0).mpr ?_,(Nat.le_div_iff_mul_le he0).mpr ?_⟩⟩
    · exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left e hgt).trans hy) (by omega)
    · rwa [mul_comm d e]
    · rwa [mul_comm d e]
  calc
    _ = ∑ d ∈ Ioc (h+1) (y/(r+1)), ∑ _e ∈ Ioc (x/d) (y/d), Λ d := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun a _ => ⟨a.2,a.1⟩) ?_ ?_ ?_ (by intros; rfl)
      · intro a ha
        obtain ⟨he,hd⟩ := mem_sigma.mp ha
        exact mem_sigma.mpr (mem he hd)
      · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ v
        cases v
        rfl
      · rintro ⟨d,e⟩ ha
        obtain ⟨hd,he⟩ := mem_sigma.mp ha
        exact ⟨⟨e,d⟩,mem_sigma.mpr (back hd he),rfl⟩
    _ = _ := by simp only [x,y,Finset.sum_const,Nat.card_Ioc,nsmul_eq_mul]

/-- Split the contribution of proper large divisors into two different averages. -/
lemma split_range (h : ℕ) (hh : 32768 ≤ h) :
    (∑ e ∈ Icc 2 h, ∑ d ∈ Ioc (h*(h+1)/e) (h*(h+2)/e), Λ d) =
      (∑ e ∈ Icc 2 h.sqrt, ∑ d ∈ Ioc (h*(h+1)/e) (h*(h+2)/e), Λ d) +
      ∑ d ∈ Ioc (h+1) (h*(h+2)/(h.sqrt+1)),
          ((h*(h+2)/d-h*(h+1)/d : ℕ) : ℝ) * Λ d := by
  have h1 : 1 ≤ h.sqrt := Nat.le_sqrt.mpr (by omega)
  have h2 : h.sqrt ≤ h := by nlinarith [Nat.sqrt_le h]
  have dj : Disjoint (Icc 2 h.sqrt) (Ioc h.sqrt h) := by
    intro t hta htb e he
    have u := (mem_Icc.mp (hta he)).2
    have v := (mem_Ioc.mp (htb he)).1
    exact (not_lt.mpr u v).elim
  have eq : Icc 2 h = Icc 2 h.sqrt ∪ Ioc h.sqrt h := by
    ext e
    simp only [mem_union,mem_Ioc,mem_Icc]
    omega
  rw [eq,sum_union dj,long_range]

lemma total_lower (h : ℕ) (hh : 32768 ≤ h) :
    (h:ℝ)*(2*Real.log h) <
    ∑ n ∈ Ioc (h*(h+1)) (h*(h+2)), Real.log (n:ℝ) := by
  have nz : (Ioc (h*(h+1)) (h*(h+2))).Nonempty :=
    nonempty_Ioc.mpr (by nlinarith)
  have hcard : (Ioc (h*(h+1)) (h*(h+2))).card = h := by
    rw [Nat.card_Ioc, show h*(h+2) = h*(h+1) + h by ring]
    omega
  calc
    _ = ∑ _n ∈ Ioc (h*(h+1)) (h*(h+2)), 2*Real.log (h:ℝ) := by
      rw [sum_const,hcard,nsmul_eq_mul]
    _ < _ := by
      apply sum_lt_sum_of_nonempty nz
      intro n hn
      have hlt : h^2 < n := by nlinarith [(mem_Ioc.mp hn).1]
      have hpos : 0 < h := by omega
      have hlog := Real.log_lt_log (by positivity : (0:ℝ) < (h:ℝ)^2)
        (show (h:ℝ)^2 < n by exact_mod_cast hlt)
      rw [Real.log_pow] at hlog
      norm_num at hlog
      exact hlog

theorem main : H1 → H2 → OMA.R_oeis_a159803_R1.H2 := by
  intro h₁ h₂ m hm _
  by_cases bound : m < 16384
  · exact prefix_ok m hm bound
  let h := 2*m
  have even : Even h := ⟨m,by unfold h; omega⟩
  have hh : 32768 ≤ h := by unfold h; omega
  by_contra hbad
  have composite : ∀ n ∈ Ioc (h*(h+1)) (h*(h+2)), ¬ n.Prime := by
    intro n hn hp
    exact hbad (witness m n hp (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2)
  have hl := total_lower h hh
  rw [decompose h (by omega),split_range h hh] at hl
  have pos : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  linarith only [pos,hl,small_bound h hh,composite_weight h hh composite,
    h₁ h even hh,h₂ h even hh]

end OMA.R_oeis_a159803_R1_H2_R1
