import OMAReductions.R_Erdos141_erdos_141_variants_infinite_three_R3

-- Reduction Erdos141.erdos_141.variants.infinite_three.R3.H1.R2 of step Erdos141.erdos_141.variants.infinite_three.R3.H1
-- Credit: @GTXFerrari

/-!
# A weighted criterion for the lower estimate on short three-prime progressions

Sources: https://www.erdosproblems.com/141 and the R3 reduction by Ethan.
The bounds here concern all three-prime progressions, without consecutiveness.
For context, see X. Shao, https://arxiv.org/abs/2611.23488. The two open
estimates below require control down to much smaller widths than that
result supplies.

The transfer between the unbounded normalized counts and the von Mangoldt
formulation is unconditional. The forward estimate removes small starts.
The reverse estimate controls shifts hitting proper prime powers by ψ−θ.
Only the last step uses distribution hypotheses. Expanding the product of
the three factors 3Λ−1 leaves three ordinary pair correlations and a first
moment, for which an elementary Chebyshev estimate suffices.
-/

namespace OMA.R_Erdos141_erdos_141_variants_infinite_three_R3_H1_R2

open Finset
open ArithmeticFunction hiding log id

/-- Combined lower bound for pairs, averaged over each sufficiently wide
range of shifts. The three pair separations are d, d and 2d. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ M : ℕ, ∀ X H : ℕ, M ≤ X → M ≤ H → 12*H ≤ X →
    Real.log X ≤ (H : ℝ)^2 →
    2 * (X : ℝ) * H ≤ ∑ d ∈ Icc 1 H, ∑ p ∈ Icc N X,
      (Λ p * Λ (p+d) + Λ (p+d) * Λ (p+2*d) + Λ p * Λ (p+2*d))

/-- A one-sided third moment on arbitrarily large scales with H/log X
arbitrarily small. It is enough to have nonnegativity on these scales. -/
def H2 : Prop :=
  ∀ N M : ℕ, ∀ A : ℝ, 0 < A → ∃ X H : ℕ,
    M ≤ X ∧ M ≤ H ∧ 12*H ≤ X ∧ Real.log X ≤ (H : ℝ)^2 ∧ A*H < Real.log X ∧
    0 ≤ ∑ d ∈ Icc 1 H, ∑ p ∈ Icc N X,
      ((3*Λ p - 1) * (3*Λ (p+d) - 1) * (3*Λ (p+2*d) - 1))

/-- Uniform control of the loss from starts up to sqrt X and from powers. -/
lemma uniform_log_error {x : ℝ} (hx : 1 ≤ x) : (Real.log x)^4 ≤ 4096 * Real.sqrt x := by
  let u := Real.sqrt (Real.sqrt (Real.sqrt x))
  have xp : 0 < x := by linarith
  have up : 0 < u := by unfold u; positivity
  have u4 : u^4 = Real.sqrt x := by
    unfold u
    rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
  have hlog : Real.log x ≤ 8*u := by
    have h := Real.log_le_sub_one_of_pos up
    have he : Real.log u = Real.log x/2/2/2 := by
      unfold u
      rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity), Real.log_sqrt xp.le]
    linarith
  calc
    _ ≤ (8*u)^4 := pow_le_pow_left₀ (Real.log_nonneg hx) hlog 4
    _ = _ := by rw [mul_pow,u4]; norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0536c3e79227dd0a739005fe0486adfe6c912dd8/proofs/Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H1.R1.H3.R1.H1.R1.H2.lean#L97-L111 (via LTS Wiki)
theorem psi_sub_theta (x : ℕ) :
    Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ (Icc 1 x).filter (fun n => ¬ n.Prime), Λ n := by
  have hI : Icc 1 x = Ioc 0 x := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.psi, Nat.floor_natCast,
    Nat.primesLE_eq_filter_Ioc_zero, hI,
    ← Finset.sum_filter_add_sum_filter_not (Ioc 0 x) Nat.Prime (fun n => Λ n)]
  have hp : ∑ n ∈ (Ioc 0 x).filter Nat.Prime, Λ n =
      ∑ p ∈ (Ioc 0 x).filter Nat.Prime, Real.log p :=
    Finset.sum_congr rfl fun p hp => vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
  rw [hp]
  ring

/-- Translate a nonnegative sum into the ambient interval. -/
lemma shifted_le {X N D c : ℕ} (hN : 1 ≤ N) (h : X+c ≤ D)
    {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) :
    (∑ p ∈ Icc N X, f (p+c)) ≤ ∑ m ∈ Icc 1 D, f m := by
  have inj : Set.InjOn (fun p : ℕ => p+c) ↑(Icc N X) := by
    intro p _ q _ eq
    exact Nat.add_right_cancel eq
  rw [← sum_image (f := f) inj]
  apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => hf p)
  intro m hm
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
  obtain ⟨lo,hi⟩ := mem_Icc.mp hp
  exact mem_Icc.mpr ⟨by omega, by omega⟩

lemma three_log {X : ℕ} (hx : 2 ≤ X) : Real.log (3 * (X : ℝ)) ≤ 3 * Real.log X := by
  have h : (2 : ℝ) ≤ X := by exact_mod_cast hx
  have h' : 3 ≤ (X : ℝ)^2 := by nlinarith
  have le : 3 * (X : ℝ) ≤ (X : ℝ)^3 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right h' (by positivity)
  have b := Real.log_le_log (by positivity) le
  rw [Real.log_pow] at b
  norm_num at b
  exact b

lemma shifted_nonprime {X N c : ℕ} (hN : 1 ≤ N) (hx : 2 ≤ X) (hc : c ≤ 2*X) :
    (∑ p ∈ Icc N X, if ¬(p+c).Prime then Λ (p+c) else 0) ≤
      12 * Real.sqrt X * Real.log X := by
  let f := fun z : ℕ => if ¬z.Prime then Λ z else 0
  have fn (z : ℕ) : 0 ≤ f z := by unfold f; split <;> simp
  have x : (2 : ℝ) ≤ X := by exact_mod_cast hx
  have ls : Real.sqrt (3 * (X : ℝ)) ≤ 2 * Real.sqrt X := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
  calc
    _ ≤ ∑ z ∈ Icc 1 (3*X), f z := shifted_le hN (by omega) fn
    _ = Chebyshev.psi (3*X : ℕ) - Chebyshev.theta (3*X : ℕ) := by
      rw [psi_sub_theta, sum_filter]
    _ ≤ 2 * Real.sqrt (3*(X : ℝ)) * Real.log (3*(X : ℝ)) := by
      push_cast
      exact Chebyshev.psi_sub_theta_le (by linarith)
    _ ≤ 2 * (2 * Real.sqrt X) * (3 * Real.log X) := by
      have := three_log hx
      have hl : 0 ≤ Real.log (3*(X : ℝ)) := Real.log_nonneg (by linarith)
      gcongr
    _ = _ := by ring

lemma weighted_point {x y z : ℕ} {L : ℝ}
    (hx : Λ x ≤ L) (hy : Λ y ≤ L) (hz : Λ z ≤ L) :
    Λ x * Λ y * Λ z ≤
      L^3 * (if x.Prime ∧ y.Prime ∧ z.Prime then 1 else 0) +
      L^2 * ((if ¬ x.Prime then Λ x else 0) +
             (if ¬ y.Prime then Λ y else 0) + (if ¬ z.Prime then Λ z else 0)) := by
  let f := fun p : ℕ => if ¬p.Prime then Λ p else 0
  have fn (p : ℕ) : 0 ≤ f p := by unfold f; split <;> simp
  have x0 : 0 ≤ Λ x := vonMangoldt_nonneg
  have y0 : 0 ≤ Λ y := vonMangoldt_nonneg
  have z0 : 0 ≤ Λ z := vonMangoldt_nonneg
  have hL := x0.trans hx
  change _ ≤ L^3 * _ + L^2 * (f x + f y + f z)
  by_cases good : x.Prime ∧ y.Prime ∧ z.Prime
  · rw [if_pos good, mul_one]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (sq_nonneg _)
      (add_nonneg (add_nonneg (fn x) (fn y)) (fn z)))
    rw [show L^3 = L * L * L by ring]
    gcongr
  rw [if_neg good, mul_zero, zero_add]
  have non (p : ℕ) (h : ¬ p.Prime) : f p = Λ p := if_pos h
  have sl : 0 ≤ L^2 := sq_nonneg _
  by_cases px : x.Prime
  · by_cases py : y.Prime
    · have nz : ¬ z.Prime := fun pz => good ⟨px,py,pz⟩
      calc
        _ ≤ L * L * Λ z := by gcongr
        _ = L^2 * f z := by rw [sq, non z nz]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [fn x, fn y]) sl
    · calc
        _ ≤ L * Λ y * L := by gcongr
        _ = L^2 * f y := by rw [non y py]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [fn x, fn z]) sl
  · calc
      _ ≤ Λ x * L * L := by gcongr
      _ = L^2 * f x := by rw [non x px]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [fn y, fn z]) sl

/-- Uniform one-step estimate, including the region beyond X reached
by translating a start. No condition on primes between the entries. -/
lemma weighted_upper {X N d : ℕ} (hN : 1 ≤ N) (hx : 2 ≤ X) (hd : d ≤ X) :
    Real.log X * (∑ p ∈ Icc N X, Λ p * Λ (p+d) * Λ (p+2*d)) ≤
      27 * (Real.log X)^4 * (((Icc N X).filter fun p =>
        p.Prime ∧ (p+d).Prime ∧ (p+2*d).Prime).card : ℝ) + 1327104 * X := by
  let L := Real.log X
  let P := fun p : ℕ => p.Prime ∧ (p+d).Prime ∧ (p+2*d).Prime
  let f := fun p : ℕ => if ¬p.Prime then Λ p else 0
  let S := Icc N X
  have x1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have lp : 0 ≤ L := Real.log_nonneg x1
  have upper (p : ℕ) (hp : 1 ≤ p) (le : p ≤ 3*X) : Λ p ≤ 3*L := by
    have pp : 0 < (p : ℝ) := by exact_mod_cast hp
    have h' : (p : ℝ) ≤ 3 * X := by exact_mod_cast le
    exact vonMangoldt_le_log.trans ((Real.log_le_log pp h').trans (three_log hx))
  have err (c : ℕ) (hc : c ≤ 2*X) :
      (∑ p ∈ S, f (p+c)) ≤ 12 * Real.sqrt X * L := shifted_nonprime hN hx hc
  have err0 : (∑ p ∈ S, f p) ≤ 12 * Real.sqrt X * L := err 0 (by omega)
  have errsum : (∑ p ∈ S, (f p + f (p+d) + f (p+2*d))) ≤ 36 * Real.sqrt X * L := by
    rw [sum_add_distrib, sum_add_distrib]
    linarith [err d (by omega), err (2*d) (by omega)]
  have point :
      (∑ p ∈ S, Λ p * Λ (p+d) * Λ (p+2*d)) ≤
      (3*L)^3 * ((S.filter P).card : ℝ) + (3*L)^2 * (36 * Real.sqrt X * L) := by
    calc
      _ ≤ ∑ p ∈ S, ((3*L)^3 * (if P p then 1 else 0) +
            (3*L)^2 * (f p + f (p+d) + f (p+2*d))) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨lo,hi⟩ := mem_Icc.mp hp
        exact weighted_point (upper p (by omega) (by omega)) (upper (p+d) (by omega) (by omega))
          (upper (p+2*d) (by omega) (by omega))
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left errsum (sq_nonneg _))
  have e : L^4 * Real.sqrt X ≤ 4096 * X := by
    have h := mul_le_mul_of_nonneg_right (uniform_log_error x1) (Real.sqrt_nonneg X)
    rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at h
    exact h
  change L * (∑ p ∈ S, Λ p * Λ (p+d) * Λ (p+2*d)) ≤
    27 * L^4 * ((S.filter P).card : ℝ) + 1327104 * X
  linarith only [mul_le_mul_of_nonneg_left point lp, e]

/-- Conversely a prime triple starting above sqrt X has three weights
at least half of log X. There is no upper restriction on d here. -/
lemma raw_upper {X N : ℕ} (hN : 1 ≤ N) (hx : 2 ≤ X) (d : ℕ) :
    (Real.log X)^4 * (((Icc N X).filter fun p =>
        p.Prime ∧ (p+d).Prime ∧ (p+2*d).Prime).card : ℝ) ≤
      8 * Real.log X * (∑ p ∈ Icc N X, Λ p * Λ (p+d) * Λ (p+2*d)) + 4096 * X := by
  let P := fun p : ℕ => p.Prime ∧ (p+d).Prime ∧ (p+2*d).Prime
  let S := Icc N X
  let L := Real.log X
  have x1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have lp : 0 ≤ L := Real.log_nonneg x1
  have bound : ((S.filter fun p => p ≤ X.sqrt).card : ℝ) ≤ Real.sqrt X := by
    have sub : (S.filter fun p => p ≤ X.sqrt) ⊆ Icc 1 X.sqrt := by
      intro p h
      obtain ⟨hs,hq⟩ := mem_filter.mp h
      exact mem_Icc.mpr ⟨hN.trans (mem_Icc.mp hs).1, hq⟩
    have b := card_le_card sub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at b
    refine (Nat.cast_le.mpr b).trans ?_
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast Nat.sqrt_le X
  have err : L^4 * ((S.filter fun p => p ≤ X.sqrt).card : ℝ) ≤ 4096 * X := by
    have e := mul_le_mul (uniform_log_error x1) bound (Nat.cast_nonneg _) (by positivity)
    rw [mul_assoc, Real.mul_self_sqrt (by positivity)] at e
    exact e
  calc
    _ = ∑ p ∈ S, L^4 * (if P p then (1:ℝ) else 0) := by rw [← mul_sum,sum_boole]
    _ ≤ ∑ p ∈ S, (8*L*(Λ p * Λ (p+d) * Λ (p+2*d)) +
        L^4 * (if p ≤ X.sqrt then (1:ℝ) else 0)) := by
      apply sum_le_sum
      intro p _
      have non : 0 ≤ 8*L*(Λ p * Λ (p+d) * Λ (p+2*d)) :=
        mul_nonneg (by positivity) (mul_nonneg (mul_nonneg vonMangoldt_nonneg
          vonMangoldt_nonneg) vonMangoldt_nonneg)
      by_cases sm : p ≤ X.sqrt
      · rw [if_pos sm]
        split <;> simp only [mul_zero,mul_one] <;> linarith [show 0 ≤ L^4 by positivity]
      rw [if_neg sm, mul_zero, add_zero]
      by_cases prime : P p
      · rw [if_pos prime, mul_one]
        have lo : X < p*p := Nat.sqrt_lt.mp (by omega)
        have lower (q : ℕ) (hq : q.Prime) (hl : p ≤ q) : L ≤ 2*Λ q := by
          have le : (X : ℝ) ≤ (q : ℝ)^2 := by
            rw [sq]
            exact_mod_cast (lo.le.trans (Nat.mul_le_mul hl hl))
          have lg := Real.log_le_log (by linarith) le
          rw [Real.log_pow] at lg
          rw [vonMangoldt_apply_prime hq]
          norm_num at lg
          exact lg
        calc
          _ = L*(L*L*L) := by ring
          _ ≤ L*((2*Λ p)*(2*Λ (p+d))*(2*Λ (p+2*d))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul (lower p prime.1 le_rfl)
                (lower (p+d) prime.2.1 (by omega)) lp (lp.trans (lower p prime.1 le_rfl)))
                (lower (p+2*d) prime.2.2 (by omega)) lp
                (mul_nonneg (lp.trans (lower p prime.1 le_rfl))
                  (lp.trans (lower (p+d) prime.2.1 (by omega))))) lp
          _ = _ := by ring
      · rw [if_neg prime, mul_zero]
        exact non
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole]
      exact add_le_add le_rfl err

lemma absorb_steps {X H : ℕ} (hh : 0 < H) :
    (H : ℝ)*X ≤ (X : ℝ)*H^2 := by
  have h : (1 : ℝ) ≤ H := by exact_mod_cast hh
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- Exact equivalence of the unboundedness questions. In the weighted
version we may insist on H ≤ X and start all cutoffs at two. -/
theorem weighted_iff :
    OMA.R_Erdos141_erdos_141_variants_infinite_three_R3.H1 ↔
    ∀ C : ℝ, 0 < C → ∀ N : ℕ, 2 ≤ N → ∃ X H : ℕ, N ≤ X ∧ 0 < H ∧ H ≤ X ∧
      C * (X : ℝ) * (H : ℝ)^2 <
        Real.log X * ∑ d ∈ Icc 1 H, ∑ p ∈ Icc N X, Λ p * Λ (p+d) * Λ (p+2*d) := by
  constructor
  · intro raw C hc N hN
    obtain ⟨X,H,hx,hh,large⟩ := raw (8*C+4096) (by positivity) N
    let P := fun d p : ℕ => p.Prime ∧ (p+d).Prime ∧ (p+2*d).Prime
    let T := fun d : ℕ => (((Icc N X).filter (P d)).card : ℝ)
    let W := fun d : ℕ => ∑ p ∈ Icc N X, Λ p * Λ (p+d) * Λ (p+2*d)
    let L := Real.log X
    change (8*C+4096) * (X : ℝ) * (H : ℝ)^2 < L^4 * ∑ d ∈ Icc 1 H, T d at large
    have x1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have le : H ≤ X := by
      by_contra! b
      have count : (∑ d ∈ Icc 1 H, T d) ≤ (H : ℝ)*X := by
        calc
          _ ≤ ∑ _d ∈ Icc 1 H, (X : ℝ) := by
            apply sum_le_sum
            intro d _
            have bound := card_le_card (filter_subset (P d) (Icc N X))
            rw [Nat.card_Icc] at bound
            exact Nat.cast_le.mpr (by omega)
          _ = _ := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have lx : L^4 ≤ 4096 * (H : ℝ) := by
        refine (uniform_log_error x1).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        have xh : (X : ℝ) ≤ H := by exact_mod_cast b.le
        exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have low : 4096 * (H : ℝ) * ((H : ℝ)*X) ≤ (8*C+4096) * X * (H : ℝ)^2 := by
        nlinarith only [show 0 ≤ C * (X : ℝ) * (H : ℝ)^2 by positivity]
      exact large.not_ge ((mul_le_mul lx count (by unfold T; positivity) (by positivity)).trans low)
    refine ⟨X,H,hx,hh,le,?_⟩
    have b : L^4 * (∑ d ∈ Icc 1 H, T d) ≤
        8*L*(∑ d ∈ Icc 1 H, W d) + (H : ℝ)*(4096 * X) := by
      have e := sum_le_sum (s := Icc 1 H) (fun d _ =>
        raw_upper (X := X) (N := N) (by omega) (by omega) d)
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul] at e
      exact e
    change C * (X : ℝ) * (H : ℝ)^2 < L * ∑ d ∈ Icc 1 H, W d
    linarith only [b,large,absorb_steps (X := X) hh]
  · intro weighted C hc N
    let K := max N 2
    have kn : N ≤ K := le_max_left _ _
    have k2 : 2 ≤ K := le_max_right _ _
    obtain ⟨X,H,hx,hh,le,large⟩ := weighted (27*C+1327104) (by positivity) K k2
    refine ⟨X,H,kn.trans hx,hh,?_⟩
    let P := fun d p : ℕ => p.Prime ∧ (p+d).Prime ∧ (p+2*d).Prime
    let T := fun d : ℕ => (((Icc N X).filter (P d)).card : ℝ)
    let W := fun d : ℕ => ∑ p ∈ Icc K X, Λ p * Λ (p+d) * Λ (p+2*d)
    let L := Real.log X
    have step (d : ℕ) (hd : d ∈ Icc 1 H) :
        L * W d ≤ 27*L^4 * T d + 1327104*X := by
      refine (weighted_upper (N := K) (by omega) (by omega : 2 ≤ X)
        ((mem_Icc.mp hd).2.trans le)).trans ?_
      refine add_le_add ?_ le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi
      obtain ⟨hk,hp⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨Icc_subset_Icc kn le_rfl hk,hp⟩
    have b := sum_le_sum step
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul] at b
    change (27*C+1327104) * (X : ℝ) * (H : ℝ)^2 < L * ∑ d ∈ Icc 1 H, W d at large
    change C * (X : ℝ) * (H : ℝ)^2 < L^4 * ∑ d ∈ Icc 1 H, T d
    linarith only [large,b,absorb_steps (X := X) hh]

/-- A coarse explicit first-moment estimate, with no distribution input. -/
lemma psi_upper {x : ℝ} (hx : 80^4 ≤ x) : Chebyshev.psi x ≤ 3*x/2 := by
  let u := Real.sqrt (Real.sqrt x)
  have h1 : 1 ≤ x := by linarith
  have xp : 0 < x := by linarith
  have up : 0 < u := by unfold u; positivity
  have u2 : u^2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
  have u4 : u^4 = x := by
    rw [show 4 = 2*2 by decide,pow_mul,u2,Real.sq_sqrt xp.le]
  have u80 : 80 ≤ u := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 80) up.le (by decide : 4 ≠ 0)).mp
    rwa [u4]
  have hlog : Real.log x ≤ 4*u := by
    have he : Real.log u = Real.log x/2/2 := by
      unfold u
      rw [Real.log_sqrt (by positivity), Real.log_sqrt xp.le]
    linarith [Real.log_le_sub_one_of_pos up]
  have err : 2 * Real.sqrt x * Real.log x ≤ x/10 := by
    calc
      _ ≤ 2 * Real.sqrt x * (4*u) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 8*u^3 := by rw [← u2]; ring
      _ ≤ x/10 := by linarith only [u4, mul_le_mul_of_nonneg_right u80 (pow_nonneg up.le 3)]
  have l4 : Real.log 4 ≤ 7/5 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  linarith only [Chebyshev.psi_sub_theta_le h1, err,
    Chebyshev.theta_le_log4_mul_x xp.le, mul_le_mul_of_nonneg_right l4 xp.le]

lemma linear_bound {X H N c : ℕ} (hn : 1 ≤ N) (hx : 80^4 ≤ X) (hh : 12*H ≤ X)
    (hc : c ≤ 2*H) :
    (∑ p ∈ Icc N X, Λ (p+c)) ≤ 7 * (X : ℝ) / 4 := by
  let D := X + 2*H
  have dx : (80 : ℝ)^4 ≤ D := by exact_mod_cast (show 80^4 ≤ D by unfold D; omega)
  have dh : 6 * (D : ℝ) ≤ 7 * X := by
    exact_mod_cast (show 6 * D ≤ 7 * X by unfold D; omega)
  calc
    _ ≤ ∑ z ∈ Icc 1 D, Λ z :=
      shifted_le hn (by unfold D; omega) (fun _ => vonMangoldt_nonneg)
    _ = Chebyshev.psi D := by
      rw [Chebyshev.psi, Nat.floor_natCast]
      have e : Icc 1 D = Ioc 0 D := by ext; simp only [mem_Icc,mem_Ioc]; omega
      rw [e]
    _ ≤ _ := by linarith only [dh, psi_upper dx]

/-- Pointwise identity summed over starts at one fixed positive shift.
We drop the nonnegative constant coming from the number of starts. -/
lemma cubic_step {X H N d : ℕ} (hn : 1 ≤ N) (hx : 80^4 ≤ X) (hh : 12*H ≤ X)
    (hd : d ≤ H) :
    (∑ p ∈ Icc N X, ((3*Λ p - 1) * (3*Λ (p+d) - 1) * (3*Λ (p+2*d) - 1))) +
      9 * (∑ p ∈ Icc N X, (Λ p * Λ (p+d) + Λ (p+d) * Λ (p+2*d) + Λ p * Λ (p+2*d))) ≤
    27 * (∑ p ∈ Icc N X, Λ p * Λ (p+d) * Λ (p+2*d)) + 63 * (X : ℝ) / 4 := by
  have lin : 3 * (∑ p ∈ Icc N X, (Λ p + Λ (p+d) + Λ (p+2*d))) ≤ 63 * (X : ℝ) / 4 := by
    have zero : (∑ p ∈ Icc N X, Λ p) ≤ 7 * (X : ℝ) / 4 :=
      linear_bound hn hx hh (c := 0) (by omega)
    rw [sum_add_distrib, sum_add_distrib]
    linarith only [zero, linear_bound hn hx hh (by omega : d ≤ 2*H),
      linear_bound hn hx hh (by omega : 2*d ≤ 2*H)]
  refine le_trans ?_ (add_le_add le_rfl lin)
  rw [mul_sum, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  linarith only

theorem main : H1 → H2 → OMA.R_Erdos141_erdos_141_variants_infinite_three_R3.H1 := by
  intro pairs centered
  apply weighted_iff.mpr
  intro C hc N hn
  obtain ⟨M, hm⟩ := pairs N
  obtain ⟨X,H,hx,hh,le,wide,narrow,third⟩ :=
    centered N (M+N+80^4) (27*C) (by positivity)
  have hpos : 0 < H := by omega
  have large : 80^4 ≤ X := by omega
  refine ⟨X,H,by omega,hpos,by omega,?_⟩
  have second := hm X H (by omega) (by omega) le wide
  have all := sum_le_sum (s := Icc 1 H) (fun d hd =>
    cubic_step (by omega : 1 ≤ N) large le (show d ≤ H from (mem_Icc.mp hd).2))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at all
  let B := ∑ d ∈ Icc 1 H, ∑ p ∈ Icc N X, Λ p * Λ (p+d) * Λ (p+2*d)
  have mass : (X : ℝ) * H ≤ 27 * B := by
    unfold B
    linarith only [all,second,third,show 0 ≤ (X : ℝ) * H by positivity]
  have pos : 0 < (X : ℝ) * H := by
    have : 0 < X := by omega
    positivity
  have lp : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  change C * X * (H : ℝ)^2 < Real.log X * B
  linarith only [mul_lt_mul_of_pos_right narrow pos, mul_le_mul_of_nonneg_left mass lp]

end OMA.R_Erdos141_erdos_141_variants_infinite_three_R3_H1_R2
