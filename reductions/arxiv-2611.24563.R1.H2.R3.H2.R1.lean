import OMAReductions.R_arxiv_2611_24563_R1_H2_R3

-- Reduction arxiv-2611.24563.R1.H2.R3.H2.R1 of step arxiv-2611.24563.R1.H2.R3.H2
-- Gamma-coordinate reduction of H2:
--   1. Rewrites U_p as g_{p,k} / alpha_{k,p} with the clean lowering recurrence
--      2*(k - 2*p)*g_{p,k} + (p + 1)*g_{p+1,k} = (X + k - 1)*taylor 1 (g_{p,k-1}),
--      where alpha_{k,p+1}/alpha_{k,p} = (4t - 6)/t with t = k + 1 - k/2 - p,
--      eliminating U, W, c, L, schurCoefficient, and same_row.
--   2. Closes all boundary cases r + p >= k unconditionally.
--   3. Expresses g_{0,k}, g_{1,k}, g_{2,k} via phi(w) = log(-log(1-w)/w),
--      q_1(w) = (2-w)*q(w) - 2, and f_2 = q_1^2/2 - Q_2 >= 0, absorbs the p = 0
--      ratio R = 1 + 3/(t*(2*t-5)) into the -alpha_1*A_1 shift for all k >= 4,
--      and closes the p = 0, r = 0 case unconditionally for all k >= 4 via the
--      integral representation k * phi_k = integral_0^1 prod_{j=1}^k (1 - t/j) dt.
--   4. Splits the remaining cases into:
--        H1: p = 0, 1 <= r <= k - 2 in pure 1D rational (phi, q_1) coordinates.
--        H2: 1 <= p <= k/2, r + p < k, r + 2 <= k in gamma polynomial coordinates.

namespace OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1

open Polynomial
open scoped BigOperators

/-- Pure 1D rational quadratic-form inequality for the p = 0, r >= 1 slice.
Uses only phi(w) = log(-log(1-w)/w) and q_1(n) = (n-1)/(n(n+1)) (n >= 2),
with Q_2 bounded above by q_1^2 / 2. -/
def H1 : Prop :=
  ∀ (φ : ℕ → ℚ),
    φ 0 = 0 →
    (∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ)) →
    let q₁ : ℕ → ℚ := fun n => if 2 ≤ n then ((n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) + 1)) else 0
    let pφ : ℕ → ℕ → ℚ := Nat.rec (fun n => if n = 0 then 1 else 0)
      (fun _ prev n => ∑ j ∈ Finset.range (n + 1), prev j * φ (n - j))
    let b : ℕ → ℕ → ℚ := fun r k =>
      ∑ j ∈ Finset.range (k + 1), q₁ j * pφ r (k - j)
    let c : ℕ → ℕ → ℚ := fun r k =>
      ∑ i ∈ Finset.range (k + 1), q₁ i * ∑ j ∈ Finset.range (k - i + 1), q₁ j * pφ r (k - i - j)
    ∀ k r : ℕ, 4 ≤ k → 1 ≤ r → r + 2 ≤ k →
      let A := pφ r k
      let B := pφ (r + 1) k
      let E := pφ (r + 2) k
      let A1 := ((k : ℚ) + 1) * b r k + (r : ℚ) * b (r - 1) k
      let B1 := ((k : ℚ) + 1) * b (r + 1) k + ((r : ℚ) + 1) * b r k
      let A2 := (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * c r k +
        (r : ℚ) * ((k : ℚ) + 3 / 2) * c (r - 1) k +
        ((r : ℚ) * ((r : ℚ) - 1) / 2) * c (r - 2) k
      0 ≤ B ^ 2 - A * E ∧
      0 ≤ A1 ^ 2 - A * A2 ∧
      (A1 * B - A * B1) ^ 2 ≤ (B ^ 2 - A * E) * (A1 ^ 2 - A * A2)

/-- Interior 2x2 PSD inequality in pure gamma polynomial coordinates g_{p,k},
for 1 <= p <= k/2, r + p < k, and r + 2 <= k, with exact ratio R = 1 + 3/(t*(2*t-5)). -/
def H2 : Prop :=
  ∀ (g : ℕ → ℕ → Polynomial ℚ),
    g 0 0 = 1 →
    (∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (g 0 (n + 1)) =
      (X + 1) * g 0 (n + 1) + (X + C ((n : ℚ) + 1)) * taylor 1 (g 0 n)) →
    (∀ n p : ℕ, 2 * (p + 1) ≤ n + 1 →
      C (2 * ((n : ℚ) + 1 - 2 * (p : ℚ))) * g p (n + 1) +
        C ((p : ℚ) + 1) * g (p + 1) (n + 1) =
      (X + C (n : ℚ)) * taylor 1 (g p n)) →
    ∀ k p r : ℕ, 4 ≤ k → 1 ≤ p → p ≤ k / 2 → r + p < k → r + 2 ≤ k →
      let M := fun q s : ℕ => if q ≤ k / 2 then (s.factorial : ℚ) * (g q k).coeff s else 0
      let t := ((k + 1 - k / 2 - p : ℕ) : ℚ)
      let R := if p + 2 ≤ k / 2 then 1 + 3 / (t * (2 * t - 5)) else 0
      let d1 := M p (r + 1) ^ 2 - M p r * M p (r + 2)
      let d2 := M (p + 1) r ^ 2 - R * M p r * M (p + 2) r
      let off := M (p + 1) r * M p (r + 1) - M p r * M (p + 1) (r + 1)
      0 < M p r ∧ 0 ≤ M (p + 2) r ∧ 0 ≤ d1 ∧ 0 ≤ d2 ∧ off ^ 2 ≤ d1 * d2

section Helpers

/-! ### Part 1: Algebraic reduction from U_p to gamma coordinates g_{p,k} -/

private lemma taylor_one_coeff_eq (A : Polynomial ℚ) (s : ℕ) :
    (taylor 1 A).coeff s = ∑ i ∈ Finset.range (A.natDegree + 1), A.coeff i * (i.choose s : ℚ) := by
  have h1 : (taylor 1 A).coeff s = (hasseDeriv s A).eval 1 := taylor_coeff 1 A s
  conv_lhs => rw [h1, Polynomial.as_sum_range A, map_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl; intro i _
  rw [hasseDeriv_monomial, eval_monomial, one_pow, mul_one]; ring

private lemma taylor_one_coeff_top (A : Polynomial ℚ) :
    (taylor 1 A).coeff A.natDegree = A.coeff A.natDegree := by
  rw [Polynomial.coeff_taylor_natDegree, Polynomial.leadingCoeff]

private lemma taylor_one_coeff_pred (A : Polynomial ℚ) (hpos : 1 ≤ A.natDegree) :
    (taylor 1 A).coeff (A.natDegree - 1) =
      A.coeff (A.natDegree - 1) + (A.natDegree : ℚ) * A.coeff A.natDegree := by
  set d := A.natDegree
  rw [taylor_one_coeff_eq A (d - 1)]
  have hsub : (∑ i ∈ Finset.range (d + 1), A.coeff i * (i.choose (d - 1) : ℚ)) =
      ∑ i ∈ ({d - 1, d} : Finset ℕ), A.coeff i * (i.choose (d - 1) : ℚ) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]; omega
    · intro x hx hx'
      rw [Finset.mem_range] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
      have hlt : x < d - 1 := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hsub, Finset.sum_pair (by omega : d - 1 ≠ d)]
  have hch : d.choose (d - 1) = d := by
    cases hd : d with
    | zero => omega
    | succ m => simpa [Nat.succ_sub_one] using Nat.choose_succ_self_right m
  simp [hch]; ring

private lemma base_unique (n : ℕ) (A : Polynomial ℚ)
    (he : (X + C ((n : ℚ) + 2)) * taylor 1 A - (X + 1) * A = 0) : A = 0 := by
  by_contra hne
  have hlc : A.coeff A.natDegree ≠ 0 := by
    rw [← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr hne
  have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff A.natDegree) he
  simp only [coeff_zero, coeff_sub] at hcoeff
  have ht_top : (taylor 1 A).coeff A.natDegree = A.coeff A.natDegree := taylor_one_coeff_top A
  cases hd : A.natDegree with
  | zero =>
    have hA0 : A = C (A.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero (by omega)
    rw [hA0, taylor_C] at he
    have h0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) he
    simp [coeff_mul, coeff_X_zero] at h0
    have hpos : (n : ℚ) + 1 ≠ 0 := by positivity
    rw [hd] at hlc
    have hmul : ((n : ℚ) + 1) * A.coeff 0 = 0 := by linarith
    exact hlc ((mul_eq_zero.mp hmul).resolve_left hpos)
  | succ m =>
    have ht_pred : (taylor 1 A).coeff m = A.coeff m + ((m + 1 : ℕ) : ℚ) * A.coeff (m + 1) := by
      have h := taylor_one_coeff_pred A (by omega)
      rw [hd] at h; exact h
    have h1 : ((X + C ((n : ℚ) + 2)) * taylor 1 A).coeff (m + 1) =
        (taylor 1 A).coeff m + ((n : ℚ) + 2) * (taylor 1 A).coeff (m + 1) := by
      simp [add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
    have h2 : ((X + 1) * A).coeff (m + 1) = A.coeff m + A.coeff (m + 1) := by
      simp [add_mul, coeff_add, coeff_X_mul]
    rw [hd] at hcoeff hlc ht_top
    rw [h1, h2, ht_pred, ht_top] at hcoeff
    have hpos : (n : ℚ) + (m : ℚ) + 2 ≠ 0 := by positivity
    have hmul : ((n : ℚ) + (m : ℚ) + 2) * A.coeff (m + 1) = 0 := by push_cast at hcoeff; linarith
    exact hlc ((mul_eq_zero.mp hmul).resolve_left hpos)

private lemma base_unique_step (n : ℕ) (A A' B : Polynomial ℚ)
    (hA : (X + C ((n : ℚ) + 2)) * taylor 1 A = (X + 1) * A + B)
    (hA' : (X + C ((n : ℚ) + 2)) * taylor 1 A' = (X + 1) * A' + B) : A = A' := by
  apply sub_eq_zero.mp
  apply base_unique n (A - A')
  rw [map_sub (taylor (1 : ℚ))]
  linear_combination hA - hA'

private lemma alpha_eq_simple (k p : ℕ) (hp : p ≤ k / 2) :
    let L := fun i : ℕ => (i : ℚ) * ((k : ℚ) + 1 - (i : ℚ))
    let alpha := ((k.factorial : ℚ) / ((k - 2 * p).factorial : ℚ)) /
      (∏ i ∈ Finset.range p, (L (k / 2) - L i))
    alpha = ∏ i ∈ Finset.range p,
      ((4 * ((k + 1 - k / 2 - i : ℕ) : ℚ) - 6) / ((k + 1 - k / 2 - i : ℕ) : ℚ)) := by
  intro L alpha
  induction p with
  | zero => simp [alpha, Nat.factorial_ne_zero]
  | succ p ih =>
    have hprev := ih (by omega)
    rw [Finset.prod_range_succ, ← hprev]
    dsimp only [alpha]
    rw [Finset.prod_range_succ]
    set m := k / 2
    set t : ℕ := k + 1 - m - p
    have hm_le : 2 * m ≤ k := Nat.mul_div_le k 2
    have hkm : k ≤ 2 * m + 1 := by omega
    have hfact : (k - 2 * p).factorial =
        (k - 2 * p) * (k - 2 * p - 1) * (k - 2 * (p + 1)).factorial := by
      have h1 : k - 2 * p = (k - 2 * p - 1) + 1 := by omega
      have h2 : k - 2 * p - 1 = (k - 2 * (p + 1)) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
      rw [← h2, ← h1]; ring
    have hfact_q : ((k - 2 * p).factorial : ℚ) =
        ((k - 2 * p : ℕ) : ℚ) * ((k - 2 * p - 1 : ℕ) : ℚ) * ((k - 2 * (p + 1)).factorial : ℚ) := by
      exact_mod_cast hfact
    have hLdiff : L m - L p = ((m - p : ℕ) : ℚ) * (t : ℚ) := by
      dsimp only [L]
      have hmp : ((m - p : ℕ) : ℚ) = (m : ℚ) - (p : ℚ) := by exact_mod_cast Int.ofNat_sub (by omega : p ≤ m)
      have htq : (t : ℚ) = (k : ℚ) + 1 - (m : ℚ) - (p : ℚ) := by
        dsimp only [t]; exact_mod_cast Int.ofNat_sub (by omega : p ≤ k + 1 - m)
          |>.trans (by congr 1; exact_mod_cast Int.ofNat_sub (by omega : m ≤ k + 1))
      rw [hmp, htq]; ring
    have ht_pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast (show 0 < t by omega)
    have hmp_pos : (0 : ℚ) < ((m - p : ℕ) : ℚ) := by exact_mod_cast (show 0 < m - p by omega)
    have hf1 : (0 : ℚ) < ((k - 2 * p).factorial : ℚ) := by positivity
    have hf2 : (0 : ℚ) < ((k - 2 * (p + 1)).factorial : ℚ) := by positivity
    have hprod_pos : 0 < ∏ i ∈ Finset.range p, (L m - L i) := by
      apply Finset.prod_pos; intro i hi; rw [Finset.mem_range] at hi
      dsimp only [L]
      have h1 : (i : ℚ) < (m : ℚ) := by exact_mod_cast (show i < m by omega)
      have h2 : (m : ℚ) + (i : ℚ) < (k : ℚ) + 1 := by exact_mod_cast (show m + i < k + 1 by omega)
      nlinarith
    have hrat' : ((k - 2 * p : ℕ) : ℚ) * ((k - 2 * p - 1 : ℕ) : ℚ) =
        ((m - p : ℕ) : ℚ) * (4 * (t : ℚ) - 6) := by
      rcases (show k = 2 * m ∨ k = 2 * m + 1 by omega) with hk | hk
      · have h1 : ((k - 2 * p : ℕ) : ℚ) = 2 * ((m - p : ℕ) : ℚ) := by
          exact_mod_cast (show k - 2 * p = 2 * (m - p) by omega)
        have h2 : ((k - 2 * p - 1 : ℕ) : ℚ) = 2 * (t : ℚ) - 3 := by
          have heq : k - 2 * p - 1 = 2 * t - 3 := by omega
          have h3le : 3 ≤ 2 * t := by omega
          rw [heq]; push_cast [h3le]; ring
        rw [h1, h2]; ring
      · have h1 : ((k - 2 * p : ℕ) : ℚ) = 2 * (t : ℚ) - 3 := by
          have heq : k - 2 * p = 2 * t - 3 := by omega
          have h3le : 3 ≤ 2 * t := by omega
          rw [heq]; push_cast [h3le]; ring
        have h2 : ((k - 2 * p - 1 : ℕ) : ℚ) = 2 * ((m - p : ℕ) : ℚ) := by
          exact_mod_cast (show k - 2 * p - 1 = 2 * (m - p) by omega)
        rw [h1, h2]; ring
    have hne1 : ((k - 2 * p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show k - 2 * p ≠ 0 by omega)
    have hne2 : ((k - 2 * p - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show k - 2 * p - 1 ≠ 0 by omega)
    rw [hfact_q, hLdiff]
    field_simp [hf2.ne', hprod_pos.ne', ht_pos.ne', hmp_pos.ne', hne1, hne2]
    linear_combination hrat'

private lemma alpha_ratio_eq (k p : ℕ) (hp : p + 2 ≤ k / 2) :
    let α := fun q : ℕ => ∏ i ∈ Finset.range q,
      ((4 * ((k + 1 - k / 2 - i : ℕ) : ℚ) - 6) / ((k + 1 - k / 2 - i : ℕ) : ℚ))
    let t := ((k + 1 - k / 2 - p : ℕ) : ℚ)
    α (p + 1) ^ 2 / (α p * α (p + 2)) = 1 + 3 / (t * (2 * t - 5)) := by
  intro α t
  have h1 : α (p + 1) = α p * ((4 * t - 6) / t) := Finset.prod_range_succ _ p
  have ht1_nat : k + 1 - k / 2 - (p + 1) = (k + 1 - k / 2 - p) - 1 := by omega
  have ht_ge3 : 3 ≤ k + 1 - k / 2 - p := by omega
  have ht1 : ((k + 1 - k / 2 - (p + 1) : ℕ) : ℚ) = t - 1 := by
    rw [ht1_nat]; dsimp only [t]; exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ k + 1 - k / 2 - p)
  have h2 : α (p + 2) = α (p + 1) * ((4 * (t - 1) - 6) / (t - 1)) := by
    have hstep := Finset.prod_range_succ (fun i =>
      (4 * ((k + 1 - k / 2 - i : ℕ) : ℚ) - 6) / ((k + 1 - k / 2 - i : ℕ) : ℚ)) (p + 1)
    change α (p + 2) = α (p + 1) * ((4 * ((k + 1 - k / 2 - (p + 1) : ℕ) : ℚ) - 6) / ((k + 1 - k / 2 - (p + 1) : ℕ) : ℚ)) at hstep
    rw [hstep, ht1]
  have hαp_pos : 0 < α p := by
    apply Finset.prod_pos; intro i hi; rw [Finset.mem_range] at hi
    have hti : (3 : ℚ) ≤ ((k + 1 - k / 2 - i : ℕ) : ℚ) := by exact_mod_cast (show 3 ≤ k + 1 - k / 2 - i by omega)
    exact div_pos (by linarith) (by linarith)
  have ht3 : (3 : ℚ) ≤ t := by dsimp only [t]; exact_mod_cast ht_ge3
  rw [h2, h1]
  have h1' : (t : ℚ) ≠ 0 := by linarith
  have h2' : t - 1 ≠ 0 := by linarith
  have h3' : 4 * t - 6 ≠ 0 := by linarith
  have h4' : 4 * (t - 1) - 6 ≠ 0 := by linarith
  have h5' : 2 * t - 5 ≠ 0 := by linarith
  have h5'' : -5 + t * 2 ≠ 0 := by linarith
  have h4t : 4 * (t - 1) - 6 = 2 * (2 * t - 5) := by ring
  rw [h4t]
  have h_cancel : (α p * ((4 * t - 6) / t)) ^ 2 /
      (α p * (α p * ((4 * t - 6) / t) * (2 * (2 * t - 5) / (t - 1)))) =
      (4 * t - 6) / t * ((t - 1) / (2 * (2 * t - 5))) := by
    field_simp [hαp_pos.ne', h1', h2', h3', h5']
  have hlhs : (4 * t - 6) / t * ((t - 1) / (2 * (2 * t - 5))) =
      ((4 * t - 6) * (t - 1)) / (2 * t * (2 * t - 5)) := by
    field_simp [h1', h5']
  rw [h_cancel, hlhs, show (1 : ℚ) + 3 / (t * (2 * t - 5)) = (t * (2 * t - 5) + 3) / (t * (2 * t - 5)) by
    rw [one_add_div (mul_ne_zero h1' h5')]]
  rw [div_eq_div_iff (by positivity : (2 * t * (2 * t - 5) : ℚ) ≠ 0) (mul_ne_zero h1' h5')]
  ring

private lemma gdiff_eq (k p j : ℕ) (hp : p ≤ k / 2) (hj : j ≤ k / 2) :
    let L := fun i : ℕ => (i : ℚ) * ((k : ℚ) + 1 - (i : ℚ))
    let c := fun a : ℕ => ((((k + 1).choose a : ℕ) : ℚ) * ((k : ℚ) + 1 - 2 * (a : ℚ))) / ((k : ℚ) + 1)
    let W := fun a q : ℕ => ∏ i ∈ Finset.range q,
      if i < k / 2 then max 0 ((L a - L i) / (L (k / 2) - L i)) else 0
    let D := ∏ i ∈ Finset.range p, (L (k / 2) - L i)
    let alpha := ((k.factorial : ℚ) / ((k - 2 * p).factorial : ℚ)) / D
    let gd : ℚ := (if p ≤ j ∧ j ≤ k - p then (((k - 2 * p).choose (j - p) : ℕ) : ℚ) else 0) -
      (if p + 1 ≤ j ∧ j ≤ k - p then (((k - 2 * p).choose (j - p - 1) : ℕ) : ℚ) else 0)
    c j * W j p = alpha * gd := by
  intro L c W D alpha gd
  have hinc : ∀ i b : ℕ, i < b → b ≤ k / 2 → L i < L b := by
    intro i b hi hb
    have h1 : (i : ℚ) < (b : ℚ) := by exact_mod_cast hi
    have h2 : (b : ℚ) + (i : ℚ) < (k : ℚ) + 1 := by exact_mod_cast (show b + i < k + 1 by omega)
    dsimp only [L]; nlinarith
  by_cases hjp : j < p
  · have hW0 : W j p = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hjp)
      rw [if_pos (by omega : j < k / 2)]; simp
    have hgd0 : gd = 0 := by
      dsimp only [gd]
      rw [if_neg (by omega), if_neg (by omega)]; ring
    rw [hW0, hgd0]; ring
  · have hpj : p ≤ j := by omega
    have hW_eq : W j p = (∏ i ∈ Finset.range p, (L j - L i)) / D := by
      dsimp only [W, D]; rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl; intro i hi; rw [Finset.mem_range] at hi
      rw [if_pos (by omega : i < k / 2)]
      have hpos1 : 0 ≤ L j - L i := sub_nonneg.mpr (by
        by_cases h : i < j
        · exact (hinc i j h hj).le
        · have : i = j := by omega
          rw [this])
      have hpos2 : 0 < L (k / 2) - L i := sub_pos.mpr (hinc i (k / 2) (by omega) le_rfl)
      exact max_eq_right (div_nonneg hpos1 hpos2.le)
    have hLprod : ∏ i ∈ Finset.range p, (L j - L i) =
        ∏ i ∈ Finset.range p, (((j - i : ℕ) : ℚ) * ((k + 1 - j - i : ℕ) : ℚ)) := by
      apply Finset.prod_congr rfl; intro i hi; rw [Finset.mem_range] at hi
      dsimp only [L]
      have h1 : ((j - i : ℕ) : ℚ) = (j : ℚ) - (i : ℚ) := by exact_mod_cast Int.ofNat_sub (by omega : i ≤ j)
      have h2 : ((k + 1 - j - i : ℕ) : ℚ) = (k : ℚ) + 1 - (j : ℚ) - (i : ℚ) := by
        exact_mod_cast (Int.ofNat_sub (by omega : i ≤ k + 1 - j)).trans
          (by congr 1; exact_mod_cast Int.ofNat_sub (by omega : j ≤ k + 1))
      rw [h1, h2]; ring
    have hprod_nat : (∏ i ∈ Finset.range p, ((j - i) * (k + 1 - j - i))) *
        (j - p).factorial * (k + 1 - j - p).factorial =
        j.factorial * (k + 1 - j).factorial := by
      have hf : ∀ a b : ℕ, b ≤ a → (∏ i ∈ Finset.range b, (a - i)) * (a - b).factorial = a.factorial := by
        intro a b hb
        induction b with
        | zero => simp
        | succ b ih =>
          rw [Finset.prod_range_succ, mul_assoc]
          have hstep : (a - b) * (a - (b + 1)).factorial = (a - b).factorial := by
            have heq : a - b = (a - (b + 1)) + 1 := by omega
            rw [heq, Nat.factorial_succ]
          rw [hstep, ih (by omega)]
      rw [Finset.prod_mul_distrib]
      have h1 := hf j p hpj
      have h2 := hf (k + 1 - j) p (by omega)
      linarith [show (∏ i ∈ Finset.range p, (j - i)) * (∏ i ∈ Finset.range p, (k + 1 - j - i)) *
          (j - p).factorial * (k + 1 - j - p).factorial =
          ((∏ i ∈ Finset.range p, (j - i)) * (j - p).factorial) *
          ((∏ i ∈ Finset.range p, (k + 1 - j - i)) * (k + 1 - j - p).factorial) by ring,
        congrArg₂ (· * ·) h1 h2]
    have hD_pos : 0 < D := by
      apply Finset.prod_pos; intro i hi; rw [Finset.mem_range] at hi
      exact sub_pos.mpr (hinc i (k / 2) (by omega) le_rfl)
    rw [hW_eq, hLprod]; dsimp only [alpha]
    rw [show c j * ((∏ i ∈ Finset.range p, (((j - i : ℕ) : ℚ) * ((k + 1 - j - i : ℕ) : ℚ))) / D) =
        (c j * ∏ i ∈ Finset.range p, (((j - i : ℕ) : ℚ) * ((k + 1 - j - i : ℕ) : ℚ))) / D by ring,
      show (k.factorial : ℚ) / ((k - 2 * p).factorial : ℚ) / D * gd =
        ((k.factorial : ℚ) / ((k - 2 * p).factorial : ℚ) * gd) / D by ring]
    congr 1
    have hgd_val : gd = (((k - 2 * p).factorial : ℚ) * ((k : ℚ) + 1 - 2 * (j : ℚ))) /
        (((j - p).factorial : ℚ) * ((k + 1 - j - p).factorial : ℚ)) := by
      dsimp only [gd]
      have hle_kp : j ≤ k - p := by omega
      rw [if_pos ⟨hpj, hle_kp⟩]
      by_cases hp1j : p + 1 ≤ j
      · rw [if_pos ⟨hp1j, hle_kp⟩]
        have hc1 : (((k - 2 * p).choose (j - p) : ℕ) : ℚ) =
            ((k - 2 * p).factorial : ℚ) / (((j - p).factorial : ℚ) * ((k - p - j).factorial : ℚ)) := by
          have := Nat.choose_mul_factorial_mul_factorial (show j - p ≤ k - 2 * p by omega)
          have hsub : k - 2 * p - (j - p) = k - p - j := by omega
          rw [hsub] at this
          field_simp; exact_mod_cast this
        have hc2 : (((k - 2 * p).choose (j - p - 1) : ℕ) : ℚ) =
            ((k - 2 * p).factorial : ℚ) / (((j - p - 1).factorial : ℚ) * ((k + 1 - j - p).factorial : ℚ)) := by
          have := Nat.choose_mul_factorial_mul_factorial (show j - p - 1 ≤ k - 2 * p by omega)
          have hsub : k - 2 * p - (j - p - 1) = k + 1 - j - p := by omega
          rw [hsub] at this
          field_simp; exact_mod_cast this
        have hfj : ((j - p).factorial : ℚ) = ((j - p : ℕ) : ℚ) * ((j - p - 1).factorial : ℚ) := by
          have : j - p = (j - p - 1) + 1 := by omega
          exact_mod_cast (by conv_lhs => rw [this, Nat.factorial_succ]; rw [← this] :
            (j - p).factorial = (j - p) * (j - p - 1).factorial)
        have hfk : ((k + 1 - j - p).factorial : ℚ) = ((k + 1 - j - p : ℕ) : ℚ) * ((k - p - j).factorial : ℚ) := by
          have : k + 1 - j - p = (k - p - j) + 1 := by omega
          exact_mod_cast (by conv_lhs => rw [this, Nat.factorial_succ]; rw [← this] :
            (k + 1 - j - p).factorial = (k + 1 - j - p) * (k - p - j).factorial)
        have hjq : ((j - p : ℕ) : ℚ) = (j : ℚ) - (p : ℚ) := by exact_mod_cast Int.ofNat_sub hpj
        have hkq : ((k + 1 - j - p : ℕ) : ℚ) = (k : ℚ) + 1 - (j : ℚ) - (p : ℚ) := by
          exact_mod_cast (Int.ofNat_sub (by omega : p ≤ k + 1 - j)).trans
            (by congr 1; exact_mod_cast Int.ofNat_sub (by omega : j ≤ k + 1))
        rw [hc1, hc2, hfj, hfk, hjq, hkq]
        have hd1 : (j : ℚ) - (p : ℚ) ≠ 0 := by
          have : (p : ℚ) < (j : ℚ) := by exact_mod_cast (show p < j by omega)
          linarith
        have hd2 : (k : ℚ) + 1 - (j : ℚ) - (p : ℚ) ≠ 0 := by
          have : (j : ℚ) + (p : ℚ) < (k : ℚ) + 1 := by exact_mod_cast (show j + p < k + 1 by omega)
          linarith
        field_simp; ring
      · have heq : j = p := by omega
        rw [if_neg (by omega)]; simp only [sub_zero, heq, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
          Nat.factorial_zero, one_mul]
        have hfk : ((k + 1 - p - p).factorial : ℚ) = ((k + 1 - 2 * p : ℕ) : ℚ) * ((k - 2 * p).factorial : ℚ) := by
          have h1 : k + 1 - p - p = (k - 2 * p) + 1 := by omega
          have h2 : (k - 2 * p) + 1 = k + 1 - 2 * p := by omega
          exact_mod_cast (by rw [h1, Nat.factorial_succ, h2] :
            (k + 1 - p - p).factorial = (k + 1 - 2 * p) * (k - 2 * p).factorial)
        have hkq : ((k + 1 - 2 * p : ℕ) : ℚ) = (k : ℚ) + 1 - 2 * (p : ℚ) := by
          exact_mod_cast Int.ofNat_sub (by omega : 2 * p ≤ k + 1)
        have hpos_d : (k : ℚ) + 1 - 2 * (p : ℚ) ≠ 0 := by
          have : (2 * p : ℕ) < k + 1 := by omega
          have : 2 * (p : ℚ) < (k : ℚ) + 1 := by exact_mod_cast this
          linarith
        rw [hfk, hkq]; field_simp [hpos_d]
    have hch : (((k + 1).choose j : ℕ) : ℚ) =
        ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) / ((j.factorial : ℚ) * ((k + 1 - j).factorial : ℚ)) := by
      have := Nat.choose_mul_factorial_mul_factorial (show j ≤ k + 1 by omega)
      have hf : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      rw [hf] at this
      field_simp; exact_mod_cast this
    have hprod_q : (∏ i ∈ Finset.range p, (((j - i : ℕ) : ℚ) * ((k + 1 - j - i : ℕ) : ℚ))) *
        ((j - p).factorial : ℚ) * ((k + 1 - j - p).factorial : ℚ) =
        (j.factorial : ℚ) * ((k + 1 - j).factorial : ℚ) := by exact_mod_cast hprod_nat
    rw [hgd_val]; dsimp only [c]; rw [hch]
    have h1 : (0 : ℚ) < ((k - 2 * p).factorial : ℚ) := by positivity
    have h2 : (0 : ℚ) < ((j - p).factorial : ℚ) := by positivity
    have h3 : (0 : ℚ) < ((k + 1 - j - p).factorial : ℚ) := by positivity
    have h4 : (0 : ℚ) < (j.factorial : ℚ) := by positivity
    have h5 : (0 : ℚ) < ((k + 1 - j).factorial : ℚ) := by positivity
    have h6 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    push_cast at hch ⊢
    field_simp
    linear_combination ((k : ℚ) + 1 - 2 * (j : ℚ)) * hprod_q

private lemma gamma_lower_diff (n p j : ℕ) (hpn : 2 * p ≤ n + 1) (hjn : 2 * (j + 1) ≤ n + 1) :
    let gd := fun k q i : ℕ =>
      (if q ≤ i ∧ i ≤ k - q then (((k - 2 * q).choose (i - q) : ℕ) : ℚ) else 0) -
      (if q + 1 ≤ i ∧ i ≤ k - q then (((k - 2 * q).choose (i - q - 1) : ℕ) : ℚ) else 0)
    ((n : ℚ) + 2 - (j : ℚ)) * gd (n + 1) p j + ((j : ℚ) + 1) * gd (n + 1) p (j + 1) =
      2 * ((n : ℚ) + 1 - 2 * (p : ℚ)) * gd n p j +
        (if 1 ≤ p then (p : ℚ) * gd n (p - 1) j else 0) := by
  intro gd
  have hgd_ch : ∀ k q i : ℕ, 2 * q ≤ k → q ≤ i → i ≤ k - q →
      gd k q i = (((k - 2 * q).choose (i - q) : ℕ) : ℚ) -
        (if q + 1 ≤ i then (((k - 2 * q).choose (i - q - 1) : ℕ) : ℚ) else 0) := by
    intro k q i hqk hqi hik
    dsimp only [gd]; rw [if_pos ⟨hqi, hik⟩]
    by_cases h : q + 1 ≤ i
    · rw [if_pos ⟨h, hik⟩, if_pos h]
    · rw [if_neg (by omega), if_neg h]
  have hgd_zero : ∀ k q i : ℕ, i < q → gd k q i = 0 := by
    intro k q i h; dsimp only [gd]; rw [if_neg (by omega), if_neg (by omega)]; ring
  -- Directly verify the identity for the 3 cases j + 1 < p, j + 1 = p, p ≤ j!
  by_cases h1 : j + 1 < p
  · rw [hgd_zero (n + 1) p j (by omega), hgd_zero (n + 1) p (j + 1) h1,
      hgd_zero n p j (by omega), if_pos (by omega : 1 ≤ p), hgd_zero n (p - 1) j (by omega)]
    ring
  · by_cases h2 : j + 1 = p
    · subst h2
      have hp1 : 1 ≤ j + 1 := by omega
      rw [hgd_zero (n + 1) (j + 1) j (by omega), hgd_zero n (j + 1) j (by omega),
        if_pos hp1, hgd_ch (n + 1) (j + 1) (j + 1) hpn le_rfl (by omega),
        Nat.add_sub_cancel, hgd_ch n j j (by omega) le_rfl (by omega)]
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
        show ¬ (j + 1 + 1 ≤ j + 1) by omega, show ¬ (j + 1 ≤ j) by omega,
        ↓reduceIte, sub_zero]
      push_cast; ring
    · have hpj : p ≤ j := by omega
      -- Now 2*p ≤ 2*j < n + 1, so 2*p ≤ n!
      have h2pn : 2 * p ≤ n := by omega
      set M : ℕ := n - 2 * p
      set a : ℕ := j - p
      have hMq : (M : ℚ) = (n : ℚ) - 2 * (p : ℚ) := by exact_mod_cast Int.ofNat_sub h2pn
      have haq : (a : ℚ) = (j : ℚ) - (p : ℚ) := by exact_mod_cast Int.ofNat_sub hpj
      have hgd1 : gd (n + 1) p j = ((M + 1).choose a : ℚ) -
          (if 1 ≤ a then ((M + 1).choose (a - 1) : ℚ) else 0) := by
        rw [hgd_ch (n + 1) p j hpn hpj (by omega)]
        rw [show n + 1 - 2 * p = M + 1 by omega]
        by_cases ha : 1 ≤ a
        · rw [if_pos (by omega), if_pos ha, show j - p - 1 = a - 1 by omega]
        · rw [if_neg (by omega), if_neg ha]
      have hgd2 : gd (n + 1) p (j + 1) = ((M + 1).choose (a + 1) : ℚ) - ((M + 1).choose a : ℚ) := by
        rw [hgd_ch (n + 1) p (j + 1) hpn (by omega) (by omega)]
        rw [show n + 1 - 2 * p = M + 1 by omega, show j + 1 - p = a + 1 by omega,
          if_pos (by omega), show a + 1 - 1 = a by omega]
      have hgd3 : gd n p j = (M.choose a : ℚ) -
          (if 1 ≤ a then (M.choose (a - 1) : ℚ) else 0) := by
        rw [hgd_ch n p j h2pn hpj (by omega)]
        by_cases ha : 1 ≤ a
        · rw [if_pos (by omega), if_pos ha, show j - p - 1 = a - 1 by omega]
        · rw [if_neg (by omega), if_neg ha]
      -- Simplify binomial identities using a*C(M, a) = (M+1-a)*C(M, a-1) and C(M+1, s) = C(M, s) + C(M, s-1)
      have habs : ∀ m s : ℕ, 1 ≤ s → (s : ℚ) * (m.choose s : ℚ) = ((m : ℚ) + 1 - (s : ℚ)) * (m.choose (s - 1) : ℚ) := by
        intro m s hs
        by_cases hsm : s ≤ m
        · have h := Nat.choose_succ_right_eq m (s - 1)
          rw [show s - 1 + 1 = s by omega] at h
          have hq : (m.choose s : ℚ) * (s : ℚ) = (m.choose (s - 1) : ℚ) * ((m - (s - 1) : ℕ) : ℚ) := by exact_mod_cast h
          have hsub : ((m - (s - 1) : ℕ) : ℚ) = (m : ℚ) + 1 - (s : ℚ) := by
            have : m - (s - 1) = m + 1 - s := by omega
            rw [this]; exact_mod_cast Int.ofNat_sub (by omega : s ≤ m + 1)
          rw [hsub] at hq; linarith
        · have h1 : m.choose s = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [h1, Nat.cast_zero, mul_zero]
          by_cases h2 : s = m + 1
          · subst h2; push_cast; ring
          · have : m.choose (s - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [this]
      have hpa : ∀ m s : ℕ, 1 ≤ s → ((m + 1).choose s : ℚ) = (m.choose s : ℚ) + (m.choose (s - 1) : ℚ) := by
        intro m s hs
        cases s with
        | zero => omega
        | succ s => simp [Nat.choose_succ_succ, add_comm]
      rw [hgd1, hgd2, hgd3]
      by_cases ha : 1 ≤ a
      · rw [if_pos ha, if_pos ha]
        have h_s := hpa M a ha
        have h_s1 := hpa M (a + 1) (by omega)
        rw [show a + 1 - 1 = a by omega] at h_s1
        have ha0 := habs M a ha
        have ha1 := habs M (a + 1) (by omega)
        rw [show a + 1 - 1 = a by omega] at ha1; push_cast at ha1
        have hm1 : 1 ≤ a → ((M + 1).choose (a - 1) : ℚ) = (M.choose (a - 1) : ℚ) +
            (if 2 ≤ a then (M.choose (a - 2) : ℚ) else 0) := by
          intro h
          by_cases h2a : 2 ≤ a
          · rw [if_pos h2a, hpa M (a - 1) (by omega), show a - 1 - 1 = a - 2 by omega]
          · have ha1' : a = 1 := by omega
            rw [if_neg h2a, ha1']; simp
        rw [hm1 ha, h_s, h_s1]
        by_cases hp1 : 1 ≤ p
        · rw [if_pos hp1]
          have hgd4 : gd n (p - 1) j = ((M + 2).choose (a + 1) : ℚ) - ((M + 2).choose a : ℚ) := by
            rw [hgd_ch n (p - 1) j (by omega) (by omega) (by omega)]
            rw [show n - 2 * (p - 1) = M + 2 by omega, show j - (p - 1) = a + 1 by omega,
              if_pos (by omega), show a + 1 - 1 = a by omega]
          rw [hgd4]
          have hp2_a1 : ((M + 2).choose (a + 1) : ℚ) = ((M + 1).choose (a + 1) : ℚ) + ((M + 1).choose a : ℚ) := by
            have := hpa (M + 1) (a + 1) (by omega); simpa [show a + 1 - 1 = a by omega] using this
          have hp2_a : ((M + 2).choose a : ℚ) = ((M + 1).choose a : ℚ) + ((M + 1).choose (a - 1) : ℚ) :=
            hpa (M + 1) a ha
          rw [hp2_a1, hp2_a, h_s1, h_s, hm1 ha]
          by_cases h2a : 2 ≤ a
          · rw [if_pos h2a]
            have ha_m1 := habs M (a - 1) (by omega)
            rw [show a - 1 - 1 = a - 2 by omega] at ha_m1
            have : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by exact_mod_cast Int.ofNat_sub ha
            rw [this] at ha_m1
            have hjn_q : (j : ℚ) = (a : ℚ) + (p : ℚ) := by linarith
            have hnn_q : (n : ℚ) = (M : ℚ) + 2 * (p : ℚ) := by linarith
            rw [hjn_q, hnn_q]
            linear_combination ha1 - 2 * ha0 + ha_m1
          · have ha_eq : a = 1 := by omega
            rw [if_neg h2a] at hm1 ⊢
            rw [ha_eq] at ha0 ha1 ⊢
            simp only [add_zero, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one] at ha0 ha1 ⊢
            have hjn_q : (j : ℚ) = 1 + (p : ℚ) := by
              have : (a : ℚ) = 1 := by exact_mod_cast ha_eq
              linarith
            have hnn_q : (n : ℚ) = (M : ℚ) + 2 * (p : ℚ) := by linarith
            rw [hjn_q, hnn_q]
            linear_combination ha1 - 2 * ha0
        · have hp0 : p = 0 := by omega
          subst hp0
          rw [if_neg (by omega : ¬ 1 ≤ 0)]
          have hM_eq : M = n := by omega
          have ha_eq : a = j := by omega
          rw [hM_eq] at hgd1 hgd2 hgd3 h_s h_s1 ha0 ha1 hm1 ⊢
          rw [ha_eq] at hgd1 hgd2 hgd3 h_s h_s1 ha0 ha1 hm1 ha ⊢
          by_cases h2a : 2 ≤ j
          · rw [if_pos h2a]
            have ha_m1 := habs n (j - 1) (by omega)
            rw [show j - 1 - 1 = j - 2 by omega] at ha_m1
            have : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := by exact_mod_cast Int.ofNat_sub ha
            rw [this] at ha_m1
            linear_combination ha1 - 2 * ha0 + ha_m1
          · have hj1 : j = 1 := by omega
            rw [if_neg h2a]
            rw [hj1] at ha0 ha1 ⊢
            simp only [add_zero, Nat.choose_zero_right, Nat.cast_one] at ha0 ha1 ⊢
            linear_combination ha1 - 2 * ha0
      · have ha0 : a = 0 := by omega
        have hjp_eq : j = p := by omega
        simp only [hjp_eq, Nat.sub_self, ha0, Nat.choose_zero_right, Nat.cast_one,
          show ¬ (1 ≤ 0) by omega, ↓reduceIte, sub_zero, zero_add]
        have hM1 : ((M + 1).choose 1 : ℚ) = (M : ℚ) + 1 := by simp [Nat.choose_one_right]
        rw [hM1]
        by_cases hp1 : 1 ≤ p
        · rw [if_pos hp1]
          have hgd4 : gd n (p - 1) p = ((M + 2).choose 1 : ℚ) - ((M + 2).choose 0 : ℚ) := by
            rw [hgd_ch n (p - 1) p (by omega) (by omega) (by omega)]
            rw [show n - 2 * (p - 1) = M + 2 by omega, show p - (p - 1) = 1 by omega,
              if_pos (by omega), show 1 - 1 = 0 by omega]
          rw [hgd4, Nat.choose_one_right, Nat.choose_zero_right]; push_cast
          have hnn_q : (n : ℚ) = (M : ℚ) + 2 * (p : ℚ) := by linarith
          rw [hnn_q]; ring
        · have hp0 : p = 0 := by omega
          rw [hp0, if_neg (by omega : ¬ 1 ≤ 0)]
          have hnn_q : (n : ℚ) = (M : ℚ) := by rw [hp0] at hMq; simpa using hMq.symm
          rw [hnn_q]; push_cast; ring

/-! ### Part 2: Pure Cauchy-convolution identities for phi, q_1, f_2, g_0, g_1, g_2 -/

private lemma conv_comm (a b : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), a i * b (n - i) =
      ∑ i ∈ Finset.range (n + 1), b i * a (n - i) := by
  refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
  · intro j hj; rw [Finset.mem_range] at hj; exact ⟨n - j, by rw [Finset.mem_range]; omega, by omega⟩
  · intro i hi; rw [Finset.mem_range] at hi; rw [show n - (n - i) = i by omega, mul_comm]

private lemma conv_assoc (a b c : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (∑ j ∈ Finset.range (i + 1), a j * b (i - j)) * c (n - i) =
      ∑ j ∈ Finset.range (n + 1), a j * ∑ k ∈ Finset.range (n - j + 1), b k * c (n - j - k) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨i, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ he
    simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at he
    have hj : j₁ = j₂ := he.1
    have hi : i₁ = i₂ := by omega
    ext <;> simp [hi, hj]
  · intro ⟨j, k⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h
    refine ⟨⟨j + k, j⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp
  · intro ⟨i, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
    rw [show n - j - (i - j) = n - i by omega]; ring

private lemma conv_deriv (a b : ℕ → ℚ) (n : ℕ) :
    (n : ℚ) * ∑ i ∈ Finset.range (n + 1), a i * b (n - i) =
      (∑ i ∈ Finset.range (n + 1), ((i : ℚ) * a i) * b (n - i)) +
      (∑ i ∈ Finset.range (n + 1), a i * (((n - i : ℕ) : ℚ) * b (n - i))) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_range] at hi
  have h : (i : ℚ) + ((n - i : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast (show i + (n - i) = n by omega)
  linear_combination (a i * b (n - i)) * h.symm

private lemma q_sq_coeff (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (1 / ((i + 1 : ℕ) : ℚ)) * (1 / ((n - i + 1 : ℕ) : ℚ)) =
      (2 / ((n + 2 : ℕ) : ℚ)) * ∑ j ∈ Finset.range (n + 1), (1 / ((j + 1 : ℕ) : ℚ)) := by
  have hpart : ∀ i ∈ Finset.range (n + 1),
      (1 / ((i + 1 : ℕ) : ℚ)) * (1 / ((n - i + 1 : ℕ) : ℚ)) =
        (1 / ((n + 2 : ℕ) : ℚ)) * (1 / ((i + 1 : ℕ) : ℚ) + 1 / ((n - i + 1 : ℕ) : ℚ)) := by
    intro i hi; have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : ((n - i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h3 : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hsum : ((i + 1 : ℕ) : ℚ) + ((n - i + 1 : ℕ) : ℚ) = ((n + 2 : ℕ) : ℚ) := by
      exact_mod_cast (show i + 1 + (n - i + 1) = n + 2 by omega)
    field_simp; linarith
  rw [Finset.sum_congr rfl hpart, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hrev : ∑ i ∈ Finset.range (n + 1), (1 / ((n - i + 1 : ℕ) : ℚ)) =
      ∑ j ∈ Finset.range (n + 1), (1 / ((j + 1 : ℕ) : ℚ)) := by
    refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_range] at hj; exact ⟨n - j, by rw [Finset.mem_range]; omega, by omega⟩
    · intro i _; rfl
  rw [hrev]; ring

private lemma q1_sq_exact (n : ℕ) (hn : 4 ≤ n) :
    let q₁ : ℕ → ℚ := fun m => if 2 ≤ m then ((m : ℚ) - 1) / ((m : ℚ) * ((m : ℚ) + 1)) else 0
    let H : ℕ → ℚ := fun m => ∑ j ∈ Finset.range m, (1 / ((j + 1 : ℕ) : ℚ))
    let f₂ : ℕ → ℚ := fun m => if 2 ≤ m then
      (((m : ℚ) + 1) * H m - 3 * (m : ℚ) + 2 - 1 / (m : ℚ)) / ((m : ℚ) * ((m : ℚ) + 1)) else 0
    (∑ i ∈ Finset.range (n + 1), q₁ i * q₁ (n - i)) / 2 - f₂ n =
      ((n : ℚ) ^ 2 + 5 * (n : ℚ) - 2 - 4 * (n : ℚ) * H n) /
        ((n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
  intro q₁ H f₂
  have hpf : ∀ m : ℕ, 2 ≤ m → q₁ m = 2 / ((m : ℚ) + 1) - 1 / (m : ℚ) := by
    intro m hm
    have h0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have h1 : (m : ℚ) + 1 ≠ 0 := by positivity
    simp only [q₁, hm, ↓reduceIte]; field_simp; ring
  have hsum_eq : (∑ i ∈ Finset.range (n + 1), q₁ i * q₁ (n - i)) =
      ∑ i ∈ Finset.Icc 2 (n - 2), q₁ i * q₁ (n - i) := by
    symm
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hi
      have : ¬ (2 ≤ i ∧ 2 ≤ n - i) := by omega
      simp only [q₁]; split_ifs <;> simp_all
  rw [hsum_eq]
  have hterm : ∀ i ∈ Finset.Icc 2 (n - 2),
      q₁ i * q₁ (n - i) =
        (4 / ((n + 2 : ℕ) : ℚ)) * (1 / ((i + 1 : ℕ) : ℚ) + 1 / ((n - i + 1 : ℕ) : ℚ)) -
        (2 / ((n + 1 : ℕ) : ℚ)) * (1 / ((i + 1 : ℕ) : ℚ) + 1 / ((n - i : ℕ) : ℚ)) -
        (2 / ((n + 1 : ℕ) : ℚ)) * (1 / (i : ℚ) + 1 / ((n - i + 1 : ℕ) : ℚ)) +
        (1 / (n : ℚ)) * (1 / (i : ℚ) + 1 / ((n - i : ℕ) : ℚ)) := by
    intro i hi; rw [Finset.mem_Icc] at hi
    rw [hpf i hi.1, hpf (n - i) (by omega)]
    have h1 : (i : ℚ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
    have h2 : (i : ℚ) + 1 ≠ 0 := by positivity
    have h3 : ((n - i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show n - i ≠ 0 by omega)
    have h4 : ((n - i : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    have h5 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h6 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h7 : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hsub : ((n - i : ℕ) : ℚ) = (n : ℚ) - (i : ℚ) := by
      exact_mod_cast Int.ofNat_sub (show i ≤ n by omega)
    push_cast; rw [hsub] at h3 h4 ⊢; field_simp; ring
  rw [Finset.sum_congr rfl hterm]
  have hrev1 : ∑ i ∈ Finset.Icc 2 (n - 2), (1 / ((n - i + 1 : ℕ) : ℚ)) =
      ∑ i ∈ Finset.Icc 2 (n - 2), (1 / ((i + 1 : ℕ) : ℚ)) := by
    refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨n - j, by rw [Finset.mem_Icc]; omega, by omega⟩
  have hrev2 : ∑ i ∈ Finset.Icc 2 (n - 2), (1 / ((n - i : ℕ) : ℚ)) =
      ∑ i ∈ Finset.Icc 2 (n - 2), (1 / (i : ℚ)) := by
    refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨n - j, by rw [Finset.mem_Icc]; omega, by omega⟩
  have hS1 : ∑ i ∈ Finset.Icc 2 (n - 2), (1 / ((i + 1 : ℕ) : ℚ)) = H n - 3 / 2 - 1 / (n : ℚ) := by
    have hrange : H n = (1 / ((0 + 1 : ℕ) : ℚ)) + (1 / ((1 + 1 : ℕ) : ℚ)) +
        (∑ i ∈ Finset.Icc 2 (n - 2), (1 / ((i + 1 : ℕ) : ℚ))) +
        (1 / (((n - 1) + 1 : ℕ) : ℚ)) := by
      dsimp only [H]
      have h1 : Finset.range n = insert 0 (insert 1 (insert (n - 1) (Finset.Icc 2 (n - 2)))) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega)]; ring
    have hsub : ((n - 1 + 1 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
    rw [hsub] at hrange; norm_num [one_div] at hrange ⊢; linarith
  have hS2 : ∑ i ∈ Finset.Icc 2 (n - 2), (1 / (i : ℚ)) =
      H n - 1 - 1 / (n : ℚ) - 1 / ((n : ℚ) - 1) := by
    have hrange : H n = (1 / ((0 + 1 : ℕ) : ℚ)) +
        (∑ i ∈ Finset.Icc 2 (n - 2), (1 / (i : ℚ))) +
        (1 / ((n - 1 : ℕ) : ℚ)) + (1 / (n : ℚ)) := by
      have hbij : ∑ i ∈ Finset.Icc 2 (n - 2), (1 / (i : ℚ)) =
          ∑ j ∈ Finset.Icc 1 (n - 3), (1 / ((j + 1 : ℕ) : ℚ)) := by
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j + 1, by rw [Finset.mem_Icc]; omega, by omega⟩
        · intro i hi; rw [Finset.mem_Icc] at hi; congr 2; omega
      rw [hbij]; dsimp only [H]
      have h1 : Finset.range n = insert 0 (insert (n - 2) (insert (n - 1) (Finset.Icc 1 (n - 3)))) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega)]
      have hs1 : ((n - 2 + 1 : ℕ) : ℚ) = ((n - 1 : ℕ) : ℚ) := by exact_mod_cast (show n - 2 + 1 = n - 1 by omega)
      have hs2 : ((n - 1 + 1 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
      rw [hs1, hs2]; ring
    have hs3 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by exact_mod_cast Int.ofNat_sub (show 1 ≤ n by omega)
    rw [hs3] at hrange; norm_num [one_div] at hrange ⊢; linarith
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hrev1, hrev2, hS1, hS2]
  simp only [f₂, show 2 ≤ n by omega, ↓reduceIte]
  have h4q : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hn0 : (n : ℚ) ≠ 0 := by linarith
  have hn1 : (n : ℚ) - 1 ≠ 0 := by linarith
  have hnp1 : (n : ℚ) + 1 ≠ 0 := by linarith
  have hnp2 : (n : ℚ) + 2 ≠ 0 := by linarith
  push_cast; field_simp; ring

private lemma f2_nonneg (n : ℕ) :
    let H : ℕ → ℚ := fun m => ∑ j ∈ Finset.range m, (1 / ((j + 1 : ℕ) : ℚ))
    let f₂ : ℕ → ℚ := fun m => if 2 ≤ m then
      (((m : ℚ) + 1) * H m - 3 * (m : ℚ) + 2 - 1 / (m : ℚ)) / ((m : ℚ) * ((m : ℚ) + 1)) else 0
    0 ≤ f₂ n := by
  intro H f₂
  by_cases hn : 2 ≤ n
  · simp only [f₂, hn, ↓reduceIte]
    apply div_nonneg _ (by positivity)
    by_cases h11 : 11 ≤ n
    · have hH11 : 3 ≤ H n := by
        have hsub : H 11 ≤ H n := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono h11) (fun _ _ _ => by positivity)
        have h11v : (3 : ℚ) ≤ H 11 := by dsimp only [H]; norm_num [Finset.sum_range_succ]
        linarith
      have h1inv : 1 / (n : ℚ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    · interval_cases n <;> dsimp only [H] <;> norm_num [Finset.sum_range_succ]
  · simp [f₂, hn]

private lemma Q2_nonneg (n : ℕ) :
    let q₁ : ℕ → ℚ := fun m => if 2 ≤ m then ((m : ℚ) - 1) / ((m : ℚ) * ((m : ℚ) + 1)) else 0
    let H : ℕ → ℚ := fun m => ∑ j ∈ Finset.range m, (1 / ((j + 1 : ℕ) : ℚ))
    let f₂ : ℕ → ℚ := fun m => if 2 ≤ m then
      (((m : ℚ) + 1) * H m - 3 * (m : ℚ) + 2 - 1 / (m : ℚ)) / ((m : ℚ) * ((m : ℚ) + 1)) else 0
    0 ≤ (∑ i ∈ Finset.range (n + 1), q₁ i * q₁ (n - i)) / 2 - f₂ n := by
  intro q₁ H f₂
  by_cases h4 : 4 ≤ n
  · rw [q1_sq_exact n h4]
    apply div_nonneg _ (by positivity)
    have hbd : ∀ m : ℕ, 4 ≤ m → 4 * (m : ℚ) * H m ≤ (m : ℚ) ^ 2 + 5 * (m : ℚ) - 2 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => dsimp only [H]; norm_num [Finset.sum_range_succ]
      | succ m hm ih =>
        have hH : H (m + 1) = H m + 1 / ((m : ℚ) + 1) := by
          dsimp only [H]; rw [Finset.sum_range_succ]; push_cast; rfl
        have hH_le : 4 * H m ≤ (m : ℚ) + 5 := by
          have hm0 : (0 : ℚ) < (m : ℚ) := by positivity
          nlinarith
        rw [hH]; push_cast
        have hm1 : (0 : ℚ) < (m : ℚ) + 1 := by positivity
        have hmul : 4 * ((m : ℚ) + 1) * (1 / ((m : ℚ) + 1)) = 4 := by field_simp
        have hmq : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
        nlinarith
    linarith [hbd n h4]
  · interval_cases n <;> dsimp only [q₁, H, f₂] <;> norm_num [Finset.sum_range_succ]

private lemma q1_sq_le_exact (n : ℕ) (hn : 4 ≤ n) :
    let q₁ : ℕ → ℚ := fun m => if 2 ≤ m then ((m : ℚ) - 1) / ((m : ℚ) * ((m : ℚ) + 1)) else 0
    let H : ℕ → ℚ := fun m => ∑ j ∈ Finset.range m, (1 / ((j + 1 : ℕ) : ℚ))
    ∑ i ∈ Finset.range (n + 1), q₁ i * q₁ (n - i) ≤ (2 / (n : ℚ)) * (H n - 2) := by
  intro q₁ H
  set f₂ : ℕ → ℚ := fun m => if 2 ≤ m then
    (((m : ℚ) + 1) * H m - 3 * (m : ℚ) + 2 - 1 / (m : ℚ)) / ((m : ℚ) * ((m : ℚ) + 1)) else 0
  have heq := q1_sq_exact n hn
  have hsum : (∑ i ∈ Finset.range (n + 1), q₁ i * q₁ (n - i)) =
      2 * (((n : ℚ) ^ 2 + 5 * (n : ℚ) - 2 - 4 * (n : ℚ) * H n) /
        ((n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2)) + f₂ n) := by
    linarith [heq]
  rw [hsum]
  simp only [f₂, show 2 ≤ n by omega, ↓reduceIte]
  have h4q : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hn0 : (0 : ℚ) < (n : ℚ) := by linarith
  have hH2 : 2 ≤ H n := by
    have h4 : H 4 ≤ H n := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hn) (fun _ _ _ => by positivity)
    have h4v : H 4 = 25 / 12 := by dsimp only [H]; norm_num [Finset.sum_range_succ]
    rw [h4v] at h4; linarith
  have hdiff : (2 / (n : ℚ)) * (H n - 2) -
      2 * (((n : ℚ) ^ 2 + 5 * (n : ℚ) - 2 - 4 * (n : ℚ) * H n) /
        ((n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2)) +
        (((n : ℚ) + 1) * H n - 3 * (n : ℚ) + 2 - 1 / (n : ℚ)) / ((n : ℚ) * ((n : ℚ) + 1))) =
      2 * (4 * (n : ℚ) ^ 2 * H n - 7 * (n : ℚ) ^ 2 - 5 * (n : ℚ) + 2) /
        ((n : ℚ) ^ 2 * ((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
    field_simp; ring
  have hnum : 0 ≤ 2 * (4 * (n : ℚ) ^ 2 * H n - 7 * (n : ℚ) ^ 2 - 5 * (n : ℚ) + 2) := by
    by_cases h4eq : n = 4
    · subst h4eq; dsimp only [H]; norm_num [Finset.sum_range_succ]
    · have h5q : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (show 5 ≤ n by omega)
      nlinarith
  linarith [div_nonneg hnum (by positivity : (0 : ℚ) ≤ (n : ℚ) ^ 2 * ((n : ℚ) + 1) * ((n : ℚ) + 2))]

private lemma q1_conv_q_closed (n : ℕ) :
    let q : ℕ → ℚ := fun m => 1 / ((m + 1 : ℕ) : ℚ)
    let q₁ : ℕ → ℚ := fun m => if 2 ≤ m then ((m : ℚ) - 1) / ((m : ℚ) * ((m : ℚ) + 1)) else 0
    let H : ℕ → ℚ := fun m => ∑ j ∈ Finset.range m, (1 / ((j + 1 : ℕ) : ℚ))
    ∑ i ∈ Finset.range (n + 1), q₁ i * q (n - i) =
      if 2 ≤ n then (2 * (n : ℚ) * (H n - 1)) / (((n : ℚ) + 1) * ((n : ℚ) + 2)) else 0 := by
  intro q q₁ H
  have hq1_eq : ∀ m : ℕ, q₁ m = 2 * q m - (if 1 ≤ m then q (m - 1) else 0) - (if m = 0 then 2 else 0) := by
    intro m; rcases m with _ | _ | m
    · simp [q₁, q]
    · norm_num [q₁, q]
    · dsimp only [q₁, q]
      rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
      simp only [Nat.add_sub_cancel]; push_cast
      have h1 : (m : ℚ) + 2 ≠ 0 := by positivity
      have h2 : (m : ℚ) + 3 ≠ 0 := by positivity
      field_simp; ring
  have hexp : ∑ i ∈ Finset.range (n + 1), q₁ i * q (n - i) =
      2 * (∑ i ∈ Finset.range (n + 1), q i * q (n - i)) -
      (if 1 ≤ n then ∑ i ∈ Finset.range n, q i * q (n - 1 - i) else 0) - 2 * q n := by
    simp_rw [hq1_eq, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have hshift : ∑ i ∈ Finset.range (n + 1), (if 1 ≤ i then q (i - 1) else 0) * q (n - i) =
        if 1 ≤ n then ∑ i ∈ Finset.range n, q i * q (n - 1 - i) else 0 := by
      cases n with
      | zero => simp
      | succ m =>
        rw [if_pos (by omega), Finset.sum_range_succ', if_neg (by omega : ¬ 1 ≤ 0)]
        simp only [zero_mul, add_zero, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte,
          Nat.add_sub_cancel, Nat.succ_sub_succ]
        apply Finset.sum_congr rfl; intro i _; simp [Nat.sub_zero]
    have hdelta : ∑ i ∈ Finset.range (n + 1), (if i = 0 then (2 : ℚ) else 0) * q (n - i) = 2 * q n := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
    rw [hshift, hdelta]
  rw [hexp, q_sq_coeff n]
  by_cases h2 : 2 ≤ n
  · rw [if_pos (by omega : 1 ≤ n), if_pos h2]
    have hq2_m := q_sq_coeff (n - 1)
    rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at hq2_m
    have hHn : ∑ j ∈ Finset.range (n + 1), q j = H n + 1 / ((n : ℚ) + 1) := by
      dsimp only [H, q]; rw [Finset.sum_range_succ]; push_cast; rfl
    change 2 * (2 / ((n + 2 : ℕ) : ℚ) * ∑ j ∈ Finset.range (n + 1), q j) -
        (∑ i ∈ Finset.range n, (1 / ((i + 1 : ℕ) : ℚ)) * (1 / ((n - 1 - i + 1 : ℕ) : ℚ))) - 2 * q n = _
    rw [hq2_m, hHn]; dsimp only [H, q]; push_cast
    have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h2' : (n : ℚ) + 2 ≠ 0 := by positivity
    field_simp; ring
  · interval_cases n <;> norm_num [q, Finset.sum_range_succ]

/-! ### Part 3: Integral representation of phi and monotonicity of u_k * H_k -/

private lemma hasDerivAt_one_sub_rpow (t : ℝ) (s : ℝ) (hs : s < 1) :
    HasDerivAt (fun x : ℝ => (1 - x) ^ (t - 1)) ((1 - t) * (1 - s) ^ (t - 2)) s := by
  have hpos : 0 < 1 - s := sub_pos.mpr hs
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
  have h2 := h1.rpow_const (Or.inl hpos.ne') (p := t - 1)
  convert h2 using 1
  rw [show t - 1 - 1 = t - 2 by ring]; ring

private lemma iteratedDeriv_one_sub_rpow (t : ℝ) (j : ℕ) (s : ℝ) (hs : s < 1) :
    iteratedDeriv j (fun x : ℝ => (1 - x) ^ (t - 1)) s =
      (j.factorial : ℝ) * (∏ i ∈ Finset.Icc 1 j, (1 - t / (i : ℝ))) * (1 - s) ^ (t - 1 - (j : ℝ)) := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv j (fun x : ℝ => (1 - x) ^ (t - 1)) =ᶠ[nhds s]
        fun y => (j.factorial : ℝ) * (∏ i ∈ Finset.Icc 1 j, (1 - t / (i : ℝ))) *
          (1 - y) ^ (t - 1 - (j : ℝ)) := by
      filter_upwards [gt_mem_nhds hs] with y hy
      exact ih y hy
    rw [heq.deriv_eq]
    have hpos : 0 < 1 - s := sub_pos.mpr hs
    have hd1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    have hd2 := hd1.rpow_const (Or.inl hpos.ne') (p := t - 1 - (j : ℝ))
    have hd3 := hd2.const_mul ((j.factorial : ℝ) * ∏ i ∈ Finset.Icc 1 j, (1 - t / (i : ℝ)))
    rw [hd3.deriv, Finset.prod_Icc_succ_top (by omega : 1 ≤ j + 1), Nat.factorial_succ]
    push_cast
    rw [show t - 1 - (j : ℝ) - 1 = t - 1 - ((j : ℝ) + 1) by ring]
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring

private lemma contDiffOn_one_sub_rpow (t : ℝ) (m : ℕ) (w : ℝ) (hw : w < 1) :
    ContDiffOn ℝ m (fun x : ℝ => (1 - x) ^ (t - 1)) (Set.uIcc 0 w) := by
  apply ContDiffOn.rpow_const_of_ne
  · exact (contDiff_const.sub contDiff_id).contDiffOn
  · intro x hx
    have hle : x ≤ max 0 w := hx.2
    have hlt : max 0 w < 1 := max_lt zero_lt_one hw
    linarith

private lemma hasSum_P_mul_pow (t w : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hw0 : 0 < w) (hw1 : w < 1 / 3) :
    HasSum (fun j : ℕ => (∏ i ∈ Finset.Icc 1 j, (1 - t / (i : ℝ))) * w ^ j) ((1 - w) ^ (t - 1)) := by
  set f : ℝ → ℝ := fun x => (1 - x) ^ (t - 1)
  set P : ℕ → ℝ := fun j => ∏ i ∈ Finset.Icc 1 j, (1 - t / (i : ℝ))
  have hP_bd : ∀ j : ℕ, 0 ≤ P j ∧ P j ≤ 1 := by
    intro j; constructor
    · apply Finset.prod_nonneg; intro i hi; rw [Finset.mem_Icc] at hi
      have : t / (i : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast (show 0 < i by omega))]; exact le_trans ht1 (by exact_mod_cast hi.1)
      linarith
    · apply Finset.prod_le_one
      · intro i hi; rw [Finset.mem_Icc] at hi
        have : t / (i : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast (show 0 < i by omega))]; exact le_trans ht1 (by exact_mod_cast hi.1)
        linarith
      · intro i hi; have : 0 ≤ t / (i : ℝ) := div_nonneg ht0 (by positivity); linarith
  have hsumm : Summable (fun j : ℕ => P j * w ^ j) := by
    refine .of_norm_bounded (summable_geometric_of_lt_one hw0.le (by linarith)) fun j => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hP_bd j).1 (pow_nonneg hw0.le j))]
    exact mul_le_of_le_one_left (pow_nonneg hw0.le j) (hP_bd j).2
  rw [hsumm.hasSum_iff_tendsto_nat, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ n : ℕ, ‖(∑ j ∈ Finset.range (n + 1), P j * w ^ j) - f w‖ ≤ 4 * (2 * w) ^ (n + 1) := by
    intro n
    obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x := w) (x₀ := 0) (n := n)
      hw0.ne (contDiffOn_one_sub_rpow t (n + 1) w (by linarith))
    have htay : taylorWithinEval f n (Set.uIcc 0 w) 0 w = ∑ j ∈ Finset.range (n + 1), P j * w ^ j := by
      rw [taylor_within_apply]
      apply Finset.sum_congr rfl; intro j hj
      have hsub : Set.uIcc 0 w ⊆ Set.Iio 1 := by
        intro x hx; rw [Set.uIcc_of_le hw0.le] at hx; show x < 1; linarith [hx.2]
      have hcd : ContDiffAt ℝ j f 0 :=
        ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (by norm_num : (1 : ℝ) - 0 ≠ 0)).of_le le_top
      have heq_d : iteratedDerivWithin j f (Set.uIcc 0 w) 0 = iteratedDeriv j f 0 := by
        rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
          iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hw0.ne) hcd
            (by rw [Set.uIcc_of_le hw0.le]; exact ⟨le_rfl, hw0.le⟩)]
      rw [heq_d, iteratedDeriv_one_sub_rpow t j 0 zero_lt_one]
      simp only [sub_zero, Real.one_rpow, mul_one, smul_eq_mul]
      field_simp; ring
    have hrem' : f w - (∑ j ∈ Finset.range (n + 1), P j * w ^ j) =
        P (n + 1) * w ^ (n + 1) * (1 - x') ^ (t - 1 - ((n + 1 : ℕ) : ℝ)) := by
      rw [← htay, hrem]
      rw [Set.uIoo_of_le hw0.le] at hx'
      rw [iteratedDeriv_one_sub_rpow t (n + 1) x' (by linarith [hx'.2])]
      simp only [sub_zero]; field_simp; ring
    rw [Real.norm_eq_abs, abs_sub_comm, hrem']
    rw [Set.uIoo_of_le hw0.le] at hx'
    have hx'1 : 1 / 2 ≤ 1 - x' := by linarith [hx'.2]
    have hx'pos : 0 < 1 - x' := by linarith
    have hrpow : (1 - x') ^ (t - 1 - ((n + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(n + 2 : ℝ)) := by
      have h1 : (1 - x') ^ (t - 1 - ((n + 1 : ℕ) : ℝ)) ≤ (1 - x') ^ (-(n + 2 : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_ge hx'pos (by linarith [hx'.1])
        push_cast; linarith
      have h2 : (1 - x') ^ (-(n + 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(n + 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hx'1 (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
      linarith
    have hpow2 : (1 / 2 : ℝ) ^ (-(n + 2 : ℝ)) = 2 * (2 : ℝ) ^ (n + 1) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
      rw [show (n : ℝ) + 2 = ((n + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      ring
    have hnn : 0 ≤ P (n + 1) * w ^ (n + 1) * (1 - x') ^ (t - 1 - ((n + 1 : ℕ) : ℝ)) :=
      mul_nonneg (mul_nonneg (hP_bd (n + 1)).1 (pow_nonneg hw0.le _)) (Real.rpow_nonneg hx'pos.le _)
    rw [abs_of_nonneg hnn]
    calc P (n + 1) * w ^ (n + 1) * (1 - x') ^ (t - 1 - ((n + 1 : ℕ) : ℝ))
        ≤ 1 * w ^ (n + 1) * (4 * (2 : ℝ) ^ (n + 1)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (hP_bd (n + 1)).2 (pow_nonneg hw0.le _))
            (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) by positivity])
            (Real.rpow_nonneg hx'pos.le _) (by positivity)
      _ = 4 * (2 * w) ^ (n + 1) := by rw [mul_pow]; ring
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
  have : Filter.Tendsto (fun n : ℕ => 4 * (2 * w) ^ (n + 1)) Filter.atTop (nhds (4 * 0)) :=
    (tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
      (Filter.tendsto_add_atTop_nat 1)))
  simpa using this

private lemma cont_P (k : ℕ) : Continuous (fun t : ℝ => ∏ j ∈ Finset.Icc 1 k, (1 - t / (j : ℝ))) := by
  induction k with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.prod_empty]
    exact continuous_const
  | succ k ih =>
    have h : (fun t : ℝ => ∏ j ∈ Finset.Icc 1 (k + 1), (1 - t / (j : ℝ))) =
        (fun t : ℝ => (∏ j ∈ Finset.Icc 1 k, (1 - t / (j : ℝ))) * (1 - t / ((k + 1 : ℕ) : ℝ))) := by
      funext t; exact Finset.prod_Icc_succ_top (f := fun j => 1 - t / (j : ℝ)) (by omega : 1 ≤ k + 1)
    rw [h]; exact ih.mul (continuous_const.sub (continuous_id.div_const _))

private lemma u_eq_integral (φ : ℕ → ℚ) (hφ0 : φ 0 = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ)) :
    ∀ n : ℕ, (if n = 0 then (1 : ℝ) else (n : ℝ) * (φ n : ℝ)) =
      ∫ t in (0 : ℝ)..1, ∏ j ∈ Finset.Icc 1 n, (1 - t / (j : ℝ)) := by
  let P : ℕ → ℝ → ℝ := fun j t => ∏ i ∈ Finset.Icc 1 j, (1 - t / (i : ℝ))
  let v : ℕ → ℝ := fun j => ∫ t in (0 : ℝ)..1, P j t
  have hP_cont : ∀ j : ℕ, Continuous (P j) := cont_P
  have hP_bd : ∀ j : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P j t ∧ P j t ≤ 1 := by
    intro j t ⟨ht0, ht1⟩; constructor
    · apply Finset.prod_nonneg; intro i hi; rw [Finset.mem_Icc] at hi
      have : t / (i : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast (show 0 < i by omega))]; exact le_trans ht1 (by exact_mod_cast hi.1)
      linarith
    · apply Finset.prod_le_one
      · intro i hi; rw [Finset.mem_Icc] at hi
        have : t / (i : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast (show 0 < i by omega))]; exact le_trans ht1 (by exact_mod_cast hi.1)
        linarith
      · intro i hi; have : 0 ≤ t / (i : ℝ) := div_nonneg ht0 (by positivity); linarith
  have hv_bd : ∀ j : ℕ, 0 ≤ v j ∧ v j ≤ 1 := by
    intro j; constructor
    · exact intervalIntegral.integral_nonneg zero_le_one fun t ht => (hP_bd j t ht).1
    · calc v j ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on zero_le_one ((hP_cont j).intervalIntegrable 0 1) intervalIntegrable_const
              fun t ht => (hP_bd j t ht).2
        _ = 1 := by simp
  -- Step 1: prove ∑_{j=0}^n v j / (n - j + 1) = 1 for all n via generating function on (0, 1/3).
  have hgf : ∀ w : ℝ, 0 < w → w < 1 / 3 →
      HasSum (fun n : ℕ => (∑ j ∈ Finset.range (n + 1), v j / ((n - j + 1 : ℕ) : ℝ)) * w ^ n)
        (1 / (1 - w)) := by
    intro w hw0 hw1
    let F : ℕ → C(ℝ, ℝ) := fun j => ⟨fun t => P j t * w ^ j, (hP_cont j).mul continuous_const⟩
    have hF_sum : Summable fun j : ℕ => ‖(F j).restrict (⟨Set.uIcc 0 1, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
      refine .of_norm_bounded (summable_geometric_of_lt_one hw0.le (by linarith)) fun j => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      refine (ContinuousMap.norm_le _ (pow_nonneg hw0.le j)).mpr fun t => ?_
      have ht : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using t.property
      simp only [ContinuousMap.restrict_apply, F, ContinuousMap.coe_mk, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg (hP_bd j t ht).1 (pow_nonneg hw0.le j))]
      exact mul_le_of_le_one_left (pow_nonneg hw0.le j) (hP_bd j t ht).2
    have hV_sum : HasSum (fun j : ℕ => v j * w ^ j) (∫ t in (0 : ℝ)..1, (1 - w) ^ (t - 1)) := by
      have hi := intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a := 0) (b := 1) hF_sum
      have heq_term : (fun j : ℕ => ∫ t in (0 : ℝ)..1, F j t) = (fun j : ℕ => v j * w ^ j) := by
        funext j; simp [F, v, intervalIntegral.integral_mul_const]
      have heq_lim : (∫ t in (0 : ℝ)..1, ∑' j : ℕ, F j t) = ∫ t in (0 : ℝ)..1, (1 - w) ^ (t - 1) := by
        apply intervalIntegral.integral_congr; intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact (hasSum_P_mul_pow t w ht.1 ht.2 hw0 hw1).tsum_eq
      rw [heq_term, heq_lim] at hi; exact hi
    have hint_val : (∫ t in (0 : ℝ)..1, (1 - w) ^ (t - 1)) = w / ((1 - w) * (-Real.log (1 - w))) := by
      have hpos : 0 < 1 - w := by linarith
      have hlog_neg : Real.log (1 - w) < 0 := Real.log_neg hpos (by linarith)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => (1 - w) ^ (t - 1) / Real.log (1 - w))
        (f' := fun t : ℝ => (1 - w) ^ (t - 1)) (a := 0) (b := 1)
        (fun t _ => by
          have hd : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id t).sub_const 1
          have h1 := ((hasDerivAt_const t (1 - w)).rpow hd hpos)
          have h2 := h1.div_const (Real.log (1 - w))
          exact h2.congr_deriv (by
            field_simp [hlog_neg.ne]; ring))
        (((continuous_const.rpow (continuous_id.sub continuous_const) fun _ => Or.inl hpos.ne')).intervalIntegrable 0 1)
      rw [hftc]; norm_num
      rw [Real.rpow_neg_one (1 - w)]
      field_simp [hlog_neg.ne]; ring
    rw [hint_val] at hV_sum
    have hlog_sum : HasSum (fun m : ℕ => w ^ m / ((m + 1 : ℕ) : ℝ)) (-Real.log (1 - w) / w) := by
      have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := w) (by rw [abs_of_pos hw0]; linarith)
      have h2 := h.div_const w
      exact h2.congr_fun fun m => by rw [pow_succ]; push_cast; field_simp
    have hV_abs : Summable (fun j : ℕ => ‖v j * w ^ j‖) := by
      refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
        (summable_geometric_of_lt_one hw0.le (by linarith))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hv_bd j).1 (pow_nonneg hw0.le j))]
      exact mul_le_of_le_one_left (pow_nonneg hw0.le j) (hv_bd j).2
    have hlog_abs : Summable (fun m : ℕ => ‖w ^ m / ((m + 1 : ℕ) : ℝ)‖) := by
      refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
        (summable_geometric_of_lt_one hw0.le (by linarith))
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_self (pow_nonneg hw0.le m) (by exact_mod_cast (show 1 ≤ m + 1 by omega))
    have hprod : HasSum (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), (v j * w ^ j) * (w ^ (n - j) / ((n - j + 1 : ℕ) : ℝ)))
        (w / ((1 - w) * (-Real.log (1 - w))) * (-Real.log (1 - w) / w)) := by
      rw [← hV_sum.tsum_eq, ← hlog_sum.tsum_eq]
      exact hasSum_sum_range_mul_of_summable_norm (f := fun j => v j * w ^ j)
        (g := fun m => w ^ m / ((m + 1 : ℕ) : ℝ)) hV_abs hlog_abs
    have hval : w / ((1 - w) * (-Real.log (1 - w))) * (-Real.log (1 - w) / w) = 1 / (1 - w) := by
      have hlog_ne : Real.log (1 - w) ≠ 0 := (Real.log_neg (by linarith) (by linarith)).ne
      field_simp [hw0.ne', (show 1 - w ≠ 0 by linarith), hlog_ne]
    rw [hval] at hprod
    refine hprod.congr_fun fun n => ?_
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj
    rw [show (v j * w ^ j) * (w ^ (n - j) / ((n - j + 1 : ℕ) : ℝ)) =
        (v j / ((n - j + 1 : ℕ) : ℝ)) * (w ^ j * w ^ (n - j)) by ring,
      ← pow_add, show j + (n - j) = n by omega]
  -- Step 2: extract coefficient identity ∑_{j=0}^n v j / (n - j + 1) = 1.
  have hcoeff : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), v j / ((n - j + 1 : ℕ) : ℝ) = 1 := by
    let d : ℕ → ℝ := fun n => (∑ j ∈ Finset.range (n + 1), v j / ((n - j + 1 : ℕ) : ℝ)) - 1
    have hd_bd : ∀ n : ℕ, |d n| ≤ (n : ℝ) + 1 := by
      intro n
      have h1 : 0 ≤ ∑ j ∈ Finset.range (n + 1), v j / ((n - j + 1 : ℕ) : ℝ) :=
        Finset.sum_nonneg fun j _ => div_nonneg (hv_bd j).1 (by positivity)
      have h2 : ∑ j ∈ Finset.range (n + 1), v j / ((n - j + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
        calc _ ≤ ∑ _ ∈ Finset.range (n + 1), (1 : ℝ) :=
              Finset.sum_le_sum fun j _ => (div_le_one (by positivity)).mpr
                (le_trans (hv_bd j).2 (by exact_mod_cast (show 1 ≤ n - j + 1 by omega)))
          _ = (n : ℝ) + 1 := by simp
      dsimp only [d]; rw [abs_le]; constructor <;> linarith
    have hd0 : ∀ n : ℕ, d n = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_contra hne
        have hpos : 0 < |d n| := abs_pos.mpr hne
        have hzero : ∀ w : ℝ, 0 < w → w < 1 / 3 →
            d n + w * ∑' m : ℕ, d (n + 1 + m) * w ^ m = 0 := by
          intro w hw0 hw1
          have hg1 := hgf w hw0 hw1
          have hg2 : HasSum (fun m : ℕ => (1 : ℝ) * w ^ m) (1 / (1 - w)) := by
            simpa using hasSum_geometric_of_lt_one hw0.le (by linarith)
          have hsub : HasSum (fun m : ℕ => d m * w ^ m) 0 := by
            simpa [d, sub_mul] using hg1.sub hg2
          have htail : HasSum (fun m : ℕ => d (n + m) * w ^ (n + m)) 0 := by
            have := (hasSum_nat_add_iff' n).mpr hsub
            have hinit : ∑ i ∈ Finset.range n, d i * w ^ i = 0 :=
              Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
            rw [hinit, sub_zero] at this
            simpa only [add_comm _ n] using this
          have hsplit := (hasSum_nat_add_iff' 1).mpr htail
          simp only [Finset.sum_range_one, add_zero, zero_sub] at hsplit
          have hfac : ∑' m : ℕ, d (n + (m + 1)) * w ^ (n + (m + 1)) =
              w ^ n * (w * ∑' m : ℕ, d (n + 1 + m) * w ^ m) := by
            rw [← tsum_mul_left, ← tsum_mul_left]
            congr 1; funext m; rw [show n + (m + 1) = n + 1 + m by omega, pow_add, pow_add]; ring
          have : d n * w ^ n + w ^ n * (w * ∑' m : ℕ, d (n + 1 + m) * w ^ m) = 0 := by
            have := hsplit.tsum_eq; linarith
          exact mul_left_cancel₀ (pow_ne_zero n hw0.ne') (by linarith)
        -- Bound |tsum d(n+1+m) w^m| uniformly for w in (0, 1/4) by C = ∑ (n+2+m) (1/4)^m!
        let C : ℝ := ∑' m : ℕ, ((n : ℝ) + 2 + (m : ℝ)) * (1 / 4 : ℝ) ^ m
        have hCs : Summable (fun m : ℕ => ((n : ℝ) + 2 + (m : ℝ)) * (1 / 4 : ℝ) ^ m) := by
          have h1 : Summable (fun m : ℕ => (1 / 4 : ℝ) ^ m) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
          have h2 : Summable (fun m : ℕ => (m : ℝ) * (1 / 4 : ℝ) ^ m) :=
            summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 4 : ℝ)) (by norm_num) |>.congr fun m => by simp
          exact (h1.mul_left ((n : ℝ) + 2)).add h2 |>.congr fun m => by ring
        have hC_pos : 0 < C := lt_of_lt_of_le (by positivity)
          (hCs.le_tsum 0 fun m _ => by positivity)
        let w : ℝ := min (1 / 4) (|d n| / (2 * C))
        have hw0 : 0 < w := lt_min (by norm_num) (div_pos hpos (by positivity))
        have hw14 : w ≤ 1 / 4 := min_le_left _ _
        have hws : Summable (fun m : ℕ => d (n + 1 + m) * w ^ m) := by
          refine .of_norm_bounded hCs fun m => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hw0.le m)]
          have hbd := hd_bd (n + 1 + m); push_cast at hbd
          exact mul_le_mul (by linarith)
            (pow_le_pow_left₀ hw0.le hw14 m) (pow_nonneg hw0.le m) (by positivity)
        have htsum_bd : |∑' m : ℕ, d (n + 1 + m) * w ^ m| ≤ C := by
          calc _ ≤ ∑' m : ℕ, ‖d (n + 1 + m) * w ^ m‖ := norm_tsum_le_tsum_norm hws.norm
            _ ≤ C := hws.norm.tsum_le_tsum (fun m => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hw0.le m)]
                have hbd := hd_bd (n + 1 + m); push_cast at hbd
                exact mul_le_mul (by linarith)
                  (pow_le_pow_left₀ hw0.le hw14 m) (pow_nonneg hw0.le m) (by positivity)) hCs
        have he := hzero w hw0 (by linarith)
        have hdn : |d n| = w * |∑' m : ℕ, d (n + 1 + m) * w ^ m| := by
          have : d n = -(w * ∑' m : ℕ, d (n + 1 + m) * w ^ m) := by linarith
          rw [this, abs_neg, abs_mul, abs_of_pos hw0]
        have hwc : w * C ≤ |d n| / 2 := by
          have := mul_le_mul_of_nonneg_right (min_le_right (1 / 4 : ℝ) (|d n| / (2 * C))) hC_pos.le
          have h2 : (|d n| / (2 * C)) * C = |d n| / 2 := by field_simp
          linarith
        nlinarith
    intro n; linarith [hd0 n]
  -- Step 3: strong induction matches u n = v n for all n.
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [v]
    | succ m =>
      have hc := hcoeff (m + 1)
      have hr : ∑ j ∈ Finset.Ico 1 (m + 1), (j : ℝ) * (φ j : ℝ) / ((m + 1 - j + 1 : ℕ) : ℝ) +
          ((m + 1 : ℕ) : ℝ) * (φ (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) := by
        have hq := hrec (m + 1) (by omega)
        have hqr : (((m + 1 : ℕ) : ℚ) * φ (m + 1) : ℝ) =
            ((((m + 1 : ℕ) : ℚ) / (((m + 1 : ℕ) : ℚ) + 1) -
              ∑ j ∈ Finset.Ico 1 (m + 1), (j : ℚ) * φ j / ((m + 1 - j + 1 : ℕ) : ℚ)) : ℝ) := by exact_mod_cast hq
        push_cast at hqr ⊢; linarith
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hc
      simp only [Nat.sub_self, zero_add, Nat.cast_one, div_one, Nat.sub_zero] at hc
      have hmid : ∑ i ∈ Finset.range m, v (i + 1) / ((m + 1 - (i + 1) + 1 : ℕ) : ℝ) =
          ∑ j ∈ Finset.Ico 1 (m + 1), (j : ℝ) * (φ j : ℝ) / ((m + 1 - j + 1 : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
        · intro i₁ _ i₂ _ h; omega
        · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - 1, by rw [Finset.mem_range]; omega, by omega⟩
        · intro i hi; rw [Finset.mem_range] at hi
          have := ih (i + 1) (by omega)
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at this
          rw [this]
      have hv0 : v 0 = 1 := by simp [v, P]
      rw [hmid, hv0] at hc
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) + ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) = 1 := by
        have hpos : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      change ((m + 1 : ℕ) : ℝ) * (φ (m + 1) : ℝ) = v (m + 1)
      push_cast at hc hr this ⊢
      rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring] at hc hr this
      linarith only [hc, hr, this]

private lemma P_convex_on (k : ℕ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ => ∏ j ∈ Finset.Icc 1 k, (1 - t / (j : ℝ))) := by
  let P : ℝ → ℝ := fun t => ∏ j ∈ Finset.Icc 1 k, (1 - t / (j : ℝ))
  have hP_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < P t := by
    intro t ⟨ht0, ht1⟩; apply Finset.prod_pos; intro j hj; rw [Finset.mem_Icc] at hj
    have : t / (j : ℝ) < 1 := by rw [div_lt_one (by exact_mod_cast (show 0 < j by omega))]; exact lt_of_lt_of_le ht1 (by exact_mod_cast hj.1)
    linarith
  have hd1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt P (- P t * ∑ j ∈ Finset.Icc 1 k, 1 / ((j : ℝ) - t)) t := by
    intro t ht
    have h := HasDerivAt.fun_finsetProd (u := Finset.Icc 1 k) (f := fun j x => 1 - x / (j : ℝ))
      (f' := fun j => -(1 / (j : ℝ))) (x := t) fun j _ => by
        simpa [sub_eq_add_neg, neg_div] using ((hasDerivAt_id t).div_const (j : ℝ)).const_sub 1
    exact h.congr_deriv (by
      simp_rw [smul_eq_mul]
      rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_Icc] at hj
      have hjt : (j : ℝ) - t ≠ 0 := by
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
        have : 0 < (j : ℝ) - t := by linarith [ht.2]
        exact this.ne'
      have h1 : P t = (1 - t / (j : ℝ)) * ∏ i ∈ (Finset.Icc 1 k).erase j, (1 - t / (i : ℝ)) :=
        (Finset.mul_prod_erase (Finset.Icc 1 k) (fun i => 1 - t / (i : ℝ)) (Finset.mem_Icc.mpr hj)).symm
      rw [h1]
      have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
      field_simp [hjt, hj0])
  have hd2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x => - P x * ∑ j ∈ Finset.Icc 1 k, 1 / ((j : ℝ) - x))
        (P t * ((∑ j ∈ Finset.Icc 1 k, 1 / ((j : ℝ) - t)) ^ 2 -
          ∑ j ∈ Finset.Icc 1 k, 1 / ((j : ℝ) - t) ^ 2)) t := by
    intro t ht
    have hs : HasDerivAt (fun x => ∑ j ∈ Finset.Icc 1 k, 1 / ((j : ℝ) - x))
        (∑ j ∈ Finset.Icc 1 k, 1 / ((j : ℝ) - t) ^ 2) t := by
      refine HasDerivAt.fun_sum fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hjt : (j : ℝ) - t ≠ 0 := by
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
        have : 0 < (j : ℝ) - t := by linarith [ht.2]
        exact this.ne'
      have h1 : HasDerivAt (fun x : ℝ => (j : ℝ) - x) (-1) t := by simpa using (hasDerivAt_id t).const_sub (j : ℝ)
      exact ((hasDerivAt_const t (1 : ℝ)).div h1 hjt).congr_deriv (by ring)
    have hmul := (hd1 t ht).neg.mul hs
    exact hmul.congr_deriv (by dsimp only [Pi.neg_apply]; ring)
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) (cont_P k).continuousOn ?_ ?_ ?_
  · rw [interior_Icc]
    exact fun t ht => (hd1 t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    have hder_eq : Set.EqOn (deriv P) (fun x => - P x * ∑ j ∈ Finset.Icc 1 k, 1 / ((j : ℝ) - x)) (Set.Ioo 0 1) :=
      fun t ht => (hd1 t ht).deriv
    intro t ht
    exact ((hd2 t ht).congr_of_eventuallyEq (hder_eq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht))).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    have hder_eq : Set.EqOn (deriv P) (fun x => - P x * ∑ j ∈ Finset.Icc 1 k, 1 / ((j : ℝ) - x)) (Set.Ioo 0 1) :=
      fun x hx => (hd1 x hx).deriv
    have h2 : deriv (deriv P) t = P t * ((∑ j ∈ Finset.Icc 1 k, 1 / ((j : ℝ) - t)) ^ 2 -
        ∑ j ∈ Finset.Icc 1 k, 1 / ((j : ℝ) - t) ^ 2) :=
      ((hd2 t ht).congr_of_eventuallyEq (hder_eq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht))).deriv
    change 0 ≤ deriv^[2] P t
    rw [Function.iterate_succ_apply', Function.iterate_one, h2]
    apply mul_nonneg (hP_pos t ht).le
    have hnn : ∀ j ∈ Finset.Icc 1 k, 0 ≤ 1 / ((j : ℝ) - t) := by
      intro j hj; rw [Finset.mem_Icc] at hj
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      exact div_nonneg zero_le_one (by linarith [ht.2])
    -- Simple: (∑ a_j)^2 - ∑ a_j^2 ≥ 0 since a_j ≥ 0!
    rw [sub_nonneg]
    calc ∑ j ∈ Finset.Icc 1 k, 1 / ((j : ℝ) - t) ^ 2
        = ∑ j ∈ Finset.Icc 1 k, (1 / ((j : ℝ) - t)) ^ 2 :=
          Finset.sum_congr rfl fun j _ => (one_div_pow _ 2).symm
      _ ≤ (∑ j ∈ Finset.Icc 1 k, 1 / ((j : ℝ) - t)) ^ 2 := by
          have hgen : ∀ s : Finset ℕ, (∀ j ∈ s, 0 ≤ 1 / ((j : ℝ) - t)) →
              ∑ j ∈ s, (1 / ((j : ℝ) - t)) ^ 2 ≤ (∑ j ∈ s, 1 / ((j : ℝ) - t)) ^ 2 := by
            intro s hs; induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              have ha_nn : 0 ≤ 1 / ((a : ℝ) - t) := hs a (Finset.mem_insert_self a s)
              have hs_nn : 0 ≤ ∑ j ∈ s, 1 / ((j : ℝ) - t) :=
                Finset.sum_nonneg fun j hj => hs j (Finset.mem_insert_of_mem hj)
              have hih := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
              nlinarith
          exact hgen (Finset.Icc 1 k) hnn

private lemma H_le_one_add_log (k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range k, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤ 1 + Real.log (k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div hk1.ne' hk0.ne', show ((k + 1 : ℕ) : ℝ) / (k : ℝ) = ((k : ℝ) / ((k : ℝ) + 1))⁻¹ by
        push_cast; field_simp]
      rw [Real.log_inv]
      have h := Real.add_one_le_exp (-1 / ((k + 1 : ℕ) : ℝ))
      have heq : 1 + (-1 / ((k + 1 : ℕ) : ℝ)) = (k : ℝ) / ((k : ℝ) + 1) := by push_cast; field_simp; ring
      have hlog : Real.log (1 + (-1 / ((k + 1 : ℕ) : ℝ))) ≤ -1 / ((k + 1 : ℕ) : ℝ) := by
        have hpos : 0 < 1 + (-1 / ((k + 1 : ℕ) : ℝ)) := by rw [heq]; positivity
        linarith [Real.log_le_log hpos (by linarith : 1 + (-1 / ((k + 1 : ℕ) : ℝ)) ≤ Real.exp (-1 / ((k + 1 : ℕ) : ℝ))),
          Real.log_exp (-1 / ((k + 1 : ℕ) : ℝ))]
      rw [heq] at hlog; push_cast at hlog ⊢
      linarith [show -(-1 / ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) by ring]
    linarith

private lemma uk_mul_H_mono_ge6 (k : ℕ) (hk : 6 ≤ k) :
    let P : ℕ → ℝ → ℝ := fun m t => ∏ j ∈ Finset.Icc 1 m, (1 - t / (j : ℝ))
    let H : ℕ → ℝ := fun m => ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)
    (∫ t in (0 : ℝ)..1, P k t) * H k ≤ (∫ t in (0 : ℝ)..1, P (k + 1) t) * H (k + 1) := by
  intro P H
  have hP_cont : ∀ m : ℕ, Continuous (P m) := cont_P
  have hP_nn : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P m t := by
    intro m t ⟨_, ht1⟩; apply Finset.prod_nonneg; intro j hj; rw [Finset.mem_Icc] at hj
    have : t / (j : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast (show 0 < j by omega))]; exact le_trans ht1 (by exact_mod_cast hj.1)
    linarith
  have hHk_eq : H (k + 1) = H k + 1 / ((k + 1 : ℕ) : ℝ) := Finset.sum_range_succ _ k
  have hH6 : (49 / 20 : ℝ) ≤ H k := by
    have hsub : H 6 ≤ H k := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hk) (fun _ _ _ => by positivity)
    have h6v : H 6 = 49 / 20 := by dsimp only [H]; norm_num [Finset.sum_range_succ]
    rw [h6v] at hsub; exact hsub
  have hHk_pos : 0 < H k := by linarith
  have hdiff : (∫ t in (0 : ℝ)..1, P (k + 1) t) * H (k + 1) - (∫ t in (0 : ℝ)..1, P k t) * H k =
      (1 / ((k + 1 : ℕ) : ℝ)) * ((∫ t in (0 : ℝ)..1, (1 - H k * t) * P k t) -
        (1 / ((k + 1 : ℕ) : ℝ)) * (∫ t in (0 : ℝ)..1, t * P k t)) := by
    rw [← intervalIntegral.integral_mul_const (H (k + 1)) (P (k + 1)),
      ← intervalIntegral.integral_mul_const (H k) (P k),
      ← intervalIntegral.integral_sub (μ := MeasureTheory.volume)
        (f := fun t => P (k + 1) t * H (k + 1)) (g := fun t => P k t * H k)
        (((hP_cont (k + 1)).mul continuous_const).intervalIntegrable 0 1)
        (((hP_cont k).mul continuous_const).intervalIntegrable 0 1),
      ← intervalIntegral.integral_const_mul (1 / ((k + 1 : ℕ) : ℝ)) (fun t => t * P k t),
      ← intervalIntegral.integral_sub (μ := MeasureTheory.volume)
        (f := fun t => (1 - H k * t) * P k t) (g := fun t => (1 / ((k + 1 : ℕ) : ℝ)) * (t * P k t))
        (((continuous_const.sub (continuous_const.mul continuous_id)).mul (hP_cont k)).intervalIntegrable 0 1)
        (((continuous_id.mul (hP_cont k)).const_mul _).intervalIntegrable 0 1),
      ← intervalIntegral.integral_const_mul (1 / ((k + 1 : ℕ) : ℝ))]
    apply intervalIntegral.integral_congr; intro t _
    dsimp only
    have hPstep : P (k + 1) t = P k t * (1 - t / ((k + 1 : ℕ) : ℝ)) :=
      Finset.prod_Icc_succ_top (f := fun j => 1 - t / (j : ℝ)) (by omega : 1 ≤ k + 1)
    rw [hPstep, hHk_eq]; ring
  have hterm1 : (1 / (2 * Real.exp 1 * (k : ℝ))) ≤ ∫ t in (0 : ℝ)..1, (1 - H k * t) * P k t := by
    let q : ℝ → ℝ := fun t => P k t * Real.exp (H k * t)
    let c : ℝ := 1 / H k
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 / 2 := by rw [div_le_div_iff₀ hHk_pos (by norm_num)]; linarith
    have hq_anti : AntitoneOn q (Set.Icc (0 : ℝ) 1) := by
      have hq_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          q t = ∏ j ∈ Finset.Icc 1 k, ((1 - t / (j : ℝ)) * Real.exp (t / (j : ℝ))) := by
        intro t _
        dsimp only [q, P, H]
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
        congr 2; rw [Finset.sum_mul]
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
        · intro i₁ _ i₂ _ h; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, by rw [Finset.mem_range]; omega, by omega⟩
        · intro i _; ring
      intro x hx y hy hxy
      rw [hq_eq x hx, hq_eq y hy]
      apply Finset.prod_le_prod
      · intro j hj; rw [Finset.mem_Icc] at hj
        have : y / (j : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast (show 0 < j by omega))]; exact le_trans hy.2 (by exact_mod_cast hj.1)
        exact mul_nonneg (by linarith) (Real.exp_pos _).le
      · intro j hj; rw [Finset.mem_Icc] at hj
        have hf : AntitoneOn (fun u : ℝ => (1 - u) * Real.exp u) (Set.Icc 0 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
            (((continuous_const.sub continuous_id).mul Real.continuous_exp).continuousOn) ?_ ?_
          · intro u _
            exact (((hasDerivAt_id u).const_sub 1).mul (Real.hasDerivAt_exp u)).differentiableAt.differentiableWithinAt
          · rw [interior_Icc]; intro u hu
            have hd : HasDerivAt (fun u : ℝ => (1 - u) * Real.exp u) (-u * Real.exp u) u :=
              (((hasDerivAt_id u).const_sub 1).mul (Real.hasDerivAt_exp u)).congr_deriv (by dsimp only [id]; ring)
            rw [hd.deriv]; nlinarith [Real.exp_pos u, hu.1]
        have hx' : x / (j : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hx.1 (by positivity), (div_le_one (by exact_mod_cast (show 0 < j by omega))).mpr (le_trans hx.2 (by exact_mod_cast hj.1))⟩
        have hy' : y / (j : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hy.1 (by positivity), (div_le_one (by exact_mod_cast (show 0 < j by omega))).mpr (le_trans hy.2 (by exact_mod_cast hj.1))⟩
        exact hf hx' hy' (div_le_div_of_nonneg_right hxy (by positivity))
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        q c * ((1 - H k * t) * Real.exp (-H k * t)) ≤ (1 - H k * t) * P k t := by
      intro t ht
      have hPeq : P k t = q t * Real.exp (-H k * t) := by
        dsimp only [q]; rw [mul_assoc, ← Real.exp_add]; simp
      rw [hPeq]
      have hsign : 0 ≤ (1 - H k * t) * (q t - q c) := by
        by_cases htc : t ≤ c
        · exact mul_nonneg (by have := mul_le_mul_of_nonneg_left htc hHk_pos.le; dsimp only [c] at this; field_simp at this; linarith)
            (sub_nonneg.mpr (hq_anti ht ⟨hc0.le, by linarith⟩ htc))
        · push Not at htc
          exact mul_nonneg_of_nonpos_of_nonpos
            (by have := mul_le_mul_of_nonneg_left htc.le hHk_pos.le; dsimp only [c] at this; field_simp at this; linarith)
            (sub_nonpos.mpr (hq_anti ⟨hc0.le, by linarith⟩ ht htc.le))
      have := mul_nonneg hsign (Real.exp_pos (-H k * t)).le
      linarith
    have hint_e : (∫ t in (0 : ℝ)..1, (1 - H k * t) * Real.exp (-H k * t)) = Real.exp (-H k) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => t * Real.exp (-H k * t))
        (f' := fun t : ℝ => (1 - H k * t) * Real.exp (-H k * t)) (a := 0) (b := 1)
        (fun t _ => by
          have h1 := (hasDerivAt_id t).mul (((hasDerivAt_id t).const_mul (-H k)).exp)
          exact h1.congr_deriv (by dsimp only [id]; ring))
        (((continuous_const.sub (continuous_const.mul continuous_id)).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
      simpa using h
    have hqc : (1 / 2 : ℝ) ≤ q c := by
      have hlog_lb : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.exp (-x - x ^ 2) ≤ 1 - x := by
        intro x hx0 hx1
        have hpos : 0 < 1 - x := by linarith
        suffices -x - x ^ 2 ≤ Real.log (1 - x) by
          simpa [Real.exp_log hpos] using Real.exp_le_exp.mpr this
        have hmono : MonotoneOn (fun u : ℝ => Real.log (1 - u) + u + u ^ 2) (Set.Icc 0 (1 / 2)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
          · exact (((continuous_const.sub continuous_id).continuousOn.log fun u hu => (sub_pos.mpr (by linarith [hu.2] : u < 1)).ne').add continuousOn_id).add (continuousOn_pow 2)
          · rw [interior_Icc]; intro u hu
            have h1 : HasDerivAt (fun z : ℝ => 1 - z) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
            have h2 := (h1.log (by linarith [hu.2] : 1 - u ≠ 0)).add (hasDerivAt_id u) |>.add (hasDerivAt_pow 2 u)
            exact h2.differentiableAt.differentiableWithinAt
          · rw [interior_Icc]; intro u hu
            have h1 : HasDerivAt (fun z : ℝ => 1 - z) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
            have h2 : HasDerivAt (fun u : ℝ => Real.log (1 - u) + u + u ^ 2) (-1 / (1 - u) + 1 + 2 * u) u :=
              (((h1.log (by linarith [hu.2] : 1 - u ≠ 0)).add (hasDerivAt_id u)).add (hasDerivAt_pow 2 u)).congr_deriv (by ring)
            rw [h2.deriv]; have h1u : 0 < 1 - u := by linarith [hu.2]
            field_simp [h1u.ne']; nlinarith [hu.1, hu.2]
        have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
        norm_num at h0; linarith
      have hfac : ∀ j ∈ Finset.Icc 1 k, Real.exp (-(c / (j : ℝ)) ^ 2) ≤ (1 - c / (j : ℝ)) * Real.exp (c / (j : ℝ)) := by
        intro j hj; rw [Finset.mem_Icc] at hj
        have h0 : 0 ≤ c / (j : ℝ) := div_nonneg hc0.le (by positivity)
        have h1 : c / (j : ℝ) ≤ 1 / 2 := le_trans (div_le_self hc0.le (by exact_mod_cast hj.1)) hc1
        calc Real.exp (-(c / (j : ℝ)) ^ 2)
            = Real.exp (-(c / (j : ℝ)) - (c / (j : ℝ)) ^ 2) * Real.exp (c / (j : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ (1 - c / (j : ℝ)) * Real.exp (c / (j : ℝ)) :=
              mul_le_mul_of_nonneg_right (hlog_lb _ h0 h1) (Real.exp_pos _).le
      have hq_eq : q c = ∏ j ∈ Finset.Icc 1 k, ((1 - c / (j : ℝ)) * Real.exp (c / (j : ℝ))) := by
        dsimp only [q, P, H]
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
        congr 2; rw [Finset.sum_mul]
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
        · intro i₁ _ i₂ _ h; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, by rw [Finset.mem_range]; omega, by omega⟩
        · intro i _; ring
      have hinv2 : ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
        have htel : ∀ m : ℕ, 1 ≤ m → ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
            have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
            have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
            have : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
              push_cast; field_simp; nlinarith
            linarith
        linarith [htel k (by omega), (show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity)]
      rw [hq_eq]
      calc (1 / 2 : ℝ) ≤ 1 - 2 * c ^ 2 := by nlinarith
        _ ≤ Real.exp (-2 * c ^ 2) := by linarith [Real.add_one_le_exp (-2 * c ^ 2)]
        _ ≤ Real.exp (∑ j ∈ Finset.Icc 1 k, -(c / (j : ℝ)) ^ 2) := by
            apply Real.exp_le_exp.mpr
            rw [Finset.sum_neg_distrib]
            have heq : ∑ j ∈ Finset.Icc 1 k, (c / (j : ℝ)) ^ 2 = c ^ 2 * ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ) ^ 2 := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
            rw [heq]; nlinarith
        _ = ∏ j ∈ Finset.Icc 1 k, Real.exp (-(c / (j : ℝ)) ^ 2) := Real.exp_sum _ _
        _ ≤ ∏ j ∈ Finset.Icc 1 k, ((1 - c / (j : ℝ)) * Real.exp (c / (j : ℝ))) :=
            Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) hfac
    have hek : 1 / (Real.exp 1 * (k : ℝ)) ≤ Real.exp (-H k) := by
      have hlog := H_le_one_add_log k (by omega)
      have h1 : Real.exp (-(1 + Real.log (k : ℝ))) ≤ Real.exp (-H k) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(1 + Real.log (k : ℝ))) = 1 / (Real.exp 1 * (k : ℝ)) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < (k : ℝ))]
        field_simp
      linarith
    calc 1 / (2 * Real.exp 1 * (k : ℝ))
        = (1 / 2) * (1 / (Real.exp 1 * (k : ℝ))) := by ring
      _ ≤ q c * Real.exp (-H k) := mul_le_mul hqc hek (by positivity) (by linarith)
      _ = ∫ t in (0 : ℝ)..1, q c * ((1 - H k * t) * Real.exp (-H k * t)) := by
          rw [intervalIntegral.integral_const_mul, hint_e]
      _ ≤ ∫ t in (0 : ℝ)..1, (1 - H k * t) * P k t :=
          intervalIntegral.integral_mono_on zero_le_one
            ((((continuous_const.sub (continuous_const.mul continuous_id)).mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_id))).const_mul _).intervalIntegrable 0 1)
            (((continuous_const.sub (continuous_const.mul continuous_id)).mul (hP_cont k)).intervalIntegrable 0 1)
            hpt
  have hterm2 : (1 / ((k + 1 : ℕ) : ℝ)) * (∫ t in (0 : ℝ)..1, t * P k t) ≤
      1 / (((k + 1 : ℕ) : ℝ) * H k ^ 2) := by
    have hP_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, t * P k t ≤ t * Real.exp (-H k * t) := by
      intro t ht
      apply mul_le_mul_of_nonneg_left _ ht.1
      have h1 : P k t ≤ ∏ j ∈ Finset.Icc 1 k, Real.exp (-(t / (j : ℝ))) := by
        apply Finset.prod_le_prod
        · intro j hj; rw [Finset.mem_Icc] at hj
          have : t / (j : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast (show 0 < j by omega))]; exact le_trans ht.2 (by exact_mod_cast hj.1)
          linarith
        · intro j _; linarith [Real.add_one_le_exp (-(t / (j : ℝ)))]
      rw [← Real.exp_sum] at h1
      have hsum : ∑ j ∈ Finset.Icc 1 k, -(t / (j : ℝ)) = -H k * t := by
        rw [Finset.sum_neg_distrib]; dsimp only [H]
        rw [neg_mul, Finset.sum_mul]; congr 1
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · intro j₁ h₁ j₂ h₂ h; rw [Finset.mem_Icc] at h₁ h₂; omega
        · intro i hi; rw [Finset.mem_range] at hi; exact ⟨i + 1, by rw [Finset.mem_Icc]; omega, by omega⟩
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega]; ring
      rwa [hsum] at h1
    have hint_t : (∫ t in (0 : ℝ)..1, t * Real.exp (-H k * t)) ≤ 1 / H k ^ 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => -(t / H k + 1 / H k ^ 2) * Real.exp (-H k * t))
        (f' := fun t : ℝ => t * Real.exp (-H k * t)) (a := 0) (b := 1)
        (fun t _ => by
          have h1 := (((hasDerivAt_id t).div_const (H k)).add_const (1 / H k ^ 2)).neg.mul
            (((hasDerivAt_id t).const_mul (-H k)).exp)
          exact h1.congr_deriv (by dsimp only [id, Pi.neg_apply, Pi.mul_apply]; field_simp [hHk_pos.ne']; ring))
        ((continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
      rw [h]; simp only [zero_div, zero_add, mul_zero, Real.exp_zero, mul_one, neg_mul, sub_neg_eq_add]
      have : 0 ≤ (1 / H k + 1 / H k ^ 2) * Real.exp (-H k) := by positivity
      linarith
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      ((continuous_id.mul (hP_cont k)).intervalIntegrable 0 1)
      ((continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1) hP_le
    calc (1 / ((k + 1 : ℕ) : ℝ)) * (∫ t in (0 : ℝ)..1, t * P k t)
        ≤ (1 / ((k + 1 : ℕ) : ℝ)) * (1 / H k ^ 2) := mul_le_mul_of_nonneg_left (le_trans hle hint_t) (by positivity)
      _ = 1 / (((k + 1 : ℕ) : ℝ) * H k ^ 2) := by ring
  have hcmp : 1 / (((k + 1 : ℕ) : ℝ) * H k ^ 2) ≤ 1 / (2 * Real.exp 1 * (k : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hHk2 : (6 : ℝ) ≤ H k ^ 2 := by nlinarith
    push_cast; nlinarith
  have hpos : 0 ≤ (1 / ((k + 1 : ℕ) : ℝ)) * ((∫ t in (0 : ℝ)..1, (1 - H k * t) * P k t) -
      (1 / ((k + 1 : ℕ) : ℝ)) * (∫ t in (0 : ℝ)..1, t * P k t)) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

private lemma uk_le_inv_H (k : ℕ) (hk : 1 ≤ k) :
    (∫ t in (0 : ℝ)..1, ∏ j ∈ Finset.Icc 1 k, (1 - t / (j : ℝ))) ≤
      1 / (∑ j ∈ Finset.range k, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
  let Hk := ∑ j ∈ Finset.range k, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)
  have hHk_pos : 0 < Hk := Finset.sum_pos (fun _ _ => by positivity) (Finset.nonempty_range_iff.mpr (by omega))
  have hP_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∏ j ∈ Finset.Icc 1 k, (1 - t / (j : ℝ)) ≤ Real.exp (-Hk * t) := by
    intro t ht
    have h1 : ∏ j ∈ Finset.Icc 1 k, (1 - t / (j : ℝ)) ≤ ∏ j ∈ Finset.Icc 1 k, Real.exp (-(t / (j : ℝ))) := by
      apply Finset.prod_le_prod
      · intro j hj; rw [Finset.mem_Icc] at hj
        have : t / (j : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast (show 0 < j by omega))]; exact le_trans ht.2 (by exact_mod_cast hj.1)
        linarith
      · intro j _; linarith [Real.add_one_le_exp (-(t / (j : ℝ)))]
    rw [← Real.exp_sum] at h1
    have hsum : ∑ j ∈ Finset.Icc 1 k, -(t / (j : ℝ)) = -Hk * t := by
      rw [Finset.sum_neg_distrib]; dsimp only [Hk]
      rw [neg_mul, Finset.sum_mul]; congr 1
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ h₁ j₂ h₂ h; rw [Finset.mem_Icc] at h₁ h₂; omega
      · intro i hi; rw [Finset.mem_range] at hi; exact ⟨i + 1, by rw [Finset.mem_Icc]; omega, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega]; ring
    rwa [hsum] at h1
  have hint_e : (∫ t in (0 : ℝ)..1, Real.exp (-Hk * t)) = (1 - Real.exp (-Hk)) / Hk := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -Real.exp (-Hk * t) / Hk)
      (f' := fun t : ℝ => Real.exp (-Hk * t)) (a := 0) (b := 1)
      (fun t _ => by
        have h1 := (((hasDerivAt_id t).const_mul (-Hk)).exp).neg.div_const Hk
        exact h1.congr_deriv (by dsimp only [id]; field_simp [hHk_pos.ne']))
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    rw [h]; simp; ring
  have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((cont_P k).intervalIntegrable 0 1)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1) hP_le
  dsimp only [Function.comp_apply, Pi.mul_apply, id] at hle
  rw [hint_e] at hle
  calc _ ≤ (1 - Real.exp (-Hk)) / Hk := hle
    _ ≤ 1 / Hk := div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-Hk)]) hHk_pos.le

private lemma midpoint_le_integral_of_convexOn (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Icc 0 1) f)
    (hc : Continuous f) (N : ℕ) (hN : 1 ≤ N) :
    (∑ i ∈ Finset.range N, f (((i : ℝ) + 1 / 2) / (N : ℝ))) / (N : ℝ) ≤ ∫ t in (0 : ℝ)..1, f t := by
  have hNp : (0 : ℝ) < (N : ℝ) := by positivity
  have hsplit : ∫ t in (0 : ℝ)..1, f t =
      ∑ i ∈ Finset.range N, ∫ t in ((i : ℝ) / (N : ℝ))..(((i + 1 : ℕ) : ℝ) / (N : ℝ)), f t := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (f := f) (a := fun i => (i : ℝ) / (N : ℝ))
      (fun i _ => hc.intervalIntegrable _ _) (n := N)
    simpa [div_self hNp.ne'] using this.symm
  rw [hsplit, Finset.sum_div]
  apply Finset.sum_le_sum; intro i hi; rw [Finset.mem_range] at hi
  set a : ℝ := (i : ℝ) / (N : ℝ)
  set b : ℝ := ((i + 1 : ℕ) : ℝ) / (N : ℝ)
  set m : ℝ := ((i : ℝ) + 1 / 2) / (N : ℝ)
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hNp.le
  have hba : b - a = 1 / (N : ℝ) := by dsimp only [a, b]; push_cast; ring
  have hpair : ∫ t in a..b, f t = ∫ u in (0 : ℝ)..(1 / (2 * (N : ℝ))), (f (m - u) + f (m + u)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) (f := f) (a := a) (b := m) (c := b)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    rw [← h1]
    have hL : ∫ t in a..m, f t = ∫ u in (0 : ℝ)..(1 / (2 * (N : ℝ))), f (m - u) := by
      have := intervalIntegral.integral_comp_sub_left f m (a := 0) (b := 1 / (2 * (N : ℝ)))
      rw [show m - 1 / (2 * (N : ℝ)) = a by dsimp only [m, a]; field_simp; ring,
        show m - 0 = m by ring] at this
      exact this.symm
    have hR : ∫ t in m..b, f t = ∫ u in (0 : ℝ)..(1 / (2 * (N : ℝ))), f (m + u) := by
      have := intervalIntegral.integral_comp_add_left f m (a := 0) (b := 1 / (2 * (N : ℝ)))
      rw [show m + 0 = m by ring,
        show m + 1 / (2 * (N : ℝ)) = b by dsimp only [m, b]; push_cast; field_simp; ring] at this
      exact this.symm
    rw [hL, hR]
    exact (intervalIntegral.integral_add (μ := MeasureTheory.volume)
      ((hc.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      ((hc.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)).symm
  rw [hpair]
  calc f m / (N : ℝ)
      = ∫ _ in (0 : ℝ)..(1 / (2 * (N : ℝ))), (2 * f m) := by simp; field_simp
    _ ≤ ∫ u in (0 : ℝ)..(1 / (2 * (N : ℝ))), (f (m - u) + f (m + u)) := by
        apply intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
          (((hc.comp (continuous_const.sub continuous_id)).add (hc.comp (continuous_const.add continuous_id))).intervalIntegrable _ _)
        intro u ⟨hu0, hu1⟩
        have hmem1 : m - u ∈ Set.Icc (0 : ℝ) 1 := by
          constructor
          · have : 0 ≤ a := div_nonneg (Nat.cast_nonneg i) hNp.le
            have : m - 1 / (2 * (N : ℝ)) = a := by dsimp only [m, a]; field_simp; ring
            linarith
          · have : m ≤ 1 := (div_le_one hNp).mpr (by
              have : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hi
              linarith)
            linarith
        have hmem2 : m + u ∈ Set.Icc (0 : ℝ) 1 := by
          constructor
          · have : 0 ≤ m := by positivity
            linarith
          · have : b ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast hi)
            have : m + 1 / (2 * (N : ℝ)) = b := by dsimp only [m, b]; push_cast; field_simp; ring
            linarith
        have hconv := hf.2 hmem1 hmem2 (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (by norm_num)
        simp only [smul_eq_mul] at hconv
        rw [show (1 / 2 : ℝ) * (m - u) + 1 / 2 * (m + u) = m by ring] at hconv
        dsimp only [Pi.add_apply, Function.comp_apply, Pi.sub_apply, id_eq]
        linarith

private lemma integral_le_trapezoid_of_convexOn (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Icc 0 1) f)
    (hc : Continuous f) (N : ℕ) (hN : 1 ≤ N) :
    ∫ t in (0 : ℝ)..1, f t ≤
      (f 0 + 2 * (∑ i ∈ Finset.Ico 1 N, f ((i : ℝ) / (N : ℝ))) + f 1) / (2 * (N : ℝ)) := by
  have hNp : (0 : ℝ) < (N : ℝ) := by positivity
  have hsplit : ∫ t in (0 : ℝ)..1, f t =
      ∑ i ∈ Finset.range N, ∫ t in ((i : ℝ) / (N : ℝ))..(((i + 1 : ℕ) : ℝ) / (N : ℝ)), f t := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (f := f) (a := fun i => (i : ℝ) / (N : ℝ))
      (fun i _ => hc.intervalIntegrable _ _) (n := N)
    simpa [div_self hNp.ne'] using this.symm
  rw [hsplit]
  have hseg : ∀ i ∈ Finset.range N,
      ∫ t in ((i : ℝ) / (N : ℝ))..(((i + 1 : ℕ) : ℝ) / (N : ℝ)), f t ≤
        (f ((i : ℝ) / (N : ℝ)) + f (((i + 1 : ℕ) : ℝ) / (N : ℝ))) / (2 * (N : ℝ)) := by
    intro i hi; rw [Finset.mem_range] at hi
    set a : ℝ := (i : ℝ) / (N : ℝ)
    set b : ℝ := ((i + 1 : ℕ) : ℝ) / (N : ℝ)
    have hch : ∫ t in a..b, f t = ∫ s in (0 : ℝ)..1, (1 / (N : ℝ)) * f ((1 - s) * a + s * b) := by
      rw [intervalIntegral.integral_const_mul]
      have hsub := intervalIntegral.integral_comp_mul_add (f := f) (a := 0) (b := 1) (c := 1 / (N : ℝ)) (d := a) (by positivity)
      rw [show (1 / (N : ℝ)) * 0 + a = a by ring,
        show (1 / (N : ℝ)) * 1 + a = b by dsimp only [a, b]; push_cast; ring,
        smul_eq_mul, one_div, inv_inv] at hsub
      have heq : (fun s : ℝ => f ((N : ℝ)⁻¹ * s + a)) = (fun s : ℝ => f ((1 - s) * a + s * b)) := by
        funext s; congr 1; dsimp only [a, b]; push_cast; ring
      rw [heq] at hsub
      have hNne : (N : ℝ) ≠ 0 := hNp.ne'
      have := congrArg ((N : ℝ)⁻¹ * ·) hsub
      simpa [← mul_assoc, inv_mul_cancel₀ hNne, one_div] using this.symm
    rw [hch]
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg i) hNp.le,
      (div_le_one hNp).mpr (by exact_mod_cast (show i ≤ N by omega))⟩
    have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hNp.le,
      (div_le_one hNp).mpr (by exact_mod_cast hi)⟩
    calc ∫ s in (0 : ℝ)..1, (1 / (N : ℝ)) * f ((1 - s) * a + s * b)
        ≤ ∫ s in (0 : ℝ)..1, (1 / (N : ℝ)) * ((1 - s) * f a + s * f b) := by
          apply intervalIntegral.integral_mono_on zero_le_one
            ((hc.comp (((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const))).const_mul _ |>.intervalIntegrable 0 1)
            ((((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const)).const_mul _ |>.intervalIntegrable 0 1)
          intro s ⟨hs0, hs1⟩
          change (1 / (N : ℝ)) * f ((1 - s) * a + s * b) ≤ (1 / (N : ℝ)) * ((1 - s) * f a + s * f b)
          exact mul_le_mul_of_nonneg_left (hf.2 ha_mem hb_mem (by linarith) hs0 (by ring)) (by positivity)
      _ = (f a + f b) / (2 * (N : ℝ)) := by
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s : ℝ => (1 / (N : ℝ)) * ((s - s ^ 2 / 2) * f a + (s ^ 2 / 2) * f b))
            (f' := fun s : ℝ => (1 / (N : ℝ)) * ((1 - s) * f a + s * f b)) (a := 0) (b := 1)
            (fun s _ => by
              have h1 := ((((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).mul_const (f a)).add
                (((hasDerivAt_pow 2 s).div_const 2).mul_const (f b))).const_mul (1 / (N : ℝ))
              exact h1.congr_deriv (by ring))
            ((((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const)).const_mul _ |>.intervalIntegrable 0 1)
          rw [h]; norm_num; ring
  calc _ ≤ ∑ i ∈ Finset.range N, (f ((i : ℝ) / (N : ℝ)) + f (((i + 1 : ℕ) : ℝ) / (N : ℝ))) / (2 * (N : ℝ)) :=
        Finset.sum_le_sum hseg
    _ = (f 0 + 2 * (∑ i ∈ Finset.Ico 1 N, f ((i : ℝ) / (N : ℝ))) + f 1) / (2 * (N : ℝ)) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        congr 1
        have h1 : ∑ i ∈ Finset.range N, f ((i : ℝ) / (N : ℝ)) =
            f 0 + ∑ i ∈ Finset.Ico 1 N, f ((i : ℝ) / (N : ℝ)) := by
          rw [← Finset.sum_range_add_sum_Ico (f := fun i => f ((i : ℝ) / (N : ℝ))) hN]; simp
        have h2 : ∑ i ∈ Finset.range N, f (((i + 1 : ℕ) : ℝ) / (N : ℝ)) =
            (∑ i ∈ Finset.Ico 1 N, f ((i : ℝ) / (N : ℝ))) + f 1 := by
          have : ∑ i ∈ Finset.range N, f (((i + 1 : ℕ) : ℝ) / (N : ℝ)) =
              ∑ j ∈ Finset.Ico 1 (N + 1), f ((j : ℝ) / (N : ℝ)) := by
            refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
            · intro i₁ _ i₂ _ h; omega
            · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - 1, by rw [Finset.mem_range]; omega, by omega⟩
          rw [this, Finset.sum_Ico_succ_top hN, div_self hNp.ne']
        linarith

/-! ### Part 4: Certified Nat midpoint/trapezoid table for k = 1..99 and p = 0, r = 0 -/

private lemma p0_r0_table_chk :
    let ulLit : List ℕ := [1000000, 500000, 416503, 374755, 348311, 329520, 315218, 303823, 294443, 286530, 279726, 273785, 268533, 263842, 259614, 255775, 252267, 249042, 246062, 243298, 240722, 238313, 236054, 233928, 231922, 230025, 228227, 226519, 224893, 223344, 221863, 220447, 219091, 217789, 216539, 215337, 214180, 213064, 211988, 210949, 209944, 208972, 208032, 207120, 206236, 205378, 204544, 203735, 202947, 202182, 201436, 200710, 200002, 199312, 198639, 197982, 197341, 196714, 196102, 195503, 194918, 194345, 193784, 193236, 192698, 192171, 191655, 191149, 190653, 190166, 189688, 189219, 188759, 188307, 187863, 187427, 186998, 186576, 186162, 185754, 185354, 184959, 184571, 184189, 183813, 183443, 183078, 182719, 182366, 182017, 181673, 181335, 181001, 180672, 180347, 180027, 179711, 179399, 179092, 178788]
    let uhLit : List ℕ := [968750, 500000, 416993, 375490, 349210, 330541, 316338, 305025, 295715, 287863, 281114, 275223, 270016, 265366, 261176, 257373, 253898, 250704, 247753, 245016, 242467, 240083, 237848, 235744, 233761, 231884, 230106, 228418, 226811, 225279, 223816, 222417, 221077, 219791, 218557, 217370, 216227, 215126, 214063, 213038, 212046, 211087, 210159, 209259, 208387, 207541, 206719, 205921, 205145, 204389, 203654, 202939, 202241, 201561, 200898, 200251, 199619, 199001, 198398, 197809, 197232, 196668, 196117, 195576, 195047, 194529, 194021, 193523, 193034, 192555, 192085, 191624, 191171, 190727, 190290, 189861, 189439, 189025, 188618, 188217, 187823, 187436, 187054, 186679, 186309, 185946, 185587, 185235, 184887, 184544, 184207, 183875, 183547, 183224, 182905, 182590, 182280, 181974, 181673, 181375]
    let hhLit : List ℕ := [0, 1000000, 1500000, 1833334, 2083334, 2283334, 2450001, 2592859, 2717859, 2828971, 2928971, 3019881, 3103215, 3180139, 3251568, 3318235, 3380735, 3439559, 3495115, 3547747, 3597747, 3645367, 3690822, 3734301, 3775968, 3815968, 3854430, 3891468, 3927183, 3961666, 3995000, 4027259, 4058509, 4088813, 4118225, 4146797, 4174575, 4201603, 4227919, 4253561, 4278561, 4302952, 4326762, 4350018, 4372746, 4394969, 4416709, 4437986, 4458820, 4479229, 4499229, 4518837, 4538068, 4556936, 4575455, 4593637, 4611495, 4629039, 4646281, 4663231, 4679898, 4696292, 4712422, 4728296, 4743921, 4759306, 4774458, 4789384, 4804090, 4818583, 4832869, 4846954, 4860843, 4874542, 4888056, 4901390, 4914548, 4927536, 4940357, 4953016, 4965516, 4977862, 4990058, 5002107, 5014012, 5025777, 5037405, 5048900, 5060264, 5071500, 5082612, 5093602, 5104472, 5115225, 5125864, 5136391, 5146808, 5157118, 5167323, 5177425]
    ∀ k : ℕ, 8 ≤ k → k ≤ 99 →
      (k - 1) * (k - 1) *
        (((List.range (k - 1)).map fun i =>
          let j := i + 1
          (uhLit.getD j 0 * uhLit.getD (k - j) 0 + j * (k - j) - 1) / (j * (k - j))).sum) * 1000000 * k +
        (k + 1) * (k + 2) * (hhLit.getD k 0 - 2 * 1000000) * uhLit.getD k 0 * uhLit.getD k 0 ≤
        2 * (k - 1) * ulLit.getD k 0 * (k + 1) * k *
        ((((List.range (k - 2)).map fun i =>
          let j := i + 2
          ((j - 1) * ulLit.getD (k - j) 0 * 1000000) / (j * (j + 1) * (k - j))).sum) +
          ((k - 1) * (1000000 * 1000000)) / (k * (k + 1) * (k + 1))) := by
  intro ulLit uhLit hhLit
  let chkK_lit : ℕ → Bool := fun k =>
    let uk_l := ulLit.getD k 0
    let uk_h := uhLit.getD k 0
    let hk_h := hhLit.getD k 0
    let e_hi := ((List.range (k - 1)).map fun i =>
      let j := i + 1
      (uhLit.getD j 0 * uhLit.getD (k - j) 0 + j * (k - j) - 1) / (j * (k - j))).sum
    let b1_lo := ((List.range (k - 2)).map fun i =>
      let j := i + 2
      ((j - 1) * ulLit.getD (k - j) 0 * 1000000) / (j * (j + 1) * (k - j))).sum +
      ((k - 1) * (1000000 * 1000000)) / (k * (k + 1) * (k + 1))
    (k - 1) * (k - 1) * e_hi * 1000000 * k + (k + 1) * (k + 2) * (hk_h - 2 * 1000000) * uk_h * uk_h ≤
      2 * (k - 1) * uk_l * (k + 1) * k * b1_lo
  have hchk_1 : (List.range 23).all (fun i => chkK_lit (i + 8)) = true := by decide
  have hchk_2 : (List.range 23).all (fun i => chkK_lit (i + 31)) = true := by decide
  have hchk_3 : (List.range 23).all (fun i => chkK_lit (i + 54)) = true := by decide
  have hchk_4 : (List.range 23).all (fun i => chkK_lit (i + 77)) = true := by decide
  intro k hk8 hk99
  have hok : chkK_lit k = true := by
    by_cases h31 : k < 31
    · have := List.all_eq_true.mp hchk_1 (k - 8) (by simp [List.mem_range]; omega)
      simpa [show k - 8 + 8 = k by omega] using this
    · by_cases h54 : k < 54
      · have := List.all_eq_true.mp hchk_2 (k - 31) (by simp [List.mem_range]; omega)
        simpa [show k - 31 + 31 = k by omega] using this
      · by_cases h77 : k < 77
        · have := List.all_eq_true.mp hchk_3 (k - 54) (by simp [List.mem_range]; omega)
          simpa [show k - 54 + 54 = k by omega] using this
        · have := List.all_eq_true.mp hchk_4 (k - 77) (by simp [List.mem_range]; omega)
          simpa [show k - 77 + 77 = k by omega] using this
  dsimp only [chkK_lit] at hok
  exact of_decide_eq_true hok

private lemma p0_r0_table_sound
    (φ : ℕ → ℚ)
    (hφ0 : φ 0 = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ)) :
    let H : ℕ → ℚ := fun m => ∑ j ∈ Finset.range m, (1 / ((j + 1 : ℕ) : ℚ))
    let S : ℕ := 1000000
    let N : ℕ := 16
    let hLoStep : ℕ → ℕ → ℕ := fun acc k => acc + S / k
    let hHiStep : ℕ → ℕ → ℕ := fun acc k => acc + (S + k - 1) / k
    let midLoStep : List ℕ → ℕ → List ℕ := fun xs k =>
      xs.mapIdx fun i x => (x * (2 * N * k - (2 * i + 1))) / (2 * N * k)
    let trpHiStep : List ℕ → ℕ → List ℕ := fun xs k =>
      xs.mapIdx fun i x => (x * (N * k - (i + 1)) + (N * k) - 1) / (N * k)
    let hLo : ℕ → ℕ := Nat.rec 0 (fun k acc => hLoStep acc (k + 1))
    let hHi : ℕ → ℕ := Nat.rec 0 (fun k acc => hHiStep acc (k + 1))
    let pMidLo : ℕ → List ℕ := Nat.rec (List.replicate N S) (fun k xs => midLoStep xs (k + 1))
    let pTrpHi : ℕ → List ℕ := Nat.rec (List.replicate (N - 1) S) (fun k xs => trpHiStep xs (k + 1))
    let uLo : ℕ → ℕ := fun k => (pMidLo k).sum / N
    let uHi : ℕ → ℕ := fun k => (S + 2 * (pTrpHi k).sum + 2 * N - 1) / (2 * N)
    (∀ k : ℕ, (Nat.cast (hLo k) : ℝ) / (S : ℝ) ≤ (H k : ℝ) ∧ (H k : ℝ) ≤ (Nat.cast (hHi k) : ℝ) / (S : ℝ)) ∧
    (∀ k : ℕ, 1 ≤ k →
      (uLo k : ℝ) / (S : ℝ) ≤ (k : ℝ) * (φ k : ℝ) ∧
      (k : ℝ) * (φ k : ℝ) ≤ (uHi k : ℝ) / (S : ℝ)) := by
  intro H S N hLoStep hHiStep midLoStep trpHiStep hLo hHi pMidLo pTrpHi uLo uHi
  -- Soundness of H bounds
  have hH_bd : ∀ k : ℕ, (Nat.cast (hLo k) : ℝ) / (S : ℝ) ≤ (H k : ℝ) ∧ (H k : ℝ) ≤ (Nat.cast (hHi k) : ℝ) / (S : ℝ) := by
    intro k; induction k with
    | zero => simp [H, hLo, hHi]
    | succ k ih =>
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
      have h1 : ((S / (k + 1) : ℕ) : ℝ) / (S : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hSpos hk1, one_mul]
        exact_mod_cast Nat.div_mul_le_self S (k + 1)
      have h2 : 1 / ((k + 1 : ℕ) : ℝ) ≤ (((S + (k + 1) - 1) / (k + 1) : ℕ) : ℝ) / (S : ℝ) := by
        rw [div_le_div_iff₀ hk1 hSpos, one_mul]
        have : S ≤ ((S + (k + 1) - 1) / (k + 1)) * (k + 1) := by
          have hd := Nat.div_add_mod (S + (k + 1) - 1) (k + 1)
          have hm := Nat.mod_lt (S + (k + 1) - 1) (by omega : 0 < k + 1)
          have hsub1 : (S + (k + 1) - 1) + 1 = S + (k + 1) := by omega
          nlinarith [mul_comm ((S + (k + 1) - 1) / (k + 1)) (k + 1)]
        exact_mod_cast this
      have hHsucc : (H (k + 1) : ℝ) = (H k : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) := by
        dsimp only [H]; rw [Finset.sum_range_succ]; push_cast; rfl
      change (((hLo k + S / (k + 1) : ℕ) : ℝ) / (S : ℝ)) ≤ _ ∧ _ ≤ (((hHi k + (S + (k + 1) - 1) / (k + 1) : ℕ) : ℝ) / (S : ℝ))
      push_cast; rw [hHsucc, add_div, add_div]; exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  -- Soundness of P_k node bounds
  have hmid_len : ∀ k : ℕ, (pMidLo k).length = N := by
    intro k; induction k with
    | zero => simp [pMidLo]
    | succ k ih => simp [pMidLo, midLoStep, ih]
  have htrp_len : ∀ k : ℕ, (pTrpHi k).length = N - 1 := by
    intro k; induction k with
    | zero => simp [pTrpHi]
    | succ k ih => simp [pTrpHi, trpHiStep, ih]
  have hmid_bd : ∀ k i : ℕ, i < N →
      ((pMidLo k).getD i 0 : ℝ) / (S : ℝ) ≤
        ∏ j ∈ Finset.Icc 1 k, (1 - (((i : ℝ) + 1 / 2) / (N : ℝ)) / (j : ℝ)) := by
    intro k i hi; induction k with
    | zero => simp [pMidLo, hi]
    | succ k ih =>
      have hget : (pMidLo (k + 1)).getD i 0 =
          ((pMidLo k).getD i 0 * (2 * N * (k + 1) - (2 * i + 1))) / (2 * N * (k + 1)) := by
        change (midLoStep (pMidLo k) (k + 1)).getD i 0 = _
        have hlen : i < (pMidLo k).length := by rw [hmid_len]; exact hi
        simp [midLoStep, List.getD_eq_getElem?_getD, List.getElem?_mapIdx,
          List.getElem?_eq_getElem hlen]
      rw [hget, Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hfac : 1 - (((i : ℝ) + 1 / 2) / (N : ℝ)) / ((k + 1 : ℕ) : ℝ) =
          ((2 * N * (k + 1) - (2 * i + 1) : ℕ) : ℝ) / ((2 * N * (k + 1) : ℕ) : ℝ) := by
        have hle : 2 * i + 1 ≤ 2 * N * (k + 1) := by nlinarith
        have hsub : ((2 * N * (k + 1) - (2 * i + 1) : ℕ) : ℝ) =
            (2 * N * (k + 1) : ℕ) - ((2 * i + 1 : ℕ) : ℝ) := by exact_mod_cast Int.ofNat_sub hle
        have hN0 : (N : ℝ) ≠ 0 := by norm_num [N]
        have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
        rw [hsub]; push_cast; field_simp [hN0, hk0]
      rw [hfac]
      have hden_pos : (0 : ℝ) < ((2 * N * (k + 1) : ℕ) : ℝ) := by positivity
      have hdiv : (((pMidLo k).getD i 0 * (2 * N * (k + 1) - (2 * i + 1)) / (2 * N * (k + 1)) : ℕ) : ℝ) ≤
          ((pMidLo k).getD i 0 : ℝ) * (((2 * N * (k + 1) - (2 * i + 1) : ℕ) : ℝ) / ((2 * N * (k + 1) : ℕ) : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hden_pos]
        exact_mod_cast Nat.div_mul_le_self _ _
      calc _ ≤ (((pMidLo k).getD i 0 : ℝ) / (S : ℝ)) *
              (((2 * N * (k + 1) - (2 * i + 1) : ℕ) : ℝ) / ((2 * N * (k + 1) : ℕ) : ℝ)) := by
            rw [show ((pMidLo k).getD i 0 : ℝ) / (S : ℝ) *
                (((2 * N * (k + 1) - (2 * i + 1) : ℕ) : ℝ) / ((2 * N * (k + 1) : ℕ) : ℝ)) =
                ((pMidLo k).getD i 0 : ℝ) *
                (((2 * N * (k + 1) - (2 * i + 1) : ℕ) : ℝ) / ((2 * N * (k + 1) : ℕ) : ℝ)) / (S : ℝ) by ring]
            exact div_le_div_of_nonneg_right hdiv (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (by positivity)
  have htrp_bd : ∀ k i : ℕ, i < N - 1 →
      ∏ j ∈ Finset.Icc 1 k, (1 - (((i + 1 : ℕ) : ℝ) / (N : ℝ)) / (j : ℝ)) ≤
        ((pTrpHi k).getD i 0 : ℝ) / (S : ℝ) := by
    intro k i hi; induction k with
    | zero => simp [pTrpHi, hi]
    | succ k ih =>
      have hget : (pTrpHi (k + 1)).getD i 0 =
          ((pTrpHi k).getD i 0 * (N * (k + 1) - (i + 1)) + N * (k + 1) - 1) / (N * (k + 1)) := by
        change (trpHiStep (pTrpHi k) (k + 1)).getD i 0 = _
        have hlen : i < (pTrpHi k).length := by rw [htrp_len]; exact hi
        simp [trpHiStep, List.getD_eq_getElem?_getD, List.getElem?_mapIdx,
          List.getElem?_eq_getElem hlen]
      rw [hget, Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hfac : 1 - (((i + 1 : ℕ) : ℝ) / (N : ℝ)) / ((k + 1 : ℕ) : ℝ) =
          ((N * (k + 1) - (i + 1) : ℕ) : ℝ) / ((N * (k + 1) : ℕ) : ℝ) := by
        have hle : i + 1 ≤ N * (k + 1) := by
          have : i + 1 ≤ N := by omega
          nlinarith
        have hsub : ((N * (k + 1) - (i + 1) : ℕ) : ℝ) =
            (N * (k + 1) : ℕ) - ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Int.ofNat_sub hle
        have hN0 : (N : ℝ) ≠ 0 := by norm_num [N]
        have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
        rw [hsub]; push_cast; field_simp [hN0, hk0]
      rw [hfac]
      have hden_pos : (0 : ℝ) < ((N * (k + 1) : ℕ) : ℝ) := by positivity
      have hdiv : ((pTrpHi k).getD i 0 : ℝ) * (((N * (k + 1) - (i + 1) : ℕ) : ℝ) / ((N * (k + 1) : ℕ) : ℝ)) ≤
          (((pTrpHi k).getD i 0 * (N * (k + 1) - (i + 1)) + N * (k + 1) - 1) / (N * (k + 1)) : ℕ) := by
        rw [mul_div_assoc', div_le_iff₀ hden_pos]
        have : (pTrpHi k).getD i 0 * (N * (k + 1) - (i + 1)) ≤
            ((pTrpHi k).getD i 0 * (N * (k + 1) - (i + 1)) + N * (k + 1) - 1) / (N * (k + 1)) * (N * (k + 1)) := by
          have hd := Nat.div_add_mod ((pTrpHi k).getD i 0 * (N * (k + 1) - (i + 1)) + N * (k + 1) - 1) (N * (k + 1))
          have hm := Nat.mod_lt ((pTrpHi k).getD i 0 * (N * (k + 1) - (i + 1)) + N * (k + 1) - 1) (by positivity : 0 < N * (k + 1))
          have hsub1 : ((pTrpHi k).getD i 0 * (N * (k + 1) - (i + 1)) + N * (k + 1) - 1) + 1 =
              (pTrpHi k).getD i 0 * (N * (k + 1) - (i + 1)) + N * (k + 1) := by
            have : 0 < N * (k + 1) := by positivity
            omega
          nlinarith [mul_comm (((pTrpHi k).getD i 0 * (N * (k + 1) - (i + 1)) + N * (k + 1) - 1) / (N * (k + 1))) (N * (k + 1))]
        exact_mod_cast this
      calc _ ≤ (((pTrpHi k).getD i 0 : ℝ) / (S : ℝ)) *
              (((N * (k + 1) - (i + 1) : ℕ) : ℝ) / ((N * (k + 1) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
        _ ≤ _ := by
            rw [show ((pTrpHi k).getD i 0 : ℝ) / (S : ℝ) *
                (((N * (k + 1) - (i + 1) : ℕ) : ℝ) / ((N * (k + 1) : ℕ) : ℝ)) =
                ((pTrpHi k).getD i 0 : ℝ) *
                (((N * (k + 1) - (i + 1) : ℕ) : ℝ) / ((N * (k + 1) : ℕ) : ℝ)) / (S : ℝ) by ring]
            exact div_le_div_of_nonneg_right hdiv (by positivity)
  have hu_bd : ∀ k : ℕ, 1 ≤ k →
      (uLo k : ℝ) / (S : ℝ) ≤ (k : ℝ) * (φ k : ℝ) ∧
      (k : ℝ) * (φ k : ℝ) ≤ (uHi k : ℝ) / (S : ℝ) := by
    intro k hk
    have hu_int := u_eq_integral φ hφ0 hrec k
    rw [if_neg (by omega : k ≠ 0)] at hu_int; rw [hu_int]
    let Pk : ℝ → ℝ := fun t => ∏ j ∈ Finset.Icc 1 k, (1 - t / (j : ℝ))
    have hPc : Continuous Pk := cont_P k
    have hPcv := P_convex_on k
    constructor
    · have hmid := midpoint_le_integral_of_convexOn Pk hPcv hPc N (by norm_num [N])
      have hsum_eq : ∑ i ∈ Finset.range N, ((pMidLo k).getD i 0 : ℝ) = ((pMidLo k).sum : ℝ) := by
        have : ∀ l : List ℕ, ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum := by
          intro l; induction l with
          | nil => simp
          | cons a l ih =>
            rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm a]
            simp only [List.getD_cons_zero, List.getD_cons_succ, ih]
        rw [← hmid_len k]; exact_mod_cast this (pMidLo k)
      calc (uLo k : ℝ) / (S : ℝ)
          ≤ ((pMidLo k).sum : ℝ) / ((N : ℝ) * (S : ℝ)) := by
            dsimp only [uLo]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have := Nat.div_mul_le_self (pMidLo k).sum N
            exact_mod_cast (by nlinarith : (pMidLo k).sum / N * (N * S) ≤ (pMidLo k).sum * S)
        _ = (∑ i ∈ Finset.range N, ((pMidLo k).getD i 0 : ℝ) / (S : ℝ)) / (N : ℝ) := by
            rw [← Finset.sum_div, hsum_eq]; ring
        _ ≤ (∑ i ∈ Finset.range N, Pk (((i : ℝ) + 1 / 2) / (N : ℝ))) / (N : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi => hmid_bd k i (Finset.mem_range.mp hi)) (by positivity)
        _ ≤ ∫ t in (0 : ℝ)..1, Pk t := hmid
    · have htrp := integral_le_trapezoid_of_convexOn Pk hPcv hPc N (by norm_num [N])
      have hP0 : Pk 0 = 1 := by simp [Pk]
      have hP1 : Pk 1 = 0 := Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩) (by norm_num)
      rw [hP0, hP1, add_zero] at htrp
      have hsum_eq : ∑ i ∈ Finset.range (N - 1), ((pTrpHi k).getD i 0 : ℝ) = ((pTrpHi k).sum : ℝ) := by
        have : ∀ l : List ℕ, ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum := by
          intro l; induction l with
          | nil => simp
          | cons a l ih =>
            rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm a]
            simp only [List.getD_cons_zero, List.getD_cons_succ, ih]
        rw [← htrp_len k]; exact_mod_cast this (pTrpHi k)
      have hico : ∑ i ∈ Finset.Ico 1 N, Pk ((i : ℝ) / (N : ℝ)) =
          ∑ i ∈ Finset.range (N - 1), Pk (((i + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
        · intro i₁ h₁ i₂ h₂ h; rw [Finset.mem_Ico] at h₁ h₂; omega
        · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + 1, by rw [Finset.mem_Ico]; omega, by omega⟩
        · intro i hi; rw [Finset.mem_Ico] at hi; rw [show i - 1 + 1 = i by omega]
      calc ∫ t in (0 : ℝ)..1, Pk t
          ≤ (1 + 2 * ∑ i ∈ Finset.range (N - 1), Pk (((i + 1 : ℕ) : ℝ) / (N : ℝ))) / (2 * (N : ℝ)) := by
            rwa [← hico]
        _ ≤ (1 + 2 * ∑ i ∈ Finset.range (N - 1), ((pTrpHi k).getD i 0 : ℝ) / (S : ℝ)) / (2 * (N : ℝ)) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            linarith [Finset.sum_le_sum fun i hi => htrp_bd k i (Finset.mem_range.mp hi)]
        _ = ((S + 2 * (pTrpHi k).sum : ℕ) : ℝ) / ((2 * N * S : ℕ) : ℝ) := by
            rw [← Finset.sum_div, hsum_eq]; push_cast; field_simp; ring
        _ ≤ (uHi k : ℝ) / (S : ℝ) := by
            dsimp only [uHi]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : S + 2 * (pTrpHi k).sum ≤ ((S + 2 * (pTrpHi k).sum + 2 * N - 1) / (2 * N)) * (2 * N) := by
              have := Nat.div_add_mod (S + 2 * (pTrpHi k).sum + 2 * N - 1) (2 * N)
              have hmod := Nat.mod_lt (S + 2 * (pTrpHi k).sum + 2 * N - 1) (by norm_num [N] : 0 < 2 * N)
              omega
            exact_mod_cast (by nlinarith : (S + 2 * (pTrpHi k).sum) * S ≤
              ((S + 2 * (pTrpHi k).sum + 2 * N - 1) / (2 * N)) * (2 * N * S))
  exact ⟨hH_bd, hu_bd⟩

private lemma p0_r0_table_bounds
    (φ : ℕ → ℚ)
    (hφ0 : φ 0 = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ)) :
    let H : ℕ → ℚ := fun m => ∑ j ∈ Finset.range m, (1 / ((j + 1 : ℕ) : ℚ))
    let q₁ : ℕ → ℚ := fun m => if 2 ≤ m then ((m : ℚ) - 1) / ((m : ℚ) * ((m : ℚ) + 1)) else 0
    (9 / 10 : ℝ) ≤ (45 : ℝ) * (φ 45 : ℝ) * (H 45 : ℝ) ∧
    ((518 / 100 : ℝ) ≤ (H 100 : ℝ) ∧ (H 100 : ℝ) ≤ 519 / 100) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ 19 →
      q₁ j ≤ (if j ≤ 5 then 9 / 4 else if j ≤ 7 then 5 / 2 else if j ≤ 8 then 11 / 4 else if j ≤ 10 then 3 else 15 / 4) * φ j) ∧
    ∃ (uLo uHi hHi : ℕ → ℕ),
      (∀ k : ℕ, (H k : ℝ) ≤ (hHi k : ℝ) / (1000000 : ℝ)) ∧
      (∀ k : ℕ, 1 ≤ k →
        (uLo k : ℝ) / (1000000 : ℝ) ≤ (k : ℝ) * (φ k : ℝ) ∧
        (k : ℝ) * (φ k : ℝ) ≤ (uHi k : ℝ) / (1000000 : ℝ)) ∧
      (∀ k : ℕ, 8 ≤ k → k ≤ 99 →
        (k - 1) * (k - 1) *
          (((List.range (k - 1)).map fun i =>
            let j := i + 1
            (uHi j * uHi (k - j) + j * (k - j) - 1) / (j * (k - j))).sum) * 1000000 * k +
          (k + 1) * (k + 2) * (hHi k - 2 * 1000000) * uHi k * uHi k ≤
          2 * (k - 1) * uLo k * (k + 1) * k *
          ((((List.range (k - 2)).map fun i =>
            let j := i + 2
            ((j - 1) * uLo (k - j) * 1000000) / (j * (j + 1) * (k - j))).sum) +
            ((k - 1) * (1000000 * 1000000)) / (k * (k + 1) * (k + 1)))) := by
  intro H q₁
  let S : ℕ := 1000000
  let N : ℕ := 16
  let hLoStep : ℕ → ℕ → ℕ := fun acc k => acc + S / k
  let hHiStep : ℕ → ℕ → ℕ := fun acc k => acc + (S + k - 1) / k
  let midLoStep : List ℕ → ℕ → List ℕ := fun xs k =>
    xs.mapIdx fun i x => (x * (2 * N * k - (2 * i + 1))) / (2 * N * k)
  let trpHiStep : List ℕ → ℕ → List ℕ := fun xs k =>
    xs.mapIdx fun i x => (x * (N * k - (i + 1)) + (N * k) - 1) / (N * k)
  let hLo : ℕ → ℕ := Nat.rec 0 (fun k acc => hLoStep acc (k + 1))
  let hHi : ℕ → ℕ := Nat.rec 0 (fun k acc => hHiStep acc (k + 1))
  let pMidLo : ℕ → List ℕ := Nat.rec (List.replicate N S) (fun k xs => midLoStep xs (k + 1))
  let pTrpHi : ℕ → List ℕ := Nat.rec (List.replicate (N - 1) S) (fun k xs => trpHiStep xs (k + 1))
  let uLo : ℕ → ℕ := fun k => (pMidLo k).sum / N
  let uHi : ℕ → ℕ := fun k => (S + 2 * (pTrpHi k).sum + 2 * N - 1) / (2 * N)
  obtain ⟨hH_bd, hu_bd⟩ := p0_r0_table_sound φ hφ0 hrec
  have hH_bd' : ∀ k : ℕ, (Nat.cast (hLo k) : ℝ) / (S : ℝ) ≤ (H k : ℝ) ∧ (H k : ℝ) ≤ (Nat.cast (hHi k) : ℝ) / (S : ℝ) := by
    intro k; dsimp only [S, H, hLo, hHi, hLoStep, hHiStep]; exact hH_bd k
  have hu_bd' : ∀ k : ℕ, 1 ≤ k → (Nat.cast (uLo k) : ℝ) / (S : ℝ) ≤ (k : ℝ) * (φ k : ℝ) ∧ (k : ℝ) * (φ k : ℝ) ≤ (Nat.cast (uHi k) : ℝ) / (S : ℝ) := by
    intro k hk; dsimp only [S, N, uLo, uHi, pMidLo, pTrpHi, midLoStep, trpHiStep]; exact hu_bd k hk
  -- Verify numeric certificates via chunked 25-step kernel reduction (no duplicate Nat.rec!).
  let M : ℕ := S * S
  have hH100_lo_nat : 5180000 ≤ hLo 100 := by decide
  have hH100_hi_nat : hHi 100 ≤ 5190000 := by decide
  let hhScan : ℕ → ℕ × List ℕ := Nat.rec (0, [0]) fun k p =>
    let a := hHiStep p.1 (k + 1)
    (a, a :: p.2)
  let hh_tbl : List ℕ := (hhScan 99).2.reverse
  let ulLit : List ℕ := [1000000, 500000, 416503, 374755, 348311, 329520, 315218, 303823, 294443, 286530, 279726, 273785, 268533, 263842, 259614, 255775, 252267, 249042, 246062, 243298, 240722, 238313, 236054, 233928, 231922, 230025, 228227, 226519, 224893, 223344, 221863, 220447, 219091, 217789, 216539, 215337, 214180, 213064, 211988, 210949, 209944, 208972, 208032, 207120, 206236, 205378, 204544, 203735, 202947, 202182, 201436, 200710, 200002, 199312, 198639, 197982, 197341, 196714, 196102, 195503, 194918, 194345, 193784, 193236, 192698, 192171, 191655, 191149, 190653, 190166, 189688, 189219, 188759, 188307, 187863, 187427, 186998, 186576, 186162, 185754, 185354, 184959, 184571, 184189, 183813, 183443, 183078, 182719, 182366, 182017, 181673, 181335, 181001, 180672, 180347, 180027, 179711, 179399, 179092, 178788]
  let uhLit : List ℕ := [968750, 500000, 416993, 375490, 349210, 330541, 316338, 305025, 295715, 287863, 281114, 275223, 270016, 265366, 261176, 257373, 253898, 250704, 247753, 245016, 242467, 240083, 237848, 235744, 233761, 231884, 230106, 228418, 226811, 225279, 223816, 222417, 221077, 219791, 218557, 217370, 216227, 215126, 214063, 213038, 212046, 211087, 210159, 209259, 208387, 207541, 206719, 205921, 205145, 204389, 203654, 202939, 202241, 201561, 200898, 200251, 199619, 199001, 198398, 197809, 197232, 196668, 196117, 195576, 195047, 194529, 194021, 193523, 193034, 192555, 192085, 191624, 191171, 190727, 190290, 189861, 189439, 189025, 188618, 188217, 187823, 187436, 187054, 186679, 186309, 185946, 185587, 185235, 184887, 184544, 184207, 183875, 183547, 183224, 182905, 182590, 182280, 181974, 181673, 181375]
  let hhLit : List ℕ := [0, 1000000, 1500000, 1833334, 2083334, 2283334, 2450001, 2592859, 2717859, 2828971, 2928971, 3019881, 3103215, 3180139, 3251568, 3318235, 3380735, 3439559, 3495115, 3547747, 3597747, 3645367, 3690822, 3734301, 3775968, 3815968, 3854430, 3891468, 3927183, 3961666, 3995000, 4027259, 4058509, 4088813, 4118225, 4146797, 4174575, 4201603, 4227919, 4253561, 4278561, 4302952, 4326762, 4350018, 4372746, 4394969, 4416709, 4437986, 4458820, 4479229, 4499229, 4518837, 4538068, 4556936, 4575455, 4593637, 4611495, 4629039, 4646281, 4663231, 4679898, 4696292, 4712422, 4728296, 4743921, 4759306, 4774458, 4789384, 4804090, 4818583, 4832869, 4846954, 4860843, 4874542, 4888056, 4901390, 4914548, 4927536, 4940357, 4953016, 4965516, 4977862, 4990058, 5002107, 5014012, 5025777, 5037405, 5048900, 5060264, 5071500, 5082612, 5093602, 5104472, 5115225, 5125864, 5136391, 5146808, 5157118, 5167323, 5177425]
  let mlTail : List (List ℕ) := [
    [968750,906250,843750,781250,718750,656250,593750,531250,468750,406250,343750,281250,218750,156250,93750,31250],
    [953613,863769,777832,695800,617675,543457,473144,406738,344238,285644,230957,180175,133300,90332,51269,16113],
    [943679,836776,737319,645064,559767,481185,409072,343185,283279,229110,180435,137008,98586,64926,35781,10909],
    [936306,817164,708517,609787,520408,439833,367525,302968,245656,195101,150832,112389,79330,51230,27674,8266],
    [930454,801842,686375,583108,491135,409594,337663,274564,219555,171932,131035,96233,66934,42584,22658,6664],
    [925607,789313,668500,561848,468113,386127,314800,253113,200115,154917,116703,84705,58218,36595,19235,5588],
    [921474,778741,653578,544290,449304,367165,296530,236163,184927,141776,105762,76007,51720,32183,16744,4814],
    [917874,769615,640812,529407,433508,351388,281471,222325,172646,131253,97086,69178,46669,28788,14847,4231],
    [914686,761598,629686,516539,419960,337966,268765,210745,162455,122593,90006,63653,42617,26089,13351,3775],
    [911827,754458,619847,505239,408148,326348,257846,200866,153824,115314,84099,59077,39287,23887,12141,3409],
    [909236,748027,611042,495191,397712,316149,248323,192306,146395,109089,79081,55216,36496,22054,11140,3108],
    [906868,742183,603085,486164,388390,307092,239916,184794,139913,103691,74756,51908,34119,20503,10298,2857],
    [904688,736830,595836,477983,379987,298971,232418,178130,134195,98955,70982,49038,32068,19172,9580,2644],
    [902668,731895,589186,470514,372353,291630,225673,172165,129102,94758,67654,46520,30278,18016,8959,2461],
    [900787,727320,583048,463652,365371,284946,219561,166784,124529,91007,64694,44290,28701,17002,8417,2302],
    [899027,723058,577354,457313,358948,278824,213986,161897,120394,87629,62040,42300,27299,16105,7940,2162],
    [897374,719070,572047,451428,353009,273186,208872,157432,116631,84568,59645,40511,26044,15305,7516,2038],
    [895816,715324,567081,445941,347493,267968,204157,153332,113188,81778,57470,38893,24913,14587,7137,1928],
    [894342,711794,562417,440806,342349,263119,199791,149549,110023,79222,55485,37421,23888,13939,6796,1829],
    [892944,708457,558023,435984,337534,258596,195732,146043,107100,76870,53664,36076,22954,13350,6488,1740],
    [891615,705294,553871,431442,333013,254363,191945,142783,104390,74696,51987,34841,22100,12813,6208,1659],
    [890348,702288,549937,427152,328755,250388,188400,139740,101869,72680,50436,33702,21315,12321,5952,1585],
    [889138,699425,546201,423089,324734,246645,185072,136892,99516,70803,48996,32648,20590,11869,5717,1518],
    [887980,696692,542645,419232,320928,243112,181939,134218,97313,69051,47656,31670,19919,11451,5501,1456],
    [886870,694079,539253,415563,317317,239769,178982,131701,95245,67411,46405,30759,19296,11064,5301,1399],
    [885804,691576,536012,412066,313884,236598,176185,129326,93298,65871,45233,29908,18716,10704,5116,1346],
    [884778,689174,532910,408727,310614,233585,173534,127080,91462,64422,44133,29111,18174,10369,4944,1297],
    [883790,686866,529936,405533,307493,230717,171016,124952,89726,63055,43098,28363,17666,10056,4783,1252],
    [882837,684645,527080,402474,304510,227982,168620,122932,88082,61764,42122,27660,17190,9763,4633,1210],
    [881917,682505,524334,399539,301655,225369,166336,121011,86522,60541,41200,26997,16742,9488,4493,1170],
    [881027,680440,521691,396719,298918,222869,164156,119181,85039,59381,40327,26371,16320,9229,4361,1133],
    [880166,678446,519143,394007,296290,220474,162071,117435,83627,58279,39499,25778,15921,8985,4237,1098],
    [879332,676518,516684,391395,293764,218177,160075,115766,82280,57230,38713,25216,15544,8755,4120,1065],
    [878523,674652,514309,388876,291333,215971,158162,114169,80994,56230,37965,24682,15186,8537,4010,1034],
    [877738,672844,512012,386445,288991,213849,156326,112639,79764,55276,37253,24175,14847,8331,3906,1005],
    [876976,671091,509789,384096,286733,211807,154561,111172,78586,54364,36573,23692,14524,8135,3807,977],
    [876235,669390,507636,381825,284553,209839,152863,109763,77457,53491,35924,23231,14217,7949,3713,951],
    [875514,667738,505548,379626,282446,207940,151228,108409,76374,52655,35303,22791,13924,7772,3624,926],
    [874812,666132,503522,377496,280409,206107,149652,107106,75333,51853,34708,22370,13645,7603,3539,902],
    [874128,664570,501555,375431,278437,204335,148132,105850,74332,51083,34138,21968,13378,7442,3458,880],
    [873461,663050,499643,373427,276526,202621,146664,104639,73368,50343,33591,21582,13123,7288,3381,859],
    [872811,661569,497784,371482,274674,200962,145245,103471,72439,49631,33066,21212,12878,7141,3308,839],
    [872176,660126,495975,369592,272877,199355,143872,102343,71544,48945,32561,20857,12644,7000,3238,820],
    [871556,658719,494213,367754,271132,197797,142543,101252,70680,48284,32075,20516,12419,6865,3171,801],
    [870950,657346,492496,365966,269437,196286,141256,100197,69845,47646,31607,20188,12203,6736,3107,783],
    [870358,656006,490823,364225,267789,194819,140008,99175,69038,47031,31156,19872,11995,6612,3045,766],
    [869779,654697,489191,362529,266186,193394,138797,98185,68257,46436,30720,19568,11795,6493,2986,750],
    [869212,653418,487598,360876,264626,192009,137622,97226,67501,45861,30300,19274,11603,6378,2929,734],
    [868657,652167,486043,359264,263107,190661,136481,96295,66769,45305,29894,18991,11418,6268,2874,719],
    [868114,650944,484524,357692,261627,189350,135372,95392,66059,44767,29501,18718,11239,6162,2821,705],
    [867582,649747,483039,356157,260184,188073,134293,94515,65370,44245,29121,18454,11066,6060,2770,691],
    [867060,648575,481587,354658,258776,186829,133243,93663,64702,43739,28753,18198,10899,5961,2721,678],
    [866548,647427,480167,353194,257402,185617,132221,92834,64053,43248,28396,17951,10738,5866,2674,665],
    [866046,646302,478777,351763,256061,184435,131226,92028,63422,42772,28050,17712,10582,5774,2629,653],
    [865553,645200,477416,350363,254751,183282,130256,91243,62809,42310,27715,17480,10431,5685,2585,641],
    [865069,644119,476083,348994,253471,182156,129311,90479,62213,41861,27390,17255,10285,5599,2543,629],
    [864594,643059,474777,347654,252220,181057,128389,89734,61633,41424,27074,17037,10144,5516,2502,618],
    [864128,642019,473497,346342,250996,179983,127489,89008,61068,40999,26767,16825,10007,5435,2462,607],
    [863670,640998,472243,345057,249799,178934,126611,88300,60518,40586,26469,16620,9874,5357,2424,597],
    [863220,639996,471013,343798,248628,177908,125753,87610,59982,40184,26179,16420,9745,5281,2387,587],
    [862777,639012,469806,342565,247481,176905,124915,86936,59459,39792,25897,16226,9620,5207,2351,577],
    [862342,638045,468622,341356,246358,175924,124096,86278,58949,39410,25622,16037,9498,5136,2316,567],
    [861914,637095,467459,340170,245258,174964,123295,85636,58451,39038,25355,15854,9380,5067,2282,558],
    [861493,636161,466317,339007,244180,174024,122512,85008,57965,38675,25095,15675,9265,5000,2249,549],
    [861078,635243,465196,337866,243123,173103,121746,84394,57491,38321,24841,15501,9153,4935,2217,540],
    [860670,634340,464094,336746,242086,172201,120996,83794,57028,37976,24594,15332,9044,4871,2186,532],
    [860268,633452,463011,335646,241069,171317,120262,83207,56575,37639,24353,15167,8938,4809,2156,524],
    [859872,632578,461947,334566,240071,170450,119543,82633,56133,37310,24117,15006,8835,4749,2127,516],
    [859482,631718,460900,333505,239092,169600,118839,82071,55700,36988,23887,14849,8734,4690,2099,508],
    [859098,630871,459871,332462,238131,168767,118149,81521,55277,36674,23663,14696,8636,4633,2071,500],
    [858719,630037,458858,331437,237187,167949,117472,80982,54863,36367,23444,14547,8540,4577,2044,493],
    [858346,629216,457862,330430,236260,167147,116809,80454,54458,36067,23230,14401,8447,4523,2018,486],
    [857978,628407,456881,329439,235349,166359,116158,79937,54061,35773,23021,14259,8356,4470,1992,479],
    [857615,627610,455916,328465,234454,165586,115520,79430,53672,35485,22816,14120,8267,4419,1967,472],
    [857257,626825,454966,327506,233574,164827,114894,78933,53291,35204,22616,13984,8180,4369,1943,465],
    [856904,626051,454030,326563,232709,164081,114279,78446,52918,34928,22420,13851,8095,4320,1919,459],
    [856556,625288,453108,325635,231859,163348,113676,77968,52552,34658,22228,13721,8012,4272,1896,453],
    [856212,624536,452200,324721,231022,162628,113083,77499,52194,34394,22040,13594,7931,4225,1873,447],
    [855873,623794,451305,323821,230199,161920,112501,77039,51843,34135,21856,13470,7852,4179,1851,441],
    [855538,623062,450423,322935,229389,161224,111929,76587,51498,33881,21676,13348,7775,4134,1830,435],
    [855207,622340,449554,322062,228592,160539,111367,76143,51160,33632,21500,13229,7700,4090,1809,429],
    [854881,621628,448697,321202,227807,159866,110815,75707,50828,33388,21327,13113,7626,4047,1789,423],
    [854559,620925,447852,320355,227035,159203,110272,75279,50502,33149,21158,12999,7554,4005,1769,418],
    [854241,620232,447018,319520,226274,158551,109738,74858,50182,32914,20992,12887,7483,3964,1749,413],
    [853926,619547,446196,318697,225525,157909,109213,74445,49868,32684,20829,12778,7414,3924,1730,408],
    [853615,618871,445385,317886,224787,157277,108697,74039,49559,32458,20670,12671,7346,3885,1711,403],
    [853308,618204,444585,317086,224060,156655,108189,73640,49256,32236,20514,12566,7280,3847,1693,398],
    [853004,617545,443795,316297,223343,156043,107689,73247,48958,32018,20361,12463,7215,3810,1675,393],
    [852704,616894,443015,315519,222637,155440,107197,72861,48665,31804,20210,12362,7151,3773,1657,388],
    [852407,616251,442245,314752,221941,154846,106713,72481,48377,31594,20062,12263,7088,3737,1640,383],
    [852114,615616,441485,313995,221255,154261,106236,72107,48094,31387,19917,12166,7027,3702,1623,378],
    [851824,614988,440735,313248,220578,153684,105766,71739,47816,31184,19774,12070,6967,3668,1607,374],
    [851537,614368,439994,312511,219910,153115,105303,71377,47542,30984,19634,11976,6908,3634,1591,370],
    [851253,613755,439262,311783,219252,152555,104847,71021,47273,30788,19496,11884,6850,3601,1575,366],
    [850972,613149,438539,311065,218602,152002,104398,70670,47008,30595,19361,11794,6793,3569,1559,362],
    [850694,612550,437825,310356,217961,151457,103956,70324,46747,30405,19228,11705,6737,3537,1544,358],
    [850419,611957,437119,309656,217329,150920,103520,69984,46490,30218,19097,11618,6682,3506,1529,354],
    [850147,611371,436422,308964,216705,150390,103090,69649,46237,30034,18969,11532,6628,3475,1514,350],
    [849878,610792,435733,308281,216089,149867,102666,69319,45988,29853,18843,11448,6575,3445,1500,346]
  ]
  let thTail : List (List ℕ) := [
    [937500,875000,812500,750000,687500,625000,562500,500000,437500,375000,312500,250000,187500,125000,62500],
    [908204,820313,736329,656250,580079,507813,439454,375000,314454,257813,205079,156250,111329,70313,33204],
    [889284,786134,690309,601563,519655,444337,375367,312500,255494,204102,158082,117188,81178,49806,22828],
    [875389,761568,657951,563966,479057,402681,334312,273438,219566,172212,130912,95216,64689,38911,17478],
    [864447,742529,633278,535768,449116,372480,305060,246095,194865,150686,112912,80934,54178,32102,14201],
    [855443,727060,613489,513445,425725,349200,282817,225588,176597,134990,99975,70818,46842,27421,11983],
    [847806,714077,597057,495108,406720,330493,265141,209475,162407,122938,90157,63231,41405,23994,10379],
    [841183,702920,583064,479636,390833,315002,250642,196383,150988,113334,82410,57304,37200,21370,9163],
    [835342,693158,570917,466313,377263,301877,238459,185473,141552,105464,76115,52529,33842,19293,8209],
    [830122,684494,560213,454656,365474,290557,228027,176200,133590,98873,70883,48590,31093,17605,7440],
    [825406,676716,550664,444323,355092,280652,218958,168191,126759,93256,66453,45278,28797,16205,6806],
    [821108,669667,542060,435067,345845,271882,210976,161184,120818,88399,62646,42449,26848,15024,6275],
    [817161,663228,534242,426701,337532,264040,203876,154985,115591,84150,59333,40001,25170,14013,5823],
    [813513,657307,527087,419082,329998,256968,197505,149450,110947,80394,56420,37859,23710,13138,5434],
    [810124,651830,520499,412098,323124,250544,191745,144469,106787,77045,53835,35967,22426,12372,5095],
    [806960,646738,514400,405659,316813,244672,186502,139955,103033,74036,51522,34282,21288,11696,4797],
    [803994,641983,508727,399694,310990,239275,181703,135839,99624,71315,49439,32770,20271,11094,4533],
    [801203,637525,503428,394143,305591,234291,177287,132066,96511,68839,47551,31405,19356,10555,4297],
    [798568,633331,498460,388957,300565,229667,173205,128591,93654,66575,45831,30166,18529,10069,4085],
    [796073,629373,493787,384096,295869,225361,169417,125377,91020,64495,44256,29035,17777,9629,3894],
    [793704,625627,489379,379524,291467,221337,165888,122392,88582,62576,42808,27999,17090,9228,3721],
    [791450,622073,485209,375212,287327,217565,162590,119611,86318,60799,41471,27045,16459,8861,3563],
    [789300,618693,481254,371134,283424,214018,159498,117011,84207,59147,40232,26164,15878,8524,3418],
    [787245,615471,477495,367269,279734,210674,156591,114574,82234,57607,39080,25347,15341,8214,3285],
    [785277,612394,473914,363597,276238,207514,153851,112283,80384,56167,38006,24587,14843,7927,3162],
    [783390,609450,470497,360101,272918,204522,151263,110124,78645,54817,37002,23878,14380,7661,3048],
    [781577,606629,467230,356767,269760,201682,148812,108085,77007,53549,36060,23215,13948,7413,2943],
    [779833,603921,464102,353582,266750,198981,146487,106155,75460,52354,35175,22594,13544,7182,2845],
    [778153,601318,461102,350534,263876,196408,144278,104325,73997,51226,34342,22010,13165,6966,2754],
    [776532,598813,458221,347613,261128,193953,142174,102587,72610,50159,33555,21460,12809,6763,2668],
    [774967,596399,455450,344810,258496,191607,140168,100933,71293,49148,32811,20941,12474,6573,2588],
    [773454,594070,452782,342117,255972,189362,138252,99356,70040,48189,32107,20451,12158,6394,2513],
    [771990,591820,450210,339526,253549,187211,136420,97851,68847,47277,31439,19987,11859,6225,2442],
    [770571,589645,447728,337030,251219,185147,134665,96413,67708,46408,30804,19547,11576,6065,2375],
    [769195,587540,445330,334623,248976,183164,132982,95036,66620,45580,30199,19129,11308,5914,2312],
    [767860,585500,443011,332300,246815,181257,131366,93717,65580,44789,29623,18731,11053,5771,2252],
    [766563,583522,440767,330055,244731,179420,129813,92451,64584,44033,29073,18352,10811,5635,2195],
    [765303,581603,438593,327884,242719,177650,128319,91235,63628,43309,28548,17990,10580,5506,2141],
    [764077,579739,436485,325783,240775,175942,126880,90066,62711,42615,28045,17645,10360,5383,2090],
    [762884,577928,434439,323747,238894,174293,125493,88941,61830,41950,27563,17315,10150,5266,2042],
    [761722,576167,432453,321773,237074,172699,124154,87857,60982,41311,27101,16999,9949,5154,1996],
    [760589,574453,430523,319858,235311,171158,122861,86812,60166,40697,26658,16696,9757,5047,1952],
    [759484,572784,428646,317999,233601,169666,121611,85803,59379,40106,26232,16405,9573,4945,1910],
    [758406,571157,426820,316193,231942,168220,120402,84828,58620,39537,25823,16126,9397,4847,1870],
    [757353,569571,425042,314437,230332,166819,119232,83886,57888,38988,25429,15858,9228,4753,1832],
    [756324,568024,423310,312729,228768,165460,118098,82975,57181,38459,25049,15600,9066,4663,1795],
    [755319,566514,421622,311066,227247,164140,116999,82093,56497,37948,24683,15352,8910,4577,1760],
    [754336,565039,419976,309446,225768,162858,115933,81238,55835,37454,24330,15113,8760,4494,1726],
    [753374,563598,418369,307868,224329,161612,114898,80410,55195,36977,23989,14882,8615,4414,1693],
    [752433,562190,416801,306329,222927,160400,113893,79606,54575,36515,23660,14659,8476,4337,1662],
    [751511,560813,415269,304828,221562,159221,112916,78826,53974,36068,23342,14444,8341,4263,1632],
    [750608,559465,413772,303363,220231,158073,111966,78069,53391,35635,23034,14236,8211,4192,1603],
    [749723,558146,412309,301933,218933,156955,111042,77333,52825,35215,22736,14035,8086,4123,1575],
    [748856,556854,410878,300536,217667,155866,110143,76617,52275,34808,22447,13841,7965,4057,1548],
    [748006,555589,409478,299170,216431,154804,109267,75921,51741,34413,22167,13653,7848,3993,1522],
    [747172,554349,408107,297835,215224,153768,108414,75244,51222,34029,21895,13471,7735,3931,1497],
    [746353,553134,406765,296529,214045,152757,107582,74584,50717,33656,21631,13294,7625,3871,1473],
    [745549,551942,405451,295251,212892,151770,106771,73942,50226,33294,21375,13123,7519,3813,1450],
    [744760,550773,404163,294000,211765,150806,105980,73316,49748,32942,21126,12957,7416,3757,1427],
    [743985,549626,402900,292775,210663,149864,105208,72706,49282,32599,20884,12796,7316,3703,1405],
    [743223,548500,401662,291576,209584,148943,104454,72111,48828,32265,20649,12639,7219,3650,1384],
    [742474,547395,400448,290401,208528,148043,103717,71530,48386,31940,20421,12487,7125,3599,1364],
    [741738,546309,399257,289249,207494,147162,102997,70963,47954,31624,20199,12339,7034,3550,1344],
    [741014,545242,398088,288120,206481,146300,102293,70409,47533,31316,19983,12195,6945,3502,1325],
    [740302,544194,396940,287012,205489,145456,101605,69868,47122,31015,19772,12055,6859,3455,1306],
    [739601,543164,395813,285925,204517,144630,100932,69339,46721,30722,19567,11919,6775,3410,1288],
    [738912,542151,394706,284859,203564,143821,100273,68822,46329,30436,19367,11786,6693,3366,1270],
    [738233,541155,393618,283812,202629,143028,99628,68316,45946,30157,19172,11657,6614,3323,1253],
    [737565,540175,392549,282784,201712,142251,98997,67821,45572,29884,18981,11531,6537,3281,1236],
    [736907,539211,391498,281775,200812,141489,98379,67337,45206,29618,18795,11408,6462,3240,1220],
    [736259,538262,390465,280783,199929,140742,97773,66863,44848,29358,18614,11288,6389,3201,1204],
    [735620,537328,389449,279809,199062,140009,97179,66399,44498,29104,18437,11171,6317,3163,1189],
    [734991,536408,388449,278851,198210,139290,96597,65945,44156,28855,18264,11057,6247,3126,1174],
    [734371,535502,387465,277909,197373,138585,96026,65500,43821,28612,18095,10945,6179,3090,1160],
    [733760,534610,386497,276983,196551,137893,95466,65064,43493,28374,17930,10836,6113,3054,1146],
    [733157,533731,385544,276072,195743,137213,94917,64636,43172,28141,17768,10730,6048,3019,1132],
    [732562,532865,384606,275176,194949,136545,94378,64217,42857,27913,17610,10626,5985,2985,1119],
    [731976,532012,383682,274295,194168,135889,93849,63806,42548,27690,17455,10524,5923,2952,1106],
    [731397,531171,382772,273427,193400,135244,93330,63403,42246,27471,17304,10425,5863,2920,1093],
    [730826,530342,381875,272573,192645,134611,92820,63007,41949,27257,17156,10328,5804,2889,1081],
    [730263,529524,380992,271732,191902,133988,92319,62619,41658,27047,17011,10233,5746,2858,1069],
    [729707,528717,380121,270904,191171,133376,91827,62238,41373,26841,16869,10140,5690,2828,1057],
    [729158,527921,379263,270089,190452,132774,91343,61864,41093,26639,16730,10049,5635,2799,1046],
    [728616,527136,378417,269286,189744,132182,90868,61496,40818,26441,16594,9960,5581,2770,1035],
    [728081,526361,377583,268494,189047,131599,90401,61135,40548,26247,16460,9873,5528,2742,1024],
    [727552,525596,376760,267714,188361,131026,89942,60780,40283,26057,16329,9787,5476,2715,1013],
    [727030,524841,375949,266945,187685,130462,89490,60431,40023,25870,16200,9703,5425,2688,1003],
    [726514,524096,375148,266187,187019,129907,89046,60088,39768,25687,16074,9621,5375,2662,993],
    [726004,523360,374358,265440,186363,129360,88609,59751,39517,25507,15950,9540,5326,2636,983],
    [725500,522634,373579,264703,185716,128821,88179,59420,39271,25330,15829,9461,5278,2611,973],
    [725002,521917,372810,263976,185079,128291,87756,59094,39029,25157,15710,9384,5231,2586,963],
    [724510,521208,372051,263259,184451,127769,87339,58773,38791,24987,15593,9308,5185,2562,954],
    [724024,520508,371301,262552,183832,127254,86929,58458,38557,24820,15478,9233,5140,2538,945],
    [723543,519816,370561,261854,183221,126747,86525,58148,38327,24655,15365,9160,5096,2515,936],
    [723067,519133,369830,261165,182619,126247,86127,57842,38101,24493,15254,9088,5053,2492,927],
    [722597,518458,369108,260485,182025,125754,85735,57541,37878,24334,15145,9017,5011,2470,918],
    [722132,517790,368395,259814,181439,125268,85349,57245,37659,24178,15038,8948,4970,2448,910],
    [721672,517130,367691,259152,180861,124789,84968,56953,37443,24024,14933,8880,4929,2427,902],
    [721217,516478,366995,258498,180291,124317,84593,56666,37231,23873,14830,8813,4889,2406,894]
  ]
  let chkRow : (ℕ → ℕ → ℕ) → ℕ → ℕ → List ℕ → List ℕ → Bool := fun num d i xs ys =>
    (List.rec (motive := fun _ => ℕ → List ℕ → Bool)
      (fun _ ys => match ys with | [] => true | _ => false)
      (fun x _ ih j ys =>
        match ys with
        | [] => false
        | y :: ys => Nat.ble (y * d) (num j x) && Nat.blt (num j x) ((y + 1) * d) && ih (j + 1) ys)
      xs) i ys
  let chkTbl : (ℕ → List ℕ → List ℕ → Bool) → ℕ → List ℕ → List (List ℕ) → Bool := fun step k0 cur rows =>
    (List.rec (motive := fun _ => ℕ → List ℕ → Bool)
      (fun _ _ => true)
      (fun row _ ih k cur => step k cur row && ih (k + 1) row)
      rows) k0 cur
  let chkSums : (List ℕ → ℕ) → List (List ℕ) → List ℕ → Bool := fun f rows vals =>
    (List.rec (motive := fun _ => List ℕ → Bool)
      (fun vs => match vs with | [] => true | _ => false)
      (fun row _ ih vs => match vs with | [] => false | v :: vs => Nat.beq (f row) v && ih vs)
      rows) vals
  let chkML : ℕ → List ℕ → List ℕ → Bool := fun k xs ys =>
    chkRow (fun j x => x * (2 * N * k - (2 * j + 1))) (2 * N * k) 0 xs ys
  let chkTH : ℕ → List ℕ → List ℕ → Bool := fun k xs ys =>
    chkRow (fun j x => x * (N * k - (j + 1)) + N * k - 1) (N * k) 0 xs ys
  have hml_ok : chkTbl chkML 1 (List.replicate N S) mlTail = true := by decide
  have hth_ok : chkTbl chkTH 1 (List.replicate (N - 1) S) thTail = true := by decide
  have hul_sum_ok : chkSums (fun xs => xs.sum / N) (List.replicate N S :: mlTail) ulLit = true := by decide
  have huh_sum_ok : chkSums (fun xs => (S + 2 * xs.sum + 2 * N - 1) / (2 * N)) (List.replicate (N - 1) S :: thTail) uhLit = true := by decide
  have hhh_lit : hh_tbl = hhLit := by decide
  have hchkRow_sound : ∀ (num : ℕ → ℕ → ℕ) (d : ℕ) (xs ys : List ℕ) (i : ℕ),
      chkRow num d i xs ys = true → xs.mapIdx (fun j x => num (i + j) x / d) = ys := by
    intro num d xs
    induction xs with
    | nil =>
      intro ys i h
      cases ys with
      | nil => simp
      | cons y ys => simp [chkRow] at h
    | cons x xs ih =>
      intro ys i h
      cases ys with
      | nil => simp [chkRow] at h
      | cons y ys =>
        change (Nat.ble (y * d) (num i x) && Nat.blt (num i x) ((y + 1) * d) && chkRow num d (i + 1) xs ys) = true at h
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
        have hq : num i x / d = y := Nat.div_eq_of_lt_le h.1.1 h.1.2
        have htail := ih ys (i + 1) h.2
        rw [List.mapIdx_cons]
        have hhead : num (i + 0) x / d = y := by simpa only [Nat.add_zero] using hq
        have hfg : (fun j a => num (i + (j + 1)) a / d) = (fun j a => num (i + 1 + j) a / d) :=
          funext fun j => funext fun a => by rw [show i + (j + 1) = i + 1 + j by omega]
        rw [hhead, hfg, htail]
  have hchkTbl_sound : ∀ (stepFn : List ℕ → ℕ → List ℕ) (stepChk : ℕ → List ℕ → List ℕ → Bool),
      (∀ k xs ys, stepChk k xs ys = true → stepFn xs k = ys) →
      ∀ (rows : List (List ℕ)) (k0 : ℕ) (cur : List ℕ),
        chkTbl stepChk k0 cur rows = true →
        ∀ t ≤ rows.length,
          Nat.rec (motive := fun _ => List ℕ) cur (fun k xs => stepFn xs (k + k0)) t = (cur :: rows).getD t [] := by
    intro stepFn stepChk hstep rows
    induction rows with
    | nil =>
      intro k0 cur _ t ht
      have ht0 : t = 0 := by simpa using ht
      subst ht0; rfl
    | cons row rows ih =>
      intro k0 cur h t ht
      change (stepChk k0 cur row && chkTbl stepChk (k0 + 1) row rows) = true at h
      rw [Bool.and_eq_true] at h
      have h1 : stepFn cur k0 = row := hstep k0 cur row h.1
      cases t with
      | zero => rfl
      | succ t =>
        have hrec_shift : ∀ (u : ℕ) (x0 : List ℕ),
            Nat.rec (motive := fun _ => List ℕ) x0 (fun k xs => stepFn xs (k + 1 + k0)) u =
              Nat.rec (motive := fun _ => List ℕ) x0 (fun k xs => stepFn xs (k + (k0 + 1))) u := by
          intro u x0; induction u with
          | zero => rfl
          | succ u ihu =>
            change stepFn _ (u + 1 + k0) = stepFn _ (u + (k0 + 1))
            rw [ihu, show u + 1 + k0 = u + (k0 + 1) by omega]
        have hrec_succ : ∀ (u : ℕ),
            Nat.rec (motive := fun _ => List ℕ) cur (fun k xs => stepFn xs (k + k0)) (u + 1) =
              Nat.rec (motive := fun _ => List ℕ) (stepFn cur k0) (fun k xs => stepFn xs (k + 1 + k0)) u := by
          intro u; induction u with
          | zero => simp [Nat.zero_add]
          | succ u ihu =>
            change stepFn _ (u + 1 + k0) = stepFn _ (u + 1 + k0)
            rw [ihu]
        rw [hrec_succ, h1, hrec_shift]
        exact ih (k0 + 1) row h.2 t (by simpa using ht)
  have hchkSums_sound : ∀ (f : List ℕ → ℕ) (rows : List (List ℕ)) (vals : List ℕ),
      chkSums f rows vals = true → ∀ t < rows.length, vals.getD t 0 = f (rows.getD t []) := by
    intro f rows
    induction rows with
    | nil => intro vals _ t ht; simp at ht
    | cons row rows ih =>
      intro vals h t ht
      cases vals with
      | nil => simp [chkSums] at h
      | cons v vs =>
        change (Nat.beq (f row) v && chkSums f rows vs) = true at h
        rw [Bool.and_eq_true, Nat.beq_eq] at h
        cases t with
        | zero => simpa using h.1.symm
        | succ t => exact ih vs h.2 t (by simpa using ht)
  have hH100_bd : (518 / 100 : ℝ) ≤ (H 100 : ℝ) ∧ (H 100 : ℝ) ≤ 519 / 100 := by
    have h1 := (hH_bd' 100).1; have h2 := (hH_bd' 100).2
    have hlo_n : 518 * S ≤ hLo 100 * 100 :=
      calc 518 * S = 5180000 * 100 := by norm_num [S]
        _ ≤ hLo 100 * 100 := Nat.mul_le_mul_right 100 hH100_lo_nat
    have hhi_n : hHi 100 * 100 ≤ 519 * S :=
      calc hHi 100 * 100 ≤ 5190000 * 100 := Nat.mul_le_mul_right 100 hH100_hi_nat
        _ = 519 * S := by norm_num [S]
    have hlo : (518 / 100 : ℝ) ≤ (Nat.cast (hLo 100) : ℝ) / (S : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hcast : ((518 * S : ℕ) : ℝ) ≤ ((hLo 100 * 100 : ℕ) : ℝ) := Nat.cast_le.mpr hlo_n
      push_cast at hcast; linarith
    have hhi : (Nat.cast (hHi 100) : ℝ) / (S : ℝ) ≤ 519 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hcast : ((hHi 100 * 100 : ℕ) : ℝ) ≤ ((519 * S : ℕ) : ℝ) := Nat.cast_le.mpr hhi_n
      push_cast at hcast; linarith
    exact ⟨le_trans hlo h1, le_trans h2 hhi⟩
  have hhhScan_eq : ∀ k : ℕ, (hhScan k).1 = hHi k ∧ (hhScan k).2.length = k + 1 ∧
      ∀ m ≤ k, (hhScan k).2.reverse.getD m 0 = hHi m := by
    intro k; induction k with
    | zero =>
      refine ⟨rfl, rfl, fun m hm => ?_⟩
      have : m = 0 := by omega
      subst this; simp [hhScan, hHi]
    | succ k ih =>
      have h1 : (hhScan (k + 1)).1 = hHi (k + 1) := by
        change hHiStep (hhScan k).1 (k + 1) = hHiStep (hHi k) (k + 1); rw [ih.1]
      have h2 : (hhScan (k + 1)).2.length = k + 2 := by
        change (hHiStep (hhScan k).1 (k + 1) :: (hhScan k).2).length = k + 2
        rw [List.length_cons, ih.2.1]
      refine ⟨h1, h2, fun m hm => ?_⟩
      have hstep : (hhScan (k + 1)).2.reverse = (hhScan k).2.reverse ++ [hHi (k + 1)] := by
        change (hHiStep (hhScan k).1 (k + 1) :: (hhScan k).2).reverse = _
        rw [List.reverse_cons, ih.1]
      rw [hstep]
      by_cases hmk : m ≤ k
      · have hlen : m < (hhScan k).2.reverse.length := by rw [List.length_reverse, ih.2.1]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
        exact ih.2.2 m hmk
      · have hmeq : m = k + 1 := by omega
        subst hmeq
        have hlen : (hhScan k).2.reverse.length = k + 1 := by rw [List.length_reverse, ih.2.1]
        simp [List.getD_eq_getElem?_getD, hlen]
  have hpml_eq : ∀ m < 100, pMidLo m = (List.replicate N S :: mlTail).getD m [] := by
    have h := hchkTbl_sound midLoStep chkML
      (fun k xs ys hok => by
        have := hchkRow_sound (fun j x => x * (2 * N * k - (2 * j + 1))) (2 * N * k) xs ys 0 hok
        simpa [midLoStep] using this)
      mlTail 1 (List.replicate N S) hml_ok
    have hlen : mlTail.length = 99 := rfl
    intro m hm; exact h m (by omega)
  have hpth_eq : ∀ m < 100, pTrpHi m = (List.replicate (N - 1) S :: thTail).getD m [] := by
    have h := hchkTbl_sound trpHiStep chkTH
      (fun k xs ys hok => by
        have := hchkRow_sound (fun j x => x * (N * k - (j + 1)) + N * k - 1) (N * k) xs ys 0 hok
        simpa [trpHiStep] using this)
      thTail 1 (List.replicate (N - 1) S) hth_ok
    have hlen : thTail.length = 99 := rfl
    intro m hm; exact h m (by omega)
  have hul_eq : ∀ m < 100, ulLit.getD m 0 = uLo m := by
    have hlen : mlTail.length = 99 := rfl
    intro m hm
    rw [hchkSums_sound (fun xs => xs.sum / N) (List.replicate N S :: mlTail) ulLit hul_sum_ok m
      (by simp [hlen]; omega), ← hpml_eq m hm]
  have huh_eq : ∀ m < 100, uhLit.getD m 0 = uHi m := by
    have hlen : thTail.length = 99 := rfl
    intro m hm
    rw [hchkSums_sound (fun xs => (S + 2 * xs.sum + 2 * N - 1) / (2 * N)) (List.replicate (N - 1) S :: thTail) uhLit huh_sum_ok m
      (by simp [hlen]; omega), ← hpth_eq m hm]
  have hhh_eq : ∀ m < 100, hh_tbl.getD m 0 = hHi m := fun m hm => (hhhScan_eq 99).2.2 m (by omega)
  have h45_nat : 9 * S * S ≤ 10 * uLo 45 * hLo 45 := by
    have hu45 : uLo 45 = 205378 := by rw [← hul_eq 45 (by omega)]; rfl
    have hh45 : 4394935 ≤ hLo 45 := by decide
    rw [hu45]
    exact le_trans (by norm_num [S]) (Nat.mul_le_mul_left (10 * 205378) hh45)
  have h45 : (9 / 10 : ℝ) ≤ (45 : ℝ) * (φ 45 : ℝ) * (H 45 : ℝ) := by
    have hu := (hu_bd' 45 (by omega)).1
    have hH := (hH_bd' 45).1
    have hu_nn : 0 ≤ (45 : ℝ) * (φ 45 : ℝ) := le_trans (by positivity) hu
    have hmul := mul_le_mul hu hH (by positivity) hu_nn
    have hnat_r : (9 / 10 : ℝ) ≤ ((Nat.cast (uLo 45) : ℝ) / (S : ℝ)) * ((Nat.cast (hLo 45) : ℝ) / (S : ℝ)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
      have hcast : ((9 * S * S : ℕ) : ℝ) ≤ ((10 * uLo 45 * hLo 45 : ℕ) : ℝ) := Nat.cast_le.mpr h45_nat
      push_cast at hcast; linarith
    exact le_trans hnat_r hmul
  let chkQ1 : ℕ → Bool := fun j =>
    let num := if j ≤ 5 then 9 else if j ≤ 7 then 5 else if j ≤ 8 then 11 else if j ≤ 10 then 3 else 15
    let den := if j ≤ 5 then 4 else if j ≤ 7 then 2 else if j ≤ 8 then 4 else if j ≤ 10 then 1 else 4
    den * (j - 1) * S ≤ num * (j + 1) * ulLit.getD j 0
  have hchkQ1_all : (List.range 18).all (fun i => chkQ1 (i + 2)) = true := by decide
  have hM2_19 : ∀ j : ℕ, 2 ≤ j → j ≤ 19 →
      q₁ j ≤ (if j ≤ 5 then 9 / 4 else if j ≤ 7 then 5 / 2 else if j ≤ 8 then 11 / 4 else if j ≤ 10 then 3 else 15 / 4) * φ j := by
    intro j hj2 hj19
    have hok : chkQ1 j = true := by
      have := List.all_eq_true.mp hchkQ1_all (j - 2) (by simp [List.mem_range]; omega)
      simpa [show j - 2 + 2 = j by omega] using this
    have hφ_lb : (uLo j : ℝ) / ((S : ℝ) * (j : ℝ)) ≤ (φ j : ℝ) := by
      have := (hu_bd' j (by omega)).1; rw [div_le_iff₀ (by positivity)] at this ⊢; linarith
    have hnat_q : (if j ≤ 5 then (4 : ℕ) else if j ≤ 7 then 2 else if j ≤ 8 then 4 else if j ≤ 10 then 1 else 4) * (j - 1) * S ≤
        (if j ≤ 5 then (9 : ℕ) else if j ≤ 7 then 5 else if j ≤ 8 then 11 else if j ≤ 10 then 3 else 15) * (j + 1) * uLo j := by
      dsimp only [chkQ1] at hok; rw [hul_eq j (by omega)] at hok; exact of_decide_eq_true hok
    have hR : (q₁ j : ℝ) ≤ (if j ≤ 5 then (9 / 4 : ℝ) else if j ≤ 7 then 5 / 2 else if j ≤ 8 then 11 / 4 else if j ≤ 10 then 3 else 15 / 4) * (φ j : ℝ) := by
      dsimp only [q₁]; rw [if_pos hj2]; push_cast
      have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ j)
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := by positivity
      have h1 : ((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1)) ≤
          (if j ≤ 5 then (9 / 4 : ℝ) else if j ≤ 7 then 5 / 2 else if j ≤ 8 then 11 / 4 else if j ≤ 10 then 3 else 15 / 4) *
            ((uLo j : ℝ) / ((S : ℝ) * (j : ℝ))) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hstep : ∀ num den : ℕ, 0 < den → den * (j - 1) * S ≤ num * (j + 1) * uLo j →
            ((j : ℝ) - 1) * ((S : ℝ) * (j : ℝ)) ≤ ((num : ℝ) / (den : ℝ)) * (uLo j : ℝ) * ((j : ℝ) * ((j : ℝ) + 1)) := by
          intro num den hden hle
          have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
          have hcr : (den : ℝ) * ((j : ℝ) - 1) * (S : ℝ) ≤ (num : ℝ) * ((j : ℝ) + 1) * (uLo j : ℝ) := by
            have : ((den * (j - 1) * S : ℕ) : ℝ) ≤ ((num * (j + 1) * uLo j : ℕ) : ℝ) := by exact_mod_cast hle
            push_cast [hj1] at this; exact this
          have hm := mul_le_mul_of_nonneg_right hcr hj_nn
          have : (den : ℝ) * (((j : ℝ) - 1) * ((S : ℝ) * (j : ℝ))) ≤ (den : ℝ) * (((num : ℝ) / (den : ℝ)) * (uLo j : ℝ) * ((j : ℝ) * ((j : ℝ) + 1))) := by
            field_simp [hden_r.ne']; linarith
          exact le_of_mul_le_mul_left this hden_r
        by_cases h5 : j ≤ 5
        · simp only [h5, ↓reduceIte] at hnat_q ⊢; exact hstep 9 4 (by norm_num) hnat_q
        · by_cases h7 : j ≤ 7
          · simp only [h5, h7, ↓reduceIte] at hnat_q ⊢; exact hstep 5 2 (by norm_num) hnat_q
          · by_cases h8 : j ≤ 8
            · simp only [h5, h7, h8, ↓reduceIte] at hnat_q ⊢; exact hstep 11 4 (by norm_num) hnat_q
            · by_cases h10 : j ≤ 10
              · simp only [h5, h7, h8, h10, ↓reduceIte] at hnat_q ⊢; simpa using hstep 3 1 (by norm_num) hnat_q
              · simp only [h5, h7, h8, h10, ↓reduceIte] at hnat_q ⊢; exact hstep 15 4 (by norm_num) hnat_q
      exact le_trans h1 (mul_le_mul_of_nonneg_left hφ_lb (by split_ifs <;> norm_num))
    by_cases h5 : j ≤ 5
    · have : (q₁ j : ℝ) ≤ (9 / 4 : ℝ) * (φ j : ℝ) := by simp only [h5, ↓reduceIte] at hR; exact hR
      simp only [h5, ↓reduceIte]
      exact Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]; exact this)
    · by_cases h7 : j ≤ 7
      · have : (q₁ j : ℝ) ≤ (5 / 2 : ℝ) * (φ j : ℝ) := by simp only [h5, h7, ↓reduceIte] at hR; exact hR
        simp only [h5, h7, ↓reduceIte]
        exact Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]; exact this)
      · by_cases h8 : j ≤ 8
        · have : (q₁ j : ℝ) ≤ (11 / 4 : ℝ) * (φ j : ℝ) := by simp only [h5, h7, h8, ↓reduceIte] at hR; exact hR
          simp only [h5, h7, h8, ↓reduceIte]
          exact Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]; exact this)
        · by_cases h10 : j ≤ 10
          · have : (q₁ j : ℝ) ≤ (3 : ℝ) * (φ j : ℝ) := by simp only [h5, h7, h8, h10, ↓reduceIte] at hR; exact hR
            simp only [h5, h7, h8, h10, ↓reduceIte]
            exact Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_mul, Rat.cast_ofNat]; exact this)
          · have : (q₁ j : ℝ) ≤ (15 / 4 : ℝ) * (φ j : ℝ) := by simp only [h5, h7, h8, h10, ↓reduceIte] at hR; exact hR
            simp only [h5, h7, h8, h10, ↓reduceIte]
            exact Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]; exact this)
  refine ⟨h45, hH100_bd, hM2_19, uLo, uHi, hHi, fun k => (hH_bd' k).2, hu_bd', ?_⟩
  intro k hk8 hk99
  have hnat := p0_r0_table_chk k hk8 hk99
  have hmap1 : ((List.range (k - 1)).map fun i =>
      let j := i + 1
      (uhLit.getD j 0 * uhLit.getD (k - j) 0 + j * (k - j) - 1) / (j * (k - j))) =
      ((List.range (k - 1)).map fun i =>
      let j := i + 1
      (uHi j * uHi (k - j) + j * (k - j) - 1) / (j * (k - j))) := by
    apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi; dsimp only
    rw [huh_eq (i + 1) (by omega), huh_eq (k - (i + 1)) (by omega)]
  have hmap2 : ((List.range (k - 2)).map fun i =>
      let j := i + 2
      ((j - 1) * ulLit.getD (k - j) 0 * 1000000) / (j * (j + 1) * (k - j))) =
      ((List.range (k - 2)).map fun i =>
      let j := i + 2
      ((j - 1) * uLo (k - j) * 1000000) / (j * (j + 1) * (k - j))) := by
    apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi; dsimp only
    rw [hul_eq (k - (i + 2)) (by omega)]
  have hul_k : ulLit.getD k 0 = uLo k := hul_eq k (by omega)
  have huh_k : uhLit.getD k 0 = uHi k := huh_eq k (by omega)
  have hhh_k : hhLit.getD k 0 = hHi k := by rw [← hhh_lit]; exact hhh_eq k (by omega)
  dsimp only [ulLit, uhLit, hhLit] at hmap1 hmap2 hul_k huh_k hhh_k
  rw [hmap1, hmap2, huh_k, hul_k, hhh_k] at hnat
  exact hnat

private lemma p0_r0_table :
    ∀ (φ : ℕ → ℚ),
      φ 0 = 0 →
      (∀ n : ℕ, 1 ≤ n →
        (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
          ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ)) →
      let H : ℕ → ℚ := fun m => ∑ j ∈ Finset.range m, (1 / ((j + 1 : ℕ) : ℚ))
      let q₁ : ℕ → ℚ := fun m => if 2 ≤ m then ((m : ℚ) - 1) / ((m : ℚ) * ((m : ℚ) + 1)) else 0
      (9 / 10 : ℝ) ≤ (45 : ℝ) * (φ 45 : ℝ) * (H 45 : ℝ) ∧
      ((518 / 100 : ℝ) ≤ (H 100 : ℝ) ∧ (H 100 : ℝ) ≤ 519 / 100) ∧
      (∀ j : ℕ, 2 ≤ j → j ≤ 19 →
        q₁ j ≤ (if j ≤ 5 then 9 / 4 else if j ≤ 7 then 5 / 2 else if j ≤ 8 then 11 / 4 else if j ≤ 10 then 3 else 15 / 4) * φ j) ∧
      (∀ k : ℕ, 8 ≤ k → k ≤ 99 →
        let A1 : ℚ := ((k : ℚ) - 1) / (k : ℚ)
        let B : ℚ := φ k
        let E : ℚ := ∑ j ∈ Finset.Ico 1 k, φ j * φ (k - j)
        let B1 : ℚ := ((k : ℚ) + 1) * (∑ j ∈ Finset.Ico 2 k,
            (((j : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) + 1))) * φ (k - j)) +
          ((k : ℚ) - 1) / ((k : ℚ) * ((k : ℚ) + 1))
        let A2 : ℚ := (((k : ℚ) + 1) * ((k : ℚ) + 2) / (k : ℚ)) * (H k - 2)
        E - 2 * (B / A1) * B1 + (B / A1) ^ 2 * A2 ≤ 0) := by
  intro φ hφ0 hrec H q₁
  obtain ⟨h45, hH100_bd, hM2_19, uLo, uHi, hHi, hH_ub_all, hu_bd_raw, hnat_all⟩ :=
    p0_r0_table_bounds φ hφ0 hrec
  let S : ℕ := 1000000
  let M : ℕ := S * S
  have hS_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hu_bd : ∀ k : ℕ, 1 ≤ k →
      (uLo k : ℝ) / (S : ℝ) ≤ (k : ℝ) * (φ k : ℝ) ∧
      (k : ℝ) * (φ k : ℝ) ≤ (uHi k : ℝ) / (S : ℝ) := hu_bd_raw
  refine ⟨h45, hH100_bd, hM2_19, ?_⟩
  intro k hk8 hk99
  have hnat : (k - 1) * (k - 1) *
      (((List.range (k - 1)).map fun i =>
        let j := i + 1
        (uHi j * uHi (k - j) + j * (k - j) - 1) / (j * (k - j))).sum) * S * k +
      (k + 1) * (k + 2) * (hHi k - 2 * S) * uHi k * uHi k ≤
      2 * (k - 1) * uLo k * (k + 1) * k *
      ((((List.range (k - 2)).map fun i =>
        let j := i + 2
        ((j - 1) * uLo (k - j) * S) / (j * (j + 1) * (k - j))).sum) +
        ((k - 1) * M) / (k * (k + 1) * (k + 1))) := hnat_all k hk8 hk99
  have hH_bd : ∀ m : ℕ, True ∧ (H m : ℝ) ≤ (hHi m : ℝ) / (S : ℝ) := fun m => ⟨trivial, hH_ub_all m⟩
  -- Translate hnat to ℝ then to ℚ!
  have hR : (∑ j ∈ Finset.Ico 1 k, (φ j : ℝ) * (φ (k - j) : ℝ)) -
      2 * ((φ k : ℝ) / (((k : ℝ) - 1) / (k : ℝ))) *
        (((k : ℝ) + 1) * (∑ j ∈ Finset.Ico 2 k,
            (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ)) +
          ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) + 1))) +
      ((φ k : ℝ) / (((k : ℝ) - 1) / (k : ℝ))) ^ 2 *
        ((((k : ℝ) + 1) * ((k : ℝ) + 2) / (k : ℝ)) * ((H k : ℝ) - 2)) ≤ 0 := by
    have hE_ub : ∑ j ∈ Finset.Ico 1 k, (φ j : ℝ) * (φ (k - j) : ℝ) ≤
        ((((List.range (k - 1)).map fun i =>
          let j := i + 1
          (uHi j * uHi (k - j) + j * (k - j) - 1) / (j * (k - j))).sum : ℕ) : ℝ) / ((S : ℝ) ^ 2) := by
      have hbij : ∑ j ∈ Finset.Ico 1 k, (φ j : ℝ) * (φ (k - j) : ℝ) =
          ∑ i ∈ Finset.range (k - 1), (φ (i + 1) : ℝ) * (φ (k - (i + 1)) : ℝ) := by
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
        · intro j₁ h₁ j₂ h₂ h; rw [Finset.mem_Ico] at h₁ h₂; omega
        · intro i hi; rw [Finset.mem_range] at hi; exact ⟨i + 1, by rw [Finset.mem_Ico]; omega, by omega⟩
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [show j - 1 + 1 = j by omega]
      rw [hbij]
      have hlist_sum_gen : ∀ (n : ℕ) (f : ℕ → ℕ), (((List.range n).map f).sum : ℝ) = ∑ i ∈ Finset.range n, (f i : ℝ) := by
        intro n f; induction n with
        | zero => simp
        | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Nat.cast_add, ih, Finset.sum_range_succ]
      have hlist_sum : ((((List.range (k - 1)).map fun i =>
          let j := i + 1
          (uHi j * uHi (k - j) + j * (k - j) - 1) / (j * (k - j))).sum : ℕ) : ℝ) =
          ∑ i ∈ Finset.range (k - 1),
            (((uHi (i + 1) * uHi (k - (i + 1)) + (i + 1) * (k - (i + 1)) - 1) /
              ((i + 1) * (k - (i + 1))) : ℕ) : ℝ) := hlist_sum_gen (k - 1) _
      rw [hlist_sum, Finset.sum_div]
      apply Finset.sum_le_sum; intro i hi; rw [Finset.mem_range] at hi
      set j := i + 1
      have h1 := (hu_bd j (by omega)).2
      have h2 := (hu_bd (k - j) (by omega)).2
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
      have hkj_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - j by omega)
      have hφ1 : (φ j : ℝ) ≤ (uHi j : ℝ) / ((S : ℝ) * (j : ℝ)) := by
        rw [le_div_iff₀ (mul_pos hS_pos hj_pos)]
        have := (le_div_iff₀ hS_pos).mp h1; linarith only [this]
      have hφ2 : (φ (k - j) : ℝ) ≤ (uHi (k - j) : ℝ) / ((S : ℝ) * ((k - j : ℕ) : ℝ)) := by
        rw [le_div_iff₀ (mul_pos hS_pos hkj_pos)]
        have := (le_div_iff₀ hS_pos).mp h2; linarith only [this]
      have hφ1_nn : 0 ≤ (φ j : ℝ) := by
        have := (hu_bd j (by omega)).1
        have : 0 ≤ (j : ℝ) * (φ j : ℝ) := le_trans (div_nonneg (Nat.cast_nonneg _) hS_pos.le) this
        exact nonneg_of_mul_nonneg_right this hj_pos
      have hφ2_nn : 0 ≤ (φ (k - j) : ℝ) := by
        have := (hu_bd (k - j) (by omega)).1
        have : 0 ≤ ((k - j : ℕ) : ℝ) * (φ (k - j) : ℝ) := le_trans (div_nonneg (Nat.cast_nonneg _) hS_pos.le) this
        exact nonneg_of_mul_nonneg_right this hkj_pos
      calc (φ j : ℝ) * (φ (k - j) : ℝ)
          ≤ ((uHi j : ℝ) / ((S : ℝ) * (j : ℝ))) * ((uHi (k - j) : ℝ) / ((S : ℝ) * ((k - j : ℕ) : ℝ))) :=
            mul_le_mul hφ1 hφ2 hφ2_nn (div_nonneg (Nat.cast_nonneg _) (mul_pos hS_pos hj_pos).le)
        _ = ((uHi j * uHi (k - j) : ℕ) : ℝ) / (((j * (k - j) : ℕ) : ℝ) * (S : ℝ) ^ 2) := by
            push_cast; ring
        _ ≤ (((uHi j * uHi (k - j) + j * (k - j) - 1) / (j * (k - j)) : ℕ) : ℝ) / (S : ℝ) ^ 2 := by
            rw [div_le_div_iff₀ (mul_pos (by exact_mod_cast (Nat.mul_pos (show 0 < j by omega) (show 0 < k - j by omega))) (sq_pos_of_pos hS_pos)) (sq_pos_of_pos hS_pos)]
            have hd : uHi j * uHi (k - j) ≤
                ((uHi j * uHi (k - j) + j * (k - j) - 1) / (j * (k - j))) * (j * (k - j)) := by
              set dd := j * (k - j)
              set uu := uHi j * uHi (k - j)
              have hjk_pos : 0 < dd := Nat.mul_pos (by omega) (by omega)
              have hdm := Nat.div_add_mod (uu + dd - 1) dd
              have hmod := Nat.mod_lt (uu + dd - 1) hjk_pos
              rw [Nat.mul_comm] at hdm
              omega
            have hd' : ((uHi j * uHi (k - j) : ℕ) : ℝ) ≤
                (((uHi j * uHi (k - j) + j * (k - j) - 1) / (j * (k - j)) : ℕ) : ℝ) * ((j * (k - j) : ℕ) : ℝ) := by
              exact_mod_cast hd
            have := mul_le_mul_of_nonneg_right hd' (sq_nonneg (S : ℝ))
            linarith only [this]
    have hB1_lb : (((((List.range (k - 2)).map fun i =>
          let j := i + 2
          ((j - 1) * uLo (k - j) * S) / (j * (j + 1) * (k - j))).sum) +
          ((k - 1) * M) / (k * (k + 1) * (k + 1)) : ℕ) : ℝ) / ((S : ℝ) ^ 2) ≤
        (∑ j ∈ Finset.Ico 2 k, (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ)) +
          (((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) + 1))) / ((k : ℝ) + 1) := by
      have hbij : ∑ j ∈ Finset.Ico 2 k, (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ) =
          ∑ i ∈ Finset.range (k - 2), ((((i + 2 : ℕ) : ℝ) - 1) / (((i + 2 : ℕ) : ℝ) * (((i + 2 : ℕ) : ℝ) + 1))) * (φ (k - (i + 2)) : ℝ) := by
        refine Finset.sum_bij (fun j _ => j - 2) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
        · intro j₁ h₁ j₂ h₂ h; rw [Finset.mem_Ico] at h₁ h₂; omega
        · intro i hi; rw [Finset.mem_range] at hi; exact ⟨i + 2, by rw [Finset.mem_Ico]; omega, by omega⟩
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [show j - 2 + 2 = j by omega]
      rw [hbij, Nat.cast_add, add_div]
      apply add_le_add
      · have hlist_sum : ((((List.range (k - 2)).map fun i =>
            let j := i + 2
            ((j - 1) * uLo (k - j) * S) / (j * (j + 1) * (k - j))).sum : ℕ) : ℝ) =
            ∑ i ∈ Finset.range (k - 2),
              ((((i + 2 - 1) * uLo (k - (i + 2)) * S) / ((i + 2) * (i + 2 + 1) * (k - (i + 2))) : ℕ) : ℝ) := by
          have hgen : ∀ (n : ℕ) (f : ℕ → ℕ), (((List.range n).map f).sum : ℝ) = ∑ i ∈ Finset.range n, (f i : ℝ) := by
            intro n f; induction n with
            | zero => simp
            | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Nat.cast_add, ih, Finset.sum_range_succ]
          exact hgen (k - 2) _
        rw [hlist_sum, Finset.sum_div]
        apply Finset.sum_le_sum; intro i hi; rw [Finset.mem_range] at hi
        set j := i + 2
        have h1 := (hu_bd (k - j) (by omega)).1
        have hkj_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - j by omega)
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
        have hφ : (uLo (k - j) : ℝ) / ((S : ℝ) * ((k - j : ℕ) : ℝ)) ≤ (φ (k - j) : ℝ) := by
          rw [div_le_iff₀ (mul_pos hS_pos hkj_pos)]
          have := (div_le_iff₀ hS_pos).mp h1; linarith only [this]
        calc ((((j - 1) * uLo (k - j) * S) / (j * (j + 1) * (k - j)) : ℕ) : ℝ) / (S : ℝ) ^ 2
            ≤ (((j - 1) * uLo (k - j) * S : ℕ) : ℝ) / (((j * (j + 1) * (k - j) : ℕ) : ℝ) * (S : ℝ) ^ 2) := by
              rw [div_le_div_iff₀ (sq_pos_of_pos hS_pos) (mul_pos (by exact_mod_cast (Nat.mul_pos (Nat.mul_pos (show 0 < j by omega) (by omega)) (show 0 < k - j by omega))) (sq_pos_of_pos hS_pos))]
              have hd := Nat.div_mul_le_self ((j - 1) * uLo (k - j) * S) (j * (j + 1) * (k - j))
              have hd' : ((((j - 1) * uLo (k - j) * S / (j * (j + 1) * (k - j)) : ℕ) : ℝ)) *
                  ((j * (j + 1) * (k - j) : ℕ) : ℝ) ≤ (((j - 1) * uLo (k - j) * S : ℕ) : ℝ) := by
                exact_mod_cast hd
              have := mul_le_mul_of_nonneg_right hd' (sq_nonneg (S : ℝ))
              linarith only [this]
          _ = (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * ((uLo (k - j) : ℝ) / ((S : ℝ) * ((k - j : ℕ) : ℝ))) := by
              have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ j)
              push_cast; rw [hj1]; field_simp [hS_pos.ne', hj_pos.ne', hkj_pos.ne', (show (j : ℝ) + 1 ≠ 0 by linarith only [hj_pos])]
          _ ≤ _ := mul_le_mul_of_nonneg_left hφ (div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ j by omega))) (mul_pos hj_pos (by linarith only [hj_pos])).le)
      · have hd := Nat.div_mul_le_self ((k - 1) * M) (k * (k + 1) * (k + 1))
        have hd' : ((((k - 1) * M) / (k * (k + 1) * (k + 1)) : ℕ) : ℝ) * ((k * (k + 1) * (k + 1) : ℕ) : ℝ) ≤
            (((k - 1) * M : ℕ) : ℝ) := by exact_mod_cast hd
        have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ k)
        have hM_eq : (M : ℝ) = (S : ℝ) ^ 2 := by dsimp only [M]; push_cast; ring
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        rw [div_div, div_le_div_iff₀ (sq_pos_of_pos hS_pos) (mul_pos (mul_pos hk_pos (by linarith only [hk_pos])) (by linarith only [hk_pos]))]
        push_cast [hk1] at hd' ⊢; rw [hM_eq] at hd'
        linarith only [hd']
    have hBl := (hu_bd k (by omega)).1
    have hBh := (hu_bd k (by omega)).2
    have hHh := (hH_bd k).2
    have h4q : (2 : ℚ) ≤ H k := by
      have hsub : ∑ j ∈ Finset.range 4, (1 : ℚ) / ((j + 1 : ℕ) : ℚ) ≤
          ∑ j ∈ Finset.range k, (1 : ℚ) / ((j + 1 : ℕ) : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : 4 ≤ k)) (fun _ _ _ => by positivity)
      have h4v : ∑ j ∈ Finset.range 4, (1 : ℚ) / ((j + 1 : ℕ) : ℚ) = 25 / 12 := by
        rw [show Finset.range 4 = {0, 1, 2, 3} by decide]; norm_num
      dsimp only [H]; linarith only [hsub, h4v]
    have h4r : (2 : ℝ) ≤ (H k : ℝ) := by exact_mod_cast h4q
    have h2S_le : 2 * S ≤ hHi k := by
      have : (2 * S : ℝ) ≤ (hHi k : ℝ) := by
        have := le_trans h4r hHh; rw [le_div_iff₀ (by positivity)] at this; linarith
      exact_mod_cast this
    -- Rewrite hnat using hul_eq and huh_eq
    set sE_n : ℕ := ((List.range (k - 1)).map fun i =>
      let j := i + 1
      (uHi j * uHi (k - j) + j * (k - j) - 1) / (j * (k - j))).sum
    set sB_n : ℕ := ((List.range (k - 2)).map fun i =>
      let j := i + 2
      ((j - 1) * uLo (k - j) * S) / (j * (j + 1) * (k - j))).sum +
      ((k - 1) * M) / (k * (k + 1) * (k + 1))
    have hnat_r : (((k - 1 : ℕ) : ℝ) ^ 2) * (sE_n : ℝ) * (S : ℝ) * (k : ℝ) +
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((hHi k : ℝ) - 2 * (S : ℝ)) * (uHi k : ℝ) ^ 2 ≤
        2 * ((k - 1 : ℕ) : ℝ) * (uLo k : ℝ) * ((k : ℝ) + 1) * (k : ℝ) * (sB_n : ℝ) := by
      have hnat_c : (((k - 1) * (k - 1) * sE_n * S * k +
          (k + 1) * (k + 2) * (hHi k - 2 * S) * uHi k * uHi k : ℕ) : ℝ) ≤
          ((2 * (k - 1) * uLo k * (k + 1) * k * sB_n : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have h2S_r : ((hHi k - 2 * S : ℕ) : ℝ) = (hHi k : ℝ) - 2 * (S : ℝ) := by exact_mod_cast Int.ofNat_sub h2S_le
      push_cast [h2S_r] at hnat_c
      have h_l : (((k - 1 : ℕ) : ℝ) ^ 2) * (sE_n : ℝ) * (S : ℝ) * (k : ℝ) +
          ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((hHi k : ℝ) - 2 * (S : ℝ)) * (uHi k : ℝ) ^ 2 =
          ((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * (sE_n : ℝ) * (S : ℝ) * (k : ℝ) +
          ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((hHi k : ℝ) - 2 * (S : ℝ)) * (uHi k : ℝ) * (uHi k : ℝ) := by ring
      linarith only [hnat_c, h_l]
    have hk1_q : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ k)
    rw [hk1_q] at hnat_r
    have hk8_r : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
    have hA1_pos : 0 < ((k : ℝ) - 1) / (k : ℝ) := div_pos (by linarith only [hk8_r]) (by linarith only [hk8_r])
    have hφk_nn : 0 ≤ (φ k : ℝ) := nonneg_of_mul_nonneg_right (le_trans (div_nonneg (Nat.cast_nonneg _) hS_pos.le) hBl) (by linarith only [hk8_r])
    -- Multiply target by A1^2 = ((k-1)/k)^2 > 0!
    suffices (((k : ℝ) - 1) / (k : ℝ)) ^ 2 * (∑ j ∈ Finset.Ico 1 k, (φ j : ℝ) * (φ (k - j) : ℝ)) +
        (φ k : ℝ) ^ 2 * ((((k : ℝ) + 1) * ((k : ℝ) + 2) / (k : ℝ)) * ((H k : ℝ) - 2)) ≤
        2 * (((k : ℝ) - 1) / (k : ℝ)) * (φ k : ℝ) *
          (((k : ℝ) + 1) * (∑ j ∈ Finset.Ico 2 k,
              (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ)) +
            ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) + 1))) by
      set EE := ∑ j ∈ Finset.Ico 1 k, (φ j : ℝ) * (φ (k - j) : ℝ)
      set BB1 := ((k : ℝ) + 1) * (∑ j ∈ Finset.Ico 2 k,
              (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ)) +
            ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) + 1))
      set AA2 := (((k : ℝ) + 1) * ((k : ℝ) + 2) / (k : ℝ)) * ((H k : ℝ) - 2)
      have heq : (((k : ℝ) - 1) / (k : ℝ)) ^ 2 *
          (EE - 2 * ((φ k : ℝ) / (((k : ℝ) - 1) / (k : ℝ))) * BB1 + ((φ k : ℝ) / (((k : ℝ) - 1) / (k : ℝ))) ^ 2 * AA2) =
          (((k : ℝ) - 1) / (k : ℝ)) ^ 2 * EE + (φ k : ℝ) ^ 2 * AA2 - 2 * (((k : ℝ) - 1) / (k : ℝ)) * (φ k : ℝ) * BB1 := by
        field_simp [(show (k : ℝ) ≠ 0 by linarith only [hk8_r]), (show (k : ℝ) - 1 ≠ 0 by linarith only [hk8_r])]
        ring
      exact nonpos_of_mul_nonpos_right (by linarith only [heq, this]) (sq_pos_of_pos hA1_pos)
    have hH_sub_nn : 0 ≤ (H k : ℝ) - 2 := by linarith only [h4r]
    have hterm_e : (((k : ℝ) - 1) / (k : ℝ)) ^ 2 * (∑ j ∈ Finset.Ico 1 k, (φ j : ℝ) * (φ (k - j) : ℝ)) ≤
        (((k : ℝ) - 1) / (k : ℝ)) ^ 2 *
          (((((List.range (k - 1)).map fun i =>
            let j := i + 1
            (uHi j * uHi (k - j) + j * (k - j) - 1) / (j * (k - j))).sum : ℕ) : ℝ) / (S : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hE_ub (sq_nonneg _)
    have hterm_a2 : (φ k : ℝ) ^ 2 * ((((k : ℝ) + 1) * ((k : ℝ) + 2) / (k : ℝ)) * ((H k : ℝ) - 2)) ≤
        ((uHi k : ℝ) / ((S : ℝ) * (k : ℝ))) ^ 2 *
          ((((k : ℝ) + 1) * ((k : ℝ) + 2) / (k : ℝ)) * ((hHi k : ℝ) / (S : ℝ) - 2)) := by
      have hφ_le : (φ k : ℝ) ≤ (uHi k : ℝ) / ((S : ℝ) * (k : ℝ)) := by
        rw [le_div_iff₀ (by positivity)] at hBh ⊢; linarith
      exact mul_le_mul (pow_le_pow_left₀ hφk_nn hφ_le 2)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (mul_nonneg (by positivity) hH_sub_nn) (sq_nonneg _)
    have hterm_b1 : 2 * (((k : ℝ) - 1) / (k : ℝ)) * ((uLo k : ℝ) / ((S : ℝ) * (k : ℝ))) *
          (((k : ℝ) + 1) * ((((((List.range (k - 2)).map fun i =>
            let j := i + 2
            ((j - 1) * uLo (k - j) * S) / (j * (j + 1) * (k - j))).sum) +
            ((k - 1) * M) / (k * (k + 1) * (k + 1)) : ℕ) : ℝ) / (S : ℝ) ^ 2)) ≤
        2 * (((k : ℝ) - 1) / (k : ℝ)) * (φ k : ℝ) *
          (((k : ℝ) + 1) * (∑ j ∈ Finset.Ico 2 k,
              (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ)) +
            ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) + 1))) := by
      have hφ_ge : (uLo k : ℝ) / ((S : ℝ) * (k : ℝ)) ≤ (φ k : ℝ) := by
        rw [div_le_iff₀ (by positivity)] at hBl ⊢; linarith
      have hrhs_eq : ((k : ℝ) + 1) * ((∑ j ∈ Finset.Ico 2 k,
              (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ)) +
            (((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) + 1))) / ((k : ℝ) + 1)) =
          ((k : ℝ) + 1) * (∑ j ∈ Finset.Ico 2 k,
              (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ)) +
            ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) + 1)) := by
        have : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      apply mul_le_mul (mul_le_mul_of_nonneg_left hφ_ge (by positivity))
        (by rw [← hrhs_eq]; exact mul_le_mul_of_nonneg_left hB1_lb (by positivity))
        (by positivity) (by positivity)
    have hmid_ineq : (((k : ℝ) - 1) / (k : ℝ)) ^ 2 *
          (((((List.range (k - 1)).map fun i =>
            let j := i + 1
            (uHi j * uHi (k - j) + j * (k - j) - 1) / (j * (k - j))).sum : ℕ) : ℝ) / (S : ℝ) ^ 2) +
        ((uHi k : ℝ) / ((S : ℝ) * (k : ℝ))) ^ 2 *
          ((((k : ℝ) + 1) * ((k : ℝ) + 2) / (k : ℝ)) * ((hHi k : ℝ) / (S : ℝ) - 2)) ≤
        2 * (((k : ℝ) - 1) / (k : ℝ)) * ((uLo k : ℝ) / ((S : ℝ) * (k : ℝ))) *
          (((k : ℝ) + 1) * ((((((List.range (k - 2)).map fun i =>
            let j := i + 2
            ((j - 1) * uLo (k - j) * S) / (j * (j + 1) * (k - j))).sum) +
            ((k - 1) * M) / (k * (k + 1) * (k + 1)) : ℕ) : ℝ) / (S : ℝ) ^ 2)) := by
      have hden_pos : (0 : ℝ) < (S : ℝ) ^ 3 * (k : ℝ) ^ 3 := mul_pos (pow_pos hS_pos 3) (pow_pos (by linarith only [hk8_r]) 3)
      have h1 := div_le_div_of_nonneg_right hnat_r hden_pos.le
      have hSk_ne : (S : ℝ) ≠ 0 := hS_pos.ne'
      have hk_ne : (k : ℝ) ≠ 0 := by linarith only [hk8_r]
      set sE : ℝ := ((((List.range (k - 1)).map fun i =>
            let j := i + 1
            (uHi j * uHi (k - j) + j * (k - j) - 1) / (j * (k - j))).sum : ℕ) : ℝ)
      set sB : ℝ := (((((List.range (k - 2)).map fun i =>
            let j := i + 2
            ((j - 1) * uLo (k - j) * S) / (j * (j + 1) * (k - j))).sum) +
            ((k - 1) * M) / (k * (k + 1) * (k + 1)) : ℕ) : ℝ)
      have hl : (((k : ℝ) - 1) / (k : ℝ)) ^ 2 * (sE / (S : ℝ) ^ 2) +
          ((uHi k : ℝ) / ((S : ℝ) * (k : ℝ))) ^ 2 *
            ((((k : ℝ) + 1) * ((k : ℝ) + 2) / (k : ℝ)) * ((hHi k : ℝ) / (S : ℝ) - 2)) =
          (((k : ℝ) - 1) ^ 2 * sE * (S : ℝ) * (k : ℝ) +
            ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((hHi k : ℝ) - 2 * (S : ℝ)) * (uHi k : ℝ) ^ 2) /
            ((S : ℝ) ^ 3 * (k : ℝ) ^ 3) := by
        field_simp [hSk_ne, hk_ne]
      have hr : 2 * (((k : ℝ) - 1) / (k : ℝ)) * ((uLo k : ℝ) / ((S : ℝ) * (k : ℝ))) *
          (((k : ℝ) + 1) * (sB / (S : ℝ) ^ 2)) =
          (2 * ((k : ℝ) - 1) * (uLo k : ℝ) * ((k : ℝ) + 1) * (k : ℝ) * sB) /
            ((S : ℝ) ^ 3 * (k : ℝ) ^ 3) := by
        field_simp [hSk_ne, hk_ne]
      rw [hl, hr]; exact h1
    linarith
  dsimp only
  exact Rat.cast_le (K := ℝ).mp (by push_cast; exact hR)

/-! ### Part 5: Analytic tail for p = 0, r = 0, k >= 100 -/


private lemma p0_r0_large_log_comb (Hr : ℕ → ℝ) (k M : ℕ) (hk : 100 ≤ k)
    (hM_def : M = (k - 1) / 2)
    (hH_sub_le_log : ∀ a b : ℕ, 1 ≤ a → a ≤ b → Hr b - Hr a ≤ Real.log ((b : ℝ) / (a : ℝ)))
    (hlog_le_H_sub : ∀ a b : ℕ, 1 ≤ a → a ≤ b → Real.log (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤ Hr b - Hr a) :
    Hr k - 6 / (k : ℝ) ≤ Hr M + (Hr (k - 2) - Hr (k - M - 1)) := by
  have h2M_le : 2 * M ≤ k - 1 := by omega
  have hk_le_2M : k - 1 ≤ 2 * M + 1 := by omega
  have h1 := hH_sub_le_log M k (by omega) (by omega)
  have h2 := hlog_le_H_sub (k - M - 1) (k - 2) (by omega) (by omega)
  have hidx1 : k - 2 + 1 = k - 1 := by omega
  have hidx2 : k - M - 1 + 1 = k - M := by omega
  rw [hidx1, hidx2] at h2
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hk1pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hkmpos : (0 : ℝ) < ((k - M : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - M by omega)
  have hlog_sub : Real.log ((k : ℝ) / (M : ℝ)) - Real.log (((k - 1 : ℕ) : ℝ) / ((k - M : ℕ) : ℝ)) =
      Real.log (((k : ℝ) * ((k - M : ℕ) : ℝ)) / ((M : ℝ) * ((k - 1 : ℕ) : ℝ))) := by
    rw [← Real.log_div (div_ne_zero hkpos.ne' hMpos.ne') (div_ne_zero hk1pos.ne' hkmpos.ne'),
      div_div_div_eq]
  have hle_exp : Real.log (((k : ℝ) * ((k - M : ℕ) : ℝ)) / ((M : ℝ) * ((k - 1 : ℕ) : ℝ))) ≤ 6 / (k : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hkpos hkmpos) (mul_pos hMpos hk1pos))
    have hrat : ((k : ℝ) * ((k - M : ℕ) : ℝ)) / ((M : ℝ) * ((k - 1 : ℕ) : ℝ)) - 1 ≤ 6 / (k : ℝ) := by
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; rfl
      have hkm : ((k - M : ℕ) : ℝ) = (k : ℝ) - (M : ℝ) := by rw [Nat.cast_sub (by omega : M ≤ k)]
      have hM_lo : (k : ℝ) - 2 ≤ 2 * (M : ℝ) := by
        have ha : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ k)]; push_cast; rfl
        have hb : ((k - 2 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
          have := Nat.cast_le (α := ℝ).mpr (show k - 2 ≤ 2 * M by omega); push_cast at this; exact this
        linarith
      have hM_hi : 2 * (M : ℝ) ≤ (k : ℝ) - 1 := by
        have ha : 2 * (M : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
          have := Nat.cast_le (α := ℝ).mpr (show 2 * M ≤ k - 1 by omega); push_cast at this; exact this
        linarith
      have hkq : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hden : 0 < (M : ℝ) * ((k : ℝ) - 1) := by rw [← hk1]; exact mul_pos hMpos hk1pos
      rw [hk1, hkm, sub_le_iff_le_add, div_le_iff₀ hden]
      have hrew : (6 / (k : ℝ) + 1) * ((M : ℝ) * ((k : ℝ) - 1)) =
          ((6 + (k : ℝ)) * (M : ℝ) * ((k : ℝ) - 1)) / (k : ℝ) := by field_simp [hkpos.ne']
      rw [hrew, le_div_iff₀ hkpos]
      have h1' : (k : ℝ) ^ 2 * ((k : ℝ) - (M : ℝ)) ≤ (k : ℝ) ^ 2 * ((k : ℝ) / 2 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have h2' : ((6 + (k : ℝ)) * ((k : ℝ) - 2) * ((k : ℝ) - 1)) / 2 ≤
          (6 + (k : ℝ)) * (M : ℝ) * ((k : ℝ) - 1) := by
        have := mul_le_mul_of_nonneg_left hM_lo (show 0 ≤ (6 + (k : ℝ)) * ((k : ℝ) - 1) by nlinarith)
        linarith
      have h3' : (k : ℝ) ^ 2 * ((k : ℝ) / 2 + 1) ≤ ((6 + (k : ℝ)) * ((k : ℝ) - 2) * ((k : ℝ) - 1)) / 2 := by
        have : ((6 + (k : ℝ)) * ((k : ℝ) - 2) * ((k : ℝ) - 1)) / 2 - (k : ℝ) ^ 2 * ((k : ℝ) / 2 + 1) =
            ((k : ℝ) * ((k : ℝ) - 16) + 12) / 2 := by ring
        nlinarith
      linarith
    linarith only [h, hrat]
  linarith only [h1, h2, hlog_sub, hle_exp]

private lemma p0_r0_large_helpers (φ : ℕ → ℚ) (hφ0 : φ 0 = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ))
    (h45 : (9 / 10 : ℝ) ≤ (45 : ℝ) * (φ 45 : ℝ) *
      ((∑ j ∈ Finset.range 45, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) : ℝ))
    (h100_bd : (518 / 100 : ℝ) ≤ ((∑ j ∈ Finset.range 100, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) : ℝ) ∧
      ((∑ j ∈ Finset.range 100, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) : ℝ) ≤ 519 / 100)
    (k : ℕ) (hk : 100 ≤ k) :
    let Hr : ℕ → ℝ := fun m => ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)
    let u : ℕ → ℝ := fun m => (m : ℝ) * (φ m : ℝ)
    (∀ a b : ℕ, 1 ≤ a → a ≤ b → u b ≤ u a) ∧
    (∀ m : ℕ, 1 ≤ m → u m ≤ 1 / Hr m) ∧
    (∀ m : ℕ, 45 ≤ m → (9 / 10 : ℝ) / Hr m ≤ u m) ∧
    (∀ m : ℕ, 1 ≤ m → 0 ≤ u m) ∧
    (∀ a b : ℕ, 1 ≤ a → a ≤ b → Hr b - Hr a ≤ Real.log ((b : ℝ) / (a : ℝ))) ∧
    (∀ a b : ℕ, 1 ≤ a → a ≤ b → Real.log (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤ Hr b - Hr a) ∧
    (∀ m n : ℕ, m ≤ n → Hr m ≤ Hr n) ∧
    ((518 / 100 : ℝ) ≤ Hr k) ∧
    (Hr k / (k : ℝ) ≤ 519 / 10000) := by
  intro Hr u
  have hu_eq : ∀ m : ℕ, 1 ≤ m → u m = ∫ t in (0 : ℝ)..1, ∏ j ∈ Finset.Icc 1 m, (1 - t / (j : ℝ)) := by
    intro m hm; have := u_eq_integral φ hφ0 hrec m; rwa [if_neg (by omega : m ≠ 0)] at this
  have hu_anti : ∀ a b : ℕ, 1 ≤ a → a ≤ b → u b ≤ u a := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have hstep : u (m + 1) ≤ u m := by
        rw [hu_eq (m + 1) (by omega), hu_eq m (by omega)]
        apply intervalIntegral.integral_mono_on zero_le_one
          ((cont_P (m + 1)).intervalIntegrable 0 1)
          ((cont_P m).intervalIntegrable 0 1)
        intro t ⟨ht0, ht1⟩
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
        have hPnn : 0 ≤ ∏ j ∈ Finset.Icc 1 m, (1 - t / (j : ℝ)) :=
          Finset.prod_nonneg fun j hj => by
            rw [Finset.mem_Icc] at hj
            have : t / (j : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast (show 0 < j by omega))]; exact le_trans ht1 (by exact_mod_cast hj.1)
            linarith
        exact mul_le_of_le_one_right hPnn (by linarith [div_nonneg ht0 (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))])
      linarith
  have hu_ub : ∀ m : ℕ, 1 ≤ m → u m ≤ 1 / Hr m := fun m hm => by
    rw [hu_eq m hm]; exact uk_le_inv_H m hm
  have hu_lb : ∀ m : ℕ, 45 ≤ m → (9 / 10 : ℝ) / Hr m ≤ u m := by
    intro m hm
    have hmono : ∀ n : ℕ, 45 ≤ n → u 45 * Hr 45 ≤ u n * Hr n := by
      intro n hn; induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih =>
        have hs := uk_mul_H_mono_ge6 n (by omega)
        dsimp only at hs
        rw [← hu_eq n (by omega), ← hu_eq (n + 1) (by omega)] at hs
        exact le_trans ih hs
    have hHr45 : (Hr 45 : ℝ) = ((∑ j ∈ Finset.range 45, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) : ℝ) := by
      dsimp only [Hr]; push_cast; rfl
    have h9 : (9 / 10 : ℝ) ≤ u m * Hr m := by
      have := hmono m hm; rw [hHr45] at this; exact le_trans h45 this
    rw [div_le_iff₀ (Finset.sum_pos (fun _ _ => by positivity) (Finset.nonempty_range_iff.mpr (by omega)))]
    exact h9
  have hu_nn : ∀ m : ℕ, 1 ≤ m → 0 ≤ u m := by
    intro m hm; rw [hu_eq m hm]
    apply intervalIntegral.integral_nonneg zero_le_one; intro t ⟨_, ht1⟩
    apply Finset.prod_nonneg; intro j hj; rw [Finset.mem_Icc] at hj
    have : t / (j : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast (show 0 < j by omega))]; exact le_trans ht1 (by exact_mod_cast hj.1)
    linarith
  have hH_sub_le_log : ∀ a b : ℕ, 1 ≤ a → a ≤ b → Hr b - Hr a ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
    intro a b ha hab; induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hb1 : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
      have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
      have hstep : 1 / ((b + 1 : ℕ) : ℝ) ≤ Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := by
        have h := Real.add_one_le_exp (-1 / ((b + 1 : ℕ) : ℝ))
        have hpos : 0 < (b : ℝ) / ((b + 1 : ℕ) : ℝ) := by positivity
        have hlog : Real.log ((b : ℝ) / ((b + 1 : ℕ) : ℝ)) ≤ -1 / ((b + 1 : ℕ) : ℝ) := by
          have : -1 / ((b + 1 : ℕ) : ℝ) + 1 = (b : ℝ) / ((b + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
          rw [this] at h; linarith [Real.log_le_log hpos h, Real.log_exp (-1 / ((b + 1 : ℕ) : ℝ))]
        rw [show ((b + 1 : ℕ) : ℝ) / (b : ℝ) = ((b : ℝ) / ((b + 1 : ℕ) : ℝ))⁻¹ by field_simp, Real.log_inv]
        push_cast at hlog ⊢
        linarith [show -(-1 / ((b : ℝ) + 1)) = 1 / ((b : ℝ) + 1) by ring]
      have hHstep : Hr (b + 1) - Hr b = 1 / ((b + 1 : ℕ) : ℝ) := by dsimp only [Hr]; rw [Finset.sum_range_succ]; ring
      have hlog_add : Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) = Real.log ((b : ℝ) / (a : ℝ)) + Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
      linarith
  have hlog_le_H_sub : ∀ a b : ℕ, 1 ≤ a → a ≤ b → Real.log (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤ Hr b - Hr a := by
    intro a b ha hab; induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      have hb1 : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
      have hb2 : (0 : ℝ) < ((b + 2 : ℕ) : ℝ) := by positivity
      have ha1 : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
      have hstep : Real.log (((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) ≤ 1 / ((b + 1 : ℕ) : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < ((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) by positivity)
        have : ((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) - 1 = 1 / ((b + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
        linarith
      have hHstep : Hr (b + 1) - Hr b = 1 / ((b + 1 : ℕ) : ℝ) := by dsimp only [Hr]; rw [Finset.sum_range_succ]; ring
      have hlog_add : Real.log (((b + 2 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) =
          Real.log (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) + Real.log (((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
      linarith
  have hH_ge : ∀ m n : ℕ, m ≤ n → Hr m ≤ Hr n := fun m n h =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => by positivity
  have hH100_eq : Hr 100 = ((∑ j ∈ Finset.range 100, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) : ℝ) := by
    dsimp only [Hr]; push_cast; rfl
  have hH100 : (518 / 100 : ℝ) ≤ Hr k := le_trans (by rw [hH100_eq]; exact h100_bd.1) (hH_ge 100 k hk)
  have hH_div_le : Hr k / (k : ℝ) ≤ Hr 100 / 100 := by
    have hmono : ∀ n : ℕ, 100 ≤ n → Hr n / (n : ℝ) ≤ Hr 100 / 100 := by
      intro n hn; induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih =>
        have hstep : Hr (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ Hr n / (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hHn1 : Hr (n + 1) = Hr n + 1 / ((n + 1 : ℕ) : ℝ) := Finset.sum_range_succ _ n
          have hH1 : (1 : ℝ) ≤ Hr n := by
            have : Hr 1 ≤ Hr n := hH_ge 1 n (by omega)
            have : Hr 1 = 1 := by simp [Hr]
            linarith
          rw [hHn1]; push_cast; field_simp; nlinarith
        linarith
    exact hmono k hk
  have hH100_ub : Hr 100 ≤ 519 / 100 := by rw [hH100_eq]; exact h100_bd.2
  exact ⟨hu_anti, hu_ub, hu_lb, hu_nn, hH_sub_le_log, hlog_le_H_sub, hH_ge, hH100, le_trans hH_div_le (by linarith [hH100_ub])⟩

private lemma p0_r0_large_neg_diff (φ : ℕ → ℚ) (hφ0 : φ 0 = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ))
    (k M : ℕ) (hk : 100 ≤ k) (hM_def : M = (k - 1) / 2)
    (hH_sub_le_log : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      (∑ j ∈ Finset.range b, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) -
        (∑ j ∈ Finset.range a, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤ Real.log ((b : ℝ) / (a : ℝ)))
    (hH_ge : ∀ m n : ℕ, m ≤ n →
      (∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤
        ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ))
    (hu_ub : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) * (φ m : ℝ) ≤ 1 / ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ))
    (hu_nn : ∀ m : ℕ, 1 ≤ m → 0 ≤ (m : ℝ) * (φ m : ℝ))
    (hH100 : (518 / 100 : ℝ) ≤ ∑ j ∈ Finset.range k, (1 : ℝ) / ((j + 1 : ℕ) : ℝ))
    (hu_pos : 0 < (k : ℝ) * (φ k : ℝ))
    (hφ_pos : 0 < (φ k : ℝ))
    (hA1_pos : 0 < ((((k : ℚ) - 1) / (k : ℚ) : ℚ) : ℝ)) :
    let Hr : ℕ → ℝ := fun m => ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)
    let A1 : ℚ := ((k : ℚ) - 1) / (k : ℚ)
    let B : ℚ := φ k
    let E : ℚ := ∑ j ∈ Finset.Ico 1 k, φ j * φ (k - j)
    (A1 : ℝ) ^ 2 * (E : ℝ) / (B : ℝ) -
      2 * (A1 : ℝ) * ((k : ℝ) + 1) * (∑ j ∈ Finset.Ico (M + 1) k, (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ)) ≤
      (146 / 100 : ℝ) * (1 / (Hr k - 72 / 100) + 2 / 100) := by
  intro Hr A1 B E
  let u : ℕ → ℝ := fun m => (m : ℝ) * (φ m : ℝ)
  have hu_eq : ∀ m : ℕ, 1 ≤ m → u m = ∫ t in (0 : ℝ)..1, ∏ j ∈ Finset.Icc 1 m, (1 - t / (j : ℝ)) := by
    intro m hm; have := u_eq_integral φ hφ0 hrec m; rwa [if_neg (by omega : m ≠ 0)] at this
  have h2M_le : 2 * M ≤ k - 1 := by omega
  have hk_le_2M : k - 1 ≤ 2 * M + 1 := by omega
  have hE_sym : (E : ℝ) ≤ 2 * ∑ j ∈ Finset.Ico 1 (k - M), (φ j : ℝ) * (φ (k - j) : ℝ) := by
    have hE_eq : (E : ℝ) = ∑ j ∈ Finset.Ico 1 (M + 1), (φ j : ℝ) * (φ (k - j) : ℝ) +
        ∑ j ∈ Finset.Ico (M + 1) k, (φ j : ℝ) * (φ (k - j) : ℝ) := by
      dsimp only [E]; push_cast
      exact (Finset.sum_Ico_consecutive _ (by omega : 1 ≤ M + 1) (by omega : M + 1 ≤ k)).symm
    rw [hE_eq]
    have hrev : ∑ j ∈ Finset.Ico (M + 1) k, (φ j : ℝ) * (φ (k - j) : ℝ) =
        ∑ i ∈ Finset.Ico 1 (k - M), (φ i : ℝ) * (φ (k - i) : ℝ) := by
      refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro j₁ h₁ j₂ h₂ h; rw [Finset.mem_Ico] at h₁ h₂; omega
      · intro i hi; rw [Finset.mem_Ico] at hi; exact ⟨k - i, by rw [Finset.mem_Ico]; omega, by omega⟩
      · intro j hj; rw [Finset.mem_Ico] at hj; rw [show k - (k - j) = j by omega, mul_comm]
    have hsub : ∑ j ∈ Finset.Ico 1 (M + 1), (φ j : ℝ) * (φ (k - j) : ℝ) ≤
        ∑ i ∈ Finset.Ico 1 (k - M), (φ i : ℝ) * (φ (k - i) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega : M + 1 ≤ k - M))
        fun i hi _ => by
          rw [Finset.mem_Ico] at hi
          exact mul_nonneg
            (nonneg_of_mul_nonneg_right (hu_nn i (by omega)) (by exact_mod_cast (show 0 < i by omega)))
            (nonneg_of_mul_nonneg_right (hu_nn (k - i) (by omega)) (by exact_mod_cast (show 0 < k - i by omega)))
    linarith
  have hB1_sym : ∑ j ∈ Finset.Ico 1 (k - M), (((k - j : ℕ) : ℝ) - 1) / (((k - j : ℕ) : ℝ) * (((k - j : ℕ) : ℝ) + 1)) * (φ j : ℝ) =
      ∑ j ∈ Finset.Ico (M + 1) k, (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ) := by
    symm
    refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
    · intro j₁ h₁ j₂ h₂ h; rw [Finset.mem_Ico] at h₁ h₂; omega
    · intro i hi; rw [Finset.mem_Ico] at hi; exact ⟨k - i, by rw [Finset.mem_Ico]; omega, by omega⟩
    · intro j hj; rw [Finset.mem_Ico] at hj; rw [show k - (k - j) = j by omega]
  have hdiff_le : (A1 : ℝ) ^ 2 * (E : ℝ) / (B : ℝ) -
      2 * (A1 : ℝ) * ((k : ℝ) + 1) * (∑ j ∈ Finset.Ico (M + 1) k, (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ)) ≤
      2 * (A1 : ℝ) * ∑ j ∈ Finset.Ico 1 (k - M),
        (1 / Hr j) * ((4 / (k : ℝ)) * (1 / (Hr k - 72 / 100) + 2 / 100)) := by
    have h1 : (A1 : ℝ) ^ 2 * (E : ℝ) / (B : ℝ) ≤
        2 * (A1 : ℝ) * ∑ j ∈ Finset.Ico 1 (k - M), (A1 : ℝ) * (φ j : ℝ) * (φ (k - j) : ℝ) / (B : ℝ) := by
      rw [Finset.mul_sum]
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE_sym (sq_nonneg (A1 : ℝ))) hφ_pos.le
      refine le_trans this (le_of_eq ?_)
      rw [show (A1 : ℝ) ^ 2 * (2 * ∑ j ∈ Finset.Ico 1 (k - M), (φ j : ℝ) * (φ (k - j) : ℝ)) / (B : ℝ) =
          2 * (A1 : ℝ) * (∑ j ∈ Finset.Ico 1 (k - M), (φ j : ℝ) * (φ (k - j) : ℝ)) * ((A1 : ℝ) / (B : ℝ)) by ring,
        Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; ring
    calc _ ≤ 2 * (A1 : ℝ) * ∑ j ∈ Finset.Ico 1 (k - M),
            ((A1 : ℝ) * (φ j : ℝ) * (φ (k - j) : ℝ) / (B : ℝ) -
              ((k : ℝ) + 1) * ((((k - j : ℕ) : ℝ) - 1) / (((k - j : ℕ) : ℝ) * (((k - j : ℕ) : ℝ) + 1))) * (φ j : ℝ)) := by
          rw [← hB1_sym, Finset.sum_sub_distrib, mul_sub]
          have heq2 : 2 * (A1 : ℝ) * ((k : ℝ) + 1) * ∑ j ∈ Finset.Ico 1 (k - M),
              (((k - j : ℕ) : ℝ) - 1) / (((k - j : ℕ) : ℝ) * (((k - j : ℕ) : ℝ) + 1)) * (φ j : ℝ) =
              2 * (A1 : ℝ) * ∑ j ∈ Finset.Ico 1 (k - M),
              ((k : ℝ) + 1) * ((((k - j : ℕ) : ℝ) - 1) / (((k - j : ℕ) : ℝ) * (((k - j : ℕ) : ℝ) + 1))) * (φ j : ℝ) := by
            rw [mul_assoc, Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro j _; ring
          linarith
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro j hj; rw [Finset.mem_Ico] at hj
          have hkq : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hkj_ge : (k : ℝ) / 2 ≤ ((k - j : ℕ) : ℝ) := by
            have : (k : ℝ) ≤ 2 * ((k - j : ℕ) : ℝ) := by exact_mod_cast (show k ≤ 2 * (k - j) by omega)
            linarith only [this]
          have hkj_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by linarith only [hkq, hkj_ge]
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
          have hHr_j_pos : 0 < Hr j := lt_of_lt_of_le (by simp [Hr]) (hH_ge 1 j hj.1)
          have hHr_sub_pos : 0 < Hr k - 72 / 100 := by linarith only [hH100]
          have hφj_ub : (φ j : ℝ) ≤ 1 / ((j : ℝ) * Hr j) := by
            have h1u := hu_ub j hj.1
            rw [le_div_iff₀ (mul_pos hj_pos hHr_j_pos)]
            have h2u := (le_div_iff₀ hHr_j_pos).mp h1u; linarith only [h2u]
          have hφj_nn : 0 ≤ (φ j : ℝ) := nonneg_of_mul_nonneg_right (hu_nn j hj.1) hj_pos
          have hHkj_lb : Hr k - 72 / 100 ≤ Hr (k - j) := by
            have hsub := hH_sub_le_log (k - j) k (by omega) (by omega)
            have hrat : (k : ℝ) / ((k - j : ℕ) : ℝ) ≤ 2 := by rw [div_le_iff₀ hkj_pos]; linarith only [hkj_ge]
            have hlog2 : Real.log 2 ≤ 72 / 100 := Real.log_two_lt_d9.le.trans (by norm_num)
            have hll := Real.log_le_log (div_pos (by linarith only [hkq]) hkj_pos) hrat
            linarith only [hsub, hlog2, hll]
          have hHkj_pos : 0 < Hr (k - j) := by linarith only [hHr_sub_pos, hHkj_lb]
          have hrat_u : u (k - j) / u k ≤ Hr k / Hr (k - j) := by
            have h1 : u (k - j) * Hr (k - j) ≤ u k * Hr k := by
              have hmono : ∀ n : ℕ, k - j ≤ n → u (k - j) * Hr (k - j) ≤ u n * Hr n := by
                intro n hn; induction n, hn using Nat.le_induction with
                | base => exact le_rfl
                | succ n hn ih =>
                  have hs := uk_mul_H_mono_ge6 n (by omega)
                  dsimp only at hs
                  rw [← hu_eq n (by omega), ← hu_eq (n + 1) (by omega)] at hs
                  exact le_trans ih hs
              exact hmono k (by omega)
            rw [div_le_div_iff₀ hu_pos hHkj_pos]; linarith only [h1]
          have hterm_eq : (A1 : ℝ) * (φ j : ℝ) * (φ (k - j) : ℝ) / (B : ℝ) -
              ((k : ℝ) + 1) * ((((k - j : ℕ) : ℝ) - 1) / (((k - j : ℕ) : ℝ) * (((k - j : ℕ) : ℝ) + 1))) * (φ j : ℝ) =
              (φ j : ℝ) * ((k : ℝ) / ((k - j : ℕ) : ℝ)) *
                ((A1 : ℝ) * (u (k - j) / u k - 1) +
                  ((A1 : ℝ) - ((k : ℝ) + 1) * (((k - j : ℕ) : ℝ) - 1) / ((k : ℝ) * (((k - j : ℕ) : ℝ) + 1)))) := by
            dsimp only [B, u]; field_simp [(show (k : ℝ) ≠ 0 by linarith only [hkq]), hkj_pos.ne', hφ_pos.ne']; ring
          rw [hterm_eq]
          have hA1_diff : (A1 : ℝ) - ((k : ℝ) + 1) * (((k - j : ℕ) : ℝ) - 1) / ((k : ℝ) * (((k - j : ℕ) : ℝ) + 1)) =
              2 * (j : ℝ) / ((k : ℝ) * (((k - j : ℕ) : ℝ) + 1)) := by
            dsimp only [A1]; push_cast
            have hsub : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by exact_mod_cast Int.ofNat_sub (by omega : j ≤ k)
            rw [hsub]
            field_simp [(show (k : ℝ) ≠ 0 by linarith only [hkq]), (show (k : ℝ) - (j : ℝ) ≠ 0 by linarith only [hsub, hkj_pos]), (show (k : ℝ) - (j : ℝ) + 1 ≠ 0 by linarith only [hsub, hkj_pos])]
            ring
          have hH_diff : Hr k / Hr (k - j) - 1 ≤ (j : ℝ) / (((k - j : ℕ) : ℝ) * Hr (k - j)) := by
            have hsub := hH_sub_le_log (k - j) k (by omega) (by omega)
            have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith only [hkq]) hkj_pos)
            have hkj_s : (k : ℝ) / ((k - j : ℕ) : ℝ) - 1 = (j : ℝ) / ((k - j : ℕ) : ℝ) := by
              have hsub' : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by exact_mod_cast Int.ofNat_sub (by omega : j ≤ k)
              rw [hsub']; field_simp [(show (k : ℝ) - (j : ℝ) ≠ 0 by linarith only [hsub', hkj_pos])]; ring
            have hHrew : Hr k / Hr (k - j) - 1 = (Hr k - Hr (k - j)) / Hr (k - j) := by field_simp [hHkj_pos.ne']
            rw [hHrew, div_le_div_iff₀ hHkj_pos (mul_pos hkj_pos hHkj_pos)]
            have hle_j : Hr k - Hr (k - j) ≤ (j : ℝ) / ((k - j : ℕ) : ℝ) := by
              rw [← hkj_s]; exact le_trans hsub hlog
            have hmul := mul_le_mul_of_nonneg_right hle_j (mul_pos hkj_pos hHkj_pos).le
            have hcancel : (j : ℝ) / ((k - j : ℕ) : ℝ) * (((k - j : ℕ) : ℝ) * Hr (k - j)) = (j : ℝ) * Hr (k - j) := by
              field_simp [hkj_pos.ne']
            rw [hcancel] at hmul
            exact hmul
          have hA1_le1 : (A1 : ℝ) ≤ 1 := by dsimp only [A1]; push_cast; rw [div_le_one (by linarith only [hkq])]; linarith only [hkq]
          have hbrk : (A1 : ℝ) * (u (k - j) / u k - 1) +
              2 * (j : ℝ) / ((k : ℝ) * (((k - j : ℕ) : ℝ) + 1)) ≤
              (j : ℝ) / (((k - j : ℕ) : ℝ) * (Hr k - 72 / 100)) +
              2 * (j : ℝ) / ((k : ℝ) * ((k - j : ℕ) : ℝ)) := by
            have h1 : (A1 : ℝ) * (u (k - j) / u k - 1) ≤ (j : ℝ) / (((k - j : ℕ) : ℝ) * (Hr k - 72 / 100)) := by
              have hu_nn' : 0 ≤ Hr k / Hr (k - j) - 1 := sub_nonneg.mpr ((one_le_div hHkj_pos).mpr (hH_ge (k - j) k (by omega)))
              calc (A1 : ℝ) * (u (k - j) / u k - 1)
                  ≤ (A1 : ℝ) * (Hr k / Hr (k - j) - 1) := mul_le_mul_of_nonneg_left (by linarith only [hrat_u]) hA1_pos.le
                _ ≤ 1 * (Hr k / Hr (k - j) - 1) := mul_le_mul_of_nonneg_right hA1_le1 hu_nn'
                _ ≤ (j : ℝ) / (((k - j : ℕ) : ℝ) * Hr (k - j)) := by linarith only [hH_diff]
                _ ≤ (j : ℝ) / (((k - j : ℕ) : ℝ) * (Hr k - 72 / 100)) :=
                    div_le_div_of_nonneg_left hj_pos.le (mul_pos hkj_pos hHr_sub_pos)
                      (mul_le_mul_of_nonneg_left hHkj_lb hkj_pos.le)
            have h2 : 2 * (j : ℝ) / ((k : ℝ) * (((k - j : ℕ) : ℝ) + 1)) ≤ 2 * (j : ℝ) / ((k : ℝ) * ((k - j : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_left (by linarith only [hj_pos]) (mul_pos (by linarith only [hkq]) hkj_pos) (by nlinarith only [hkq])
            linarith only [h1, h2]
          rw [hA1_diff]
          calc (φ j : ℝ) * ((k : ℝ) / ((k - j : ℕ) : ℝ)) * _
              ≤ (φ j : ℝ) * ((k : ℝ) / ((k - j : ℕ) : ℝ)) *
                  ((j : ℝ) / (((k - j : ℕ) : ℝ) * (Hr k - 72 / 100)) + 2 * (j : ℝ) / ((k : ℝ) * ((k - j : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hbrk (mul_nonneg hφj_nn (div_nonneg (by linarith only [hkq]) hkj_pos.le))
            _ ≤ (1 / ((j : ℝ) * Hr j)) * ((k : ℝ) / ((k - j : ℕ) : ℝ)) *
                  ((j : ℝ) / (((k - j : ℕ) : ℝ) * (Hr k - 72 / 100)) + 2 * (j : ℝ) / ((k : ℝ) * ((k - j : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hφj_ub (div_nonneg (by linarith only [hkq]) hkj_pos.le))
                  (add_nonneg (div_nonneg hj_pos.le (mul_pos hkj_pos hHr_sub_pos).le) (div_nonneg (by linarith only [hj_pos]) (mul_pos (by linarith only [hkq]) hkj_pos).le))
            _ = (1 / Hr j) * (((k : ℝ) / ((k - j : ℕ) : ℝ) ^ 2) * (1 / (Hr k - 72 / 100) + 2 / (k : ℝ))) := by
                field_simp [hj_pos.ne', hHr_j_pos.ne', hkj_pos.ne', hHr_sub_pos.ne', (show (k : ℝ) ≠ 0 by linarith only [hkq])]
            _ ≤ (1 / Hr j) * ((4 / (k : ℝ)) * (1 / (Hr k - 72 / 100) + 2 / 100)) := by
                apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one hHr_j_pos.le)
                have hk_sq : (k : ℝ) / ((k - j : ℕ) : ℝ) ^ 2 ≤ 4 / (k : ℝ) := by
                  rw [div_le_div_iff₀ (sq_pos_of_pos hkj_pos) (by linarith only [hkq])]; nlinarith only [hkj_ge, hkq]
                have h2k : 2 / (k : ℝ) ≤ 2 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hkq
                exact mul_le_mul hk_sq (by linarith only [h2k]) (add_nonneg (div_nonneg zero_le_one hHr_sub_pos.le) (div_nonneg (by norm_num) (by linarith only [hkq]))) (div_nonneg (by norm_num) (by linarith only [hkq]))
  have hSinvH : ∑ j ∈ Finset.Ico 1 (k - M), (1 / Hr j) ≤ 17 / 3 + (k : ℝ) / 8 := by
    have hH_nat : ∀ m : ℕ, ((∑ j ∈ Finset.range m, 1000 / (j + 1) : ℕ) : ℝ) ≤ 1000 * Hr m := by
      intro m; induction m with
      | zero => simp [Hr]
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.cast_add]; dsimp only [Hr]; rw [Finset.sum_range_succ, mul_add]
        have : ((1000 / (n + 1) : ℕ) : ℝ) ≤ 1000 * (1 / ((n + 1 : ℕ) : ℝ)) := by
          rw [mul_one_div, le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self 1000 (n + 1)
        linarith
    have hH4 : (2 : ℝ) ≤ Hr 4 := by dsimp only [Hr]; norm_num [Finset.sum_range_succ]
    have hH11 : (3 : ℝ) ≤ Hr 11 := by
      have hnat : 3000 ≤ ∑ j ∈ Finset.range 11, 1000 / (j + 1) := by decide
      have h3 : (3000 : ℝ) ≤ 1000 * Hr 11 := le_trans (by exact_mod_cast hnat) (hH_nat 11)
      linarith only [h3]
    have hH31 : (4 : ℝ) ≤ Hr 31 := by
      have hnat : 4000 ≤ ∑ j ∈ Finset.range 31, 1000 / (j + 1) := by decide
      have h4 : (4000 : ℝ) ≤ 1000 * Hr 31 := le_trans (by exact_mod_cast hnat) (hH_nat 31)
      linarith only [h4]
    have hs1 : ∑ j ∈ Finset.Ico 1 4, (1 / Hr j) ≤ 3 := by
      calc _ ≤ ∑ _ ∈ Finset.Ico 1 4, (1 : ℝ) := Finset.sum_le_sum fun j hj => by
            rw [Finset.mem_Ico] at hj; rw [div_le_one (by linarith [hH_ge 1 j hj.1, show Hr 1 = 1 by simp [Hr]])]
            linarith [hH_ge 1 j hj.1, show Hr 1 = 1 by simp [Hr]]
        _ = 3 := by norm_num
    have hs2 : ∑ j ∈ Finset.Ico 4 11, (1 / Hr j) ≤ 7 / 2 := by
      calc _ ≤ ∑ _ ∈ Finset.Ico 4 11, (1 / 2 : ℝ) := Finset.sum_le_sum fun j hj => by
            rw [Finset.mem_Ico] at hj; exact one_div_le_one_div_of_le (by norm_num) (le_trans hH4 (hH_ge 4 j hj.1))
        _ = 7 / 2 := by simp [Nat.card_Ico]; norm_num
    have hs3 : ∑ j ∈ Finset.Ico 11 31, (1 / Hr j) ≤ 20 / 3 := by
      calc _ ≤ ∑ _ ∈ Finset.Ico 11 31, (1 / 3 : ℝ) := Finset.sum_le_sum fun j hj => by
            rw [Finset.mem_Ico] at hj; exact one_div_le_one_div_of_le (by norm_num) (le_trans hH11 (hH_ge 11 j hj.1))
        _ = 20 / 3 := by simp [Nat.card_Ico]; norm_num
    have hs4 : ∑ j ∈ Finset.Ico 31 (k - M), (1 / Hr j) ≤ ((k - M - 31 : ℕ) : ℝ) / 4 := by
      calc _ ≤ ∑ _ ∈ Finset.Ico 31 (k - M), (1 / 4 : ℝ) := Finset.sum_le_sum fun j hj => by
            rw [Finset.mem_Ico] at hj; exact one_div_le_one_div_of_le (by norm_num) (le_trans hH31 (hH_ge 31 j hj.1))
        _ = ((k - M - 31 : ℕ) : ℝ) / 4 := by simp [Nat.card_Ico]; ring
    have hsp1 := Finset.sum_Ico_consecutive (fun j => 1 / Hr j) (by norm_num : 1 ≤ 4) (by norm_num : 4 ≤ 11)
    have hsp2 := Finset.sum_Ico_consecutive (fun j => 1 / Hr j) (by norm_num : 1 ≤ 11) (by norm_num : 11 ≤ 31)
    have hsp3 := Finset.sum_Ico_consecutive (fun j => 1 / Hr j) (by norm_num : 1 ≤ 31) (by omega : 31 ≤ k - M)
    have hM31 : ((k - M - 31 : ℕ) : ℝ) = ((k - M : ℕ) : ℝ) - 31 := by exact_mod_cast Int.ofNat_sub (by omega : 31 ≤ k - M)
    have hkm_le : 2 * ((k - M : ℕ) : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast (show 2 * (k - M) ≤ k + 2 by omega)
    linarith
  have hA1_le1 : (A1 : ℝ) ≤ 1 := by dsimp only [A1]; push_cast; rw [div_le_one (by positivity)]; linarith
  have hcoeff_d : 2 * (A1 : ℝ) * (4 / (k : ℝ)) * (∑ j ∈ Finset.Ico 1 (k - M), (1 / Hr j)) ≤ 146 / 100 := by
    have hkq : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    calc _ ≤ 2 * 1 * (4 / (k : ℝ)) * (17 / 3 + (k : ℝ) / 8) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA1_le1 (by norm_num)) (by positivity))
            hSinvH (Finset.sum_nonneg fun j hj => by
              rw [Finset.mem_Ico] at hj
              have h1j : (1 : ℝ) ≤ Hr j := le_trans (by simp [Hr]) (hH_ge 1 j hj.1)
              exact div_nonneg zero_le_one (by linarith only [h1j]))
            (by positivity)
      _ = 1 + (136 / 3) / (k : ℝ) := by field_simp; ring
      _ ≤ 1 + (136 / 3) / 100 := by linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 136 / 3) (by norm_num) hkq]
      _ ≤ 146 / 100 := by norm_num
  rw [← Finset.sum_mul] at hdiff_le
  calc _ ≤ 2 * (A1 : ℝ) * (4 / (k : ℝ)) * (∑ j ∈ Finset.Ico 1 (k - M), (1 / Hr j)) * (1 / (Hr k - 72 / 100) + 2 / 100) := by
        rw [show 2 * (A1 : ℝ) * (4 / (k : ℝ)) * (∑ j ∈ Finset.Ico 1 (k - M), (1 / Hr j)) * (1 / (Hr k - 72 / 100) + 2 / 100) =
          2 * (A1 : ℝ) * ((∑ j ∈ Finset.Ico 1 (k - M), (1 / Hr j)) * ((4 / (k : ℝ)) * (1 / (Hr k - 72 / 100) + 2 / 100))) by ring]
        exact hdiff_le
    _ ≤ (146 / 100 : ℝ) * (1 / (Hr k - 72 / 100) + 2 / 100) := by
        have hHr_sub_pos : 0 < Hr k - 72 / 100 := by linarith only [hH100]
        exact mul_le_mul_of_nonneg_right hcoeff_d (add_nonneg (div_nonneg zero_le_one hHr_sub_pos.le) (by norm_num))

private lemma p0_r0_large_pos1 (φ : ℕ → ℚ) (k M : ℕ) (hk : 100 ≤ k) (hM_def : M = (k - 1) / 2)
    (hu_anti : ∀ a b : ℕ, 1 ≤ a → a ≤ b → (b : ℝ) * (φ b : ℝ) ≤ (a : ℝ) * (φ a : ℝ))
    (hu_lb : ∀ m : ℕ, 45 ≤ m → (9 / 10 : ℝ) / (∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤ (m : ℝ) * (φ m : ℝ))
    (hH_sub_le_log : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      (∑ j ∈ Finset.range b, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) - (∑ j ∈ Finset.range a, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤ Real.log ((b : ℝ) / (a : ℝ)))
    (hlog_le_H_sub : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      Real.log (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤ (∑ j ∈ Finset.range b, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) - (∑ j ∈ Finset.range a, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)))
    (hH_ge : ∀ m n : ℕ, m ≤ n →
      (∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤ (∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)))
    (hH100 : (518 / 100 : ℝ) ≤ ∑ j ∈ Finset.range k, (1 : ℝ) / ((j + 1 : ℕ) : ℝ))
    (hH_div : (∑ j ∈ Finset.range k, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) / (k : ℝ) ≤ 519 / 10000) :
    let Hr : ℕ → ℝ := fun m => ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)
    let A1r : ℝ := ((k : ℝ) - 1) / (k : ℝ)
    (1782 / 1000 : ℝ) * (1 - (227 / 100 : ℝ) / Hr k) ≤
      2 * A1r * (((k : ℝ) + 1) * ∑ j ∈ Finset.Ico 2 (M + 1),
        (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ)) := by
  intro Hr A1r
  let u : ℕ → ℝ := fun m => (m : ℝ) * (φ m : ℝ)
  have hHr_pos : 0 < Hr k := by linarith only [hH100]
  have hsum_lb : ∑ j ∈ Finset.Ico 2 (M + 1), (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ) ≥
      (u k / (k : ℝ)) * ∑ j ∈ Finset.Ico 2 (M + 1), ((k : ℝ) / ((k - j : ℕ) : ℝ)) * (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj; rw [Finset.mem_Ico] at hj
    have hkj_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - j by omega)
    have hule : u k ≤ u (k - j) := hu_anti (k - j) k (by omega) (by omega)
    have hφge : u k / ((k - j : ℕ) : ℝ) ≤ (φ (k - j) : ℝ) := by
      rw [div_le_iff₀ hkj_pos]; dsimp only [u] at hule ⊢; linarith
    have : (u k / (k : ℝ)) * ((k : ℝ) / ((k - j : ℕ) : ℝ)) = u k / ((k - j : ℕ) : ℝ) := by field_simp
    calc _ = (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (u k / ((k - j : ℕ) : ℝ)) := by
          rw [← this]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hφge (div_nonneg (by linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast (show 1 ≤ j by omega)]) (by positivity))
  have htel_lb : Hr M - 2 + (Hr (k - 2) - Hr (k - M - 1)) - 2 * Hr k / ((k - M : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.Ico 2 (M + 1), ((k : ℝ) / ((k - j : ℕ) : ℝ)) * (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) := by
    have hterm : ∀ j ∈ Finset.Ico 2 (M + 1),
        ((k : ℝ) / ((k - j : ℕ) : ℝ)) * (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) =
          (2 / ((j + 1 : ℕ) : ℝ) - 1 / (j : ℝ)) + 1 / ((k - j : ℕ) : ℝ) -
            2 / (((k - j : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
      intro j hj; rw [Finset.mem_Ico] at hj
      have h1 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
      have h2 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h3 : ((k - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show k - j ≠ 0 by omega)
      have hsub : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by exact_mod_cast Int.ofNat_sub (by omega : j ≤ k)
      push_cast; rw [hsub] at h3 ⊢; field_simp; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA : ∑ j ∈ Finset.Ico 2 (M + 1), (2 / ((j + 1 : ℕ) : ℝ) - 1 / (j : ℝ)) ≥ Hr M - 2 := by
      have h1 : ∑ j ∈ Finset.Ico 2 (M + 1), (1 / ((j + 1 : ℕ) : ℝ)) = Hr (M + 1) - 3 / 2 := by
        dsimp only [Hr]
        have hsp := Finset.sum_range_add_sum_Ico (f := fun i => (1 : ℝ) / ((i + 1 : ℕ) : ℝ)) (by omega : 2 ≤ M + 1)
        have h2v : ∑ i ∈ Finset.range 2, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) = 3 / 2 := by norm_num [Finset.sum_range_succ]
        linarith
      have h2 : ∑ j ∈ Finset.Ico 2 (M + 1), (1 / (j : ℝ)) = Hr M - 1 := by
        have hbij : ∑ j ∈ Finset.Ico 2 (M + 1), (1 / (j : ℝ)) = ∑ i ∈ Finset.Ico 1 M, (1 / ((i + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
          · intro j₁ h₁ j₂ h₂ h; rw [Finset.mem_Ico] at h₁ h₂; omega
          · intro i hi; rw [Finset.mem_Ico] at hi; exact ⟨i + 1, by rw [Finset.mem_Ico]; omega, by omega⟩
          · intro j hj; rw [Finset.mem_Ico] at hj; congr 2; omega
        rw [hbij]; dsimp only [Hr]
        have hsp := Finset.sum_range_add_sum_Ico (f := fun i => (1 : ℝ) / ((i + 1 : ℕ) : ℝ)) (by omega : 1 ≤ M)
        have h1v : ∑ i ∈ Finset.range 1, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) = 1 := by norm_num [Finset.sum_range_succ]
        linarith
      have h3 : (∑ j ∈ Finset.Ico 2 (M + 1), 2 / ((j + 1 : ℕ) : ℝ)) = 2 * ∑ j ∈ Finset.Ico 2 (M + 1), (1 / ((j + 1 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]; congr 1; funext j; ring
      rw [Finset.sum_sub_distrib, h3, h1, h2]
      have hM1 : Hr M ≤ Hr (M + 1) := hH_ge M (M + 1) (by omega)
      linarith
    have hB : ∑ j ∈ Finset.Ico 2 (M + 1), (1 / ((k - j : ℕ) : ℝ)) = Hr (k - 2) - Hr (k - M - 1) := by
      have hbij : ∑ j ∈ Finset.Ico 2 (M + 1), (1 / ((k - j : ℕ) : ℝ)) =
          ∑ i ∈ Finset.Ico (k - M - 1) (k - 2), (1 / ((i + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun j _ => k - j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
        · intro j₁ h₁ j₂ h₂ h; rw [Finset.mem_Ico] at h₁ h₂; omega
        · intro i hi; rw [Finset.mem_Ico] at hi; exact ⟨k - i - 1, by rw [Finset.mem_Ico]; omega, by omega⟩
        · intro j hj; rw [Finset.mem_Ico] at hj; congr 2; omega
      rw [hbij]; dsimp only [Hr]
      have hsp := Finset.sum_range_add_sum_Ico (f := fun i => (1 : ℝ) / ((i + 1 : ℕ) : ℝ)) (by omega : k - M - 1 ≤ k - 2)
      linarith only [hsp]
    have hC : ∑ j ∈ Finset.Ico 2 (M + 1), 2 / (((k - j : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) ≤ 2 * Hr k / ((k - M : ℕ) : ℝ) := by
      have hkm_p : (0 : ℝ) < ((k - M : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - M by omega)
      calc _ ≤ ∑ j ∈ Finset.Ico 2 (M + 1), (2 / ((k - M : ℕ) : ℝ)) * (1 / ((j + 1 : ℕ) : ℝ)) := by
            apply Finset.sum_le_sum; intro j hj; rw [Finset.mem_Ico] at hj
            rw [show (2 / ((k - M : ℕ) : ℝ)) * (1 / ((j + 1 : ℕ) : ℝ)) = 2 / (((k - M : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) by ring]
            apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hkm_p (by positivity))
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k - M ≤ k - j by omega)) (by positivity)
        _ = (2 / ((k - M : ℕ) : ℝ)) * ∑ j ∈ Finset.Ico 2 (M + 1), (1 / ((j + 1 : ℕ) : ℝ)) := (Finset.mul_sum ..).symm
        _ ≤ (2 / ((k - M : ℕ) : ℝ)) * Hr k := by
            apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) hkm_p.le)
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega)
              (fun _ _ _ => by positivity)
        _ = 2 * Hr k / ((k - M : ℕ) : ℝ) := by ring
    linarith only [hA, hB, hC]
  have hlog_comb : Hr k - 6 / (k : ℝ) ≤ Hr M + (Hr (k - 2) - Hr (k - M - 1)) :=
    p0_r0_large_log_comb Hr k M hk hM_def hH_sub_le_log hlog_le_H_sub
  have hcoeff_lb : Hr k - 227 / 100 ≤ Hr M - 2 + (Hr (k - 2) - Hr (k - M - 1)) - 2 * Hr k / ((k - M : ℕ) : ℝ) := by
    have hkq : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h6 : 6 / (k : ℝ) ≤ 6 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hkq
    have hkm_lo : (k : ℝ) / 2 ≤ ((k - M : ℕ) : ℝ) := by
      have hn : k ≤ 2 * (k - M) := by omega
      have hr_le : (k : ℝ) ≤ 2 * ((k - M : ℕ) : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr hn; push_cast at this; exact this
      linarith only [hr_le]
    have h2H : 2 * Hr k / ((k - M : ℕ) : ℝ) ≤ 4 * (Hr k / (k : ℝ)) := by
      have := div_le_div_of_nonneg_left (show 0 ≤ 2 * Hr k by linarith only [hHr_pos]) (by linarith only [hkq]) hkm_lo
      linarith only [this, show 2 * Hr k / ((k : ℝ) / 2) = 4 * (Hr k / (k : ℝ)) by ring]
    have hdiv : 4 * (Hr k / (k : ℝ)) ≤ 21 / 100 := by linarith only [hH_div]
    linarith only [hlog_comb, h6, h2H, hdiv]
  have hA1_lb : (99 / 100 : ℝ) ≤ A1r := by
    dsimp only [A1r]
    have hkq : (100 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    rw [le_div_iff₀ (by linarith only [hkq])]; linarith only [hkq]
  have hk1k : (1 : ℝ) ≤ ((k : ℝ) + 1) / (k : ℝ) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hA1r_nn : 0 ≤ A1r := by linarith only [hA1_lb]
  have hcoef_prod : (1782 / 1000 : ℝ) / Hr k ≤ 2 * A1r * (((k : ℝ) + 1) / (k : ℝ)) * u k := by
    have h1 : (9 / 10 : ℝ) / Hr k ≤ u k := hu_lb k (by omega)
    have h2 : (1782 / 1000 : ℝ) / Hr k = 2 * (99 / 100) * 1 * ((9 / 10) / Hr k) := by ring
    rw [h2]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hA1_lb (by norm_num)) hk1k (by norm_num) (by linarith))
      h1 (by positivity) (by positivity)
  have hcoef_nn : 0 ≤ 2 * A1r * (((k : ℝ) + 1) / (k : ℝ)) * u k :=
    le_trans (div_nonneg (by norm_num) hHr_pos.le) hcoef_prod
  have hcomb : ((1782 / 1000 : ℝ) / Hr k) * (Hr k - 227 / 100) ≤
      2 * A1r * (((k : ℝ) + 1) / (k : ℝ)) * u k * (Hr M - 2 + (Hr (k - 2) - Hr (k - M - 1)) - 2 * Hr k / ((k - M : ℕ) : ℝ)) :=
    mul_le_mul hcoef_prod hcoeff_lb (by linarith) hcoef_nn
  have hrew : (1782 / 1000 : ℝ) * (1 - (227 / 100 : ℝ) / Hr k) = ((1782 / 1000 : ℝ) / Hr k) * (Hr k - 227 / 100) := by
    have : Hr k ≠ 0 := by linarith
    field_simp
  have huk_nn : 0 ≤ u k / (k : ℝ) :=
    div_nonneg (le_trans (div_nonneg (by norm_num) hHr_pos.le) (hu_lb k (by omega))) (by positivity)
  rw [hrew]
  calc _ ≤ 2 * A1r * (((k : ℝ) + 1) / (k : ℝ)) * u k *
          (∑ j ∈ Finset.Ico 2 (M + 1), ((k : ℝ) / ((k - j : ℕ) : ℝ)) * (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1)))) :=
        le_trans hcomb (mul_le_mul_of_nonneg_left htel_lb hcoef_nn)
    _ = 2 * A1r * (((k : ℝ) + 1) * ((u k / (k : ℝ)) *
          ∑ j ∈ Finset.Ico 2 (M + 1), ((k : ℝ) / ((k - j : ℕ) : ℝ)) * (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_lb (by positivity)) (by linarith only [hA1r_nn])

private lemma p0_r0_large (φ : ℕ → ℚ) (hφ0 : φ 0 = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ j / ((n - j + 1 : ℕ) : ℚ))
    (h45 : (9 / 10 : ℝ) ≤ (45 : ℝ) * (φ 45 : ℝ) *
      ((∑ j ∈ Finset.range 45, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) : ℝ))
    (h100_bd : (518 / 100 : ℝ) ≤ ((∑ j ∈ Finset.range 100, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) : ℝ) ∧
      ((∑ j ∈ Finset.range 100, (1 : ℚ) / ((j + 1 : ℕ) : ℝ)) : ℝ) ≤ 519 / 100)
    (k : ℕ) (hk : 100 ≤ k) :
    let H : ℕ → ℚ := fun m => ∑ j ∈ Finset.range m, (1 / ((j + 1 : ℕ) : ℚ))
    let A1 : ℚ := ((k : ℚ) - 1) / (k : ℚ)
    let B : ℚ := φ k
    let E : ℚ := ∑ j ∈ Finset.Ico 1 k, φ j * φ (k - j)
    let B1 : ℚ := ((k : ℚ) + 1) * (∑ j ∈ Finset.Ico 2 k,
        (((j : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) + 1))) * φ (k - j)) +
      ((k : ℚ) - 1) / ((k : ℚ) * ((k : ℚ) + 1))
    let A2 : ℚ := (((k : ℚ) + 1) * ((k : ℚ) + 2) / (k : ℚ)) * (H k - 2)
    E - 2 * (B / A1) * B1 + (B / A1) ^ 2 * A2 ≤ 0 := by
  intro H A1 B E B1 A2
  let Hr : ℕ → ℝ := fun m => ∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)
  let u : ℕ → ℝ := fun m => (m : ℝ) * (φ m : ℝ)
  obtain ⟨hu_anti, hu_ub, hu_lb, hu_nn, hH_sub_le_log, hlog_le_H_sub, hH_ge, hH100, hH_div⟩ :=
    p0_r0_large_helpers φ hφ0 hrec h45 h100_bd k hk
  have hHr_pos : 0 < Hr k := by linarith only [hH100]
  have hu_pos : 0 < u k := lt_of_lt_of_le (div_pos (by norm_num) hHr_pos) (hu_lb k (by omega))
  have hφ_pos : 0 < (φ k : ℝ) := pos_of_mul_pos_right hu_pos (by positivity)
  have hA1_pos : 0 < (A1 : ℝ) := by dsimp only [A1]; push_cast; exact div_pos (by linarith [show (100 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]) (by positivity)
  -- Step 1: reduce target to pos1 ≥ negA2 + neg_diff (multiplying by A1^2 / B).
  have hscale : (E : ℝ) - 2 * ((B : ℝ) / (A1 : ℝ)) * (B1 : ℝ) + ((B : ℝ) / (A1 : ℝ)) ^ 2 * (A2 : ℝ) ≤ 0 ↔
      (A1 : ℝ) ^ 2 * (E : ℝ) / (B : ℝ) + (A2 : ℝ) * (B : ℝ) ≤ 2 * (A1 : ℝ) * (B1 : ℝ) := by
    have h1 : 0 < (A1 : ℝ) ^ 2 / (B : ℝ) := div_pos (sq_pos_of_pos hA1_pos) hφ_pos
    have heq : ((A1 : ℝ) ^ 2 / (B : ℝ)) * ((E : ℝ) - 2 * ((B : ℝ) / (A1 : ℝ)) * (B1 : ℝ) + ((B : ℝ) / (A1 : ℝ)) ^ 2 * (A2 : ℝ)) =
        (A1 : ℝ) ^ 2 * (E : ℝ) / (B : ℝ) + (A2 : ℝ) * (B : ℝ) - 2 * (A1 : ℝ) * (B1 : ℝ) := by
      have hA : (A1 : ℝ) ≠ 0 := hA1_pos.ne'
      have hB : (B : ℝ) ≠ 0 := hφ_pos.ne'
      field_simp [hA, hB]
      ring
    constructor <;> intro h
    · have hm := mul_nonpos_of_nonneg_of_nonpos h1.le h; linarith
    · exact nonpos_of_mul_nonpos_right (by linarith) h1
  suffices (A1 : ℝ) ^ 2 * (E : ℝ) / (B : ℝ) + (A2 : ℝ) * (B : ℝ) ≤ 2 * (A1 : ℝ) * (B1 : ℝ) by
    exact_mod_cast hscale.mpr this
  set M : ℕ := (k - 1) / 2
  have hpos1_lb : (1782 / 1000 : ℝ) * (1 - (227 / 100 : ℝ) / Hr k) ≤
      2 * (A1 : ℝ) * (((k : ℝ) + 1) * ∑ j ∈ Finset.Ico 2 (M + 1),
        (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ)) := by
    have h := p0_r0_large_pos1 φ k M hk rfl hu_anti hu_lb hH_sub_le_log hlog_le_H_sub hH_ge hH100 hH_div
    simpa only [A1, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one] using h
  -- Bound negA2 = A2 * B from above!
  have hnegA2_ub : (A2 : ℝ) * (B : ℝ) ≤ (1031 / 1000 : ℝ) * (1 - 2 / Hr k) := by
    have hkq : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hrat : ((k : ℝ) + 1) * ((k : ℝ) + 2) / (k : ℝ) ^ 2 ≤ 1031 / 1000 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have huH : u k * (Hr k - 2) ≤ 1 - 2 / Hr k := by
      have := mul_le_mul_of_nonneg_right (hu_ub k (by omega)) (by linarith : 0 ≤ Hr k - 2)
      have heq : (1 / Hr k) * (Hr k - 2) = 1 - 2 / Hr k := by field_simp [hHr_pos.ne']
      linarith
    have hA2B : (A2 : ℝ) * (B : ℝ) = (((k : ℝ) + 1) * ((k : ℝ) + 2) / (k : ℝ) ^ 2) * (u k * (Hr k - 2)) := by
      dsimp only [A2, B, H, Hr, u]; push_cast; field_simp
    rw [hA2B]
    exact mul_le_mul hrat huH (mul_nonneg (hu_nn k (by omega)) (by linarith)) (by norm_num)
  have hneg_diff_ub : (A1 : ℝ) ^ 2 * (E : ℝ) / (B : ℝ) -
      2 * (A1 : ℝ) * ((k : ℝ) + 1) * (∑ j ∈ Finset.Ico (M + 1) k, (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ)) ≤
      (146 / 100 : ℝ) * (1 / (Hr k - 72 / 100) + 2 / 100) :=
    p0_r0_large_neg_diff φ hφ0 hrec k M hk rfl hH_sub_le_log hH_ge hu_ub hu_nn hH100 hu_pos hφ_pos hA1_pos
  -- Split B1 over Ico 2 (M+1) and Ico (M+1) k (plus positive q1(k) term)
  have hB1_split : 2 * (A1 : ℝ) * (((k : ℝ) + 1) * ∑ j ∈ Finset.Ico 2 (M + 1),
        (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ)) +
      2 * (A1 : ℝ) * ((k : ℝ) + 1) * ∑ j ∈ Finset.Ico (M + 1) k,
        (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ) ≤
      2 * (A1 : ℝ) * (B1 : ℝ) := by
    dsimp only [B1]; push_cast
    have hsp := Finset.sum_Ico_consecutive (fun j : ℕ => (((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1))) * (φ (k - j) : ℝ))
      (by omega : 2 ≤ M + 1) (by omega : M + 1 ≤ k)
    have hqk_nn : 0 ≤ ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) + 1)) := by
      have hkq : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact div_nonneg (by linarith only [hkq]) (mul_nonneg (by linarith only [hkq]) (by linarith only [hkq]))
    have hsp' := congrArg (fun v => 2 * (A1 : ℝ) * ((k : ℝ) + 1) * v) hsp
    have hkq : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hmul_nn : 0 ≤ 2 * (A1 : ℝ) * (((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) + 1))) :=
      mul_nonneg (mul_nonneg (by norm_num) hA1_pos.le) hqk_nn
    linarith only [hsp', hmul_nn]
  -- Final 1-line quadratic inequality in H = Hr k >= 5.18!
  have hquad : (1031 / 1000 : ℝ) * (1 - 2 / Hr k) + (146 / 100 : ℝ) * (1 / (Hr k - 72 / 100) + 2 / 100) ≤
      (1782 / 1000 : ℝ) * (1 - (227 / 100 : ℝ) / Hr k) := by
    have h1 : 0 < Hr k := by linarith only [hH100]
    have h2 : 0 < Hr k - 72 / 100 := by linarith only [hH100]
    have hclear : (Hr k * (Hr k - 72 / 100)) *
        ((1782 / 1000 : ℝ) * (1 - (227 / 100 : ℝ) / Hr k) -
          (1031 / 1000 : ℝ) * (1 - 2 / Hr k) -
          (146 / 100 : ℝ) * (1 / (Hr k - 72 / 100) + 2 / 100)) =
        (7218 / 10000 : ℝ) * Hr k ^ 2 - (3962836 / 1000000 : ℝ) * Hr k + (14278608 / 10000000 : ℝ) := by
      have hne1 : Hr k ≠ 0 := h1.ne'
      have hne2 : Hr k - 72 / 100 ≠ 0 := h2.ne'
      set x := Hr k
      have hc1 : x * (1 - (227 / 100 : ℝ) / x) = x - 227 / 100 := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hne1]
      have hc2 : x * (1 - 2 / x) = x - 2 := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hne1]
      have hc3 : (x - 72 / 100) * (1 / (x - 72 / 100)) = 1 :=
        mul_one_div_cancel hne2
      linear_combination (1782 / 1000 : ℝ) * (x - 72 / 100) * hc1 -
        (1031 / 1000 : ℝ) * (x - 72 / 100) * hc2 -
        (146 / 100 : ℝ) * x * hc3
    have hpos_q : 0 ≤ (7218 / 10000 : ℝ) * Hr k ^ 2 - (3962836 / 1000000 : ℝ) * Hr k + (14278608 / 10000000 : ℝ) := by
      nlinarith only [sq_nonneg (Hr k - 518 / 100), hH100]
    have hnn : 0 ≤ (Hr k * (Hr k - 72 / 100)) *
        ((1782 / 1000 : ℝ) * (1 - (227 / 100 : ℝ) / Hr k) -
          (1031 / 1000 : ℝ) * (1 - 2 / Hr k) -
          (146 / 100 : ℝ) * (1 / (Hr k - 72 / 100) + 2 / 100)) := by
      rw [hclear]; exact hpos_q
    linarith only [nonneg_of_mul_nonneg_right hnn (mul_pos h1 h2)]
  linarith

/-! ### Part 6: Reduction from R3.H2 to H1 and H2 -/

private lemma psd_to_quad (A B E A1 B1 A2eff : ℚ)
    (hA : 0 < A)
    (hd1 : 0 ≤ B ^ 2 - A * E)
    (hd2 : 0 ≤ A1 ^ 2 - A * A2eff)
    (hdet : (A1 * B - A * B1) ^ 2 ≤ (B ^ 2 - A * E) * (A1 ^ 2 - A * A2eff))
    (x z : ℚ) (hxz : A * x + B = A1 * z) :
    A * x ^ 2 + 2 * B * x + E - 2 * z * (A1 * x + B1) + A2eff * z ^ 2 ≤ 0 := by
  have hx : A * x = A1 * z - B := by linarith
  have hscaled : A * (A * x ^ 2 + 2 * B * x + E - 2 * z * (A1 * x + B1) + A2eff * z ^ 2) =
      -((B ^ 2 - A * E) - 2 * (A1 * B - A * B1) * z + (A1 ^ 2 - A * A2eff) * z ^ 2) := by
    linear_combination (A * x + B - A1 * z) * hxz
  set D1 := B ^ 2 - A * E
  set D2 := A1 ^ 2 - A * A2eff
  have hquad : 0 ≤ D1 - 2 * (A1 * B - A * B1) * z + D2 * z ^ 2 := by
    by_cases h0 : D1 = 0
    · rw [h0, zero_mul] at hdet
      have hoff : A1 * B - A * B1 = 0 := by nlinarith
      rw [h0, hoff]; nlinarith [sq_nonneg z]
    · have hD1p : 0 < D1 := lt_of_le_of_ne hd1 (Ne.symm h0)
      nlinarith [sq_nonneg (D1 - (A1 * B - A * B1) * z), sq_nonneg z]
  nlinarith

private lemma exists_poly_sum_pow (r : ℕ) :
    ∃ Q : Polynomial ℚ, Q.natDegree ≤ r + 1 ∧
      ∀ d : ℕ, Q.eval (d : ℚ) = ∑ i ∈ Finset.range (d + 1), (i : ℚ) ^ r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    choose Qs hQdeg hQev using fun t (ht : t < r) => ih t ht
    let R : Polynomial ℚ := (X + 1) ^ (r + 1) -
      ∑ t ∈ (Finset.range r).attach, C (((r + 1).choose t.val : ℕ) : ℚ) * Qs t.val (Finset.mem_range.mp t.property)
    refine ⟨C (((r : ℚ) + 1)⁻¹) * R, ?_, ?_⟩
    · apply (natDegree_C_mul_le _ _).trans
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · rw [natDegree_pow, show (1 : Polynomial ℚ) = C 1 by simp, natDegree_X_add_C, mul_one]
      · refine natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
        apply (natDegree_C_mul_le _ _).trans
        have := hQdeg t.val (Finset.mem_range.mp t.property)
        have ht := Finset.mem_range.mp t.property; omega
    · intro d
      have htel : ((d : ℚ) + 1) ^ (r + 1) =
          ∑ i ∈ Finset.range (d + 1), (((i : ℚ) + 1) ^ (r + 1) - (i : ℚ) ^ (r + 1)) := by
        induction d with
        | zero => simp
        | succ d ihd =>
          rw [Finset.sum_range_succ, ← ihd]; push_cast; ring
      have hbin : ∀ i : ℕ, ((i : ℚ) + 1) ^ (r + 1) - (i : ℚ) ^ (r + 1) =
          ((r : ℚ) + 1) * (i : ℚ) ^ r +
          ∑ t ∈ Finset.range r, (((r + 1).choose t : ℕ) : ℚ) * (i : ℚ) ^ t := by
        intro i
        have h := add_pow (i : ℚ) (1 : ℚ) (r + 1)
        simp only [one_pow, mul_one] at h
        rw [h, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.choose_succ_self_right]
        push_cast; ring
      simp_rw [hbin, Finset.sum_add_distrib, ← Finset.mul_sum] at htel
      rw [Finset.sum_comm] at htel
      have hsumR : R.eval (d : ℚ) = ((r : ℚ) + 1) * ∑ i ∈ Finset.range (d + 1), (i : ℚ) ^ r := by
        simp only [R, eval_sub, eval_pow, eval_add, eval_X, eval_one, eval_finsetSum, eval_mul, eval_C]
        have heq : ∑ t ∈ (Finset.range r).attach, (((r + 1).choose t.val : ℕ) : ℚ) *
              (Qs t.val (Finset.mem_range.mp t.property)).eval (d : ℚ) =
            ∑ t ∈ Finset.range r, ∑ i ∈ Finset.range (d + 1), (((r + 1).choose t : ℕ) : ℚ) * (i : ℚ) ^ t := by
          calc _ = ∑ t ∈ (Finset.range r).attach, ∑ i ∈ Finset.range (d + 1), (((r + 1).choose t.val : ℕ) : ℚ) * (i : ℚ) ^ t.val :=
                Finset.sum_congr rfl fun t _ => by rw [hQev t.val (Finset.mem_range.mp t.property), Finset.mul_sum]
            _ = _ := Finset.sum_attach (Finset.range r) fun t =>
                ∑ i ∈ Finset.range (d + 1), (((r + 1).choose t : ℕ) : ℚ) * (i : ℚ) ^ t
        rw [heq]; linarith
      rw [eval_mul, eval_C, hsumR, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

private lemma exists_poly_centered_pow (m : ℕ) :
    ∃ Q : Polynomial ℚ, Q.natDegree ≤ m + 1 ∧ (m = 1 → Q = 0) ∧
      ∀ d : ℕ, Q.eval (d : ℚ) = ∑ i ∈ Finset.range (d + 1), (2 * (i : ℚ) - (d : ℚ)) ^ m := by
  by_cases hm1 : m = 1
  · subst hm1; refine ⟨0, by simp, fun _ => rfl, fun d => ?_⟩
    simp only [eval_zero, pow_one]
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ]; push_cast
      have : ∑ x ∈ Finset.range (d + 1), (2 * (x : ℚ) - ((d : ℚ) + 1)) =
          (∑ x ∈ Finset.range (d + 1), (2 * (x : ℚ) - (d : ℚ))) - ((d : ℚ) + 1) := by
        calc _ = ∑ x ∈ Finset.range (d + 1), ((2 * (x : ℚ) - (d : ℚ)) - 1) :=
              Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [Finset.sum_sub_distrib]; simp
      rw [this, ih]; ring
  · choose Qp hQp_deg hQp_ev using exists_poly_sum_pow
    let Q : Polynomial ℚ := ∑ t ∈ Finset.range (m + 1),
      C (((m.choose t : ℕ) : ℚ) * (2 : ℚ) ^ t * (-1 : ℚ) ^ (m - t)) * X ^ (m - t) * Qp t
    refine ⟨Q, ?_, fun h => absurd h hm1, ?_⟩
    · refine natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
      rw [Finset.mem_range] at ht
      apply natDegree_mul_le.trans
      have h1 : (C (((m.choose t : ℕ) : ℚ) * (2 : ℚ) ^ t * (-1 : ℚ) ^ (m - t)) * X ^ (m - t)).natDegree ≤ m - t :=
        (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
      have h2 := hQp_deg t; omega
    · intro d
      simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, hQp_ev, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      have h := add_pow (2 * (i : ℚ)) (-(d : ℚ)) m
      rw [sub_eq_add_neg, h]
      apply Finset.sum_congr rfl; intro t _
      rw [mul_pow, show (-(d : ℚ)) ^ (m - t) = (-1 : ℚ) ^ (m - t) * (d : ℚ) ^ (m - t) by
        rw [← mul_pow]; ring]
      ring

private lemma newton_identity {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]
    (s : Finset α) (a : α → R) (k : ℕ) :
    (k : R) * (∑ I ∈ s.powersetCard k, ∏ i ∈ I, a i) =
      ∑ r ∈ Finset.Icc 1 k, (-1 : R) ^ (r - 1) *
        (∑ I ∈ s.powersetCard (k - r), ∏ i ∈ I, a i) * (∑ i ∈ s, (a i) ^ r) := by
  let T : ℕ → R := fun r =>
    ∑ I ∈ s.powersetCard (k - r), ∑ i ∈ I, (∏ j ∈ I, a j) * (a i) ^ r
  have hT0 : T 0 = (k : R) * ∑ I ∈ s.powersetCard k, ∏ i ∈ I, a i := by
    dsimp only [T]; simp only [Nat.sub_zero, pow_zero, mul_one, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro I hI
    rw [Finset.mem_powersetCard] at hI
    simp [hI.2]
  have hTk : T k = 0 := by
    dsimp only [T]; simp [Nat.sub_self, Finset.powersetCard_zero]
  have hstep : ∀ r : ℕ, 1 ≤ r → r ≤ k →
      (∑ I ∈ s.powersetCard (k - r), ∏ i ∈ I, a i) * (∑ i ∈ s, (a i) ^ r) = T (r - 1) + T r := by
    intro r hr1 hrk
    rw [Finset.sum_mul]
    have hsp : ∀ I ∈ s.powersetCard (k - r),
        (∏ j ∈ I, a j) * (∑ i ∈ s, (a i) ^ r) =
          (∑ i ∈ s \ I, (∏ j ∈ I, a j) * (a i) ^ r) + (∑ i ∈ I, (∏ j ∈ I, a j) * (a i) ^ r) := by
      intro I hI; rw [Finset.mem_powersetCard] at hI
      rw [Finset.mul_sum, ← Finset.sum_sdiff hI.1]
    rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]
    congr 1
    dsimp only [T]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨I, i⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
      refine ⟨⟨Finset.insert_subset hp.2.1 hp.1.1, by rw [Finset.card_insert_of_notMem hp.2.2, hp.1.2]; omega⟩,
        Finset.mem_insert_self i I⟩
    · intro ⟨I₁, i₁⟩ h₁ ⟨I₂, i₂⟩ h₂ heq
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h₁ h₂
      have hi : i₁ = i₂ := congrArg Sigma.snd heq
      subst hi
      have hI : insert i₁ I₁ = insert i₁ I₂ := congrArg Sigma.fst heq
      have := congrArg (fun t => t.erase i₁) hI
      simp only [Finset.erase_insert h₁.2.2, Finset.erase_insert h₂.2.2] at this
      exact Sigma.ext this (HEq.rfl)
    · intro ⟨J, i⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hq
      refine ⟨⟨J.erase i, i⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
        exact ⟨⟨(Finset.erase_subset i J).trans hq.1.1, by rw [Finset.card_erase_of_mem hq.2, hq.1.2]; omega⟩,
          hq.1.1 hq.2, Finset.notMem_erase i J⟩
      · simp [Finset.insert_erase hq.2]
    · intro ⟨I, i⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp
      dsimp only
      rw [Finset.prod_insert hp.2.2]
      simp only [mul_assoc, mul_left_comm (a i), ← pow_succ', Nat.sub_add_cancel hr1]
  cases k with
  | zero => simp
  | succ k =>
    let k' := k + 1
    have halt : ∀ m : ℕ, 1 ≤ m → m ≤ k' →
        ∑ r ∈ Finset.Icc 1 m, (-1 : R) ^ (r - 1) * (T (r - 1) + T r) =
          T 0 + (-1 : R) ^ (m - 1) * T m := by
      intro m hm1 hmk; induction m, hm1 using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih (by omega)]
        simp only [Nat.add_sub_cancel]
        have : (-1 : R) ^ m = -((-1 : R) ^ (m - 1)) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          ring
        rw [this]; ring
    rw [← hT0]
    have h1 := halt k' (by omega) le_rfl
    rw [show k' = k + 1 from rfl, hTk, mul_zero, add_zero] at h1
    rw [← h1]
    apply Finset.sum_congr rfl; intro r hr; rw [Finset.mem_Icc] at hr
    rw [← hstep r hr.1 hr.2]; ring

private lemma e_centered_poly_deg (k m : ℕ) :
    ∃ Q : Polynomial ℚ, Q.natDegree ≤ 2 * k - (m + 1) / 2 ∧
      ∀ d : ℕ, Q.eval (d : ℚ) =
        (∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
          ∏ i ∈ I, (C (d : ℚ) + C (2 * (i.val : ℚ) - (d : ℚ)) * X)).coeff m := by
  have hp_deg : ∀ r b : ℕ, 1 ≤ r →
      ∃ Q : Polynomial ℚ, Q.natDegree ≤ 2 * r - (b + 1) / 2 ∧
        ∀ d : ℕ, Q.eval (d : ℚ) =
          (∑ i ∈ Finset.range (d + 1), (C (d : ℚ) + C (2 * (i : ℚ) - (d : ℚ)) * X) ^ r).coeff b := by
    intro r b hr
    by_cases hbr : b ≤ r
    · obtain ⟨Qc, hQc_deg, hQc1, hQc_ev⟩ := exists_poly_centered_pow b
      by_cases hb1 : b = 1
      · subst hb1; refine ⟨0, by simp, fun d => ?_⟩
        simp only [eval_zero, finsetSum_coeff]
        have hterm : ∀ (d i t : ℕ), C (d : ℚ) ^ t * (C (2 * (i : ℚ) - (d : ℚ)) * X) ^ (r - t) * ((r.choose t : ℕ) : Polynomial ℚ) =
            C (((r.choose t : ℕ) : ℚ) * (d : ℚ) ^ t * (2 * (i : ℚ) - (d : ℚ)) ^ (r - t)) * X ^ (r - t) := by
          intro d i t; rw [mul_pow, ← map_pow, ← map_pow, ← map_natCast (C : ℚ →+* Polynomial ℚ)]
          simp only [map_mul]; ring
        have heq : ∑ i ∈ Finset.range (d + 1), ((C (d : ℚ) + C (2 * (i : ℚ) - (d : ℚ)) * X) ^ r).coeff 1 =
            ((r.choose 1 : ℕ) : ℚ) * (d : ℚ) ^ (r - 1) * ∑ i ∈ Finset.range (d + 1), (2 * (i : ℚ) - (d : ℚ)) ^ 1 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
          rw [add_pow, finsetSum_coeff, Finset.sum_eq_single (r - 1)]
          · rw [hterm d i (r - 1), coeff_C_mul_X_pow, if_pos (by omega), show r - (r - 1) = 1 by omega,
              Nat.choose_symm (by omega : 1 ≤ r)]
          · intro t ht hne; rw [Finset.mem_range] at ht
            rw [hterm d i t, coeff_C_mul_X_pow, if_neg (by omega)]
          · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
        rw [heq, ← hQc_ev d, hQc1 rfl, eval_zero, mul_zero]
      · have hterm : ∀ (d i t : ℕ), C (d : ℚ) ^ t * (C (2 * (i : ℚ) - (d : ℚ)) * X) ^ (r - t) * ((r.choose t : ℕ) : Polynomial ℚ) =
            C (((r.choose t : ℕ) : ℚ) * (d : ℚ) ^ t * (2 * (i : ℚ) - (d : ℚ)) ^ (r - t)) * X ^ (r - t) := by
          intro d i t; rw [mul_pow, ← map_pow, ← map_pow, ← map_natCast (C : ℚ →+* Polynomial ℚ)]
          simp only [map_mul]; ring
        refine ⟨C ((r.choose b : ℕ) : ℚ) * X ^ (r - b) * Qc, ?_, fun d => ?_⟩
        · apply natDegree_mul_le.trans
          have h1 : (C ((r.choose b : ℕ) : ℚ) * X ^ (r - b)).natDegree ≤ r - b :=
            (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
          have h2 : (r - b) + (b + 1) ≤ 2 * r - (b + 1) / 2 := by omega
          omega
        · simp only [eval_mul, eval_C, eval_pow, eval_X, hQc_ev, finsetSum_coeff, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [add_pow, finsetSum_coeff, Finset.sum_eq_single (r - b)]
          · rw [hterm d i (r - b), coeff_C_mul_X_pow, if_pos (by omega), show r - (r - b) = b by omega,
              Nat.choose_symm hbr]
          · intro t ht hne; rw [Finset.mem_range] at ht
            rw [hterm d i t, coeff_C_mul_X_pow, if_neg (by omega)]
          · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
    · refine ⟨0, by simp, fun d => ?_⟩
      simp only [eval_zero, finsetSum_coeff]
      symm; apply Finset.sum_eq_zero; intro i _
      apply coeff_eq_zero_of_natDegree_lt
      calc ((C (d : ℚ) + C (2 * (i : ℚ) - (d : ℚ)) * X) ^ r).natDegree
          ≤ r * (C (d : ℚ) + C (2 * (i : ℚ) - (d : ℚ)) * X).natDegree := natDegree_pow_le
        _ ≤ r * 1 := Nat.mul_le_mul_left r ((natDegree_add_le _ _).trans (max_le (by simp)
              ((natDegree_C_mul_le _ _).trans (by simp))))
        _ < b := by omega
  induction k using Nat.strong_induction_on generalizing m with
  | h k ih =>
    cases k with
    | zero =>
      refine ⟨if m = 0 then 1 else 0, by split_ifs <;> simp, fun d => ?_⟩
      simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, coeff_one]
      split_ifs <;> simp
    | succ k =>
      have hterm : ∀ r : ℕ, r ∈ Finset.Icc 1 (k + 1) → ∀ a ∈ Finset.range (m + 1),
          ∃ Q : Polynomial ℚ, Q.natDegree ≤ 2 * (k + 1) - (m + 1) / 2 ∧
            ∀ d : ℕ, Q.eval (d : ℚ) =
              (∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard (k + 1 - r),
                ∏ i ∈ I, (C (d : ℚ) + C (2 * (i.val : ℚ) - (d : ℚ)) * X)).coeff a *
              (∑ i ∈ Finset.range (d + 1),
                (C (d : ℚ) + C (2 * (i : ℚ) - (d : ℚ)) * X) ^ r).coeff (m - a) := by
        intro r hr a ha
        rw [Finset.mem_Icc] at hr; rw [Finset.mem_range] at ha
        obtain ⟨Qe, hQe_deg, hQe_ev⟩ := ih (k + 1 - r) (by omega) a
        obtain ⟨Qp, hQp_deg, hQp_ev⟩ := hp_deg r (m - a) hr.1
        refine ⟨Qe * Qp, ?_, fun d => by rw [eval_mul, hQe_ev, hQp_ev]⟩
        by_cases h0e : Qe = 0
        · simp [h0e]
        · by_cases h0p : Qp = 0
          · simp [h0p]
          · apply natDegree_mul_le.trans
            have hinf : (Set.range (Nat.cast : ℕ → ℚ)).Infinite :=
              Set.infinite_range_of_injective Nat.cast_injective
            have ha1 : a ≤ k + 1 - r := by
              by_contra hgt
              exact h0e (Polynomial.eq_zero_of_infinite_isRoot Qe (hinf.mono fun x hx => by
                obtain ⟨d, rfl⟩ := hx
                change Qe.eval (d : ℚ) = 0
                rw [hQe_ev, finsetSum_coeff]
                apply Finset.sum_eq_zero; intro I hI
                rw [Finset.mem_powersetCard] at hI
                apply coeff_eq_zero_of_natDegree_lt
                calc (∏ i ∈ I, (C (d : ℚ) + C (2 * (i.val : ℚ) - (d : ℚ)) * X)).natDegree
                    ≤ ∑ i ∈ I, (C (d : ℚ) + C (2 * (i.val : ℚ) - (d : ℚ)) * X).natDegree := natDegree_prod_le _ _
                  _ ≤ ∑ _ ∈ I, (1 : ℕ) := Finset.sum_le_sum (f := fun i : Fin (d + 1) => (C (d : ℚ) + C (2 * (i.val : ℚ) - (d : ℚ)) * X).natDegree) fun _ _ => (natDegree_add_le _ _).trans
                        (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
                  _ = I.card := by simp
                  _ < a := by omega))
            have hb1 : m - a ≤ r := by
              by_contra hgt
              exact h0p (Polynomial.eq_zero_of_infinite_isRoot Qp (hinf.mono fun x hx => by
                obtain ⟨d, rfl⟩ := hx
                change Qp.eval (d : ℚ) = 0
                rw [hQp_ev, finsetSum_coeff]
                apply Finset.sum_eq_zero; intro i _
                apply coeff_eq_zero_of_natDegree_lt
                calc ((C (d : ℚ) + C (2 * (i : ℚ) - (d : ℚ)) * X) ^ r).natDegree
                    ≤ r * (C (d : ℚ) + C (2 * (i : ℚ) - (d : ℚ)) * X).natDegree := natDegree_pow_le
                  _ ≤ r * 1 := Nat.mul_le_mul_left r ((natDegree_add_le _ _).trans
                        (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))))
                  _ < m - a := by omega))
            omega
      choose Qt hQt_deg hQt_ev using fun (r : {r // r ∈ Finset.Icc 1 (k + 1)}) (a : {a // a ∈ Finset.range (m + 1)}) =>
        hterm r.val r.property a.val a.property
      let Qall : Polynomial ℚ := C (((k + 1 : ℕ) : ℚ)⁻¹) *
        ∑ r ∈ (Finset.Icc 1 (k + 1)).attach, C ((-1 : ℚ) ^ (r.val - 1)) *
          ∑ a ∈ (Finset.range (m + 1)).attach, Qt r a
      refine ⟨Qall, ?_, fun d => ?_⟩
      · apply (natDegree_C_mul_le _ _).trans
        refine natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
        apply (natDegree_C_mul_le _ _).trans
        exact natDegree_sum_le_of_forall_le _ _ fun a _ => hQt_deg r a
      · have hni := newton_identity (Finset.univ : Finset (Fin (d + 1)))
          (fun i => C (d : ℚ) + C (2 * (i.val : ℚ) - (d : ℚ)) * X) (k + 1)
        have hfin_rng : ∀ r : ℕ, (∑ i : Fin (d + 1), (C (d : ℚ) + C (2 * (i.val : ℚ) - (d : ℚ)) * X) ^ r) =
            ∑ i ∈ Finset.range (d + 1), (C (d : ℚ) + C (2 * (i : ℚ) - (d : ℚ)) * X) ^ r := fun r =>
          Fin.sum_univ_eq_sum_range (fun i => (C (d : ℚ) + C (2 * (i : ℚ) - (d : ℚ)) * X) ^ r) (d + 1)
        have hnic : ((k + 1 : ℕ) : ℚ) * (∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard (k + 1),
              ∏ i ∈ I, (C (d : ℚ) + C (2 * (i.val : ℚ) - (d : ℚ)) * X)).coeff m =
            ∑ r ∈ Finset.Icc 1 (k + 1), ((-1 : ℚ) ^ (r - 1) *
              ∑ a ∈ Finset.range (m + 1),
                (∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard (k + 1 - r),
                  ∏ i ∈ I, (C (d : ℚ) + C (2 * (i.val : ℚ) - (d : ℚ)) * X)).coeff a *
                (∑ i ∈ Finset.range (d + 1),
                  (C (d : ℚ) + C (2 * (i : ℚ) - (d : ℚ)) * X) ^ r).coeff (m - a)) := by
          have := congrArg (fun p : Polynomial ℚ => p.coeff m) hni
          simp only [coeff_natCast_mul, finsetSum_coeff] at this
          rw [finsetSum_coeff, this]
          apply Finset.sum_congr rfl; intro r _
          rw [show (-1 : Polynomial ℚ) ^ (r - 1) *
                (∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard (k + 1 - r),
                  ∏ i ∈ I, (C (d : ℚ) + C (2 * (i.val : ℚ) - (d : ℚ)) * X)) *
                (∑ i : Fin (d + 1), (C (d : ℚ) + C (2 * (i.val : ℚ) - (d : ℚ)) * X) ^ r) =
              C ((-1 : ℚ) ^ (r - 1)) *
                ((∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard (k + 1 - r),
                    ∏ i ∈ I, (C (d : ℚ) + C (2 * (i.val : ℚ) - (d : ℚ)) * X)) *
                  (∑ i ∈ Finset.range (d + 1), (C (d : ℚ) + C (2 * (i : ℚ) - (d : ℚ)) * X) ^ r)) by
                rw [hfin_rng r]; simp [mul_assoc]]
          rw [coeff_C_mul, coeff_mul]
          congr 1
          exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
            (∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard (k + 1 - r),
              ∏ i ∈ I, (C (d : ℚ) + C (2 * (i.val : ℚ) - (d : ℚ)) * X)).coeff x *
            (∑ i ∈ Finset.range (d + 1), (C (d : ℚ) + C (2 * (i : ℚ) - (d : ℚ)) * X) ^ r).coeff y) m
        simp only [Qall, eval_mul, eval_C, eval_finsetSum]
        have heq_rhs : ∑ r ∈ (Finset.Icc 1 (k + 1)).attach, (-1 : ℚ) ^ (r.val - 1) *
              ∑ a ∈ (Finset.range (m + 1)).attach, (Qt r a).eval (d : ℚ) =
            ∑ r ∈ Finset.Icc 1 (k + 1), ((-1 : ℚ) ^ (r - 1) *
              ∑ a ∈ Finset.range (m + 1),
                (∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard (k + 1 - r),
                  ∏ i ∈ I, (C (d : ℚ) + C (2 * (i.val : ℚ) - (d : ℚ)) * X)).coeff a *
                (∑ i ∈ Finset.range (d + 1),
                  (C (d : ℚ) + C (2 * (i : ℚ) - (d : ℚ)) * X) ^ r).coeff (m - a)) := by
          rw [← Finset.sum_attach (Finset.Icc 1 (k + 1))]
          apply Finset.sum_congr rfl; intro r _; congr 1
          rw [← Finset.sum_attach (Finset.range (m + 1))]
          exact Finset.sum_congr rfl fun a _ => hQt_ev r a d
        rw [heq_rhs, ← hnic, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

private lemma g_natDegree_le (k : ℕ) (hk : 4 ≤ k) (g : ℕ → ℕ → Polynomial ℚ)
    (hrep : ∀ j : ℕ, 2 * j ≤ k → ∀ d : ℕ,
      (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) =
        (∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (i : ℚ))) *
          (∑ q ∈ Finset.range (k / 2 + 1),
            C ((if q ≤ j ∧ j ≤ k - q then (((k - 2 * q).choose (j - q) : ℕ) : ℚ) else 0) -
              (if q + 1 ≤ j ∧ j ≤ k - q then (((k - 2 * q).choose (j - q - 1) : ℕ) : ℚ) else 0)) *
              g q k).eval ((d : ℚ) + 1 - (k : ℚ))) :
    ∀ q : ℕ, q ≤ k / 2 → (g q k).natDegree ≤ k - q := by
  let m := k / 2
  let gd_full : ℕ → ℕ → ℚ := fun q j =>
    (if q ≤ j ∧ j ≤ k - q then (((k - 2 * q).choose (j - q) : ℕ) : ℚ) else 0) -
    (if q + 1 ≤ j ∧ j ≤ k - q + 1 then (((k - 2 * q).choose (j - q - 1) : ℕ) : ℚ) else 0)
  have hgd_anti : ∀ q j : ℕ, q ≤ m → j ≤ k + 1 → gd_full q (k + 1 - j) = -gd_full q j := by
    intro q j hq hj
    dsimp only [gd_full]
    have hch_eq : ∀ a b : ℕ, a + b = k - 2 * q → (k - 2 * q).choose a = (k - 2 * q).choose b := by
      intro a b hab; rw [show b = k - 2 * q - a by omega]; exact (Nat.choose_symm (by omega)).symm
    by_cases h1 : q ≤ j ∧ j ≤ k - q
    · by_cases h2 : q + 1 ≤ j ∧ j ≤ k - q + 1
      · rw [if_pos h1, if_pos h2, if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩,
          hch_eq (k + 1 - j - q) (j - q - 1) (by omega), hch_eq (k + 1 - j - q - 1) (j - q) (by omega)]
        ring
      · rw [if_pos h1, if_neg h2, if_neg (by omega), if_pos ⟨by omega, by omega⟩,
          hch_eq (k + 1 - j - q - 1) (j - q) (by omega)]
        ring
    · by_cases h2 : q + 1 ≤ j ∧ j ≤ k - q + 1
      · rw [if_neg h1, if_pos h2, if_pos ⟨by omega, by omega⟩, if_neg (by omega),
          hch_eq (k + 1 - j - q) (j - q - 1) (by omega)]
        ring
      · rw [if_neg h1, if_neg h2, if_neg (by omega), if_neg (by omega)]; ring
  have hlin_deg : ∀ a b : ℤ, (C a + C b * X).natDegree ≤ 1 := fun a b =>
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hchern_pal : ∀ d j : ℕ, j ≤ k →
      (OMA.S_arxiv_2611_24563.chernAtOne k d).coeff (k - j) =
        (OMA.S_arxiv_2611_24563.chernAtOne k d).coeff j := by
    intro d j hj
    dsimp only [OMA.S_arxiv_2611_24563.chernAtOne]
    simp only [finsetSum_coeff]
    have hinv : Function.Involutive (fun i : Fin (d + 1) => (⟨d - i.val, by omega⟩ : Fin (d + 1))) := by
      intro i; ext; dsimp only; have := i.isLt; omega
    let fI : Finset (Fin (d + 1)) → Finset (Fin (d + 1)) := fun I =>
      I.image (fun i : Fin (d + 1) => ⟨d - i.val, by omega⟩)
    refine Finset.sum_bij (fun I _ => fI I) ?_ ?_ ?_ ?_
    · intro I hI; rw [Finset.mem_powersetCard] at hI ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hinv.injective, hI.2]⟩
    · intro I₁ _ I₂ _ h
      ext i; have := congrArg (fun S => (⟨d - i.val, by omega⟩ : Fin (d + 1)) ∈ S) h
      simp only [fI, Finset.mem_image] at this
      constructor <;> intro hi
      · obtain ⟨a, ha, hae⟩ := this.mp ⟨i, hi, rfl⟩
        have : a = i := hinv.injective (by ext; have := congrArg Fin.val hae; omega)
        subst this; exact ha
      · obtain ⟨a, ha, hae⟩ := this.mpr ⟨i, hi, rfl⟩
        have : a = i := hinv.injective (by ext; have := congrArg Fin.val hae; omega)
        subst this; exact ha
    · intro J hJ; rw [Finset.mem_powersetCard] at hJ
      refine ⟨fI J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_image_of_injective _ hinv.injective, hJ.2]⟩, ?_⟩
      ext i; simp only [fI, Finset.mem_image]
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; simpa [show d - (d - b.val) = b.val by omega] using hb
      · intro hi; exact ⟨⟨d - i.val, by omega⟩, ⟨i, hi, rfl⟩, by ext; dsimp only; have := i.isLt; omega⟩
    · intro I hI; rw [Finset.mem_powersetCard] at hI
      have hstep : ∀ (s : Finset (Fin (d + 1))) (t : ℕ), t ≤ s.card →
          (∏ i ∈ s, (C ((d - i.val : ℕ) : ℤ) + C (i.val : ℤ) * X)).coeff t =
          (∏ i ∈ s, (C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) * X)).coeff (s.card - t) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro t ht; simp [Nat.le_zero.mp ht]
        | @insert a s ha ih =>
          intro t ht
          rw [Finset.card_insert_of_notMem ha] at ht
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          set P1 := ∏ i ∈ s, (C ((d - i.val : ℕ) : ℤ) + C (i.val : ℤ) * X)
          set P2 := ∏ i ∈ s, (C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) * X)
          have hd1 : P1.natDegree ≤ s.card := by
            calc P1.natDegree ≤ ∑ i ∈ s, (C ((d - i.val : ℕ) : ℤ) + C (i.val : ℤ) * X).natDegree := natDegree_prod_le _ _
              _ ≤ ∑ _ ∈ s, 1 := Finset.sum_le_sum (f := fun i : Fin (d + 1) => (C ((d - i.val : ℕ) : ℤ) + C (i.val : ℤ) * X).natDegree) fun _ _ => hlin_deg _ _
              _ = s.card := by simp
          have hd2 : P2.natDegree ≤ s.card := by
            calc P2.natDegree ≤ ∑ i ∈ s, (C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) * X).natDegree := natDegree_prod_le _ _
              _ ≤ ∑ _ ∈ s, 1 := Finset.sum_le_sum (f := fun i : Fin (d + 1) => (C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) * X).natDegree) fun _ _ => hlin_deg _ _
              _ = s.card := by simp
          rw [add_mul, mul_assoc, add_mul, mul_assoc]
          cases t with
          | zero =>
            simp only [Nat.sub_zero, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero,
              coeff_X_mul]
            have h0 := ih 0 (Nat.zero_le _); simp only [Nat.sub_zero] at h0
            rw [h0, coeff_eq_zero_of_natDegree_lt (by omega : P2.natDegree < s.card + 1)]
            ring
          | succ t =>
            simp only [coeff_add, coeff_C_mul, coeff_X_mul]
            by_cases httop : t = s.card
            · subst httop
              rw [Nat.sub_self, coeff_eq_zero_of_natDegree_lt (by omega : P1.natDegree < s.card + 1),
                coeff_X_mul_zero, mul_zero, add_zero]
              have htop := ih s.card le_rfl; simp only [Nat.sub_self] at htop
              rw [htop]; ring
            · have htlt : t < s.card := by omega
              have h1 := ih (t + 1) (by omega)
              have h2 := ih t (by omega)
              have hX : (X * P2).coeff (s.card - t) = P2.coeff (s.card - t - 1) := by
                conv_lhs => rw [show s.card - t = (s.card - t - 1) + 1 by omega]
                exact coeff_X_mul P2 _
              rw [show s.card - (t + 1) = s.card - t - 1 by omega] at h1
              rw [show s.card + 1 - (t + 1) = s.card - t by omega, h2, hX, h1]
              ring
      have h := hstep I j (by omega)
      rw [hI.2] at h
      rw [show fI I = I.image (fun i : Fin (d + 1) => ⟨d - i.val, by omega⟩) from rfl,
        Finset.prod_image (fun a _ b _ he => hinv.injective he)]
      have hprod_eq : ∏ i ∈ I, (C ((d - i.val : ℕ) : ℤ) + C ((d - (d - i.val) : ℕ) : ℤ) * X) =
          ∏ i ∈ I, (C ((d - i.val : ℕ) : ℤ) + C (i.val : ℤ) * X) :=
        Finset.prod_congr rfl fun i _ => by rw [show d - (d - i.val) = i.val by omega]
      rw [hprod_eq, h]
  have hrep_full : ∀ j : ℕ, j ≤ k + 1 → ∀ d : ℕ,
      (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) =
        (∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (i : ℚ))) *
          ∑ q ∈ Finset.range (m + 1), gd_full q j * (g q k).eval ((d : ℚ) + 1 - (k : ℚ)) := by
    intro j hj d
    by_cases hjm : 2 * j ≤ k
    · have h := hrep j hjm d
      rw [h]; congr 1; rw [eval_finsetSum]; apply Finset.sum_congr rfl; intro q hq
      rw [Finset.mem_range] at hq
      rw [eval_mul, eval_C]; congr 1
      dsimp only [gd_full]; congr 1
      by_cases hle : j ≤ k - q
      · simp [hle, show j ≤ k - q + 1 by omega]
      · omega
    · by_cases hmid : 2 * j = k + 1
      · have hsch0 : (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) = 0 := by
          have hp1 := hchern_pal d j (by omega)
          have hp2 := hchern_pal d (j - 1) (by omega)
          rw [show k - j = j - 1 by omega] at hp1
          dsimp only [OMA.S_arxiv_2611_24563.schurCoefficient]
          rw [if_neg (by omega : j ≠ 0)]
          have : (OMA.S_arxiv_2611_24563.chernAtOne k d).coeff j -
              (OMA.S_arxiv_2611_24563.chernAtOne k d).coeff (j - 1) = 0 := by linarith
          exact_mod_cast this
        have hsum0 : ∑ q ∈ Finset.range (m + 1), gd_full q j * (g q k).eval ((d : ℚ) + 1 - (k : ℚ)) = 0 :=
          Finset.sum_eq_zero fun q hq => by
            have := hgd_anti q j (by have := Finset.mem_range.mp hq; omega) hj
            rw [show k + 1 - j = j by omega] at this
            simp [show gd_full q j = 0 by linarith]
        rw [hsch0, hsum0, mul_zero]
      · have hj' : 2 * (k + 1 - j) ≤ k := by omega
        have hsch_anti : (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) =
            -(OMA.S_arxiv_2611_24563.schurCoefficient k (k + 1 - j) d : ℚ) := by
          have hcz : ∀ a : ℕ, k < a → (OMA.S_arxiv_2611_24563.chernAtOne k d).coeff a = 0 := fun a ha => by
            dsimp only [OMA.S_arxiv_2611_24563.chernAtOne]; rw [finsetSum_coeff]
            apply Finset.sum_eq_zero; intro I hI; rw [Finset.mem_powersetCard] at hI
            apply coeff_eq_zero_of_natDegree_lt
            calc (∏ i ∈ I, (C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) * X)).natDegree
                ≤ ∑ i ∈ I, (C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) * X).natDegree := natDegree_prod_le _ _
              _ ≤ ∑ _ ∈ I, 1 := Finset.sum_le_sum (f := fun i : Fin (d + 1) => (C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) * X).natDegree) fun _ _ => hlin_deg _ _
              _ = k := by simp [hI.2]
              _ < a := ha
          have h1 : OMA.S_arxiv_2611_24563.schurCoefficient k j d =
              -OMA.S_arxiv_2611_24563.schurCoefficient k (k + 1 - j) d := by
            dsimp only [OMA.S_arxiv_2611_24563.schurCoefficient]
            by_cases hjk1 : j = k + 1
            · subst hjk1
              rw [if_neg (by omega : k + 1 ≠ 0), Nat.sub_self, if_pos rfl,
                hcz (k + 1) (by omega), show k + 1 - 1 = k by omega,
                show (OMA.S_arxiv_2611_24563.chernAtOne k d).coeff k =
                  (OMA.S_arxiv_2611_24563.chernAtOne k d).coeff 0 by
                    have := hchern_pal d 0 (by omega); simpa using this]
              ring
            · rw [if_neg (by omega : j ≠ 0), if_neg (by omega : k + 1 - j ≠ 0)]
              have hp1 := hchern_pal d (k + 1 - j) (by omega)
              have hp2 := hchern_pal d (k + 1 - j - 1) (by omega)
              rw [show k - (k + 1 - j) = j - 1 by omega] at hp1
              rw [show k - (k + 1 - j - 1) = j by omega] at hp2
              linarith
          exact_mod_cast h1
        rw [hsch_anti, hrep (k + 1 - j) hj' d]
        rw [← mul_neg, eval_finsetSum, ← Finset.sum_neg_distrib]
        congr 1; apply Finset.sum_congr rfl; intro q hq; rw [Finset.mem_range] at hq
        rw [eval_mul, eval_C]
        have hgd_eq : (if q ≤ k + 1 - j ∧ k + 1 - j ≤ k - q then (((k - 2 * q).choose (k + 1 - j - q) : ℕ) : ℚ) else 0) -
              (if q + 1 ≤ k + 1 - j ∧ k + 1 - j ≤ k - q then (((k - 2 * q).choose (k + 1 - j - q - 1) : ℕ) : ℚ) else 0) =
            gd_full q (k + 1 - j) := by
          dsimp only [gd_full]; congr 1
          by_cases hle : k + 1 - j ≤ k - q
          · simp [hle, show k + 1 - j ≤ k - q + 1 by omega]
          · omega
        rw [hgd_eq, hgd_anti q j (by omega) hj]; ring
  have hE_eq : ∀ d : ℕ,
      let E : Polynomial ℚ := ∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
        ∏ i ∈ I, (C (d : ℚ) + C (2 * (i.val : ℚ) - (d : ℚ)) * X)
      ∑ q ∈ Finset.range (m + 1),
        C ((2 : ℚ) ^ (k - 2 * q) * (∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (i : ℚ))) *
          (g q k).eval ((d : ℚ) + 1 - (k : ℚ))) * (1 - X ^ 2) ^ q = E := by
    intro d E
    have hLHS_E : 2 * X * E =
        ∑ j ∈ Finset.range (k + 2),
          C (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) * (1 - X) ^ j * (1 + X) ^ (k + 1 - j) := by
      have hhom : E = ∑ j ∈ Finset.range (k + 1),
          C ((OMA.S_arxiv_2611_24563.chernAtOne k d).coeff j : ℚ) * (1 - X) ^ j * (1 + X) ^ (k - j) := by
        dsimp only [E, OMA.S_arxiv_2611_24563.chernAtOne]
        simp_rw [finsetSum_coeff, Int.cast_sum, map_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro I hI; rw [Finset.mem_powersetCard] at hI
        have hstep : ∀ (s : Finset (Fin (d + 1))),
            ∏ i ∈ s, (C (d : ℚ) + C (2 * (i.val : ℚ) - (d : ℚ)) * X) =
            ∑ j ∈ Finset.range (s.card + 1),
              C ((∏ i ∈ s, (C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) * X)).coeff j : ℚ) *
                (1 - X) ^ j * (1 + X) ^ (s.card - j) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, ih]
            have hfac : C (d : ℚ) + C (2 * (a.val : ℚ) - (d : ℚ)) * X =
                C (a.val : ℚ) * (1 + X) + C ((d - a.val : ℕ) : ℚ) * (1 - X) := by
              have hda : ((d - a.val : ℕ) : ℚ) = (d : ℚ) - (a.val : ℚ) := by
                have := a.isLt; exact_mod_cast Int.ofNat_sub (by omega : a.val ≤ d)
              rw [hda]; simp only [map_sub, map_mul, map_ofNat]; ring
            rw [hfac, add_mul, Finset.mul_sum, Finset.mul_sum]
            set P := ∏ i ∈ s, (C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) * X)
            rw [Finset.sum_range_succ']
            have h0 : ((C (a.val : ℤ) + C ((d - a.val : ℕ) : ℤ) * X) * P).coeff 0 =
                (a.val : ℤ) * P.coeff 0 := by simp [add_mul, mul_assoc]
            have hs_c : ∀ j : ℕ, ((C (a.val : ℤ) + C ((d - a.val : ℕ) : ℤ) * X) * P).coeff (j + 1) =
                (a.val : ℤ) * P.coeff (j + 1) + ((d - a.val : ℕ) : ℤ) * P.coeff j := by
              intro j; simp [add_mul, mul_assoc]
            conv_rhs =>
              rw [Finset.sum_range_succ', h0]
              simp only [hs_c, Int.cast_add, Int.cast_mul, Int.cast_natCast, map_add, map_mul,
                Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
            rw [show ∑ j ∈ Finset.range (s.card + 1),
                  (C (a.val : ℚ) * C (P.coeff (j + 1) : ℚ) + C ((d - a.val : ℕ) : ℚ) * C (P.coeff j : ℚ)) *
                    (1 - X) ^ (j + 1) * (1 + X) ^ (s.card - j) =
                (∑ j ∈ Finset.range (s.card + 1),
                  C (a.val : ℚ) * C (P.coeff (j + 1) : ℚ) * (1 - X) ^ (j + 1) * (1 + X) ^ (s.card - j)) +
                (∑ j ∈ Finset.range (s.card + 1),
                  C ((d - a.val : ℕ) : ℚ) * C (P.coeff j : ℚ) * (1 - X) ^ (j + 1) * (1 + X) ^ (s.card - j)) by
              simp_rw [add_mul, Finset.sum_add_distrib]]
            have hPtop : P.coeff (s.card + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by
              calc P.natDegree ≤ ∑ i ∈ s, (C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) * X).natDegree := natDegree_prod_le _ _
                _ ≤ ∑ _ ∈ s, 1 := Finset.sum_le_sum (f := fun i : Fin (d + 1) => (C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) * X).natDegree) fun _ _ => hlin_deg _ _
                _ = s.card := by simp
                _ < s.card + 1 := by omega)
            conv_rhs => arg 1; arg 1; rw [Finset.sum_range_succ]
            rw [hPtop, Int.cast_zero, map_zero, mul_zero, zero_mul, zero_mul, add_zero]
            have h1 : C (a.val : ℚ) * (1 + X) * (C (P.coeff 0 : ℚ) * (1 - X) ^ 0 * (1 + X) ^ (s.card - 0)) =
                C (a.val : ℚ) * C (P.coeff 0 : ℚ) * (1 - X) ^ 0 * (1 + X) ^ (s.card + 1 - 0) := by
              rw [show s.card + 1 - 0 = s.card + 1 by omega, Nat.sub_zero, pow_succ]; ring
            have h2 : ∑ j ∈ Finset.range s.card,
                  C (a.val : ℚ) * (1 + X) * (C (P.coeff (j + 1) : ℚ) * (1 - X) ^ (j + 1) * (1 + X) ^ (s.card - (j + 1))) =
                ∑ j ∈ Finset.range s.card,
                  C (a.val : ℚ) * C (P.coeff (j + 1) : ℚ) * (1 - X) ^ (j + 1) * (1 + X) ^ (s.card - j) :=
              Finset.sum_congr rfl fun j hj => by
                rw [Finset.mem_range] at hj
                rw [show s.card - j = (s.card - (j + 1)) + 1 by omega, pow_succ]; ring
            have h3 : ∑ j ∈ Finset.range (s.card + 1),
                  C ((d - a.val : ℕ) : ℚ) * (1 - X) * (C (P.coeff j : ℚ) * (1 - X) ^ j * (1 + X) ^ (s.card - j)) =
                ∑ j ∈ Finset.range (s.card + 1),
                  C ((d - a.val : ℕ) : ℚ) * C (P.coeff j : ℚ) * (1 - X) ^ (j + 1) * (1 + X) ^ (s.card - j) :=
              Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
            rw [h1, h2, h3, Nat.sub_zero]; ring
        rw [hstep I, hI.2]
      rw [hhom, show (2 : Polynomial ℚ) * X = (1 + X) - (1 - X) by ring, sub_mul, Finset.mul_sum, Finset.mul_sum]
      set c := fun j : ℕ => ((OMA.S_arxiv_2611_24563.chernAtOne k d).coeff j : ℚ)
      have htop : c (k + 1) = 0 := by
        dsimp only [c, OMA.S_arxiv_2611_24563.chernAtOne]; rw [finsetSum_coeff]
        have : ∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
            (∏ i ∈ I, (C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) * X)).coeff (k + 1) = 0 :=
          Finset.sum_eq_zero fun I hI => by
            rw [Finset.mem_powersetCard] at hI
            apply coeff_eq_zero_of_natDegree_lt
            calc (∏ i ∈ I, (C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) * X)).natDegree
                ≤ ∑ i ∈ I, (C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) * X).natDegree := natDegree_prod_le _ _
              _ ≤ ∑ _ ∈ I, 1 := Finset.sum_le_sum (f := fun i : Fin (d + 1) => (C (i.val : ℤ) + C ((d - i.val : ℕ) : ℤ) * X).natDegree) fun _ _ => hlin_deg _ _
              _ = k := by simp [hI.2]
              _ < k + 1 := by omega
        simp only [this, Int.cast_zero]
      rw [Finset.sum_range_succ' (fun j => _ * (1 - X) ^ j * (1 + X) ^ (k + 1 - j)) (k + 1),
        Finset.sum_range_succ' (fun j => (1 + X) * (C (c j) * (1 - X) ^ j * (1 + X) ^ (k - j))) k]
      simp only [OMA.S_arxiv_2611_24563.schurCoefficient, ↓reduceIte, sub_zero, Nat.sub_zero,
        Nat.succ_ne_zero, Int.cast_sub, map_sub, Nat.add_sub_cancel, Nat.succ_sub_succ]
      have hmid1 : ∀ j ∈ Finset.range k,
          (1 + X) * (C (c (j + 1)) * (1 - X) ^ (j + 1) * (1 + X) ^ (k - (j + 1))) =
          C (c (j + 1)) * (1 - X) ^ (j + 1) * (1 + X) ^ (k - j) := fun j hj => by
        rw [Finset.mem_range] at hj
        rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ]; ring
      have hmid2 : ∀ j ∈ Finset.range (k + 1),
          (1 - X) * (C (c j) * (1 - X) ^ j * (1 + X) ^ (k - j)) =
          C (c j) * (1 - X) ^ (j + 1) * (1 + X) ^ (k - j) := fun j _ => by
        rw [pow_succ]; ring
      rw [Finset.sum_congr rfl hmid1]
      rw [show (1 + X) * (C (c 0) * (1 - X) ^ 0 * (1 + X) ^ k) = C (c 0) * (1 - X) ^ 0 * (1 + X) ^ (k + 1) by
        rw [pow_succ]; ring]
      rw [show ∑ j ∈ Finset.range (k + 1), (1 - X) * (C (c j) * (1 - X) ^ j * (1 + X) ^ (k - j)) =
          ∑ j ∈ Finset.range (k + 1), C (c j) * (1 - X) ^ (j + 1) * (1 + X) ^ (k - j) from
        Finset.sum_congr rfl hmid2]
      rw [Finset.sum_range_succ (fun j => (C (c (j + 1)) - C (c j)) * (1 - X) ^ (j + 1) * (1 + X) ^ (k - j)) k,
        Finset.sum_range_succ (fun j => C (c j) * (1 - X) ^ (j + 1) * (1 + X) ^ (k - j)) k]
      simp only [sub_mul, Finset.sum_sub_distrib, htop, map_zero, zero_mul, add_zero]
      ring
    have hgd_poly : ∀ q : ℕ, q ≤ m →
        ∑ j ∈ Finset.range (k + 2), C (gd_full q j) * (1 - X) ^ j * (1 + X) ^ (k + 1 - j) =
        2 * X * C ((2 : ℚ) ^ (k - 2 * q)) * (1 - X ^ 2) ^ q := by
      intro q hq
      have hsum_split : ∑ j ∈ Finset.range (k + 2), C (gd_full q j) * (1 - X) ^ j * (1 + X) ^ (k + 1 - j) =
          (∑ j ∈ Finset.range (k + 2),
            C (if q ≤ j ∧ j ≤ k - q then (((k - 2 * q).choose (j - q) : ℕ) : ℚ) else 0) * (1 - X) ^ j * (1 + X) ^ (k + 1 - j)) -
          (∑ j ∈ Finset.range (k + 2),
            C (if q + 1 ≤ j ∧ j ≤ k - q + 1 then (((k - 2 * q).choose (j - q - 1) : ℕ) : ℚ) else 0) * (1 - X) ^ j * (1 + X) ^ (k + 1 - j)) := by
        dsimp only [gd_full]; simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib]
      have hS1 : ∑ j ∈ Finset.range (k + 2),
          C (if q ≤ j ∧ j ≤ k - q then (((k - 2 * q).choose (j - q) : ℕ) : ℚ) else 0) * (1 - X) ^ j * (1 + X) ^ (k + 1 - j) =
          (1 + X) * (1 - X ^ 2) ^ q * C ((2 : ℚ) ^ (k - 2 * q)) := by
        have hbij : ∑ j ∈ Finset.range (k + 2),
            C (if q ≤ j ∧ j ≤ k - q then (((k - 2 * q).choose (j - q) : ℕ) : ℚ) else 0) * (1 - X) ^ j * (1 + X) ^ (k + 1 - j) =
            ∑ t ∈ Finset.range (k - 2 * q + 1),
              (1 + X) * (1 - X ^ 2) ^ q * ((1 - X) ^ t * (1 + X) ^ (k - 2 * q - t) * (((k - 2 * q).choose t : ℕ) : Polynomial ℚ)) := by
          rw [← Finset.sum_subset (s₁ := Finset.Ico q (k - q + 1)) (s₂ := Finset.range (k + 2))]
          · refine Finset.sum_bij (fun j _ => j - q) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
            · intro j₁ h₁ j₂ h₂ h; rw [Finset.mem_Ico] at h₁ h₂; omega
            · intro t ht; rw [Finset.mem_range] at ht; exact ⟨q + t, by rw [Finset.mem_Ico]; omega, by omega⟩
            · intro j hj; rw [Finset.mem_Ico] at hj
              rw [if_pos ⟨hj.1, by omega⟩, show C (((k - 2 * q).choose (j - q) : ℕ) : ℚ) = (((k - 2 * q).choose (j - q) : ℕ) : Polynomial ℚ) by simp]
              rw [show (1 - X ^ 2 : Polynomial ℚ) = (1 - X) * (1 + X) by ring, mul_pow]
              have hj_eq : (1 - X : Polynomial ℚ) ^ j = (1 - X) ^ q * (1 - X) ^ (j - q) := by
                rw [← pow_add, show q + (j - q) = j by omega]
              have hkj_eq : (1 + X : Polynomial ℚ) ^ (k + 1 - j) = (1 + X) * (1 + X) ^ q * (1 + X) ^ (k - 2 * q - (j - q)) := by
                rw [← pow_succ', ← pow_add, show q + 1 + (k - 2 * q - (j - q)) = k + 1 - j by omega]
              rw [hj_eq, hkj_eq]; ring
          · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
          · intro j _ hj; rw [Finset.mem_Ico] at hj; rw [if_neg (by omega)]; simp
        rw [hbij, ← Finset.mul_sum, ← add_pow (1 - X) (1 + X) (k - 2 * q)]
        rw [show (1 - X) + (1 + X) = C (2 : ℚ) by simp [map_ofNat]; ring, ← map_pow]
      have hS2 : ∑ j ∈ Finset.range (k + 2),
          C (if q + 1 ≤ j ∧ j ≤ k - q + 1 then (((k - 2 * q).choose (j - q - 1) : ℕ) : ℚ) else 0) * (1 - X) ^ j * (1 + X) ^ (k + 1 - j) =
          (1 - X) * (1 - X ^ 2) ^ q * C ((2 : ℚ) ^ (k - 2 * q)) := by
        have hbij : ∑ j ∈ Finset.range (k + 2),
            C (if q + 1 ≤ j ∧ j ≤ k - q + 1 then (((k - 2 * q).choose (j - q - 1) : ℕ) : ℚ) else 0) * (1 - X) ^ j * (1 + X) ^ (k + 1 - j) =
            ∑ t ∈ Finset.range (k - 2 * q + 1),
              (1 - X) * (1 - X ^ 2) ^ q * ((1 - X) ^ t * (1 + X) ^ (k - 2 * q - t) * (((k - 2 * q).choose t : ℕ) : Polynomial ℚ)) := by
          rw [← Finset.sum_subset (s₁ := Finset.Ico (q + 1) (k - q + 2)) (s₂ := Finset.range (k + 2))]
          · refine Finset.sum_bij (fun j _ => j - q - 1) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
            · intro j₁ h₁ j₂ h₂ h; rw [Finset.mem_Ico] at h₁ h₂; omega
            · intro t ht; rw [Finset.mem_range] at ht; exact ⟨q + 1 + t, by rw [Finset.mem_Ico]; omega, by omega⟩
            · intro j hj; rw [Finset.mem_Ico] at hj
              rw [if_pos ⟨hj.1, by omega⟩, show C (((k - 2 * q).choose (j - q - 1) : ℕ) : ℚ) = (((k - 2 * q).choose (j - q - 1) : ℕ) : Polynomial ℚ) by simp]
              rw [show (1 - X ^ 2 : Polynomial ℚ) = (1 - X) * (1 + X) by ring, mul_pow]
              have hj_eq : (1 - X : Polynomial ℚ) ^ j = (1 - X) * (1 - X) ^ q * (1 - X) ^ (j - q - 1) := by
                rw [← pow_succ', ← pow_add, show q + 1 + (j - q - 1) = j by omega]
              have hkj_eq : (1 + X : Polynomial ℚ) ^ (k + 1 - j) = (1 + X) ^ q * (1 + X) ^ (k - 2 * q - (j - q - 1)) := by
                rw [← pow_add, show q + (k - 2 * q - (j - q - 1)) = k + 1 - j by omega]
              rw [hj_eq, hkj_eq]; ring
          · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
          · intro j _ hj; rw [Finset.mem_Ico] at hj; rw [if_neg (by omega)]; simp
        rw [hbij, ← Finset.mul_sum, ← add_pow (1 - X) (1 + X) (k - 2 * q)]
        rw [show (1 - X) + (1 + X) = C (2 : ℚ) by simp [map_ofNat]; ring, ← map_pow]
      rw [hsum_split, hS1, hS2]; ring
    apply mul_left_cancel₀ (show (2 * X : Polynomial ℚ) ≠ 0 by
      exact mul_ne_zero (by norm_num) X_ne_zero)
    rw [hLHS_E]
    have hsub : ∑ j ∈ Finset.range (k + 2),
          C (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) * (1 - X) ^ j * (1 + X) ^ (k + 1 - j) =
        ∑ q ∈ Finset.range (m + 1),
          C ((∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (i : ℚ))) * (g q k).eval ((d : ℚ) + 1 - (k : ℚ))) *
            (∑ j ∈ Finset.range (k + 2), C (gd_full q j) * (1 - X) ^ j * (1 + X) ^ (k + 1 - j)) := by
      have : ∀ j ∈ Finset.range (k + 2),
          C (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) * (1 - X) ^ j * (1 + X) ^ (k + 1 - j) =
          ∑ q ∈ Finset.range (m + 1),
            C ((∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (i : ℚ))) * (g q k).eval ((d : ℚ) + 1 - (k : ℚ))) *
              (C (gd_full q j) * (1 - X) ^ j * (1 + X) ^ (k + 1 - j)) := by
        intro j hj; rw [Finset.mem_range] at hj
        rw [hrep_full j (by omega) d, Finset.mul_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro q _; simp only [map_mul]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q _; rw [Finset.mul_sum]
    rw [hsub, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q hq; rw [Finset.mem_range] at hq
    rw [hgd_poly q (by omega)]; simp only [map_mul]; ring
  intro q hq
  choose Qe hQe_deg hQe_ev using fun s : ℕ => e_centered_poly_deg k (2 * s)
  let Q : Polynomial ℚ := C (((2 : ℚ) ^ (k - 2 * q))⁻¹) *
    ∑ s ∈ Finset.range (m + 1), C (((1 - X : Polynomial ℚ) ^ s).coeff q) * Qe s
  have hQ_deg : Q.natDegree ≤ 2 * k - q := by
    apply (natDegree_C_mul_le _ _).trans
    refine natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
    by_cases hsq : s < q
    · have hc0 : ((1 - X : Polynomial ℚ) ^ s).coeff q = 0 :=
        coeff_eq_zero_of_natDegree_lt (by
          calc ((1 - X : Polynomial ℚ) ^ s).natDegree
              ≤ s * (1 - X : Polynomial ℚ).natDegree := natDegree_pow_le
            _ ≤ s * 1 := Nat.mul_le_mul_left s ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
            _ < q := by omega)
      simp [hc0]
    · apply (natDegree_C_mul_le _ _).trans
      have := hQe_deg s; omega
  have hQ_eval : ∀ d : ℕ,
      (∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (i : ℚ))) * (g q k).eval ((d : ℚ) + 1 - (k : ℚ)) = Q.eval (d : ℚ) := by
    intro d
    have hE := hE_eq d
    set E : Polynomial ℚ := ∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
      ∏ i ∈ I, (C (d : ℚ) + C (2 * (i.val : ℚ) - (d : ℚ)) * X)
    let evEven : Polynomial ℚ → Polynomial ℚ := fun p =>
      ∑ s ∈ Finset.range (m + 1), C (p.coeff (2 * s)) * X ^ s
    have hL_ev : evEven (∑ r ∈ Finset.range (m + 1),
          C ((2 : ℚ) ^ (k - 2 * r) * (∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (i : ℚ))) *
            (g r k).eval ((d : ℚ) + 1 - (k : ℚ))) * (1 - X ^ 2) ^ r) =
        ∑ r ∈ Finset.range (m + 1),
          C ((2 : ℚ) ^ (k - 2 * r) * (∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (i : ℚ))) *
            (g r k).eval ((d : ℚ) + 1 - (k : ℚ))) * (1 - X) ^ r := by
      ext s
      simp only [evEven, finsetSum_coeff, coeff_C_mul_X_pow]
      by_cases hsm : s ≤ m
      · rw [Finset.sum_eq_single s]
        · simp only [↓reduceIte]
          apply Finset.sum_congr rfl; intro r _
          rw [coeff_C_mul, coeff_C_mul]; congr 1
          have hc_sq : ∀ p : Polynomial ℚ, (p.comp (X ^ 2)).coeff (2 * s) = p.coeff s := by
            intro p; induction p using Polynomial.induction_on' with
            | add p₁ p₂ ih₁ ih₂ => simp [add_comp, ih₁, ih₂]
            | monomial a c =>
              rw [monomial_comp, ← pow_mul, coeff_C_mul, coeff_X_pow, coeff_monomial]
              by_cases h : a = s
              · subst h; simp
              · rw [if_neg (by omega), if_neg h, mul_zero]
          have := hc_sq ((1 - X : Polynomial ℚ) ^ r)
          simpa [sub_comp, pow_comp] using this
        · intro t _ ht; rw [if_neg ht.symm]
        · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
      · rw [Finset.sum_eq_zero fun t ht => by rw [if_neg (by rw [Finset.mem_range] at ht; omega)]]
        symm; apply Finset.sum_eq_zero; intro r hr; rw [Finset.mem_range] at hr
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by
          calc ((1 - X : Polynomial ℚ) ^ r).natDegree
              ≤ r * (1 - X : Polynomial ℚ).natDegree := natDegree_pow_le
            _ ≤ r * 1 := Nat.mul_le_mul_left r ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
            _ < s := by omega), mul_zero]
    have hcomp_eq : (∑ r ∈ Finset.range (m + 1),
          C ((2 : ℚ) ^ (k - 2 * r) * (∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (i : ℚ))) *
            (g r k).eval ((d : ℚ) + 1 - (k : ℚ))) * (1 - X) ^ r).comp (1 - X) =
        (evEven E).comp (1 - X) := by
      rw [← hL_ev, hE]
    have hLHS_c : ((∑ r ∈ Finset.range (m + 1),
          C ((2 : ℚ) ^ (k - 2 * r) * (∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (i : ℚ))) *
            (g r k).eval ((d : ℚ) + 1 - (k : ℚ))) * (1 - X) ^ r).comp (1 - X)).coeff q =
        (2 : ℚ) ^ (k - 2 * q) * (∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (i : ℚ))) *
          (g q k).eval ((d : ℚ) + 1 - (k : ℚ)) := by
      rw [sum_comp]
      simp only [mul_comp, C_comp, pow_comp, sub_comp, one_comp, X_comp,
        show (1 : Polynomial ℚ) - (1 - X) = X by ring, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hr; rw [if_neg hr.symm]
      · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
    have hRHS_c : ((evEven E).comp (1 - X)).coeff q =
        ∑ s ∈ Finset.range (m + 1), ((1 - X : Polynomial ℚ) ^ s).coeff q * (Qe s).eval (d : ℚ) := by
      dsimp only [evEven]; rw [sum_comp, finsetSum_coeff]
      apply Finset.sum_congr rfl; intro s _
      rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, hQe_ev s, mul_comm]
    have hcomp_coeff := congrArg (fun p : Polynomial ℚ => p.coeff q) hcomp_eq
    rw [hLHS_c, hRHS_c] at hcomp_coeff
    have h2ne : (2 : ℚ) ^ (k - 2 * q) ≠ 0 := by positivity
    simp only [Q, eval_mul, eval_C, eval_finsetSum, ← hcomp_coeff, ← mul_assoc]
    rw [inv_mul_cancel₀ h2ne, one_mul]
  let F : Polynomial ℚ := (∏ i ∈ Finset.range k, (X + C ((k : ℚ) - (i : ℚ)))) * g q k
  have hFQ : F = Q.comp (X + C ((k : ℚ) - 1)) := by
    have hinf : (Set.range (fun d : ℕ => (d : ℚ) + 1 - (k : ℚ))).Infinite :=
      Set.infinite_range_of_injective fun a b h => by
        have : (a : ℚ) = (b : ℚ) := by linarith
        exact_mod_cast this
    by_contra hne
    have hroot : ∀ d : ℕ, (F - Q.comp (X + C ((k : ℚ) - 1))).IsRoot ((d : ℚ) + 1 - (k : ℚ)) := by
      intro d; simp only [IsRoot.def, eval_sub, F, eval_mul, eval_prod, eval_add, eval_X, eval_C, eval_comp]
      rw [show (d : ℚ) + 1 - (k : ℚ) + ((k : ℚ) - 1) = (d : ℚ) by ring]
      rw [show ∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (k : ℚ) + ((k : ℚ) - (i : ℚ))) =
          ∏ i ∈ Finset.range k, ((d : ℚ) + 1 - (i : ℚ)) from Finset.prod_congr rfl fun _ _ => by ring]
      rw [hQ_eval d, sub_self]
    exact hne (sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun x hx => by
      obtain ⟨d, rfl⟩ := hx; exact hroot d)))
  have hPmon : (∏ i ∈ Finset.range k, (X + C ((k : ℚ) - (i : ℚ)))).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _
  have hPdeg : (∏ i ∈ Finset.range k, (X + C ((k : ℚ) - (i : ℚ)))).natDegree = k := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]
    simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  by_cases hg0 : g q k = 0
  · simp [hg0]
  · have hFdeg : F.natDegree = k + (g q k).natDegree := by
      rw [natDegree_mul hPmon.ne_zero hg0, hPdeg]
    have hQcomp_deg : (Q.comp (X + C ((k : ℚ) - 1))).natDegree ≤ 2 * k - q := by
      calc _ ≤ Q.natDegree * (X + C ((k : ℚ) - 1)).natDegree := natDegree_comp_le
        _ ≤ (2 * k - q) * 1 := Nat.mul_le_mul hQ_deg (natDegree_X_add_C _).le
        _ = 2 * k - q := mul_one _
    rw [hFQ] at hFdeg; omega


private lemma g01_formulas (φ' : ℕ → ℚ) (hφ0 : φ' 0 = 0)
    (hφ_rec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ' n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ' j / ((n - j + 1 : ℕ) : ℚ))
    (g : ℕ → ℕ → Polynomial ℚ) (hg00 : g 0 0 = 1)
    (hg0_rec : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (g 0 (n + 1)) =
      (X + 1) * g 0 (n + 1) + (X + C ((n : ℚ) + 1)) * taylor 1 (g 0 n))
    (hg_low : ∀ n q : ℕ, 2 * (q + 1) ≤ n + 1 →
      C (2 * ((n : ℚ) + 1 - 2 * (q : ℚ))) * g q (n + 1) + C ((q : ℚ) + 1) * g (q + 1) (n + 1) =
        (X + C (n : ℚ)) * taylor 1 (g q n))
    (pφ : ℕ → ℕ → ℚ)
    (hpφ0 : ∀ n : ℕ, pφ 0 n = if n = 0 then 1 else 0)
    (hpφ_succ : ∀ s n : ℕ, pφ (s + 1) n = ∑ j ∈ Finset.range (n + 1), pφ s j * φ' (n - j))
    (hpφ_zero : ∀ s n : ℕ, n < s → pφ s n = 0) :
    let q : ℕ → ℚ := fun n => 1 / ((n + 1 : ℕ) : ℚ)
    let q₁ : ℕ → ℚ := fun n => if 2 ≤ n then ((n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) + 1)) else 0
    let b : ℕ → ℕ → ℚ := fun s n => ∑ j ∈ Finset.range (n + 1), q₁ j * pφ s (n - j)
    (∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (if j = 0 then (1 : ℚ) else (j : ℚ) * φ' j) * q (n - j) = 1) ∧
    (∀ s n : ℕ, (n : ℚ) * pφ s n = (s : ℚ) * ∑ j ∈ Finset.range (n + 1), ((j : ℚ) * φ' j) * pφ (s - 1) (n - j)) ∧
    (∀ (S : ℕ → ℚ) (n : ℕ),
      taylor 1 (∑ s ∈ Finset.range (n + 1), C ((∑ j ∈ Finset.range (n + 1), S j * pφ s (n - j)) / (s.factorial : ℚ)) * X ^ s) =
      ∑ s ∈ Finset.range (n + 1),
        C ((∑ j ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (j + 1), S i * q (j - i)) * pφ s (n - j)) / (s.factorial : ℚ)) * X ^ s) ∧
    (∀ n : ℕ, g 0 n = ∑ s ∈ Finset.range (n + 1), C (pφ s n / (s.factorial : ℚ)) * X ^ s) ∧
    (∀ n : ℕ, 2 ≤ n →
      g 1 n = (X + C ((n : ℚ) + 1)) * ∑ s ∈ Finset.range (n + 1), C (b s n / (s.factorial : ℚ)) * X ^ s) := by
  intro q q₁ b
  let H : ℕ → ℚ := fun n => ∑ j ∈ Finset.range n, (1 / ((j + 1 : ℕ) : ℚ))
  let f₂ : ℕ → ℚ := fun n => if 2 ≤ n then
    (((n : ℚ) + 1) * H n - 3 * (n : ℚ) + 2 - 1 / (n : ℚ)) / ((n : ℚ) * ((n : ℚ) + 1)) else 0
  let c_q : ℕ → ℕ → ℚ := fun s n =>
    ∑ i ∈ Finset.range (n + 1), q₁ i * ∑ j ∈ Finset.range (n - i + 1), q₁ j * pφ s (n - i - j)
  have hφ_conv_q : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (if j = 0 then (1 : ℚ) else (j : ℚ) * φ' j) * q (n - j) = 1 := by
    intro n; cases n with
    | zero => simp [q]
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self, q, zero_add, Nat.cast_one, div_one, Nat.sub_zero, one_mul]
      have hrec := hφ_rec (m + 1) (by omega)
      have hmid : ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℚ) * φ' (i + 1) * (1 / ((m + 1 - (i + 1) + 1 : ℕ) : ℚ)) =
          ∑ j ∈ Finset.Ico 1 (m + 1), (j : ℚ) * φ' j / ((m + 1 - j + 1 : ℕ) : ℚ) := by
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
        · intro i₁ _ i₂ _ h; omega
        · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - 1, by rw [Finset.mem_range]; omega, by omega⟩
        · intro i _; ring
      rw [hmid]; have hpos : ((m + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      push_cast at hrec ⊢; field_simp at hrec ⊢; linarith
  have hpφ_deriv : ∀ s n : ℕ,
      (n : ℚ) * pφ s n = (s : ℚ) * ∑ j ∈ Finset.range (n + 1), ((j : ℚ) * φ' j) * pφ (s - 1) (n - j) := by
    intro s; induction s with
    | zero =>
      intro n; cases n <;> simp [hpφ0]
    | succ s ih =>
      intro n
      have hcd := conv_deriv (pφ s) φ' n
      have h1 : ∑ i ∈ Finset.range (n + 1), pφ s i * (((n - i : ℕ) : ℚ) * φ' (n - i)) =
          ∑ j ∈ Finset.range (n + 1), ((j : ℚ) * φ' j) * pφ s (n - j) := by
        refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro i₁ h₁ i₂ h₂ h; rw [Finset.mem_range] at h₁ h₂; omega
        · intro j hj; rw [Finset.mem_range] at hj; exact ⟨n - j, by rw [Finset.mem_range]; omega, by omega⟩
        · intro i hi; rw [Finset.mem_range] at hi; rw [show n - (n - i) = i by omega, mul_comm]
      have h2 : ∑ i ∈ Finset.range (n + 1), ((i : ℚ) * pφ s i) * φ' (n - i) =
          (s : ℚ) * ∑ j ∈ Finset.range (n + 1), ((j : ℚ) * φ' j) * pφ s (n - j) := by
        cases s with
        | zero =>
          simp only [Nat.cast_zero, zero_mul]
          apply Finset.sum_eq_zero; intro i _; cases i <;> simp [hpφ0]
        | succ s =>
          simp only [ih, Nat.add_sub_cancel, mul_assoc]
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [← mul_assoc]
          rw [conv_assoc (fun j => (j : ℚ) * φ' j) (pφ s) φ' n]
          apply Finset.sum_congr rfl; intro i _; rw [hpφ_succ]
      rw [hpφ_succ]
      rw [hcd, h1, h2, Nat.add_sub_cancel]; push_cast; ring
  have hexp_φ : ∀ n : ℕ, ∑ s ∈ Finset.range (n + 1), pφ s n / (s.factorial : ℚ) = q n := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp [hpφ0, q]
      | succ m =>
        apply mul_left_cancel₀ (show ((m + 1 : ℕ) : ℚ) ≠ 0 by positivity)
        rw [Finset.mul_sum]
        have hlhs : ∑ s ∈ Finset.range (m + 2), ((m + 1 : ℕ) : ℚ) * (pφ s (m + 1) / (s.factorial : ℚ)) =
            ∑ j ∈ Finset.range (m + 2), ((j : ℚ) * φ' j) * ∑ s ∈ Finset.range (m + 1), pφ s (m + 1 - j) / (s.factorial : ℚ) := by
          have hstep : ∀ s ∈ Finset.range (m + 2),
              ((m + 1 : ℕ) : ℚ) * (pφ s (m + 1) / (s.factorial : ℚ)) =
                if s = 0 then 0 else
                  (∑ j ∈ Finset.range (m + 2), ((j : ℚ) * φ' j) * (pφ (s - 1) (m + 1 - j) / ((s - 1).factorial : ℚ))) := by
            intro s _; cases s with
            | zero => simp [hpφ0]
            | succ s =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ]
              rw [mul_div_assoc', hpφ_deriv (s + 1) (m + 1), Nat.add_sub_cancel]
              rw [show (∑ j ∈ Finset.range (m + 2), ((j : ℚ) * φ' j) * (pφ s (m + 1 - j) / (s.factorial : ℚ))) =
                  (∑ j ∈ Finset.range (m + 2), ((j : ℚ) * φ' j) * pφ s (m + 1 - j)) / (s.factorial : ℚ) by
                    rw [Finset.sum_div]; congr 1; funext j; ring]
              push_cast; field_simp
          rw [Finset.sum_congr rfl hstep, Finset.sum_range_succ']
          simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
        rw [hlhs]
        have hsub : ∑ j ∈ Finset.range (m + 2), ((j : ℚ) * φ' j) * ∑ s ∈ Finset.range (m + 1), pφ s (m + 1 - j) / (s.factorial : ℚ) =
            ∑ j ∈ Finset.range (m + 2), ((j : ℚ) * φ' j) * q (m + 1 - j) := by
          apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj
          cases j with
          | zero => simp
          | succ j =>
            congr 1
            rw [show ∑ s ∈ Finset.range (m + 1), pφ s (m + 1 - (j + 1)) / (s.factorial : ℚ) =
                ∑ s ∈ Finset.range (m + 1 - (j + 1) + 1), pφ s (m + 1 - (j + 1)) / (s.factorial : ℚ) by
              refine (Finset.sum_subset (Finset.range_mono (by omega)) fun s hs hs' => ?_).symm
              rw [Finset.mem_range] at hs hs'
              rw [hpφ_zero s (m + 1 - (j + 1)) (by omega), zero_div]
            ]
            exact ih (m + 1 - (j + 1)) (by omega)
        rw [hsub]
        have hrec := hφ_conv_q (m + 1)
        rw [Finset.sum_range_succ'] at hrec
        simp only [↓reduceIte, one_mul, Nat.sub_zero, Nat.succ_ne_zero] at hrec
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero]
        dsimp only [q] at hrec ⊢; push_cast at hrec ⊢
        have : ((m : ℚ) + 2) ≠ 0 := by positivity
        field_simp at hrec ⊢; linarith
  -- Helper: taylor 1 of exp_poly S n := ∑ s, C (conv S (pφ s) n / s!) * X^s = conv (conv S q) (pφ s) n / s!
  have htaylor_exp : ∀ (S : ℕ → ℚ) (n : ℕ),
      taylor 1 (∑ s ∈ Finset.range (n + 1), C ((∑ j ∈ Finset.range (n + 1), S j * pφ s (n - j)) / (s.factorial : ℚ)) * X ^ s) =
      ∑ s ∈ Finset.range (n + 1),
        C ((∑ j ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (j + 1), S i * q (j - i)) * pφ s (n - j)) / (s.factorial : ℚ)) * X ^ s := by
    intro S n
    ext s
    rw [taylor_coeff, map_sum, Polynomial.eval_finsetSum]
    have hL : (∑ i ∈ Finset.range (n + 1),
          ((hasseDeriv s) (C ((∑ j ∈ Finset.range (n + 1), S j * pφ i (n - j)) / (i.factorial : ℚ)) * X ^ i)).eval 1) =
        ∑ i ∈ Finset.range (n + 1),
          (∑ j ∈ Finset.range (n + 1), S j * pφ i (n - j)) / (i.factorial : ℚ) * (i.choose s : ℚ) := by
      apply Finset.sum_congr rfl; intro i _
      rw [C_mul_X_pow_eq_monomial, hasseDeriv_monomial, eval_monomial, one_pow, mul_one]; ring
    rw [hL]
    rw [finsetSum_coeff]
    by_cases hsn : s ≤ n
    · have hR_single : (∑ r ∈ Finset.range (n + 1),
          (C ((∑ j ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (j + 1), S i * q (j - i)) * pφ r (n - j)) / (r.factorial : ℚ)) * X ^ r).coeff s) =
          (∑ j ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (j + 1), S i * q (j - i)) * pφ s (n - j)) / (s.factorial : ℚ) := by
        rw [Finset.sum_eq_single s]
        · simp [coeff_C_mul_X_pow]
        · intro r _ hr; simp [coeff_C_mul_X_pow, hr.symm]
        · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
      rw [hR_single]
      -- Show ∑_{i=s}^n (S * pφ i)_n * C(i,s) / i! = (S * q * pφ s)_n / s!
      have hconv_pφ : ∀ a b m : ℕ,
          ∑ j ∈ Finset.range (m + 1), pφ a j * pφ b (m - j) = pφ (a + b) m := by
        intro a b; induction b with
        | zero =>
          intro m; simp only [add_zero]
          rw [Finset.sum_eq_single m]
          · simp [hpφ0]
          · intro j hj hne; rw [Finset.mem_range] at hj; simp [hpφ0, show m - j ≠ 0 by omega]
          · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
        | succ b ih =>
          intro m; rw [← Nat.add_assoc]
          simp_rw [hpφ_succ]
          rw [← conv_assoc (pφ a) (pφ b) φ' m]
          apply Finset.sum_congr rfl; intro k _; rw [ih k]
      have hRHS : (∑ j ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (j + 1), S i * q (j - i)) * pφ s (n - j)) / (s.factorial : ℚ) =
          ∑ i ∈ Finset.range (n + 1), S i * (∑ t ∈ Finset.range (n - i + 1), q t * pφ s (n - i - t)) / (s.factorial : ℚ) := by
        rw [conv_assoc S q (pφ s) n, Finset.sum_div]
      have hLHS : ∑ i ∈ Finset.range (n + 1),
          (∑ j ∈ Finset.range (n + 1), S j * pφ i (n - j)) / (i.factorial : ℚ) * (i.choose s : ℚ) =
          ∑ j ∈ Finset.range (n + 1), S j *
            (∑ t ∈ Finset.range (n - j + 1), pφ (s + t) (n - j) / (t.factorial : ℚ)) / (s.factorial : ℚ) := by
        have hswap : ∑ i ∈ Finset.range (n + 1),
            (∑ j ∈ Finset.range (n + 1), S j * pφ i (n - j)) / (i.factorial : ℚ) * (i.choose s : ℚ) =
            ∑ j ∈ Finset.range (n + 1), S j *
              ∑ i ∈ Finset.Ico s (n + 1), pφ i (n - j) * ((i.choose s : ℚ) / (i.factorial : ℚ)) := by
          simp_rw [Finset.sum_div, Finset.sum_mul]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
          have hterm_eq : ∀ i : ℕ, S j * (pφ i (n - j) * ((i.choose s : ℚ) / (i.factorial : ℚ))) =
              S j * pφ i (n - j) / (i.factorial : ℚ) * (i.choose s : ℚ) := fun i => by ring
          simp_rw [hterm_eq]
          symm
          refine Finset.sum_subset (s₁ := Finset.Ico s (n + 1)) (s₂ := Finset.range (n + 1))
            (f := fun i : ℕ => S j * pφ i (n - j) / (i.factorial : ℚ) * (i.choose s : ℚ))
            (fun i hi => by rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega) fun i hi hi' => ?_
          rw [Finset.mem_range] at hi; rw [Finset.mem_Ico] at hi'
          simp [Nat.choose_eq_zero_of_lt (by omega : i < s)]
        rw [hswap]; apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj
        rw [mul_div_assoc]
        congr 1; rw [Finset.sum_div]
        have hbij : ∑ i ∈ Finset.Ico s (n + 1), pφ i (n - j) * ((i.choose s : ℚ) / (i.factorial : ℚ)) =
            ∑ t ∈ Finset.range (n + 1 - s), pφ (s + t) (n - j) / (t.factorial : ℚ) / (s.factorial : ℚ) := by
          refine Finset.sum_bij (fun i _ => i - s) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
          · intro i₁ h₁ i₂ h₂ h; rw [Finset.mem_Ico] at h₁ h₂; omega
          · intro t ht; rw [Finset.mem_range] at ht; exact ⟨s + t, by rw [Finset.mem_Ico]; omega, by omega⟩
          · intro i hi; rw [Finset.mem_Ico] at hi
            rw [show s + (i - s) = i by omega]
            have hch' : (i.choose s : ℚ) * (s.factorial : ℚ) * ((i - s).factorial : ℚ) = (i.factorial : ℚ) := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show s ≤ i by omega)
            have hs1 : (s.factorial : ℚ) ≠ 0 := by positivity
            have hs2 : ((i - s).factorial : ℚ) ≠ 0 := by positivity
            have hs3 : (i.factorial : ℚ) ≠ 0 := by positivity
            field_simp; linear_combination pφ i (n - j) * hch'
        rw [hbij]
        by_cases hle : n - j ≤ n - s
        · rw [← Finset.sum_subset (Finset.range_mono (by omega : n - j + 1 ≤ n + 1 - s))]
          intro t ht ht'; rw [Finset.mem_range] at ht ht'
          simp [hpφ_zero (s + t) (n - j) (by omega)]
        · rw [Finset.sum_subset (Finset.range_mono (by omega : n + 1 - s ≤ n - j + 1))]
          intro t ht ht'; rw [Finset.mem_range] at ht ht'
          simp [hpφ_zero (s + t) (n - j) (by omega)]
      rw [hLHS, hRHS]
      apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_range] at hi
      congr 2
      calc ∑ t ∈ Finset.range (n - i + 1), pφ (s + t) (n - i) / (t.factorial : ℚ)
          = ∑ t ∈ Finset.range (n - i + 1), (∑ u ∈ Finset.range (n - i + 1), pφ t u * pφ s (n - i - u)) / (t.factorial : ℚ) := by
            apply Finset.sum_congr rfl; intro t _; congr 1
            rw [conv_comm (pφ t) (pφ s) (n - i), hconv_pφ s t (n - i)]
        _ = ∑ u ∈ Finset.range (n - i + 1), (∑ t ∈ Finset.range (n - i + 1), pφ t u / (t.factorial : ℚ)) * pφ s (n - i - u) := by
            simp_rw [Finset.sum_div, Finset.sum_mul]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro t _; ring
        _ = ∑ u ∈ Finset.range (n - i + 1), q u * pφ s (n - i - u) := by
            apply Finset.sum_congr rfl; intro u hu; rw [Finset.mem_range] at hu; congr 1
            rw [← Finset.sum_subset (Finset.range_mono (by omega : u + 1 ≤ n - i + 1))]
            · exact hexp_φ u
            · intro t ht ht'; rw [Finset.mem_range] at ht ht'; simp [hpφ_zero t u (by omega)]
    · have hR0 : (∑ b ∈ Finset.range (n + 1),
            (C ((∑ j ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (j + 1), S i * q (j - i)) * pφ b (n - j)) / (b.factorial : ℚ)) * X ^ b).coeff s) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          rw [coeff_C_mul_X_pow, if_neg (show s ≠ r by rw [Finset.mem_range] at hr; omega)]
      rw [hR0]
      exact Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi; simp [Nat.choose_eq_zero_of_lt (by omega : i < s)]
  -- Prove g 0 n = ∑ s, C (pφ s n / s!) * X^s!
  have hδ_conv : ∀ (F : ℕ → ℚ) (n : ℕ), ∑ j ∈ Finset.range (n + 1), (if j = 0 then (1 : ℚ) else 0) * F (n - j) = F n := by
    intro F n; rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
  have hg0_cf : ∀ n : ℕ, g 0 n = ∑ s ∈ Finset.range (n + 1), C (pφ s n / (s.factorial : ℚ)) * X ^ s := by
    intro n; induction n with
    | zero => simp [hg00, hpφ0]
    | succ n ih =>
      let G0 : ℕ → Polynomial ℚ := fun m => ∑ s ∈ Finset.range (m + 1), C (pφ s m / (s.factorial : ℚ)) * X ^ s
      apply base_unique_step n (g 0 (n + 1)) (G0 (n + 1)) ((X + C ((n : ℚ) + 1)) * taylor 1 (g 0 n))
      · exact hg0_rec n
      · rw [ih]
        have ht_eq : ∀ m : ℕ, taylor 1 (G0 m) =
            ∑ s ∈ Finset.range (m + 1), C ((∑ j ∈ Finset.range (m + 1), q j * pφ s (m - j)) / (s.factorial : ℚ)) * X ^ s := by
          intro m
          have h := htaylor_exp (fun j => if j = 0 then 1 else 0) m
          simp_rw [hδ_conv] at h
          exact h
        rw [ht_eq (n + 1), ht_eq n]
        ext s
        have hcoeff_eq : ∀ (F : ℕ → ℚ) (m t : ℕ),
            (∑ r ∈ Finset.range (m + 1), C (F r / (r.factorial : ℚ)) * X ^ r).coeff t =
              if t ≤ m then F t / (t.factorial : ℚ) else 0 := by
          intro F m t; simp only [finsetSum_coeff, coeff_C_mul_X_pow]
          by_cases htm : t ≤ m
          · rw [if_pos htm, Finset.sum_eq_single t]
            · simp
            · intro r _ hr; rw [if_neg hr.symm]
            · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
          · rw [if_neg htm]; exact Finset.sum_eq_zero fun r hr => by rw [if_neg (by rw [Finset.mem_range] at hr; omega)]
        simp only [add_mul, coeff_add, coeff_X_mul, coeff_C_mul, one_mul, hcoeff_eq]
        cases s with
        | zero =>
          simp only [coeff_X_mul_zero, add_zero, Nat.zero_le, ↓reduceIte, Nat.factorial_zero,
            Nat.cast_one, div_one]
          have h0_eq : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), q j * pφ 0 (m - j)) = q m := by
            intro m; rw [Finset.sum_eq_single m]
            · simp [hpφ0]
            · intro j hj hne; rw [Finset.mem_range] at hj; simp [hpφ0, show m - j ≠ 0 by omega]
            · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
          rw [h0_eq (n + 1), h0_eq n]; simp only [hpφ0, Nat.succ_ne_zero, ↓reduceIte, zero_add]
          dsimp only [G0, q]; rw [hcoeff_eq]
          simp only [Nat.zero_le, ↓reduceIte, Nat.factorial_zero, Nat.cast_one, div_one, hpφ0,
            Nat.succ_ne_zero, zero_mul, mul_zero, add_zero]
          push_cast
          have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
          have h2 : (n : ℚ) + 2 ≠ 0 := by positivity
          field_simp [h1, h2]; ring
        | succ s =>
          simp only [Nat.cast_add, Nat.cast_one, Nat.factorial_succ]
          have hprev_s : ∀ m : ℕ, (if s ≤ m then (∑ j ∈ Finset.range (m + 1), q j * pφ s (m - j)) / (s.factorial : ℚ) else 0) =
              (∑ j ∈ Finset.range (m + 1), q j * pφ s (m - j)) / (s.factorial : ℚ) := by
            intro m; by_cases h : s ≤ m
            · rw [if_pos h]
            · rw [if_neg h]; symm; apply div_eq_zero_iff.mpr; left
              apply Finset.sum_eq_zero; intro j _; simp [hpφ_zero s (m - j) (by omega)]
          have hprev_p : ∀ m : ℕ, (if s ≤ m then pφ s m / (s.factorial : ℚ) else 0) = pφ s m / (s.factorial : ℚ) := by
            intro m; by_cases h : s ≤ m
            · rw [if_pos h]
            · rw [if_neg h]; simp [hpφ_zero s m (by omega)]
          have hcur_s : ∀ m : ℕ, (if s + 1 ≤ m then (∑ j ∈ Finset.range (m + 1), q j * pφ (s + 1) (m - j)) / (((s + 1) * s.factorial : ℕ) : ℚ) else 0) =
              (∑ j ∈ Finset.range (m + 1), q j * pφ (s + 1) (m - j)) / (((s + 1) * s.factorial : ℕ) : ℚ) := by
            intro m; by_cases h : s + 1 ≤ m
            · rw [if_pos h]
            · rw [if_neg h]; symm; apply div_eq_zero_iff.mpr; left
              apply Finset.sum_eq_zero; intro j _; simp [hpφ_zero (s + 1) (m - j) (by omega)]
          have hcur_p : ∀ m : ℕ, (if s + 1 ≤ m then pφ (s + 1) m / (((s + 1) * s.factorial : ℕ) : ℚ) else 0) =
              pφ (s + 1) m / (((s + 1) * s.factorial : ℕ) : ℚ) := by
            intro m; by_cases h : s + 1 ≤ m
            · rw [if_pos h]
            · rw [if_neg h]; simp [hpφ_zero (s + 1) m (by omega)]
          have hkey : ((n : ℚ) + 2) * (∑ j ∈ Finset.range (n + 2), q j * pφ (s + 1) (n + 1 - j)) +
              ((s : ℚ) + 1) * (∑ j ∈ Finset.range (n + 2), q j * pφ s (n + 1 - j)) =
              pφ (s + 1) (n + 1) + ((s : ℚ) + 1) * pφ s (n + 1) +
              ((n : ℚ) + 1) * (∑ j ∈ Finset.range (n + 1), q j * pφ (s + 1) (n - j)) +
              ((s : ℚ) + 1) * (∑ j ∈ Finset.range (n + 1), q j * pφ s (n - j)) := by
            -- Direct check via hsplit:
            have hsp : ∀ a r : ℕ, ((a + 1 : ℕ) : ℚ) * ∑ j ∈ Finset.range (a + 1), q j * pφ r (a - j) =
                (∑ j ∈ Finset.range (a + 1), pφ r j) +
                ∑ j ∈ Finset.range (a + 1), q j * (((a - j : ℕ) : ℚ) * pφ r (a - j)) := by
              intro a r; rw [Finset.mul_sum]
              have hrev : ∑ j ∈ Finset.range (a + 1), pφ r (a - j) = ∑ j ∈ Finset.range (a + 1), pφ r j := by
                refine Finset.sum_bij (fun j _ => a - j) ?_ ?_ ?_ ?_
                · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
                · intro j₁ h₁ j₂ h₂ h; rw [Finset.mem_range] at h₁ h₂; omega
                · intro j hj; rw [Finset.mem_range] at hj; exact ⟨a - j, by rw [Finset.mem_range]; omega, by omega⟩
                · intro j hj; rw [Finset.mem_range] at hj
              rw [← hrev, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj
              have hsum : (j + 1 : ℚ) + ((a - j : ℕ) : ℚ) = ((a + 1 : ℕ) : ℚ) := by
                exact_mod_cast (show j + 1 + (a - j) = a + 1 by omega)
              have hq1 : (j + 1 : ℚ) * q j = 1 := by dsimp only [q]; push_cast; field_simp
              linear_combination q j * pφ r (a - j) * hsum.symm + pφ r (a - j) * hq1
            have h1' := hsp (n + 1) (s + 1); have h2' := hsp n (s + 1)
            have hsum_d : ∑ j ∈ Finset.range (n + 2), pφ (s + 1) j - ∑ j ∈ Finset.range (n + 1), pφ (s + 1) j = pφ (s + 1) (n + 1) := by
              rw [Finset.sum_range_succ]; ring
            have hshift : ∀ (F G : ℕ → ℚ) (m : ℕ),
                ∑ j ∈ Finset.range (m + 1), (if 1 ≤ j then F (j - 1) else 0) * G (m - j) =
                  if 1 ≤ m then ∑ j ∈ Finset.range m, F j * G (m - 1 - j) else 0 := by
              intro F G m; cases m with
              | zero => simp
              | succ a =>
                rw [if_pos (by omega : 1 ≤ a + 1), Nat.add_sub_cancel, Finset.sum_range_succ']
                simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero,
                  Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub,
                  Nat.sub_zero]
            have hqw : ∀ F : ℕ → ℚ,
                (∑ j ∈ Finset.range (n + 2), q j * F (n + 1 - j)) -
                  (∑ j ∈ Finset.range (n + 1), q j * F (n - j)) =
                ∑ j ∈ Finset.range (n + 2), (q j - (if 1 ≤ j then q (j - 1) else 0)) * F (n + 1 - j) := by
              intro F; simp_rw [sub_mul, Finset.sum_sub_distrib]; congr 1
              rw [hshift q F (n + 1), if_pos (by omega : 1 ≤ n + 1)]; simp only [Nat.add_sub_cancel]
            have hinv : ∀ i : ℕ, ∑ j ∈ Finset.range (i + 1),
                (q j - (if 1 ≤ j then q (j - 1) else 0)) *
                  (if i - j = 0 then (1 : ℚ) else ((i - j : ℕ) : ℚ) * φ' (i - j)) =
                if i = 0 then 1 else 0 := by
              intro i; cases i with
              | zero => simp [q]
              | succ i =>
                rw [if_neg (by omega : i + 1 ≠ 0)]
                simp_rw [sub_mul, Finset.sum_sub_distrib]
                have ha1 := hφ_conv_q (i + 1); have ha2 := hφ_conv_q i
                rw [conv_comm _ q (i + 1)] at ha1; rw [conv_comm _ q i] at ha2
                rw [hshift q (fun t => if t = 0 then (1 : ℚ) else (t : ℚ) * φ' t) (i + 1),
                  if_pos (by omega : 1 ≤ i + 1)]
                simp only [Nat.add_sub_cancel]
                linarith only [ha1, ha2]
            have hsd := hqw (fun i => (i : ℚ) * pφ (s + 1) i)
            have hconv_id : ∑ j ∈ Finset.range (n + 2), (q j - (if 1 ≤ j then q (j - 1) else 0)) * (((n + 1 - j : ℕ) : ℚ) * pφ (s + 1) (n + 1 - j)) =
                ((s : ℚ) + 1) * ∑ j ∈ Finset.range (n + 2), (q j - (if 1 ≤ j then q (j - 1) else 0)) *
                  ∑ u ∈ Finset.range (n + 1 - j + 1), ((u : ℚ) * φ' u) * pφ s (n + 1 - j - u) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
              have := hpφ_deriv (s + 1) (n + 1 - j); simp only [Nat.add_sub_cancel] at this; push_cast at this; rw [this]; ring
            rw [hconv_id, ← conv_assoc (fun j => q j - if 1 ≤ j then q (j - 1) else 0) (fun u => (u : ℚ) * φ' u) (pφ s) (n + 1)] at hsd
            have hinner : ∀ i ∈ Finset.range (n + 2),
                ∑ j ∈ Finset.range (i + 1), (q j - (if 1 ≤ j then q (j - 1) else 0)) * (((i - j : ℕ) : ℚ) * φ' (i - j)) =
                  (if i = 0 then (1 : ℚ) else 0) - (q i - (if 1 ≤ i then q (i - 1) else 0)) := by
              intro i _; have hi := hinv i
              have hd : ∑ j ∈ Finset.range (i + 1), (q j - (if 1 ≤ j then q (j - 1) else 0)) *
                  (if i - j = 0 then (1 : ℚ) else ((i - j : ℕ) : ℚ) * φ' (i - j)) =
                  (q i - (if 1 ≤ i then q (i - 1) else 0)) +
                  ∑ j ∈ Finset.range (i + 1), (q j - (if 1 ≤ j then q (j - 1) else 0)) * (((i - j : ℕ) : ℚ) * φ' (i - j)) := by
                rw [Finset.sum_range_succ, Finset.sum_range_succ]
                simp only [Nat.sub_self, ↓reduceIte, mul_one, Nat.cast_zero, zero_mul, add_zero]
                rw [show ∑ j ∈ Finset.range i, (q j - (if 1 ≤ j then q (j - 1) else 0)) *
                    (if i - j = 0 then (1 : ℚ) else ((i - j : ℕ) : ℚ) * φ' (i - j)) =
                    ∑ j ∈ Finset.range i, (q j - (if 1 ≤ j then q (j - 1) else 0)) * (((i - j : ℕ) : ℚ) * φ' (i - j)) from
                  Finset.sum_congr rfl fun j hj => by rw [Finset.mem_range] at hj; rw [if_neg (by omega : ¬ i - j = 0)]]
                ring
              linarith
            rw [show ∑ i ∈ Finset.range (n + 2), (∑ j ∈ Finset.range (i + 1), (q j - (if 1 ≤ j then q (j - 1) else 0)) *
                (((i - j : ℕ) : ℚ) * φ' (i - j))) * pφ s (n + 1 - i) =
                ∑ i ∈ Finset.range (n + 2), ((if i = 0 then (1 : ℚ) else 0) - (q i - (if 1 ≤ i then q (i - 1) else 0))) * pφ s (n + 1 - i) from
              Finset.sum_congr rfl fun i hi => by rw [hinner i hi]] at hsd
            simp_rw [sub_mul, Finset.sum_sub_distrib, hδ_conv] at hsd
            have hqs := hqw (pφ s)
            simp_rw [sub_mul, Finset.sum_sub_distrib] at hqs
            push_cast at h1' h2' hsd hqs ⊢
            rw [show n + 1 + 1 = n + 2 by omega, show (n : ℚ) + 1 + 1 = (n : ℚ) + 2 by ring] at h1'
            linear_combination h1' - h2' + hsum_d + hsd + ((s : ℚ) + 1) * hqs
          dsimp only [G0]
          simp only [coeff_X_mul, hcoeff_eq, Nat.factorial_succ]
          rw [hprev_s (n + 1), hprev_s n, hprev_p (n + 1), hcur_s (n + 1), hcur_s n, hcur_p (n + 1)]
          push_cast; field_simp; linarith
  -- Prove g 1 n = (X + C (n + 1)) * ∑ s, C (b s n / s!) * X^s (for n ≥ 2)!
  have hg1_cf : ∀ n : ℕ, 2 ≤ n →
      g 1 n = (X + C ((n : ℚ) + 1)) * ∑ s ∈ Finset.range (n + 1), C (b s n / (s.factorial : ℚ)) * X ^ s := by
    intro n hn
    have hlow0 := hg_low (n - 1) 0 (by omega)
    simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add, map_one, one_mul] at hlow0
    rw [show n - 1 + 1 = n by omega] at hlow0
    have hbase0 := hg0_rec (n - 1)
    rw [show n - 1 + 1 = n by omega] at hbase0
    have hsub_eq : g 1 n = (X + C ((n : ℚ) + 1)) *
        (2 * taylor 1 (g 0 n) - taylor 1 (g 0 (n - 1)) - 2 * g 0 n) := by
      have hcast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ n)
      rw [hcast] at hlow0 hbase0
      simp only [map_add, map_sub, map_mul, map_ofNat, map_one] at hlow0 hbase0 ⊢
      linear_combination hlow0 - 2 * hbase0
    rw [hsub_eq]; congr 1
    have ht_eq : ∀ m : ℕ, taylor 1 (g 0 m) =
        ∑ s ∈ Finset.range (m + 1), C ((∑ j ∈ Finset.range (m + 1), q j * pφ s (m - j)) / (s.factorial : ℚ)) * X ^ s := by
      intro m; rw [hg0_cf m]
      have h := htaylor_exp (fun j => if j = 0 then 1 else 0) m
      simp_rw [hδ_conv] at h; exact h
    rw [ht_eq n, ht_eq (n - 1), hg0_cf n]
    ext s
    rw [show (2 : Polynomial ℚ) * (∑ s ∈ Finset.range (n + 1), C ((∑ j ∈ Finset.range (n + 1), q j * pφ s (n - j)) / (s.factorial : ℚ)) * X ^ s) =
        C (2 : ℚ) * (∑ s ∈ Finset.range (n + 1), C ((∑ j ∈ Finset.range (n + 1), q j * pφ s (n - j)) / (s.factorial : ℚ)) * X ^ s) by rw [map_ofNat],
      show (2 : Polynomial ℚ) * (∑ s ∈ Finset.range (n + 1), C (pφ s n / (s.factorial : ℚ)) * X ^ s) =
        C (2 : ℚ) * (∑ s ∈ Finset.range (n + 1), C (pφ s n / (s.factorial : ℚ)) * X ^ s) by rw [map_ofNat]]
    simp only [coeff_sub, coeff_C_mul]
    have hce : ∀ (F : ℕ → ℚ) (m : ℕ),
        (∑ r ∈ Finset.range (m + 1), C (F r / (r.factorial : ℚ)) * X ^ r).coeff s =
          if s ≤ m then F s / (s.factorial : ℚ) else 0 := by
      intro F m; simp only [finsetSum_coeff, coeff_C_mul_X_pow]
      by_cases hsm : s ≤ m
      · rw [if_pos hsm, Finset.sum_eq_single s]
        · simp
        · intro r _ hr; rw [if_neg hr.symm]
        · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
      · rw [if_neg hsm]; exact Finset.sum_eq_zero fun r hr => by rw [if_neg (by rw [Finset.mem_range] at hr; omega)]
    rw [hce, hce, hce, hce]
    have hq1_id : ∀ j : ℕ, q₁ j = 2 * q j - (if 1 ≤ j then q (j - 1) else 0) - (if j = 0 then 2 else 0) := by
      intro j; rcases j with _ | _ | j
      · simp [q₁, q]
      · norm_num [q₁, q]
      · dsimp only [q₁, q]; rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
        simp only [Nat.add_sub_cancel]; push_cast
        have : (j : ℚ) + 2 ≠ 0 := by positivity
        have : (j : ℚ) + 3 ≠ 0 := by positivity
        field_simp; ring
    by_cases hsn : s ≤ n
    · simp only [hsn, ↓reduceIte]
      have htm1 : (if s ≤ n - 1 then (∑ j ∈ Finset.range (n - 1 + 1), q j * pφ s (n - 1 - j)) / (s.factorial : ℚ) else 0) =
          (∑ j ∈ Finset.range n, q j * pφ s (n - 1 - j)) / (s.factorial : ℚ) := by
        rw [show n - 1 + 1 = n by omega]
        by_cases h : s ≤ n - 1
        · rw [if_pos h]
        · rw [if_neg h]; symm; apply div_eq_zero_iff.mpr; left
          apply Finset.sum_eq_zero; intro j _; simp [hpφ_zero s (n - 1 - j) (by omega)]
      rw [htm1]
      have hb_eq : b s n = 2 * (∑ j ∈ Finset.range (n + 1), q j * pφ s (n - j)) -
          (∑ j ∈ Finset.range n, q j * pφ s (n - 1 - j)) - 2 * pφ s n := by
        dsimp only [b]; simp_rw [hq1_id, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        have hsh : ∑ j ∈ Finset.range (n + 1), (if 1 ≤ j then q (j - 1) else 0) * pφ s (n - j) =
            ∑ j ∈ Finset.range n, q j * pφ s (n - 1 - j) := by
          cases n with
          | zero => omega
          | succ a =>
            rw [Finset.sum_range_succ']
            simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero,
              Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub,
              Nat.sub_zero]
        have hdl : ∑ j ∈ Finset.range (n + 1), (if j = 0 then (2 : ℚ) else 0) * pφ s (n - j) = 2 * pφ s n := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
        rw [hsh, hdl]
      rw [hb_eq]; ring
    · simp only [hsn, show ¬ s ≤ n - 1 by omega, ↓reduceIte]; ring
  exact ⟨hφ_conv_q, hpφ_deriv, htaylor_exp, hg0_cf, hg1_cf⟩

private lemma g2_formula (φ' : ℕ → ℚ)
    (g : ℕ → ℕ → Polynomial ℚ)
    (hg_low : ∀ n q : ℕ, 2 * (q + 1) ≤ n + 1 →
      C (2 * ((n : ℚ) + 1 - 2 * (q : ℚ))) * g q (n + 1) + C ((q : ℚ) + 1) * g (q + 1) (n + 1) =
        (X + C (n : ℚ)) * taylor 1 (g q n))
    (pφ : ℕ → ℕ → ℚ)
    (hpφ_zero : ∀ s n : ℕ, n < s → pφ s n = 0)
    (hφ_conv_q : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1),
      (if j = 0 then (1 : ℚ) else (j : ℚ) * φ' j) * (1 / ((n - j + 1 : ℕ) : ℚ)) = 1)
    (hpφ_deriv : ∀ s n : ℕ, (n : ℚ) * pφ s n =
      (s : ℚ) * ∑ j ∈ Finset.range (n + 1), ((j : ℚ) * φ' j) * pφ (s - 1) (n - j))
    (htaylor_exp : ∀ (S : ℕ → ℚ) (n : ℕ),
      taylor 1 (∑ s ∈ Finset.range (n + 1), C ((∑ j ∈ Finset.range (n + 1), S j * pφ s (n - j)) / (s.factorial : ℚ)) * X ^ s) =
      ∑ s ∈ Finset.range (n + 1),
        C ((∑ j ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (j + 1), S i * (1 / ((j - i + 1 : ℕ) : ℚ))) * pφ s (n - j)) / (s.factorial : ℚ)) * X ^ s)
    (hg1_cf : ∀ n : ℕ, 2 ≤ n →
      let q₁ : ℕ → ℚ := fun m => if 2 ≤ m then ((m : ℚ) - 1) / ((m : ℚ) * ((m : ℚ) + 1)) else 0
      g 1 n = (X + C ((n : ℚ) + 1)) * ∑ s ∈ Finset.range (n + 1), C ((∑ j ∈ Finset.range (n + 1), q₁ j * pφ s (n - j)) / (s.factorial : ℚ)) * X ^ s) :
    let q₁ : ℕ → ℚ := fun n => if 2 ≤ n then ((n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) + 1)) else 0
    let H : ℕ → ℚ := fun n => ∑ j ∈ Finset.range n, (1 / ((j + 1 : ℕ) : ℚ))
    let f₂ : ℕ → ℚ := fun n => if 2 ≤ n then
      (((n : ℚ) + 1) * H n - 3 * (n : ℚ) + 2 - 1 / (n : ℚ)) / ((n : ℚ) * ((n : ℚ) + 1)) else 0
    let c_q : ℕ → ℕ → ℚ := fun s n =>
      ∑ i ∈ Finset.range (n + 1), q₁ i * ∑ j ∈ Finset.range (n - i + 1), q₁ j * pφ s (n - i - j)
    ∀ n : ℕ, 4 ≤ n →
      g 2 n = (X + C ((n : ℚ) + 1)) *
        (C (1 / 2) * (X + C ((n : ℚ) + 2)) * (∑ s ∈ Finset.range (n + 1), C (c_q s n / (s.factorial : ℚ)) * X ^ s) -
          ∑ s ∈ Finset.range (n + 1), C ((∑ j ∈ Finset.range (n + 1), f₂ j * pφ s (n - j)) / (s.factorial : ℚ)) * X ^ s) := by
  intro q₁ H f₂ c_q
  let q : ℕ → ℚ := fun n => 1 / ((n + 1 : ℕ) : ℚ)
  let b : ℕ → ℕ → ℚ := fun s n => ∑ j ∈ Finset.range (n + 1), q₁ j * pφ s (n - j)
  have hg2_cf : ∀ n : ℕ, 4 ≤ n →
      g 2 n = (X + C ((n : ℚ) + 1)) *
        (C (1 / 2) * (X + C ((n : ℚ) + 2)) * (∑ s ∈ Finset.range (n + 1), C (c_q s n / (s.factorial : ℚ)) * X ^ s) -
          ∑ s ∈ Finset.range (n + 1), C ((∑ j ∈ Finset.range (n + 1), f₂ j * pφ s (n - j)) / (s.factorial : ℚ)) * X ^ s) := by
    intro n hn
    have hlow1 := hg_low (n - 1) 1 (by omega)
    rw [show n - 1 + 1 = n by omega] at hlow1
    have hcast1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ n)
    rw [hcast1] at hlow1
    have hg1_n := hg1_cf n (by omega)
    have hg1_nm1 := hg1_cf (n - 1) (by omega)
    have ht1_nm1 : taylor 1 (g 1 (n - 1)) = (X + C ((n : ℚ) + 1)) *
        ∑ s ∈ Finset.range n,
          C ((∑ j ∈ Finset.range n, (∑ i ∈ Finset.range (j + 1), q₁ i * q (j - i)) * pφ s (n - 1 - j)) / (s.factorial : ℚ)) * X ^ s := by
      rw [hg1_nm1, taylor_apply, mul_comp, add_comp, X_comp, C_comp, ← taylor_apply, htaylor_exp q₁ (n - 1)]
      rw [show n - 1 + 1 = n by omega]; congr 1
      rw [show ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 by exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ n)]
      simp only [map_add, map_sub, map_one]; ring
    let q1q : ℕ → ℚ := fun i => ∑ j ∈ Finset.range (i + 1), q₁ j * q (i - j)
    let q1sq : ℕ → ℚ := fun i => ∑ j ∈ Finset.range (i + 1), q₁ j * q₁ (i - j)
    have hcq_eq : ∀ s m : ℕ, c_q s m = ∑ j ∈ Finset.range (m + 1), q1sq j * pφ s (m - j) := by
      intro s m; dsimp only [c_q, q1sq]
      exact (conv_assoc q₁ q₁ (pφ s) m).symm
    have h2g2 : C 2 * g 2 n = (X + C ((n : ℚ) + 1)) *
        ((X + C ((n : ℚ) - 1)) * (∑ s ∈ Finset.range n, C ((∑ j ∈ Finset.range n, q1q j * pφ s (n - 1 - j)) / (s.factorial : ℚ)) * X ^ s) -
          C (2 * ((n : ℚ) - 2)) * (∑ s ∈ Finset.range (n + 1), C (b s n / (s.factorial : ℚ)) * X ^ s)) := by
      rw [ht1_nm1, hg1_n] at hlow1
      push_cast at hlow1
      simp only [map_add, map_sub, map_mul, map_ofNat, map_one] at hlow1 ⊢
      linear_combination hlow1
    apply mul_left_cancel₀ (show C (2 : ℚ) ≠ (0 : Polynomial ℚ) by rw [Ne, C_eq_zero]; norm_num)
    rw [h2g2]
    have hsimp : C (2 : ℚ) * ((X + C ((n : ℚ) + 1)) *
        (C (1 / 2) * (X + C ((n : ℚ) + 2)) * (∑ s ∈ Finset.range (n + 1), C (c_q s n / (s.factorial : ℚ)) * X ^ s) -
          ∑ s ∈ Finset.range (n + 1), C ((∑ j ∈ Finset.range (n + 1), f₂ j * pφ s (n - j)) / (s.factorial : ℚ)) * X ^ s)) =
        (X + C ((n : ℚ) + 1)) *
        ((X + C ((n : ℚ) + 2)) * (∑ s ∈ Finset.range (n + 1), C (c_q s n / (s.factorial : ℚ)) * X ^ s) -
          C 2 * ∑ s ∈ Finset.range (n + 1), C ((∑ j ∈ Finset.range (n + 1), f₂ j * pφ s (n - j)) / (s.factorial : ℚ)) * X ^ s) := by
      have : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← map_mul]; norm_num
      linear_combination ((X + C ((n : ℚ) + 1)) * (X + C ((n : ℚ) + 2)) * ∑ s ∈ Finset.range (n + 1), C (c_q s n / (s.factorial : ℚ)) * X ^ s) * this
    rw [hsimp]; congr 1
    -- Prove the two exact 1-line convolution identities id0 and id1!
    let A : ℕ → ℚ := fun i => -2 * (q1q i - if 1 ≤ i then q1q (i - 1) else 0)
    have hid0 : ∀ i : ℕ, (i : ℚ) * A i - (if 1 ≤ i then q1q (i - 1) else 0) + 4 * q₁ i - 2 * q1sq i + 2 * f₂ i = 0 := by
      intro i
      by_cases h4 : 4 ≤ i
      · rw [if_pos (by omega : 1 ≤ i)]
        have hq1_i : q1q i = 2 * (i : ℚ) * (H i - 1) / (((i : ℚ) + 1) * ((i : ℚ) + 2)) := by
          have := q1_conv_q_closed i; dsimp only at this; rw [if_pos (by omega : 2 ≤ i)] at this; exact this
        have hq1_im : q1q (i - 1) = 2 * ((i : ℚ) - 1) * (H (i - 1) - 1) / ((i : ℚ) * ((i : ℚ) + 1)) := by
          have := q1_conv_q_closed (i - 1); dsimp only at this; rw [if_pos (by omega : 2 ≤ i - 1)] at this
          have hsub : ((i - 1 : ℕ) : ℚ) = (i : ℚ) - 1 := by exact_mod_cast Int.ofNat_sub (by omega : 1 ≤ i)
          rw [hsub] at this; convert this using 2; ring
        have hH_im : H (i - 1) = H i - 1 / (i : ℚ) := by
          have h1 : H i = H (i - 1) + 1 / (i : ℚ) := by
            dsimp only [H]; conv_lhs => rw [show i = (i - 1) + 1 by omega, Finset.sum_range_succ]
            rw [show i - 1 + 1 = i by omega]
          linarith
        have hsq : q1sq i = 2 * (f₂ i + ((i : ℚ) ^ 2 + 5 * (i : ℚ) - 2 - 4 * (i : ℚ) * H i) /
            ((i : ℚ) * ((i : ℚ) + 1) * ((i : ℚ) + 2))) := by
          linarith [q1_sq_exact i h4]
        simp only [A, q₁, f₂, show 1 ≤ i by omega, show 2 ≤ i by omega, ↓reduceIte, hq1_i, hq1_im, hH_im, hsq]
        have h4q : (4 : ℚ) ≤ i := by exact_mod_cast h4
        have : (i : ℚ) ≠ 0 := by linarith
        have : (i : ℚ) + 1 ≠ 0 := by linarith
        have : (i : ℚ) + 2 ≠ 0 := by linarith
        field_simp; ring
      · interval_cases i <;> dsimp only [A, q1q, q1sq, q₁, q, f₂, H] <;> norm_num [Finset.sum_range_succ]
    have hid1 : ∀ i : ℕ, (if 1 ≤ i then q1q (i - 1) else 0) - q1sq i +
        ∑ j ∈ Finset.range (i + 1), A j * (((i - j : ℕ) : ℚ) * φ' (i - j)) = 0 := by
      intro i
      have hq1_id : ∀ m : ℕ, q₁ m = 2 * q m - (if 1 ≤ m then q (m - 1) else 0) - (if m = 0 then 2 else 0) := by
        intro m; rcases m with _ | _ | m
        · simp [q₁, q]
        · norm_num [q₁, q]
        · dsimp only [q₁, q]; rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
          simp only [Nat.add_sub_cancel]; push_cast
          have : (m : ℚ) + 2 ≠ 0 := by positivity
          have : (m : ℚ) + 3 ≠ 0 := by positivity
          field_simp; ring
      have hA_eq : ∀ j : ℕ, A j = -2 * ∑ u ∈ Finset.range (j + 1), q₁ u * (q (j - u) - if 1 ≤ j - u then q (j - u - 1) else 0) := by
        intro j; dsimp only [A, q1q]; congr 1
        simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
        cases j with
        | zero => simp
        | succ a =>
          rw [if_pos (by omega : 1 ≤ a + 1), Nat.add_sub_cancel]
          conv_rhs => rw [Finset.sum_range_succ]
          simp only [Nat.sub_self, show ¬ (1 ≤ 0) by omega, ↓reduceIte, mul_zero, add_zero]
          apply Finset.sum_congr rfl; intro u hu; rw [Finset.mem_range] at hu
          rw [if_pos (by omega : 1 ≤ a + 1 - u), show a + 1 - u - 1 = a - u by omega]
      have hinv : ∀ m : ℕ, ∑ u ∈ Finset.range (m + 1),
          (q u - (if 1 ≤ u then q (u - 1) else 0)) * (((m - u : ℕ) : ℚ) * φ' (m - u)) =
          (if m = 0 then (1 : ℚ) else 0) - (q m - (if 1 ≤ m then q (m - 1) else 0)) := by
        intro m
        have h0 : ∑ u ∈ Finset.range (m + 1), (q u - (if 1 ≤ u then q (u - 1) else 0)) *
            (if m - u = 0 then (1 : ℚ) else ((m - u : ℕ) : ℚ) * φ' (m - u)) =
            if m = 0 then 1 else 0 := by
          cases m with
          | zero => simp [q]
          | succ m =>
            rw [if_neg (by omega : m + 1 ≠ 0)]
            simp_rw [sub_mul, Finset.sum_sub_distrib]
            have ha1 := hφ_conv_q (m + 1); have ha2 := hφ_conv_q m
            rw [conv_comm _ q (m + 1)] at ha1; rw [conv_comm _ q m] at ha2
            conv_lhs => arg 2; rw [Finset.sum_range_succ']
            simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero,
              Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub,
              Nat.sub_zero]
            linarith
        have hd : ∑ u ∈ Finset.range (m + 1), (q u - (if 1 ≤ u then q (u - 1) else 0)) *
            (if m - u = 0 then (1 : ℚ) else ((m - u : ℕ) : ℚ) * φ' (m - u)) =
            (q m - (if 1 ≤ m then q (m - 1) else 0)) +
            ∑ u ∈ Finset.range (m + 1), (q u - (if 1 ≤ u then q (u - 1) else 0)) * (((m - u : ℕ) : ℚ) * φ' (m - u)) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          simp only [Nat.sub_self, ↓reduceIte, mul_one, Nat.cast_zero, zero_mul, add_zero]
          rw [show ∑ u ∈ Finset.range m, (q u - (if 1 ≤ u then q (u - 1) else 0)) *
              (if m - u = 0 then (1 : ℚ) else ((m - u : ℕ) : ℚ) * φ' (m - u)) =
              ∑ u ∈ Finset.range m, (q u - (if 1 ≤ u then q (u - 1) else 0)) * (((m - u : ℕ) : ℚ) * φ' (m - u)) from
            Finset.sum_congr rfl fun u hu => by
              rw [Finset.mem_range] at hu
              congr 1; exact if_neg (by omega : ¬ m - u = 0)]
          ring
        linarith
      have hconvA : ∑ j ∈ Finset.range (i + 1), A j * (((i - j : ℕ) : ℚ) * φ' (i - j)) =
          -2 * ∑ u ∈ Finset.range (i + 1), q₁ u * ((if i - u = 0 then (1 : ℚ) else 0) -
            (q (i - u) - if 1 ≤ i - u then q (i - u - 1) else 0)) := by
        simp_rw [hA_eq, mul_assoc, ← Finset.mul_sum]; congr 1
        rw [conv_assoc q₁ (fun t => q t - if 1 ≤ t then q (t - 1) else 0) (fun t => (t : ℚ) * φ' t) i]
        apply Finset.sum_congr rfl; intro u _; rw [hinv (i - u)]
      rw [hconvA]
      have h1 : ∑ u ∈ Finset.range (i + 1), q₁ u * (if i - u = 0 then (1 : ℚ) else 0) = q₁ i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro u hu hne; rw [Finset.mem_range] at hu; rw [if_neg (by omega), mul_zero]
        · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
      have h2 : ∑ u ∈ Finset.range (i + 1), q₁ u * (q (i - u) - if 1 ≤ i - u then q (i - u - 1) else 0) =
          q1q i - (if 1 ≤ i then q1q (i - 1) else 0) := by
        have := hA_eq i; dsimp only [A] at this; linarith
      have h3 : q1sq i = 2 * q1q i - (if 1 ≤ i then q1q (i - 1) else 0) - 2 * q₁ i := by
        dsimp only [q1sq, q1q]
        have : ∑ u ∈ Finset.range (i + 1), q₁ u * q₁ (i - u) =
            ∑ u ∈ Finset.range (i + 1), q₁ u * (2 * q (i - u) - (if 1 ≤ i - u then q (i - u - 1) else 0) - (if i - u = 0 then 2 else 0)) :=
          Finset.sum_congr rfl fun u _ => by rw [hq1_id (i - u)]
        rw [this]; simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hsh : ∑ u ∈ Finset.range (i + 1), q₁ u * (if 1 ≤ i - u then q (i - u - 1) else 0) =
            if 1 ≤ i then ∑ u ∈ Finset.range i, q₁ u * q (i - 1 - u) else 0 := by
          cases i with
          | zero => simp
          | succ a =>
            rw [if_pos (by omega : 1 ≤ a + 1), Nat.add_sub_cancel]
            conv_lhs => rw [Finset.sum_range_succ]
            simp only [Nat.sub_self, show ¬ (1 ≤ 0) by omega, ↓reduceIte, mul_zero, add_zero]
            apply Finset.sum_congr rfl; intro u hu; rw [Finset.mem_range] at hu
            rw [if_pos (by omega : 1 ≤ a + 1 - u), show a + 1 - u - 1 = a - u by omega]
        have hdl : ∑ u ∈ Finset.range (i + 1), q₁ u * (if i - u = 0 then (2 : ℚ) else 0) = 2 * q₁ i := by
          rw [Finset.sum_eq_single i]
          · simp; ring
          · intro u hu hne; rw [Finset.mem_range] at hu; rw [if_neg (by omega), mul_zero]
          · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
        have hmul2 : ∑ u ∈ Finset.range (i + 1), q₁ u * (2 * q (i - u)) = 2 * ∑ u ∈ Finset.range (i + 1), q₁ u * q (i - u) := by
          rw [Finset.mul_sum]; congr 1; funext u; ring
        rw [hmul2, hsh, hdl]
        by_cases hi1 : 1 ≤ i <;> simp [hi1, Nat.sub_add_cancel]
      have h2' : ∑ x ∈ Finset.range (i + 1), q₁ x * q (i - x) -
          ∑ x ∈ Finset.range (i + 1), q₁ x * (if 1 ≤ i - x then q (i - x - 1) else 0) =
          q1q i - (if 1 ≤ i then q1q (i - 1) else 0) := by
        rw [← h2]; simp_rw [mul_sub, Finset.sum_sub_distrib]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [h1, h2', h3]; ring
    -- Compare coeff s of LHS and RHS!
    ext s
    have hce : ∀ (F : ℕ → ℚ) (m t : ℕ),
        (∑ r ∈ Finset.range (m + 1), C (F r / (r.factorial : ℚ)) * X ^ r).coeff t =
          if t ≤ m then F t / (t.factorial : ℚ) else 0 := by
      intro F m t; rw [finsetSum_coeff]
      by_cases htm : t ≤ m
      · rw [if_pos htm, Finset.sum_eq_single t]
        · rw [coeff_C_mul_X_pow, if_pos rfl]
        · intro r _ hr; rw [coeff_C_mul_X_pow, if_neg hr.symm]
        · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
      · rw [if_neg htm]; exact Finset.sum_eq_zero fun r hr => by rw [coeff_C_mul_X_pow, if_neg (by rw [Finset.mem_range] at hr; omega)]
    simp only [coeff_sub, add_mul, coeff_add, coeff_X_mul, coeff_C_mul,
      show n - 1 + 1 = n by omega]
    simp_rw [hcq_eq]
    have hce_s : ∀ (F : ℕ → ℚ) (m : ℕ),
        (∑ r ∈ Finset.range (m + 1), C ((∑ j ∈ Finset.range (m + 1), F j * pφ r (m - j)) / (r.factorial : ℚ)) * X ^ r).coeff s =
          (∑ j ∈ Finset.range (m + 1), F j * pφ s (m - j)) / (s.factorial : ℚ) := by
      intro F m; rw [hce]
      by_cases h : s ≤ m
      · rw [if_pos h]
      · rw [if_neg h]; symm; apply div_eq_zero_iff.mpr; left
        exact Finset.sum_eq_zero fun j _ => by simp [hpφ_zero s (m - j) (by omega)]
    have hce_p : ∀ (F : ℕ → ℚ) (m t : ℕ),
        (∑ r ∈ Finset.range (m + 1), C ((∑ j ∈ Finset.range (m + 1), F j * pφ r (m - j)) / (r.factorial : ℚ)) * X ^ r).coeff t =
          (∑ j ∈ Finset.range (m + 1), F j * pφ t (m - j)) / (t.factorial : ℚ) := by
      intro F m t; rw [hce]
      by_cases h : t ≤ m
      · rw [if_pos h]
      · rw [if_neg h]; symm; apply div_eq_zero_iff.mpr; left
        exact Finset.sum_eq_zero fun j _ => by simp [hpφ_zero t (m - j) (by omega)]
    have hmain_id : ∀ t : ℕ,
        ((n : ℚ) - 1) * (∑ j ∈ Finset.range n, q1q j * pφ t (n - 1 - j)) +
        (t : ℚ) * (∑ j ∈ Finset.range n, q1q j * pφ (t - 1) (n - 1 - j)) -
        2 * ((n : ℚ) - 2) * (∑ j ∈ Finset.range (n + 1), q₁ j * pφ t (n - j)) -
        ((n : ℚ) + 2) * (∑ j ∈ Finset.range (n + 1), q1sq j * pφ t (n - j)) -
        (t : ℚ) * (∑ j ∈ Finset.range (n + 1), q1sq j * pφ (t - 1) (n - j)) +
        2 * (∑ j ∈ Finset.range (n + 1), f₂ j * pφ t (n - j)) = 0 := by
      intro t
      have hd := conv_deriv A (pφ t) n
      have hA_conv : ∑ j ∈ Finset.range (n + 1), A j * pφ t (n - j) =
          -2 * ((∑ j ∈ Finset.range (n + 1), q1q j * pφ t (n - j)) -
            (∑ j ∈ Finset.range n, q1q j * pφ t (n - 1 - j))) := by
        dsimp only [A]; simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
        simp_rw [sub_mul, Finset.sum_sub_distrib]; congr 1
        cases n with
        | zero => omega
        | succ a =>
          rw [Finset.sum_range_succ']
          simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero,
            Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub,
            Nat.sub_zero]
      have hsh_q1q : ∑ j ∈ Finset.range (n + 1), (if 1 ≤ j then q1q (j - 1) else 0) * pφ t (n - j) =
          ∑ j ∈ Finset.range n, q1q j * pφ t (n - 1 - j) := by
        cases n with
        | zero => omega
        | succ a =>
          rw [Finset.sum_range_succ']
          simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero,
            Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub,
            Nat.sub_zero]
      have hsh_q1q' : ∑ j ∈ Finset.range (n + 1), (if 1 ≤ j then q1q (j - 1) else 0) * pφ (t - 1) (n - j) =
          ∑ j ∈ Finset.range n, q1q j * pφ (t - 1) (n - 1 - j) := by
        cases n with
        | zero => omega
        | succ a =>
          rw [Finset.sum_range_succ']
          simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero,
            Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub,
            Nat.sub_zero]
      have h0_sum : ∑ j ∈ Finset.range (n + 1),
          ((j : ℚ) * A j - (if 1 ≤ j then q1q (j - 1) else 0) + 4 * q₁ j - 2 * q1sq j + 2 * f₂ j) * pφ t (n - j) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hid0 j, zero_mul]
      have h1_sum : ∑ j ∈ Finset.range (n + 1),
          ((if 1 ≤ j then q1q (j - 1) else 0) - q1sq j +
            ∑ u ∈ Finset.range (j + 1), A u * (((j - u : ℕ) : ℚ) * φ' (j - u))) * pφ (t - 1) (n - j) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hid1 j, zero_mul]
      have h0_sum' : (∑ j ∈ Finset.range (n + 1), (j : ℚ) * A j * pφ t (n - j)) -
          (∑ j ∈ Finset.range n, q1q j * pφ t (n - 1 - j)) +
          4 * (∑ j ∈ Finset.range (n + 1), q₁ j * pφ t (n - j)) -
          2 * (∑ j ∈ Finset.range (n + 1), q1sq j * pφ t (n - j)) +
          2 * (∑ j ∈ Finset.range (n + 1), f₂ j * pφ t (n - j)) = 0 := by
        simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at h0_sum
        rw [hsh_q1q] at h0_sum
        simpa only [mul_assoc] using h0_sum
      have h1_sum' : (∑ j ∈ Finset.range n, q1q j * pφ (t - 1) (n - 1 - j)) -
          (∑ j ∈ Finset.range (n + 1), q1sq j * pφ (t - 1) (n - j)) +
          (∑ j ∈ Finset.range (n + 1), (∑ u ∈ Finset.range (j + 1), A u * (((j - u : ℕ) : ℚ) * φ' (j - u))) * pφ (t - 1) (n - j)) = 0 := by
        simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1_sum
        rw [hsh_q1q'] at h1_sum; exact h1_sum
      rw [conv_assoc A (fun u => (u : ℚ) * φ' u) (pφ (t - 1)) n] at h1_sum'
      have hd_t : ∑ j ∈ Finset.range (n + 1), A j * (((n - j : ℕ) : ℚ) * pφ t (n - j)) =
          (t : ℚ) * ∑ j ∈ Finset.range (n + 1), A j * ∑ u ∈ Finset.range (n - j + 1), ((u : ℚ) * φ' u) * pφ (t - 1) (n - j - u) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [hpφ_deriv t (n - j)]; ring
      rw [hd_t] at hd
      -- Combine with `hA_conv`: n * A_n = 2*n*(q1q_{n-1} - q1q_n); wait also cancel q1q_n?
      -- Actually A_j = q1q_{j-1} - 2*q1_j - q1sq_j!! So we have:
      have hA_alt : ∀ j : ℕ, A j = (if 1 ≤ j then q1q (j - 1) else 0) - 2 * q₁ j - q1sq j := by
        intro j; dsimp only [A]
        have : q1sq j = 2 * q1q j - (if 1 ≤ j then q1q (j - 1) else 0) - 2 * q₁ j := by
          dsimp only [q1sq, q1q]
          have hq1_id : ∀ m : ℕ, q₁ m = 2 * q m - (if 1 ≤ m then q (m - 1) else 0) - (if m = 0 then 2 else 0) := by
            intro m; rcases m with _ | _ | m
            · simp [q₁, q]
            · norm_num [q₁, q]
            · dsimp only [q₁, q]; rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
              simp only [Nat.add_sub_cancel]; push_cast
              have : (m : ℚ) + 2 ≠ 0 := by positivity
              have : (m : ℚ) + 3 ≠ 0 := by positivity
              field_simp; ring
          rw [show ∑ u ∈ Finset.range (j + 1), q₁ u * q₁ (j - u) =
              ∑ u ∈ Finset.range (j + 1), q₁ u * (2 * q (j - u) - (if 1 ≤ j - u then q (j - u - 1) else 0) - (if j - u = 0 then 2 else 0)) from
            Finset.sum_congr rfl fun u _ => by rw [hq1_id (j - u)]]
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have hsh : ∑ u ∈ Finset.range (j + 1), q₁ u * (if 1 ≤ j - u then q (j - u - 1) else 0) =
              if 1 ≤ j then ∑ u ∈ Finset.range j, q₁ u * q (j - 1 - u) else 0 := by
            cases j with
            | zero => simp
            | succ a =>
              rw [if_pos (by omega : 1 ≤ a + 1), Nat.add_sub_cancel]
              conv_lhs => rw [Finset.sum_range_succ]
              simp only [Nat.sub_self, show ¬ (1 ≤ 0) by omega, ↓reduceIte, mul_zero, add_zero]
              apply Finset.sum_congr rfl; intro u hu; rw [Finset.mem_range] at hu
              rw [if_pos (by omega : 1 ≤ a + 1 - u), show a + 1 - u - 1 = a - u by omega]
          have hdl : ∑ u ∈ Finset.range (j + 1), q₁ u * (if j - u = 0 then (2 : ℚ) else 0) = 2 * q₁ j := by
            rw [Finset.sum_eq_single j]
            · simp; ring
            · intro u hu hne; rw [Finset.mem_range] at hu; rw [if_neg (by omega), mul_zero]
            · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
          have hmul2 : ∑ u ∈ Finset.range (j + 1), q₁ u * (2 * q (j - u)) = 2 * ∑ u ∈ Finset.range (j + 1), q₁ u * q (j - u) := by
            rw [Finset.mul_sum]; congr 1; funext u; ring
          rw [hmul2, hsh, hdl]
          by_cases hj1 : 1 ≤ j <;> simp [hj1, Nat.sub_add_cancel]
        linarith
      have hA_conv' : ∑ j ∈ Finset.range (n + 1), A j * pφ t (n - j) =
          (∑ j ∈ Finset.range n, q1q j * pφ t (n - 1 - j)) -
          2 * (∑ j ∈ Finset.range (n + 1), q₁ j * pφ t (n - j)) -
          (∑ j ∈ Finset.range (n + 1), q1sq j * pφ t (n - j)) := by
        simp_rw [hA_alt, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hsh_q1q]
      rw [hA_conv'] at hd
      linear_combination hd + h0_sum' + (t : ℚ) * h1_sum'
    have hce_p_n1 : ∀ t : ℕ,
        (∑ r ∈ Finset.range n, C ((∑ j ∈ Finset.range n, q1q j * pφ r (n - 1 - j)) / (r.factorial : ℚ)) * X ^ r).coeff t =
          (∑ j ∈ Finset.range n, q1q j * pφ t (n - 1 - j)) / (t.factorial : ℚ) := by
      intro t; have := hce_p q1q (n - 1) t; rwa [show n - 1 + 1 = n by omega] at this
    cases s with
    | zero =>
      simp only [coeff_X_mul_zero, zero_add]
      dsimp only [b]
      simp only [hce_p, hce_p_n1]
      have hm := hmain_id 0; simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero] at hm
      simp only [Nat.factorial_zero, Nat.cast_one, div_one]; dsimp only [q1q] at hm ⊢; linarith
    | succ s =>
      dsimp only [b]
      simp only [coeff_X_mul, hce_p, hce_p_n1, Nat.factorial_succ]
      have hm := hmain_id (s + 1); simp only [Nat.add_sub_cancel] at hm; push_cast at hm ⊢
      dsimp only [q1q] at hm ⊢; field_simp; linarith
  exact hg2_cf

private lemma g012_formulas (φ' : ℕ → ℚ) (hφ0 : φ' 0 = 0)
    (hφ_rec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ' n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ' j / ((n - j + 1 : ℕ) : ℚ))
    (g : ℕ → ℕ → Polynomial ℚ) (hg00 : g 0 0 = 1)
    (hg0_rec : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (g 0 (n + 1)) =
      (X + 1) * g 0 (n + 1) + (X + C ((n : ℚ) + 1)) * taylor 1 (g 0 n))
    (hg_low : ∀ n q : ℕ, 2 * (q + 1) ≤ n + 1 →
      C (2 * ((n : ℚ) + 1 - 2 * (q : ℚ))) * g q (n + 1) + C ((q : ℚ) + 1) * g (q + 1) (n + 1) =
        (X + C (n : ℚ)) * taylor 1 (g q n))
    (pφ : ℕ → ℕ → ℚ)
    (hpφ0 : ∀ n : ℕ, pφ 0 n = if n = 0 then 1 else 0)
    (hpφ_succ : ∀ s n : ℕ, pφ (s + 1) n = ∑ j ∈ Finset.range (n + 1), pφ s j * φ' (n - j))
    (hpφ_zero : ∀ s n : ℕ, n < s → pφ s n = 0) :
    let q₁ : ℕ → ℚ := fun n => if 2 ≤ n then ((n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) + 1)) else 0
    let H : ℕ → ℚ := fun n => ∑ j ∈ Finset.range n, (1 / ((j + 1 : ℕ) : ℚ))
    let f₂ : ℕ → ℚ := fun n => if 2 ≤ n then
      (((n : ℚ) + 1) * H n - 3 * (n : ℚ) + 2 - 1 / (n : ℚ)) / ((n : ℚ) * ((n : ℚ) + 1)) else 0
    let b : ℕ → ℕ → ℚ := fun s n => ∑ j ∈ Finset.range (n + 1), q₁ j * pφ s (n - j)
    let c_q : ℕ → ℕ → ℚ := fun s n =>
      ∑ i ∈ Finset.range (n + 1), q₁ i * ∑ j ∈ Finset.range (n - i + 1), q₁ j * pφ s (n - i - j)
    (∀ n : ℕ, g 0 n = ∑ s ∈ Finset.range (n + 1), C (pφ s n / (s.factorial : ℚ)) * X ^ s) ∧
    (∀ n : ℕ, 2 ≤ n →
      g 1 n = (X + C ((n : ℚ) + 1)) * ∑ s ∈ Finset.range (n + 1), C (b s n / (s.factorial : ℚ)) * X ^ s) ∧
    (∀ n : ℕ, 4 ≤ n →
      g 2 n = (X + C ((n : ℚ) + 1)) *
        (C (1 / 2) * (X + C ((n : ℚ) + 2)) * (∑ s ∈ Finset.range (n + 1), C (c_q s n / (s.factorial : ℚ)) * X ^ s) -
          ∑ s ∈ Finset.range (n + 1), C ((∑ j ∈ Finset.range (n + 1), f₂ j * pφ s (n - j)) / (s.factorial : ℚ)) * X ^ s)) := by
  obtain ⟨hφ_conv_q, hpφ_deriv, htaylor_exp, hg0_cf, hg1_cf⟩ :=
    g01_formulas φ' hφ0 hφ_rec g hg00 hg0_rec hg_low pφ hpφ0 hpφ_succ hpφ_zero
  exact ⟨hg0_cf, hg1_cf, g2_formula φ' g hg_low pφ hpφ_zero hφ_conv_q hpφ_deriv htaylor_exp hg1_cf⟩


private lemma p0_absorb_C2 (k : ℕ) (hk20 : 20 ≤ k) (φ' : ℕ → ℚ) (hφ0 : φ' 0 = 0)
    (hφ_rec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ' n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ' j / ((n - j + 1 : ℕ) : ℚ))
    (hφ_nn : ∀ n : ℕ, 0 ≤ φ' n) (j : ℕ) (hjk : j ≤ k) :
    (if 2 ≤ j then ((j : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) + 1)) else 0) ≤
      (3 / 2) * (∑ i ∈ Finset.range k, (1 / ((i + 1 : ℕ) : ℚ))) * φ' j := by
  let q₁ : ℕ → ℚ := fun n => if 2 ≤ n then ((n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) + 1)) else 0
  let H : ℕ → ℚ := fun n => ∑ i ∈ Finset.range n, (1 / ((i + 1 : ℕ) : ℚ))
  change q₁ j ≤ (3 / 2) * H k * φ' j
  by_cases h2 : 2 ≤ j
  · by_cases h3 : 3 ≤ j
    · have hHj : H j ≤ H k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk) fun _ _ _ => by positivity
      have h1 : (2 / 3 : ℝ) ≤ (j : ℝ) * (φ' j : ℝ) * (H j : ℝ) := by
        have hv1' := hφ_rec 1 (by omega); norm_num at hv1'
        have hv1 : φ' 1 = 1 / 2 := by linarith only [hv1']
        have h2r := hφ_rec 2 (by omega); rw [show Finset.Ico (1 : ℕ) 2 = {1} by decide] at h2r; norm_num [hv1] at h2r
        have hv2 : φ' 2 = 5 / 24 := by linarith only [h2r]
        have h3r := hφ_rec 3 (by omega); rw [show Finset.Ico (1 : ℕ) 3 = {1, 2} by decide] at h3r; norm_num [hv1, hv2] at h3r
        have hv3 : φ' 3 = 1 / 8 := by linarith only [h3r]
        have h4r := hφ_rec 4 (by omega); rw [show Finset.Ico (1 : ℕ) 4 = {1, 2, 3} by decide] at h4r; norm_num [hv1, hv2, hv3] at h4r
        have hv4 : φ' 4 = 251 / 2880 := by linarith only [h4r]
        have h5r := hφ_rec 5 (by omega); rw [show Finset.Ico (1 : ℕ) 5 = {1, 2, 3, 4} by decide] at h5r; norm_num [hv1, hv2, hv3, hv4] at h5r
        have hv5 : φ' 5 = 19 / 288 := by linarith only [h5r]
        have h6r := hφ_rec 6 (by omega); rw [show Finset.Ico (1 : ℕ) 6 = {1, 2, 3, 4, 5} by decide] at h6r; norm_num [hv1, hv2, hv3, hv4, hv5] at h6r
        have hv6 : φ' 6 = 19087 / 362880 := by linarith only [h6r]
        by_cases h6 : 6 ≤ j
        · have h6v : (2 / 3 : ℝ) ≤ (6 : ℝ) * (φ' 6 : ℝ) * (H 6 : ℝ) := by
            rw [hv6]; dsimp only [H]; rw [show Finset.range 6 = {0, 1, 2, 3, 4, 5} by decide]; norm_num
          have hmono : ∀ n : ℕ, 6 ≤ n → (6 : ℝ) * (φ' 6 : ℝ) * (H 6 : ℝ) ≤ (n : ℝ) * (φ' n : ℝ) * (H n : ℝ) := by
            intro n hn; induction n, hn using Nat.le_induction with
            | base => exact le_rfl
            | succ n hn ih =>
              have hs := uk_mul_H_mono_ge6 n hn
              have hi1 := u_eq_integral φ' hφ0 hφ_rec n; rw [if_neg (by omega)] at hi1
              have hi2 := u_eq_integral φ' hφ0 hφ_rec (n + 1); rw [if_neg (by omega)] at hi2
              have hHn : (H n : ℝ) = ∑ i ∈ Finset.range n, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) := by dsimp only [H]; push_cast; rfl
              have hHn1 : (H (n + 1) : ℝ) = ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i + 1 : ℕ) : ℝ) := by dsimp only [H]; push_cast; rfl
              have hi1' : (n : ℝ) * (φ' n : ℝ) = ∫ t in (0 : ℝ)..1, ∏ i ∈ Finset.Icc 1 n, (1 - t / (i : ℝ)) := hi1
              have hi2' : ((n + 1 : ℕ) : ℝ) * (φ' (n + 1) : ℝ) = ∫ t in (0 : ℝ)..1, ∏ i ∈ Finset.Icc 1 (n + 1), (1 - t / (i : ℝ)) := hi2
              have hs' : (n : ℝ) * (φ' n : ℝ) * (H n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (φ' (n + 1) : ℝ) * (H (n + 1) : ℝ) := by
                rw [hi1', hi2', hHn, hHn1]; exact hs
              exact le_trans ih hs'
          exact le_trans h6v (hmono j h6)
        · interval_cases j
          · rw [hv3]; dsimp only [H]; rw [show Finset.range 3 = {0, 1, 2} by decide]; norm_num
          · rw [hv4]; dsimp only [H]; rw [show Finset.range 4 = {0, 1, 2, 3} by decide]; norm_num
          · rw [hv5]; dsimp only [H]; rw [show Finset.range 5 = {0, 1, 2, 3, 4} by decide]; norm_num
      have hq1_le : (q₁ j : ℝ) ≤ 1 / (j : ℝ) := by
        dsimp only [q₁]; rw [if_pos h2]; push_cast
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
        rw [div_le_div_iff₀ (mul_pos (by linarith only [hj1]) (by linarith only [hj1])) (by linarith only [hj1])]; nlinarith only [hj1]
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
      have hHj_pos : (0 : ℝ) < (H j : ℝ) := by
        exact_mod_cast Finset.sum_pos (fun _ _ => by positivity) (Finset.nonempty_range_iff.mpr (by omega))
      have hR : (q₁ j : ℝ) ≤ (3 / 2 : ℝ) * (H k : ℝ) * (φ' j : ℝ) := by
        have h1' : (2 / 3 : ℝ) / ((j : ℝ) * (H j : ℝ)) ≤ (φ' j : ℝ) := by
          rw [div_le_iff₀ (mul_pos hj_pos hHj_pos)]; linarith only [h1]
        have h2' : 1 / (j : ℝ) ≤ (3 / 2 : ℝ) * (H j : ℝ) * (φ' j : ℝ) := by
          have := mul_le_mul_of_nonneg_left h1' (show 0 ≤ (3 / 2 : ℝ) * (H j : ℝ) by linarith only [hHj_pos])
          have heq : (3 / 2 : ℝ) * (H j : ℝ) * ((2 / 3 : ℝ) / ((j : ℝ) * (H j : ℝ))) = 1 / (j : ℝ) := by
            field_simp [hj_pos.ne', hHj_pos.ne']
          linarith only [this, heq]
        have hHj_r : (H j : ℝ) ≤ (H k : ℝ) := by exact_mod_cast hHj
        have h3' : (3 / 2 : ℝ) * (H j : ℝ) * (φ' j : ℝ) ≤ (3 / 2 : ℝ) * (H k : ℝ) * (φ' j : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hHj_r]) (by exact_mod_cast hφ_nn j)
        linarith only [hq1_le, h2', h3']
      exact Rat.cast_le (K := ℝ).mp (by push_cast; exact hR)
    · have hj2 : j = 2 := by omega
      subst hj2
      have hv1 := hφ_rec 1 (by omega); norm_num at hv1
      have hv2' := hφ_rec 2 (by omega); rw [show Finset.Ico (1 : ℕ) 2 = {1} by decide] at hv2'; norm_num [show φ' 1 = 1 / 2 by linarith only [hv1]] at hv2'
      have hHk3 : (3 : ℚ) ≤ H k := by
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (1 : ℚ) / ((i + 1 : ℕ) : ℚ)) (Finset.range_mono (by omega : 11 ≤ k)) (fun _ _ _ => by positivity)
        have h11 : (3 : ℚ) ≤ H 11 := by dsimp only [H]; rw [show Finset.range 11 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]; norm_num
        exact le_trans h11 hsub
      dsimp only [q₁]; norm_num
      have hv2 : φ' 2 = 5 / 24 := by linarith only [hv2']
      rw [hv2]; linarith only [hHk3]
  · interval_cases j <;> simp [q₁] <;>
      exact mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)) (hφ_nn _)

private lemma p0_absorb_M1_lo (m : ℕ) (hm2 : 2 ≤ m) (hm10 : m ≤ 10) :
    let q₁ : ℕ → ℚ := fun n => if 2 ≤ n then ((n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) + 1)) else 0
    (∑ i ∈ Finset.range (m + 1), q₁ i * q₁ (m - i)) ≤
      (if m ≤ 5 then 1 / 2 else if m ≤ 6 then 3 / 4 else if m ≤ 7 then 1 else if m ≤ 8 then 5 / 4 else 3 / 2) * q₁ m := by
  intro q₁
  interval_cases m <;> dsimp only [q₁] <;> norm_num [Finset.sum_range_succ]

private lemma p0_absorb_M1_hi (m : ℕ) (hm11 : 11 ≤ m) (hm19 : m ≤ 19) :
    let q₁ : ℕ → ℚ := fun n => if 2 ≤ n then ((n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) + 1)) else 0
    (∑ i ∈ Finset.range (m + 1), q₁ i * q₁ (m - i)) ≤ (11 / 4) * q₁ m := by
  intro q₁
  interval_cases m <;> dsimp only [q₁] <;> norm_num [Finset.sum_range_succ]

private lemma p0_absorb_small (k : ℕ) (hk5 : 5 ≤ k) (hk19 : k ≤ 19) (φ' : ℕ → ℚ) (hφ0 : φ' 0 = 0)
    (hφ_rec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ' n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ' j / ((n - j + 1 : ℕ) : ℚ))
    (hφ_nn : ∀ n : ℕ, 0 ≤ φ' n)
    (pφ : ℕ → ℕ → ℚ) (hpφ_nn : ∀ s n : ℕ, 0 ≤ pφ s n)
    (s : ℕ) (hs : s + 2 ≤ k)
    (q₁ : ℕ → ℚ) (hq₁_def : q₁ = fun n : ℕ => if 2 ≤ n then ((n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) + 1)) else 0)
    (hq₁_nn : ∀ n : ℕ, 0 ≤ q₁ n)
    (b : ℕ → ℕ → ℚ) (hb_def : b = fun s n => ∑ j ∈ Finset.range (n + 1), q₁ j * pφ s (n - j))
    (c_q : ℕ → ℕ → ℚ) (hcq_def : c_q = fun s n => ∑ i ∈ Finset.range (n + 1), q₁ i * ∑ j ∈ Finset.range (n - i + 1), q₁ j * pφ s (n - i - j))
    (hc_le_b : ∀ (C1 : ℚ), (∀ j : ℕ, 2 ≤ j → j ≤ k → (∑ i ∈ Finset.range (j + 1), q₁ i * q₁ (j - i)) ≤ C1 * q₁ j) →
      ∀ u : ℕ, c_q u k ≤ C1 * b u k)
    (hc_le_b_succ : ∀ (C2 : ℚ), (∀ j : ℕ, j ≤ k → q₁ j ≤ C2 * φ' j) →
      ∀ u : ℕ, c_q u k ≤ C2 * b (u + 1) k)
    (t : ℕ) (ht_eq : t = k + 1 - k / 2) :
    3 * ((((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * c_q s k +
        (s : ℚ) * ((k : ℚ) + 3 / 2) * c_q (s - 1) k +
        ((s : ℚ) * ((s : ℚ) - 1) / 2) * c_q (s - 2) k) ≤
      (4 * (t : ℚ) - 6) * (2 * (t : ℚ) - 5) * (((k : ℚ) + 1) * b s k + (s : ℚ) * b (s - 1) k) := by
  obtain ⟨_, _, hM2_tab, _⟩ := p0_r0_table φ' hφ0 hφ_rec
  let c1 : ℚ := if k ≤ 5 then 1 / 2 else if k ≤ 6 then 3 / 4 else if k ≤ 7 then 1 else if k ≤ 8 then 5 / 4 else if k ≤ 10 then 3 / 2 else 11 / 4
  let c2 : ℚ := if k ≤ 5 then 9 / 4 else if k ≤ 7 then 5 / 2 else if k ≤ 8 then 11 / 4 else if k ≤ 10 then 3 else 15 / 4
  have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; split_ifs <;> norm_num
  have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; split_ifs <;> norm_num
  have hM1 : ∀ j : ℕ, 2 ≤ j → j ≤ k → (∑ i ∈ Finset.range (j + 1), q₁ i * q₁ (j - i)) ≤ c1 * q₁ j := by
    intro j hj2 hjk
    have hj19 : j ≤ 19 := by omega
    by_cases h10 : j ≤ 10
    · have hlo := p0_absorb_M1_lo j hj2 h10; rw [← hq₁_def] at hlo
      have hmono : (if j ≤ 5 then (1 / 2 : ℚ) else if j ≤ 6 then 3 / 4 else if j ≤ 7 then 1 else if j ≤ 8 then 5 / 4 else 3 / 2) ≤ c1 := by
        dsimp only [c1]; split_ifs <;> (try omega) <;> norm_num
      exact le_trans hlo (mul_le_mul_of_nonneg_right hmono (hq₁_nn j))
    · have hhi := p0_absorb_M1_hi j (by omega) hj19; rw [← hq₁_def] at hhi
      have hmono : (11 / 4 : ℚ) ≤ c1 := by
        dsimp only [c1]; split_ifs <;> (try omega) <;> norm_num
      exact le_trans hhi (mul_le_mul_of_nonneg_right hmono (hq₁_nn j))
  have hM2 : ∀ j : ℕ, j ≤ k → q₁ j ≤ c2 * φ' j := by
    intro j hjk
    by_cases h2 : 2 ≤ j
    · have hmono : (if j ≤ 5 then (9 / 4 : ℚ) else if j ≤ 7 then 5 / 2 else if j ≤ 8 then 11 / 4 else if j ≤ 10 then 3 else 15 / 4) ≤ c2 := by
        dsimp only [c2]; split_ifs <;> (try omega) <;> norm_num
      have htab := hM2_tab j h2 (by omega)
      rw [← hq₁_def] at htab
      exact le_trans htab (mul_le_mul_of_nonneg_right hmono (hφ_nn j))
    · interval_cases j <;> simp [hq₁_def] <;> exact mul_nonneg hc2_nn (hφ_nn _)
  have hb_nn : ∀ u : ℕ, 0 ≤ b u k := fun u => by
    rw [hb_def]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hq₁_nn j) (hpφ_nn _ _)
  have hkq : (5 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk5
  have ht1 : (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * c_q s k ≤
      (((k : ℚ) + 3 / 2) * c1 + ((k : ℚ) - 3) / 2 * c2) * (((k : ℚ) + 1) * b s k) := by
    have h := mul_le_mul_of_nonneg_left (hc_le_b c1 hM1 s)
      (by positivity : 0 ≤ ((k : ℚ) + 1) * ((k : ℚ) + 2) / 2)
    have hc_le : ((k : ℚ) + 2) / 2 * c1 ≤ ((k : ℚ) + 3 / 2) * c1 + ((k : ℚ) - 3) / 2 * c2 := by
      nlinarith only [hc1_nn, hc2_nn, hkq]
    have hbm := mul_le_mul_of_nonneg_right hc_le (mul_nonneg (by positivity : (0 : ℚ) ≤ (k : ℚ) + 1) (hb_nn s))
    linarith only [h, hbm]
  have ht2 : (s : ℚ) * ((k : ℚ) + 3 / 2) * c_q (s - 1) k ≤
      ((k : ℚ) + 3 / 2) * c1 * ((s : ℚ) * b (s - 1) k) := by
    have h := mul_le_mul_of_nonneg_left (hc_le_b c1 hM1 (s - 1))
      (by positivity : 0 ≤ (s : ℚ) * ((k : ℚ) + 3 / 2))
    linarith only [h]
  have ht3 : ((s : ℚ) * ((s : ℚ) - 1) / 2) * c_q (s - 2) k ≤
      ((k : ℚ) - 3) / 2 * c2 * ((s : ℚ) * b (s - 1) k) := by
    cases s with
    | zero => simp
    | succ s =>
      cases s with
      | zero =>
        simp only [Nat.cast_add, Nat.cast_one, zero_add, sub_self, mul_zero, zero_div, zero_mul, one_mul]
        exact mul_nonneg (mul_nonneg (div_nonneg (by linarith only [hkq]) (by norm_num)) hc2_nn) (hb_nn 0)
      | succ s =>
        simp only [Nat.add_sub_cancel, show s + 1 + 1 - 2 = s by omega]
        have hsnn : (0 : ℚ) ≤ ((s + 1 + 1 : ℕ) : ℚ) * (((s + 1 + 1 : ℕ) : ℚ) - 1) / 2 :=
          div_nonneg (mul_nonneg (by positivity) (by push_cast; linarith only [Nat.cast_nonneg (α := ℚ) s])) (by norm_num)
        have h := mul_le_mul_of_nonneg_left (hc_le_b_succ c2 hM2 s) hsnn
        have hsk : ((s + 1 + 1 : ℕ) : ℚ) - 1 ≤ (k : ℚ) - 3 := by
          have h1 : ((s + 1 + 1 + 2 : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast hs
          push_cast at h1 ⊢; linarith only [h1]
        have hbm := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsk (by norm_num : (0 : ℚ) ≤ 2))
          (mul_nonneg (mul_nonneg hc2_nn (Nat.cast_nonneg (s + 1 + 1))) (hb_nn (s + 1)))
        linarith only [h, hbm]
  have hA2_bd : (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * c_q s k +
      (s : ℚ) * ((k : ℚ) + 3 / 2) * c_q (s - 1) k +
      ((s : ℚ) * ((s : ℚ) - 1) / 2) * c_q (s - 2) k ≤
      (((k : ℚ) + 3 / 2) * c1 + ((k : ℚ) - 3) / 2 * c2) * (((k : ℚ) + 1) * b s k + (s : ℚ) * b (s - 1) k) := by
    nlinarith only [ht1, ht2, ht3, hb_nn s, hc2_nn, hkq]
  have hpoly : 3 * (((k : ℚ) + 3 / 2) * c1 + ((k : ℚ) - 3) / 2 * c2) ≤
      (4 * (t : ℚ) - 6) * (2 * (t : ℚ) - 5) := by
    dsimp only [c1, c2]; rw [ht_eq]; interval_cases k <;> norm_num
  have hA1_nn : 0 ≤ ((k : ℚ) + 1) * b s k + (s : ℚ) * b (s - 1) k :=
    add_nonneg (mul_nonneg (by positivity) (hb_nn s)) (mul_nonneg (Nat.cast_nonneg s) (hb_nn (s - 1)))
  nlinarith only [hA2_bd, hpoly, hA1_nn]

private lemma p0_absorb_lemma (k : ℕ) (hk : 4 ≤ k) (φ' : ℕ → ℚ) (hφ0 : φ' 0 = 0)
    (hφ_rec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ' n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ' j / ((n - j + 1 : ℕ) : ℚ))
    (hφ_nn : ∀ n : ℕ, 0 ≤ φ' n)
    (pφ : ℕ → ℕ → ℚ)
    (hpφ0 : ∀ n : ℕ, pφ 0 n = if n = 0 then 1 else 0)
    (hpφ_succ : ∀ s n : ℕ, pφ (s + 1) n = ∑ j ∈ Finset.range (n + 1), pφ s j * φ' (n - j))
    (hpφ_nn : ∀ s n : ℕ, 0 ≤ pφ s n)
    (s : ℕ) (hs : s + 2 ≤ k) (hk5 : 5 ≤ k) :
    let q₁ : ℕ → ℚ := fun n => if 2 ≤ n then ((n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) + 1)) else 0
    let b : ℕ → ℕ → ℚ := fun s n => ∑ j ∈ Finset.range (n + 1), q₁ j * pφ s (n - j)
    let c_q : ℕ → ℕ → ℚ := fun s n => ∑ i ∈ Finset.range (n + 1), q₁ i * ∑ j ∈ Finset.range (n - i + 1), q₁ j * pφ s (n - i - j)
    let α : ℕ → ℕ → ℚ := fun n q => ∏ i ∈ Finset.range q,
      ((4 * ((n + 1 - n / 2 - i : ℕ) : ℚ) - 6) / ((n + 1 - n / 2 - i : ℕ) : ℚ))
    let A1_ub : ℕ → ℚ := fun s => ((k : ℚ) + 1) * b s k + (s : ℚ) * b (s - 1) k
    let A2_ub : ℕ → ℚ := fun s =>
      (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * c_q s k +
        (s : ℚ) * ((k : ℚ) + 3 / 2) * c_q (s - 1) k +
        ((s : ℚ) * ((s : ℚ) - 1) / 2) * c_q (s - 2) k
    (α k 1 ^ 2 / (α k 0 * α k 2)) * A2_ub s - α k 1 * A1_ub s ≤ A2_ub s := by
  intro q₁ b c_q α A1_ub A2_ub
  let H : ℕ → ℚ := fun n => ∑ j ∈ Finset.range n, (1 / ((j + 1 : ℕ) : ℚ))
  have hq₁_nn : ∀ n : ℕ, 0 ≤ q₁ n := fun n => by
    dsimp only [q₁]; split_ifs with h
    · exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))) (by positivity)
    · exact le_rfl
  let m := k / 2
  have hp2m : 2 ≤ m := by omega
  have hR := alpha_ratio_eq k 0 (by omega)
  set t : ℕ := k + 1 - k / 2
  have ht_eq : (k + 1 - k / 2 - 0 : ℕ) = t := rfl
  rw [ht_eq] at hR
  have hR' : α k 1 ^ 2 / (α k 0 * α k 2) = 1 + 3 / ((t : ℚ) * (2 * (t : ℚ) - 5)) := by
    dsimp only at hR; exact hR
  have hα1 : α k 1 = (4 * (t : ℚ) - 6) / (t : ℚ) := by simp [α, t]
  have ht_ge3 : 3 ≤ t := by omega
  have ht_pos : (0 : ℚ) < (t : ℚ) := by positivity
  have h2t5_pos : (0 : ℚ) < 2 * (t : ℚ) - 5 := by
    have ht3 : (3 : ℚ) ≤ (t : ℚ) := Nat.cast_le.mpr ht_ge3; linarith only [ht3]
  rw [hR', hα1]
  suffices (3 / ((t : ℚ) * (2 * (t : ℚ) - 5))) * A2_ub s ≤ ((4 * (t : ℚ) - 6) / (t : ℚ)) * A1_ub s by linarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos ht_pos h2t5_pos) ht_pos]
  suffices 3 * A2_ub s ≤ (4 * (t : ℚ) - 6) * (2 * (t : ℚ) - 5) * A1_ub s by nlinarith
  -- Bound c_q u k ≤ M1 * b u k and c_q u k ≤ M2 * b (u + 1) k!
  have hc_le_b : ∀ (C1 : ℚ), (∀ j : ℕ, 2 ≤ j → j ≤ k → (∑ i ∈ Finset.range (j + 1), q₁ i * q₁ (j - i)) ≤ C1 * q₁ j) →
      ∀ u : ℕ, c_q u k ≤ C1 * b u k := by
    intro C1 hC1 u
    have hcq_eq' : c_q u k = ∑ j ∈ Finset.range (k + 1), (∑ i ∈ Finset.range (j + 1), q₁ i * q₁ (j - i)) * pφ u (k - j) :=
      (conv_assoc q₁ q₁ (pφ u) k).symm
    rw [hcq_eq']; dsimp only [b]; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj; rw [Finset.mem_range] at hj
    by_cases h2 : 2 ≤ j
    · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hC1 j h2 (by omega)) (hpφ_nn _ _)
    · interval_cases j <;> norm_num [Finset.sum_range_succ, q₁]
  have hc_le_b_succ : ∀ (C2 : ℚ), (∀ j : ℕ, j ≤ k → q₁ j ≤ C2 * φ' j) →
      ∀ u : ℕ, c_q u k ≤ C2 * b (u + 1) k := by
    intro C2 hC2 u
    dsimp only [c_q, b]; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i hi; rw [Finset.mem_range] at hi
    rw [← mul_assoc, mul_comm C2 (q₁ i), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hq₁_nn i)
    simp_rw [hpφ_succ]
    rw [conv_comm (pφ u) φ' (k - i), Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj; rw [Finset.mem_range] at hj
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hC2 j (by omega)) (hpφ_nn _ _)
  -- Universal bounds for k ≥ 20: C1 = 2*(H k - 1), C2 = (3/2)*H k!
  have hC1_all : ∀ j : ℕ, 2 ≤ j → j ≤ k → (∑ i ∈ Finset.range (j + 1), q₁ i * q₁ (j - i)) ≤ 2 * (H k - 1) * q₁ j := by
    intro j hj2 hjk
    by_cases h4 : 4 ≤ j
    · have h1 := q1_sq_le_exact j h4
      have hHj : H j ≤ H k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk) fun _ _ _ => by positivity
      have hHj_ub : 2 * H j ≤ (j : ℚ) + 3 := by
        have : ∀ m : ℕ, 1 ≤ m → H m ≤ 1 + ((m : ℚ) - 1) / 2 := by
          intro m hm; induction m, hm using Nat.le_induction with
          | base => simp [H]
          | succ m hm ih =>
            have : H (m + 1) = H m + 1 / ((m + 1 : ℕ) : ℚ) := Finset.sum_range_succ _ m
            have hhalf : 1 / ((m + 1 : ℕ) : ℚ) ≤ 1 / 2 := by
              apply one_div_le_one_div_of_le (by norm_num); exact_mod_cast (show 2 ≤ m + 1 by omega)
            push_cast; linarith
        linarith [this j (by omega)]
      have h2 : (2 / (j : ℚ)) * (H j - 2) ≤ 2 * (H j - 1) * q₁ j := by
        dsimp only [q₁]; rw [if_pos hj2]
        have h4q : (4 : ℚ) ≤ j := by exact_mod_cast h4
        field_simp; nlinarith
      have h3 : 2 * (H j - 1) * q₁ j ≤ 2 * (H k - 1) * q₁ j :=
        mul_le_mul_of_nonneg_right (by linarith) (hq₁_nn j)
      linarith
    · interval_cases j <;> dsimp only [q₁] <;> norm_num [Finset.sum_range_succ]
      · have h2 : (3 / 2 : ℚ) ≤ H k := by
          have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) (Finset.range_mono (by omega : 2 ≤ k)) (fun _ _ _ => by positivity)
          dsimp only [H] at this ⊢; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at this
          norm_num [one_div] at this ⊢; linarith only [this]
        linarith only [h2]
      · have h2 : (3 / 2 : ℚ) ≤ H k := by
          have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) (Finset.range_mono (by omega : 2 ≤ k)) (fun _ _ _ => by positivity)
          dsimp only [H] at this ⊢; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at this
          norm_num [one_div] at this ⊢; linarith only [this]
        linarith only [h2]
  by_cases hk20 : 20 ≤ k
  · have hC2_all : ∀ j : ℕ, j ≤ k → q₁ j ≤ (3 / 2) * H k * φ' j :=
      fun j hjk => p0_absorb_C2 k hk20 φ' hφ0 hφ_rec hφ_nn j hjk
    have hA2_bd : A2_ub s ≤ ((2 * (k : ℚ) + 3) * (H k - 1) + (3 / 4) * ((k : ℚ) - 3) * H k) * A1_ub s := by
      have hb_nn : ∀ u : ℕ, 0 ≤ b u k := fun u => Finset.sum_nonneg fun j _ => mul_nonneg (hq₁_nn j) (hpφ_nn _ _)
      have ht1 : (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * c_q s k ≤
          (2 * (k : ℚ) + 3) * (H k - 1) * (((k : ℚ) + 1) * b s k) := by
        have := mul_le_mul_of_nonneg_left (hc_le_b (2 * (H k - 1)) hC1_all s)
          (by positivity : 0 ≤ ((k : ℚ) + 1) * ((k : ℚ) + 2) / 2)
        have hH1 : 0 ≤ H k - 1 := by
          have h1s : ∑ j ∈ Finset.range 1, (1 : ℚ) / ((j + 1 : ℕ) : ℚ) ≤
              ∑ j ∈ Finset.range k, (1 : ℚ) / ((j + 1 : ℕ) : ℚ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : 1 ≤ k)) (fun _ _ _ => by positivity)
          have h1v : ∑ j ∈ Finset.range 1, (1 : ℚ) / ((j + 1 : ℕ) : ℚ) = 1 := by simp
          dsimp only [H]; linarith only [h1s, h1v]
        have hkq : (20 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk20
        have hc_le : ((k : ℚ) + 2) * (H k - 1) ≤ (2 * (k : ℚ) + 3) * (H k - 1) := by
          nlinarith only [hH1, hkq]
        have hbm := mul_le_mul_of_nonneg_right hc_le (mul_nonneg (by positivity : (0 : ℚ) ≤ (k : ℚ) + 1) (hb_nn s))
        linarith only [this, hbm]
      have ht2 : (s : ℚ) * ((k : ℚ) + 3 / 2) * c_q (s - 1) k ≤
          (2 * (k : ℚ) + 3) * (H k - 1) * ((s : ℚ) * b (s - 1) k) := by
        have := mul_le_mul_of_nonneg_left (hc_le_b (2 * (H k - 1)) hC1_all (s - 1))
          (by positivity : 0 ≤ (s : ℚ) * ((k : ℚ) + 3 / 2))
        linarith only [this]
      have ht3 : ((s : ℚ) * ((s : ℚ) - 1) / 2) * c_q (s - 2) k ≤
          (3 / 4) * ((k : ℚ) - 3) * H k * ((s : ℚ) * b (s - 1) k) := by
        have hHnn : 0 ≤ H k := Finset.sum_nonneg fun _ _ => by positivity
        have hk3 : 0 ≤ (k : ℚ) - 3 := by linarith only [show (20 : ℚ) ≤ (k : ℚ) by exact_mod_cast hk20]
        cases s with
        | zero => simp
        | succ s =>
          cases s with
          | zero =>
            simp only [Nat.cast_add, Nat.cast_one, zero_add, sub_self, mul_zero, zero_div, zero_mul, one_mul]
            exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk3) hHnn) (hb_nn 0)
          | succ s =>
            simp only [Nat.add_sub_cancel, show s + 1 + 1 - 2 = s by omega]
            have hsnn : (0 : ℚ) ≤ ((s + 1 + 1 : ℕ) : ℚ) * (((s + 1 + 1 : ℕ) : ℚ) - 1) / 2 :=
              div_nonneg (mul_nonneg (by positivity) (by push_cast; linarith only [Nat.cast_nonneg (α := ℚ) s])) (by norm_num)
            have h := mul_le_mul_of_nonneg_left (hc_le_b_succ ((3 / 2) * H k) hC2_all s) hsnn
            have hsk : ((s + 1 + 1 : ℕ) : ℚ) - 1 ≤ (k : ℚ) - 3 := by
              have h1 : ((s + 1 + 1 + 2 : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast hs
              push_cast at h1 ⊢; linarith only [h1]
            have hbm := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsk (by norm_num : (0 : ℚ) ≤ 3 / 4)) hHnn)
              (mul_nonneg (Nat.cast_nonneg (s + 1 + 1)) (hb_nn (s + 1)))
            linarith only [h, hbm]
      have hHnn : 0 ≤ H k := Finset.sum_nonneg fun _ _ => by positivity
      have hk3 : 0 ≤ (k : ℚ) - 3 := by linarith only [show (20 : ℚ) ≤ (k : ℚ) by exact_mod_cast hk20]
      have hextra : 0 ≤ (3 / 4) * ((k : ℚ) - 3) * H k * (((k : ℚ) + 1) * b s k) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk3) hHnn) (mul_nonneg (by positivity) (hb_nn s))
      dsimp only [A2_ub, A1_ub]
      linarith only [ht1, ht2, ht3, hextra]
    have hHk_lin : H k ≤ (k : ℚ) / 10 + 2 := by
      have hgen : ∀ m : ℕ, 20 ≤ m → H m ≤ (m : ℚ) / 10 + 2 := by
        intro m hm; induction m, hm using Nat.le_induction with
        | base => dsimp only [H]; norm_num [Finset.sum_range_succ]
        | succ n hn ih =>
          have hstep : H (n + 1) = H n + 1 / ((n + 1 : ℕ) : ℚ) := Finset.sum_range_succ _ n
          have h10 : 1 / ((n + 1 : ℕ) : ℚ) ≤ 1 / 10 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 10 ≤ n + 1 by omega))
          calc H (n + 1) = H n + 1 / ((n : ℚ) + 1) := by simpa only [Nat.cast_add, Nat.cast_one] using hstep
            _ ≤ ((n : ℚ) / 10 + 2) + 1 / 10 := add_le_add ih (by simpa only [Nat.cast_add, Nat.cast_one] using h10)
            _ = ((n : ℚ) + 1) / 10 + 2 := by ring
            _ = ((n + 1 : ℕ) : ℚ) / 10 + 2 := by push_cast; ring
      exact hgen k hk20
    have hpoly : 3 * ((2 * (k : ℚ) + 3) * (H k - 1) + (3 / 4) * ((k : ℚ) - 3) * H k) ≤
        (4 * (t : ℚ) - 6) * (2 * (t : ℚ) - 5) := by
      have ht_lo : (k : ℚ) + 1 ≤ 2 * (t : ℚ) := by exact_mod_cast (show k + 1 ≤ 2 * t by omega)
      have hkq : (20 : ℚ) ≤ k := by exact_mod_cast hk20
      nlinarith
    have hA1_nn : 0 ≤ A1_ub s := add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => mul_nonneg (hq₁_nn j) (hpφ_nn _ _)))
      (mul_nonneg (Nat.cast_nonneg s) (Finset.sum_nonneg fun j _ => mul_nonneg (hq₁_nn j) (hpφ_nn _ _)))
    nlinarith
  · exact p0_absorb_small k hk5 (by omega) φ' hφ0 hφ_rec hφ_nn pφ hpφ_nn s hs q₁ rfl hq₁_nn b rfl c_q rfl hc_le_b hc_le_b_succ t rfl

private lemma p0_absorb_k4 (φ' : ℕ → ℚ) (hφ0 : φ' 0 = 0)
    (hφ_rec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ' n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ' j / ((n - j + 1 : ℕ) : ℚ))
    (pφ : ℕ → ℕ → ℚ)
    (hpφ0 : ∀ n : ℕ, pφ 0 n = if n = 0 then 1 else 0)
    (hpφ_succ : ∀ s n : ℕ, pφ (s + 1) n = ∑ j ∈ Finset.range (n + 1), pφ s j * φ' (n - j))
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r + 2 ≤ 4) :
    let q₁ : ℕ → ℚ := fun n => if 2 ≤ n then ((n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) + 1)) else 0
    let b : ℕ → ℕ → ℚ := fun s n => ∑ j ∈ Finset.range (n + 1), q₁ j * pφ s (n - j)
    let c_q : ℕ → ℕ → ℚ := fun s n => ∑ i ∈ Finset.range (n + 1), q₁ i * ∑ j ∈ Finset.range (n - i + 1), q₁ j * pφ s (n - i - j)
    let A1_ub : ℕ → ℚ := fun s => ((4 : ℚ) + 1) * b s 4 + (s : ℚ) * b (s - 1) 4
    let A2_ub : ℕ → ℚ := fun s =>
      (((4 : ℚ) + 1) * ((4 : ℚ) + 2) / 2) * c_q s 4 +
        (s : ℚ) * ((4 : ℚ) + 3 / 2) * c_q (s - 1) 4 +
        ((s : ℚ) * ((s : ℚ) - 1) / 2) * c_q (s - 2) 4
    2 * A2_ub r - 2 * A1_ub r ≤ A2_ub r := by
  intro q₁ b c_q A1_ub A2_ub
  have hv1' := hφ_rec 1 (by omega); norm_num at hv1'
  have hv1 : φ' 1 = 1 / 2 := by linarith only [hv1']
  have h2r := hφ_rec 2 (by omega); rw [show Finset.Ico (1 : ℕ) 2 = {1} by decide] at h2r; norm_num [hv1] at h2r
  have hv2 : φ' 2 = 5 / 24 := by linarith only [h2r]
  have h3r := hφ_rec 3 (by omega); rw [show Finset.Ico (1 : ℕ) 3 = {1, 2} by decide] at h3r; norm_num [hv1, hv2] at h3r
  have hv3 : φ' 3 = 1 / 8 := by linarith only [h3r]
  have h4r := hφ_rec 4 (by omega); rw [show Finset.Ico (1 : ℕ) 4 = {1, 2, 3} by decide] at h4r; norm_num [hv1, hv2, hv3] at h4r
  have hv4 : φ' 4 = 251 / 2880 := by linarith only [h4r]
  have hr12 : r = 1 ∨ r = 2 := by omega
  rcases hr12 with rfl | rfl <;>
    (dsimp only [A2_ub, A1_ub, b, c_q, q₁]; simp_rw [hpφ_succ, hpφ0]; norm_num [Finset.sum_range_succ, hφ0, hv1, hv2, hv3, hv4])

private lemma p0_phi_exists_pos :
    ∃ φ' : ℕ → ℚ, φ' 0 = 0 ∧
      (∀ n : ℕ, 1 ≤ n →
        (n : ℚ) * φ' n = (n : ℚ) / ((n : ℚ) + 1) -
          ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ' j / ((n - j + 1 : ℕ) : ℚ)) ∧
      (∀ n : ℕ, 1 ≤ n → 0 < φ' n) := by
  let build : ℕ → ℕ → ℚ := Nat.rec (fun _ => 0) fun m prev j =>
    if j ≤ m then prev j
    else if j = m + 1 then ((j : ℚ) / ((j : ℚ) + 1) -
      ∑ i ∈ Finset.Ico 1 j, (i : ℚ) * prev i / ((j - i + 1 : ℕ) : ℚ)) / (j : ℚ)
    else 0
  have hagree : ∀ m n j : ℕ, j ≤ m → m ≤ n → build n j = build m j := by
    intro m n j hjm hmn; induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      change (if j ≤ n then build n j else _) = build m j
      rw [if_pos (by omega), ih]
  let φ' : ℕ → ℚ := fun n => build n n
  have hφ0 : φ' 0 = 0 := by simp [φ', build]
  have hφ_rec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ' n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ' j / ((n - j + 1 : ℕ) : ℚ) := by
    intro n hn; cases n with
    | zero => omega
    | succ m =>
      dsimp only [φ']
      have hstep : build (m + 1) (m + 1) = (((m + 1 : ℕ) : ℚ) / (((m + 1 : ℕ) : ℚ) + 1) -
          ∑ i ∈ Finset.Ico 1 (m + 1), (i : ℚ) * build m i / ((m + 1 - i + 1 : ℕ) : ℚ)) / ((m + 1 : ℕ) : ℚ) := by
        change (if m + 1 ≤ m then build m (m + 1) else if m + 1 = m + 1 then _ else 0) = _
        rw [if_neg (by omega), if_pos rfl]
      rw [hstep, mul_div_cancel₀ _ (by positivity)]
      congr 1; apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_Ico] at hi
      rw [hagree i m i le_rfl (by omega)]
  refine ⟨φ', hφ0, hφ_rec, fun n hn => ?_⟩
  have hint := u_eq_integral φ' hφ0 hφ_rec n
  rw [if_neg (by omega : n ≠ 0)] at hint
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, ∏ j ∈ Finset.Icc 1 n, (1 - t / (j : ℝ)) := by
    apply intervalIntegral.integral_pos zero_lt_one
    · exact (cont_P n).continuousOn
    · intro t ⟨_, ht1⟩
      apply Finset.prod_nonneg; intro j hj; rw [Finset.mem_Icc] at hj
      have : t / (j : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (show 0 < j by omega))]
        exact le_trans ht1 (by exact_mod_cast hj.1)
      linarith
    · exact ⟨1 / 2, by norm_num, Finset.prod_pos fun j hj => by
        rw [Finset.mem_Icc] at hj
        have : (1 / 2 : ℝ) / (j : ℝ) < 1 := by
          rw [div_lt_one (by exact_mod_cast (show 0 < j by omega))]
          linarith [show (1 : ℝ) ≤ j by exact_mod_cast hj.1]
        linarith⟩
  have hmul_pos : 0 < (n : ℝ) * (Rat.cast (φ' n) : ℝ) := by rw [hint]; exact hint_pos
  exact Rat.cast_pos (K := ℝ).mp (pos_of_mul_pos_right hmul_pos (by positivity))

private lemma p0_r0_k456 (φ' : ℕ → ℚ)
    (hφ_rec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ' n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ' j / ((n - j + 1 : ℕ) : ℚ))
    (k : ℕ) (hk4 : 4 ≤ k) (hk6 : k ≤ 6) (M20 : ℚ)
    (hM20 : M20 ≤ (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) *
      ∑ i ∈ Finset.range (k + 1),
        (if 2 ≤ i then ((i : ℚ) - 1) / ((i : ℚ) * ((i : ℚ) + 1)) else 0) *
        (if 2 ≤ k - i then (((k - i : ℕ) : ℚ) - 1) / (((k - i : ℕ) : ℚ) * (((k - i : ℕ) : ℚ) + 1)) else 0)) :
    let α : ℕ → ℕ → ℚ := fun n q => ∏ i ∈ Finset.range q,
      ((4 * ((n + 1 - n / 2 - i : ℕ) : ℚ) - 6) / ((n + 1 - n / 2 - i : ℕ) : ℚ))
    let A1 : ℚ := ((k : ℚ) - 1) / (k : ℚ)
    let B : ℚ := φ' k
    let E : ℚ := ∑ j ∈ Finset.Ico 1 k, φ' j * φ' (k - j)
    let B1 : ℚ := ((k : ℚ) + 1) * (∑ j ∈ Finset.Ico 2 k,
        (((j : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) + 1))) * φ' (k - j)) +
      ((k : ℚ) - 1) / ((k : ℚ) * ((k : ℚ) + 1))
    E - 2 * (B / A1) * B1 + (B / A1) ^ 2 * ((α k 1 ^ 2 / (α k 0 * α k 2)) * M20 - α k 1 * A1) ≤ 0 := by
  intro α A1 B E B1
  have h1 := hφ_rec 1 (by omega); norm_num at h1
  have hv1 : φ' 1 = 1 / 2 := by linarith
  have h2' := hφ_rec 2 (by omega)
  rw [show Finset.Ico (1 : ℕ) 2 = {1} by decide] at h2'; norm_num [hv1] at h2'
  have hv2 : φ' 2 = 5 / 24 := by linarith
  have h3' := hφ_rec 3 (by omega)
  rw [show Finset.Ico (1 : ℕ) 3 = {1, 2} by decide] at h3'; norm_num [hv1, hv2] at h3'
  have hv3 : φ' 3 = 1 / 8 := by linarith
  have h4' := hφ_rec 4 (by omega)
  rw [show Finset.Ico (1 : ℕ) 4 = {1, 2, 3} by decide] at h4'; norm_num [hv1, hv2, hv3] at h4'
  have hv4 : φ' 4 = 251 / 2880 := by linarith
  have h5' := hφ_rec 5 (by omega)
  rw [show Finset.Ico (1 : ℕ) 5 = {1, 2, 3, 4} by decide] at h5'; norm_num [hv1, hv2, hv3, hv4] at h5'
  have hv5 : φ' 5 = 19 / 288 := by linarith
  have h6' := hφ_rec 6 (by omega)
  rw [show Finset.Ico (1 : ℕ) 6 = {1, 2, 3, 4, 5} by decide] at h6'; norm_num [hv1, hv2, hv3, hv4, hv5] at h6'
  have hv6 : φ' 6 = 19087 / 362880 := by linarith
  dsimp only [A1, B, E, B1]
  interval_cases k
  · have hR4 : α 4 1 ^ 2 / (α 4 0 * α 4 2) = 2 := by norm_num [α]
    have hα14 : α 4 1 = 2 := by norm_num [α]
    have hE4 : ∑ j ∈ Finset.Ico (1 : ℕ) 4, φ' j * φ' (4 - j) = 97 / 576 := by
      rw [show Finset.Ico (1 : ℕ) 4 = {1, 2, 3} by decide]; norm_num [hv1, hv2, hv3]
    have hB14 : ((4 : ℚ) + 1) * (∑ j ∈ Finset.Ico (2 : ℕ) 4, (((j : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) + 1))) * φ' (4 - j)) +
        ((4 : ℚ) - 1) / ((4 : ℚ) * ((4 : ℚ) + 1)) = 533 / 720 := by
      rw [show Finset.Ico (2 : ℕ) 4 = {2, 3} by decide]; norm_num [hv1, hv2]
    have hM : M20 ≤ 5 / 12 := by
      rw [show Finset.range 5 = {0, 1, 2, 3, 4} by decide] at hM20; norm_num at hM20; exact hM20
    simp only [Nat.cast_ofNat]
    rw [hR4, hα14, hE4, hB14, hv4]; norm_num; nlinarith [hM]
  · have hR5 : α 5 1 ^ 2 / (α 5 0 * α 5 2) = 5 / 4 := by norm_num [α]
    have hα15 : α 5 1 = 5 / 2 := by norm_num [α]
    have hE5 : ∑ j ∈ Finset.Ico (1 : ℕ) 5, φ' j * φ' (5 - j) = 401 / 2880 := by
      rw [show Finset.Ico (1 : ℕ) 5 = {1, 2, 3, 4} by decide]; norm_num [hv1, hv2, hv3, hv4]
    have hB15 : ((5 : ℚ) + 1) * (∑ j ∈ Finset.Ico (2 : ℕ) 5, (((j : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) + 1))) * φ' (5 - j)) +
        ((5 : ℚ) - 1) / ((5 : ℚ) * ((5 : ℚ) + 1)) = 11 / 12 := by
      rw [show Finset.Ico (2 : ℕ) 5 = {2, 3, 4} by decide]; norm_num [hv1, hv2, hv3]
    have hM : M20 ≤ 7 / 6 := by
      rw [show Finset.range 6 = {0, 1, 2, 3, 4, 5} by decide] at hM20; norm_num at hM20; exact hM20
    simp only [Nat.cast_ofNat]
    rw [hR5, hα15, hE5, hB15, hv5]; norm_num; nlinarith [hM]
  · have hR6 : α 6 1 ^ 2 / (α 6 0 * α 6 2) = 5 / 4 := by norm_num [α]
    have hα16 : α 6 1 = 5 / 2 := by norm_num [α]
    have hE6 : ∑ j ∈ Finset.Ico (1 : ℕ) 6, φ' j * φ' (6 - j) = 815 / 6912 := by
      rw [show Finset.Ico (1 : ℕ) 6 = {1, 2, 3, 4, 5} by decide]; norm_num [hv1, hv2, hv3, hv4, hv5]
    have hB16 : ((6 : ℚ) + 1) * (∑ j ∈ Finset.Ico (2 : ℕ) 6, (((j : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) + 1))) * φ' (6 - j)) +
        ((6 : ℚ) - 1) / ((6 : ℚ) * ((6 : ℚ) + 1)) = 127247 / 120960 := by
      rw [show Finset.Ico (2 : ℕ) 6 = {2, 3, 4, 5} by decide]; norm_num [hv1, hv2, hv3, hv4]
    have hM : M20 ≤ 98 / 45 := by
      rw [show Finset.range 7 = {0, 1, 2, 3, 4, 5, 6} by decide] at hM20; norm_num at hM20; exact hM20
    simp only [Nat.cast_ofNat]
    rw [hR6, hα16, hE6, hB16, hv6]; norm_num; nlinarith [hM]

private lemma p0_r0_k7 (φ' : ℕ → ℚ)
    (hφ_rec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ' n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ' j / ((n - j + 1 : ℕ) : ℚ)) :
    let H : ℕ → ℚ := fun m => ∑ j ∈ Finset.range m, (1 / ((j + 1 : ℕ) : ℚ))
    (∑ j ∈ Finset.Ico (1 : ℕ) 7, φ' j * φ' (7 - j)) -
      2 * (φ' 7 / (((7 : ℚ) - 1) / (7 : ℚ))) *
        (((7 : ℚ) + 1) * (∑ j ∈ Finset.Ico (2 : ℕ) 7,
            (((j : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) + 1))) * φ' (7 - j)) +
          ((7 : ℚ) - 1) / ((7 : ℚ) * ((7 : ℚ) + 1))) +
      (φ' 7 / (((7 : ℚ) - 1) / (7 : ℚ))) ^ 2 *
        ((((7 : ℚ) + 1) * ((7 : ℚ) + 2) / (7 : ℚ)) * (H 7 - 2)) ≤ 0 := by
  intro H
  have h1 := hφ_rec 1 (by omega); norm_num at h1
  have hv1 : φ' 1 = 1 / 2 := by linarith
  have h2' := hφ_rec 2 (by omega)
  rw [show Finset.Ico (1 : ℕ) 2 = {1} by decide] at h2'; norm_num [hv1] at h2'
  have hv2 : φ' 2 = 5 / 24 := by linarith
  have h3' := hφ_rec 3 (by omega)
  rw [show Finset.Ico (1 : ℕ) 3 = {1, 2} by decide] at h3'; norm_num [hv1, hv2] at h3'
  have hv3 : φ' 3 = 1 / 8 := by linarith
  have h4' := hφ_rec 4 (by omega)
  rw [show Finset.Ico (1 : ℕ) 4 = {1, 2, 3} by decide] at h4'; norm_num [hv1, hv2, hv3] at h4'
  have hv4 : φ' 4 = 251 / 2880 := by linarith
  have h5' := hφ_rec 5 (by omega)
  rw [show Finset.Ico (1 : ℕ) 5 = {1, 2, 3, 4} by decide] at h5'; norm_num [hv1, hv2, hv3, hv4] at h5'
  have hv5 : φ' 5 = 19 / 288 := by linarith
  have h6' := hφ_rec 6 (by omega)
  rw [show Finset.Ico (1 : ℕ) 6 = {1, 2, 3, 4, 5} by decide] at h6'; norm_num [hv1, hv2, hv3, hv4, hv5] at h6'
  have hv6 : φ' 6 = 19087 / 362880 := by linarith
  have h7' := hφ_rec 7 (by omega)
  rw [show Finset.Ico (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6} by decide] at h7'; norm_num [hv1, hv2, hv3, hv4, hv5, hv6] at h7'
  have hv7 : φ' 7 = 751 / 17280 := by linarith
  rw [show Finset.Ico (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6} by decide, show Finset.Ico (2 : ℕ) 7 = {2, 3, 4, 5, 6} by decide]
  dsimp only [H]; rw [show Finset.range 7 = {0, 1, 2, 3, 4, 5, 6} by decide]
  norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7]

private lemma p0_r0_ge7 (φ' : ℕ → ℚ) (hφ0 : φ' 0 = 0)
    (hφ_rec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ' n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ' j / ((n - j + 1 : ℕ) : ℚ))
    (k : ℕ) (hk7 : 7 ≤ k) :
    let H : ℕ → ℚ := fun m => ∑ j ∈ Finset.range m, (1 / ((j + 1 : ℕ) : ℚ))
    let A1 : ℚ := ((k : ℚ) - 1) / (k : ℚ)
    let B : ℚ := φ' k
    let E : ℚ := ∑ j ∈ Finset.Ico 1 k, φ' j * φ' (k - j)
    let B1 : ℚ := ((k : ℚ) + 1) * (∑ j ∈ Finset.Ico 2 k,
        (((j : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) + 1))) * φ' (k - j)) +
      ((k : ℚ) - 1) / ((k : ℚ) * ((k : ℚ) + 1))
    let A2 : ℚ := (((k : ℚ) + 1) * ((k : ℚ) + 2) / (k : ℚ)) * (H k - 2)
    E - 2 * (B / A1) * B1 + (B / A1) ^ 2 * A2 ≤ 0 := by
  by_cases hk8 : k < 8
  · have hkeq : k = 7 := by omega
    subst hkeq; exact p0_r0_k7 φ' hφ_rec
  · obtain ⟨h45, h100_bd, _, hmid⟩ := p0_r0_table φ' hφ0 hφ_rec
    by_cases hk100 : k < 100
    · exact hmid k (by omega) (by omega)
    · have hsum_cast : ∀ m : ℕ,
          Rat.cast (∑ j ∈ Finset.range m, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) =
            ∑ j ∈ Finset.range m, (Rat.cast (1 : ℚ) : ℝ) / Rat.cast ((j + 1 : ℕ) : ℚ) := by
        intro m; rw [Rat.cast_sum]; apply Finset.sum_congr rfl; intro j _; rw [Rat.cast_div]
      dsimp only at h45 h100_bd
      rw [hsum_cast 45] at h45
      rw [hsum_cast 100] at h100_bd
      exact p0_r0_large φ' hφ0 hφ_rec h45 h100_bd k (by omega)

private lemma p0_rge1_psd (A B E A1 B1 A2ub A2eff : ℚ)
    (hA_pos : 0 < A) (hd1 : 0 ≤ B ^ 2 - A * E) (hd2 : 0 ≤ A1 ^ 2 - A * A2ub)
    (hdet : (A1 * B - A * B1) ^ 2 ≤ (B ^ 2 - A * E) * (A1 ^ 2 - A * A2ub))
    (hA2eff_le : A2eff ≤ A2ub)
    (x' z' : ℚ) (hxz' : A * x' + B = A1 * z') :
    A * x' ^ 2 + 2 * B * x' + E - 2 * z' * (A1 * x' + B1) + A2eff * z' ^ 2 ≤ 0 := by
  have hle : A * A2eff ≤ A * A2ub := mul_le_mul_of_nonneg_left hA2eff_le hA_pos.le
  have hd2' : 0 ≤ A1 ^ 2 - A * A2eff := by linarith only [hd2, hle]
  have hdet' : (A1 * B - A * B1) ^ 2 ≤ (B ^ 2 - A * E) * (A1 ^ 2 - A * A2eff) := by
    have := mul_le_mul_of_nonneg_left (show A1 ^ 2 - A * A2ub ≤ A1 ^ 2 - A * A2eff by linarith only [hle]) hd1
    linarith only [hdet, this]
  exact psd_to_quad A B E A1 B1 A2eff hA_pos hd1 hd2' hdet' x' z' hxz'

private lemma p0_M_bounds (k : ℕ) (hk : 4 ≤ k)
    (φ' : ℕ → ℚ) (hφ0 : φ' 0 = 0)
    (hφ_rec : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * φ' n = (n : ℚ) / ((n : ℚ) + 1) -
        ∑ j ∈ Finset.Ico 1 n, (j : ℚ) * φ' j / ((n - j + 1 : ℕ) : ℚ))
    (g : ℕ → ℕ → Polynomial ℚ) (hg00 : g 0 0 = 1)
    (hg0_rec : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (g 0 (n + 1)) =
      (X + 1) * g 0 (n + 1) + (X + C ((n : ℚ) + 1)) * taylor 1 (g 0 n))
    (hg_low : ∀ n p : ℕ, 2 * (p + 1) ≤ n + 1 →
      C (2 * ((n : ℚ) + 1 - 2 * (p : ℚ))) * g p (n + 1) + C ((p : ℚ) + 1) * g (p + 1) (n + 1) =
        (X + C (n : ℚ)) * taylor 1 (g p n))
    (pφ : ℕ → ℕ → ℚ)
    (hpφ0 : ∀ n : ℕ, pφ 0 n = if n = 0 then 1 else 0)
    (hpφ_succ : ∀ s n : ℕ, pφ (s + 1) n = ∑ j ∈ Finset.range (n + 1), pφ s j * φ' (n - j))
    (hpφ_zero : ∀ s n : ℕ, n < s → pφ s n = 0)
    (hpφ_nn : ∀ s n : ℕ, 0 ≤ pφ s n) :
    let q₁ : ℕ → ℚ := fun n => if 2 ≤ n then ((n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) + 1)) else 0
    let b : ℕ → ℕ → ℚ := fun s n => ∑ j ∈ Finset.range (n + 1), q₁ j * pφ s (n - j)
    let c_q : ℕ → ℕ → ℚ := fun s n =>
      ∑ i ∈ Finset.range (n + 1), q₁ i * ∑ j ∈ Finset.range (n - i + 1), q₁ j * pφ s (n - i - j)
    let M := fun q s : ℕ => if q ≤ k / 2 then (s.factorial : ℚ) * (g q k).coeff s else 0
    (∀ s : ℕ, M 0 s = pφ s k) ∧
    (∀ s : ℕ, M 1 s = ((k : ℚ) + 1) * b s k + (s : ℚ) * b (s - 1) k) ∧
    (∀ s : ℕ, M 2 s ≤
      (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * c_q s k +
        (s : ℚ) * ((k : ℚ) + 3 / 2) * c_q (s - 1) k +
        ((s : ℚ) * ((s : ℚ) - 1) / 2) * c_q (s - 2) k) := by
  intro q₁ b c_q M
  let H : ℕ → ℚ := fun n => ∑ j ∈ Finset.range n, (1 / ((j + 1 : ℕ) : ℚ))
  let f₂ : ℕ → ℚ := fun n => if 2 ≤ n then
    (((n : ℚ) + 1) * H n - 3 * (n : ℚ) + 2 - 1 / (n : ℚ)) / ((n : ℚ) * ((n : ℚ) + 1)) else 0
  let m := k / 2
  obtain ⟨hg0_cf, hg1_cf, hg2_cf⟩ := g012_formulas φ' hφ0 hφ_rec g hg00 hg0_rec hg_low pφ hpφ0 hpφ_succ hpφ_zero
  refine ⟨?_, ?_, ?_⟩
  · intro s; dsimp only [M]; rw [if_pos (by omega : 0 ≤ k / 2), hg0_cf k, finsetSum_coeff]
    by_cases hs : s ≤ k
    · rw [Finset.sum_eq_single s]
      · simp [mul_div_cancel₀ _ (by positivity : (s.factorial : ℚ) ≠ 0)]
      · intro i _ hi; simp [hi.symm]
      · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
    · rw [Finset.sum_eq_zero fun i hi => by simp [show s ≠ i by rw [Finset.mem_range] at hi; omega]]
      simp [hpφ_zero s k (by omega)]
  · intro s; dsimp only [M]; rw [if_pos (by omega : 1 ≤ k / 2), hg1_cf k (by omega)]
    rw [add_mul, coeff_add, coeff_C_mul]
    have hce : ∀ t : ℕ, (∑ i ∈ Finset.range (k + 1), C (b i k / (i.factorial : ℚ)) * X ^ i).coeff t =
        b t k / (t.factorial : ℚ) := by
      intro t; rw [finsetSum_coeff]
      by_cases ht : t ≤ k
      · rw [Finset.sum_eq_single t]
        · simp
        · intro i _ hi; simp [hi.symm]
        · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
      · rw [Finset.sum_eq_zero fun i hi => by simp [show t ≠ i by rw [Finset.mem_range] at hi; omega]]
        symm; apply div_eq_zero_iff.mpr; left; dsimp only [b]
        exact Finset.sum_eq_zero fun j _ => by simp [hpφ_zero t (k - j) (by omega)]
    cases s with
    | zero => rw [coeff_X_mul_zero, zero_add, hce 0]; simp
    | succ s => rw [coeff_X_mul, hce (s + 1), hce s, Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; field_simp; ring
  · intro s; dsimp only [M]; rw [if_pos (by omega : 2 ≤ k / 2), hg2_cf k (by omega)]
    have hce : ∀ (F : ℕ → ℚ) (t : ℕ),
        (∑ i ∈ Finset.range (k + 1), C (F i / (i.factorial : ℚ)) * X ^ i).coeff t =
          if t ≤ k then F t / (t.factorial : ℚ) else 0 := by
      intro F t; rw [finsetSum_coeff]
      by_cases ht : t ≤ k
      · rw [if_pos ht, Finset.sum_eq_single t]
        · simp
        · intro i _ hi; simp [hi.symm]
        · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
      · rw [if_neg ht]; exact Finset.sum_eq_zero fun i hi => by simp [show t ≠ i by rw [Finset.mem_range] at hi; omega]
    have hcf2_nn : ∀ t : ℕ, 0 ≤ (∑ j ∈ Finset.range (k + 1), f₂ j * pφ t (k - j)) :=
      fun t => Finset.sum_nonneg fun j _ => mul_nonneg (f2_nonneg j) (hpφ_nn _ _)
    have hcq_ce : ∀ t : ℕ, (∑ i ∈ Finset.range (k + 1), C (c_q i k / (i.factorial : ℚ)) * X ^ i).coeff t =
        c_q t k / (t.factorial : ℚ) := by
      intro t; rw [hce]
      by_cases ht : t ≤ k
      · rw [if_pos ht]
      · rw [if_neg ht]; symm; apply div_eq_zero_iff.mpr; left; dsimp only [c_q]
        exact Finset.sum_eq_zero fun i _ => by
          rw [Finset.sum_eq_zero fun j _ => by rw [hpφ_zero t (k - i - j) (by omega), mul_zero], mul_zero]
    have hneg_f2 : 0 ≤ ((X + C ((k : ℚ) + 1)) * ∑ i ∈ Finset.range (k + 1),
        C ((∑ j ∈ Finset.range (k + 1), f₂ j * pφ i (k - j)) / (i.factorial : ℚ)) * X ^ i).coeff s := by
      rw [add_mul, coeff_add, coeff_C_mul]
      have h1 : 0 ≤ ((k : ℚ) + 1) * (if s ≤ k then (∑ j ∈ Finset.range (k + 1), f₂ j * pφ s (k - j)) / (s.factorial : ℚ) else 0) := by
        split_ifs
        · exact mul_nonneg (by positivity) (div_nonneg (hcf2_nn s) (by positivity))
        · exact by simp
      have h2 : 0 ≤ (X * ∑ i ∈ Finset.range (k + 1),
          C ((∑ j ∈ Finset.range (k + 1), f₂ j * pφ i (k - j)) / (i.factorial : ℚ)) * X ^ i).coeff s := by
        cases s with
        | zero => simp
        | succ s =>
          rw [coeff_X_mul, hce]; split_ifs
          · exact div_nonneg (hcf2_nn s) (by positivity)
          · exact le_rfl
      rw [hce]; linarith
    rw [mul_sub, coeff_sub]
    have hpos_part : (s.factorial : ℚ) * ((X + C ((k : ℚ) + 1)) * (C (1 / 2) * (X + C ((k : ℚ) + 2)) *
        ∑ i ∈ Finset.range (k + 1), C (c_q i k / (i.factorial : ℚ)) * X ^ i)).coeff s =
        (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * c_q s k +
          (s : ℚ) * ((k : ℚ) + 3 / 2) * c_q (s - 1) k +
          ((s : ℚ) * ((s : ℚ) - 1) / 2) * c_q (s - 2) k := by
      have hpoly : (X + C ((k : ℚ) + 1)) * (C (1 / 2) * (X + C ((k : ℚ) + 2)) *
          ∑ i ∈ Finset.range (k + 1), C (c_q i k / (i.factorial : ℚ)) * X ^ i) =
          C (1 / 2) * (X * (X * ∑ i ∈ Finset.range (k + 1), C (c_q i k / (i.factorial : ℚ)) * X ^ i)) +
          C ((k : ℚ) + 3 / 2) * (X * ∑ i ∈ Finset.range (k + 1), C (c_q i k / (i.factorial : ℚ)) * X ^ i) +
          C (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * (∑ i ∈ Finset.range (k + 1), C (c_q i k / (i.factorial : ℚ)) * X ^ i) := by
        have hc1 : C ((k : ℚ) + 3 / 2) = C (1 / 2 : ℚ) * (C ((k : ℚ) + 1) + C ((k : ℚ) + 2)) := by
          rw [← map_add, ← map_mul]; congr 1; ring
        have hc2 : C (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) = C (1 / 2 : ℚ) * (C ((k : ℚ) + 1) * C ((k : ℚ) + 2)) := by
          rw [← map_mul, ← map_mul]; congr 1; ring
        rw [hc1, hc2]; ring
      rw [hpoly]; simp only [coeff_add, coeff_C_mul]
      rcases s with _ | _ | s
      · simp [hcq_ce]
      · simp [coeff_X_mul, hcq_ce, Nat.factorial_succ]; ring
      · simp only [coeff_X_mul, hcq_ce,
          show s + 2 - 2 = s by omega, show s + 2 - 1 = s + 1 by omega,
          Nat.factorial_succ]
        push_cast; field_simp; ring
    have : 0 ≤ (s.factorial : ℚ) * ((X + C ((k : ℚ) + 1)) * ∑ i ∈ Finset.range (k + 1),
        C ((∑ j ∈ Finset.range (k + 1), f₂ j * pφ i (k - j)) / (i.factorial : ℚ)) * X ^ i).coeff s :=
      mul_nonneg (by positivity) hneg_f2
    linarith

private lemma p0_case_close (h1 : H1) (k r : ℕ) (hk : 4 ≤ k) (hr : r + 2 ≤ k)
    (g : ℕ → ℕ → Polynomial ℚ) (hg00 : g 0 0 = 1)
    (hg0_rec : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (g 0 (n + 1)) =
      (X + 1) * g 0 (n + 1) + (X + C ((n : ℚ) + 1)) * taylor 1 (g 0 n))
    (hg_low : ∀ n p : ℕ, 2 * (p + 1) ≤ n + 1 →
      C (2 * ((n : ℚ) + 1 - 2 * (p : ℚ))) * g p (n + 1) + C ((p : ℚ) + 1) * g (p + 1) (n + 1) =
        (X + C (n : ℚ)) * taylor 1 (g p n))
    (x' z' : ℚ)
    (hxz' : ((r.factorial : ℚ) * (g 0 k).coeff r) * x' + (((r + 1).factorial : ℚ) * (g 0 k).coeff (r + 1)) =
      ((r.factorial : ℚ) * (g 1 k).coeff r) * z') :
    let α : ℕ → ℕ → ℚ := fun n q => ∏ i ∈ Finset.range q,
      ((4 * ((n + 1 - n / 2 - i : ℕ) : ℚ) - 6) / ((n + 1 - n / 2 - i : ℕ) : ℚ))
    let M := fun q s : ℕ => if q ≤ k / 2 then (s.factorial : ℚ) * (g q k).coeff s else 0
    let A2eff : ℚ := (if 2 ≤ k / 2 then (α k 1 ^ 2 / (α k 0 * α k 2)) * M 2 r else 0) - α k 1 * M 1 r
    M 0 r * x' ^ 2 + 2 * M 0 (r + 1) * x' + M 0 (r + 2) - 2 * z' * (M 1 r * x' + M 1 (r + 1)) + A2eff * z' ^ 2 ≤ 0 := by
  intro α M A2eff
  let m := k / 2
  have hα_pos : ∀ q : ℕ, q ≤ m → 0 < α k q := fun q hq =>
    Finset.prod_pos fun i hi => by
      rw [Finset.mem_range] at hi
      have hge2 : 2 ≤ k + 1 - k / 2 - i := by omega
      have hq2 : (2 : ℚ) ≤ ((k + 1 - k / 2 - i : ℕ) : ℚ) := Nat.cast_le.mpr hge2
      exact div_pos (by linarith only [hq2]) (by linarith only [hq2])
  obtain ⟨φ', hφ0, hφ_rec, hφ_pos⟩ := p0_phi_exists_pos
  have hφ_nn : ∀ n : ℕ, 0 ≤ φ' n := fun n => by
    by_cases h : n = 0
    · simp [h, hφ0]
    · exact (hφ_pos n (by omega)).le
  let q₁ : ℕ → ℚ := fun n => if 2 ≤ n then ((n : ℚ) - 1) / ((n : ℚ) * ((n : ℚ) + 1)) else 0
  let H : ℕ → ℚ := fun n => ∑ j ∈ Finset.range n, (1 / ((j + 1 : ℕ) : ℚ))
  let pφ : ℕ → ℕ → ℚ := Nat.rec (motive := fun _ => ℕ → ℚ) (fun n => if n = 0 then 1 else 0)
    (fun _ prev n => ∑ j ∈ Finset.range (n + 1), prev j * φ' (n - j))
  have hpφ0 : ∀ n : ℕ, pφ 0 n = if n = 0 then 1 else 0 := fun _ => rfl
  have hpφ_succ : ∀ s n : ℕ, pφ (s + 1) n = ∑ j ∈ Finset.range (n + 1), pφ s j * φ' (n - j) := fun _ _ => rfl
  let b : ℕ → ℕ → ℚ := fun s n => ∑ j ∈ Finset.range (n + 1), q₁ j * pφ s (n - j)
  let c_q : ℕ → ℕ → ℚ := fun s n =>
    ∑ i ∈ Finset.range (n + 1), q₁ i * ∑ j ∈ Finset.range (n - i + 1), q₁ j * pφ s (n - i - j)
  have hpφ_zero : ∀ s n : ℕ, n < s → pφ s n = 0 := by
    intro s; induction s with
    | zero => intro n h; omega
    | succ s ih =>
      intro n hn; rw [hpφ_succ]
      apply Finset.sum_eq_zero; intro j hj; rw [Finset.mem_range] at hj
      by_cases hjs : j < s
      · simp [ih j hjs]
      · have : n - j = 0 := by omega
        simp [this, hφ0]
  have hpφ_nn : ∀ s n : ℕ, 0 ≤ pφ s n := by
    intro s; induction s with
    | zero => intro n; rw [hpφ0]; split_ifs <;> norm_num
    | succ s ih =>
      intro n; rw [hpφ_succ]; exact Finset.sum_nonneg fun j _ => mul_nonneg (ih j) (hφ_nn _)
  have hpφ_pos : ∀ s n : ℕ, 1 ≤ s → s ≤ n → 0 < pφ s n := by
    intro s; induction s with
    | zero => intro _ h; omega
    | succ s ih =>
      intro n _ hsn
      cases s with
      | zero =>
        rw [hpφ_succ]; simp_rw [hpφ0]
        rw [Finset.sum_eq_single 0]
        · simpa using hφ_pos n (by omega)
        · intro j _ hj; simp [hj]
        · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
      | succ s =>
        rw [show pφ (s + 1 + 1) n = ∑ j ∈ Finset.range (n + 1), pφ (s + 1) j * φ' (n - j) from hpφ_succ (s + 1) n]
        refine lt_of_lt_of_le (mul_pos (ih (n - 1) (by omega) (by omega)) (hφ_pos 1 le_rfl)) ?_
        have hmem : n - 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum (f := fun j => pφ (s + 1) j * φ' (n - j))
          (fun j _ => mul_nonneg (hpφ_nn (s + 1) j) (hφ_nn (n - j))) hmem
        simpa [show n - (n - 1) = 1 by omega] using hle
  obtain ⟨hM0_raw, hM1_raw, hM2_raw⟩ :=
    p0_M_bounds k hk φ' hφ0 hφ_rec g hg00 hg0_rec hg_low pφ hpφ0 hpφ_succ hpφ_zero hpφ_nn
  have hM0_eq : ∀ s : ℕ, M 0 s = pφ s k := hM0_raw
  have hM1_eq : ∀ s : ℕ, M 1 s = ((k : ℚ) + 1) * b s k + (s : ℚ) * b (s - 1) k := hM1_raw
  have hM2_le : ∀ s : ℕ, M 2 s ≤
      (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * c_q s k +
        (s : ℚ) * ((k : ℚ) + 3 / 2) * c_q (s - 1) k +
        ((s : ℚ) * ((s : ℚ) - 1) / 2) * c_q (s - 2) k := hM2_raw
  let A1_ub : ℕ → ℚ := fun s => ((k : ℚ) + 1) * b s k + (s : ℚ) * b (s - 1) k
  let A2_ub : ℕ → ℚ := fun s =>
    (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * c_q s k +
      (s : ℚ) * ((k : ℚ) + 3 / 2) * c_q (s - 1) k +
      ((s : ℚ) * ((s : ℚ) - 1) / 2) * c_q (s - 2) k
  have hp0_absorb : ∀ (s : ℕ), s + 2 ≤ k → 5 ≤ k →
      (α k 1 ^ 2 / (α k 0 * α k 2)) * A2_ub s - α k 1 * A1_ub s ≤ A2_ub s :=
    fun s hs hk5 => p0_absorb_lemma k hk φ' hφ0 hφ_rec hφ_nn pφ hpφ0 hpφ_succ hpφ_nn s hs hk5
  have hxz'' : M 0 r * x' + M 0 (r + 1) = M 1 r * z' := by
    simpa only [M, if_pos (by omega : 0 ≤ k / 2), if_pos (by omega : 1 ≤ k / 2)] using hxz'
  by_cases hr0 : r = 0
  · subst hr0
    have hA0 : M 0 0 = 0 := by rw [hM0_eq 0, hpφ0]; simp [show k ≠ 0 by omega]
    have hB0 : M 0 1 = φ' k := by
      rw [hM0_eq 1, show pφ 1 k = ∑ j ∈ Finset.range (k + 1), pφ 0 j * φ' (k - j) from hpφ_succ 0 k]; simp_rw [hpφ0]
      rw [Finset.sum_eq_single 0]; · simp
      · intro j _ hj; simp [hj]
      · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
    have hE0 : M 0 2 = ∑ j ∈ Finset.Ico 1 k, φ' j * φ' (k - j) := by
      rw [hM0_eq 2, show pφ 2 k = ∑ j ∈ Finset.range (k + 1), pφ 1 j * φ' (k - j) from hpφ_succ 1 k]
      have hp1 : ∀ n : ℕ, pφ 1 n = φ' n := fun n => by
        rw [show pφ 1 n = ∑ j ∈ Finset.range (n + 1), pφ 0 j * φ' (n - j) from hpφ_succ 0 n]; simp_rw [hpφ0]
        rw [Finset.sum_eq_single 0]; · simp
        · intro j _ hj; simp [hj]
        · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
      simp_rw [hp1]
      rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ k)]
      simp [hφ0]
    have hA10 : M 1 0 = ((k : ℚ) - 1) / (k : ℚ) := by
      rw [hM1_eq 0]; simp only [Nat.cast_zero, zero_mul, add_zero]
      dsimp only [b]; rw [Finset.sum_eq_single k]
      · simp [hpφ0, q₁, show 2 ≤ k by omega]
        have : (k : ℚ) + 1 ≠ 0 := by positivity
        field_simp
      · intro j hj hne; rw [Finset.mem_range] at hj; simp [hpφ0, show k - j ≠ 0 by omega]
      · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
    have hB10 : M 1 1 = ((k : ℚ) + 1) * (∑ j ∈ Finset.Ico 2 k,
          (((j : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) + 1))) * φ' (k - j)) +
        ((k : ℚ) - 1) / ((k : ℚ) * ((k : ℚ) + 1)) := by
      rw [hM1_eq 1]; simp only [Nat.cast_one, one_mul, Nat.sub_self]
      have hp1 : ∀ n : ℕ, pφ 1 n = φ' n := fun n => by
        rw [show pφ 1 n = ∑ j ∈ Finset.range (n + 1), pφ 0 j * φ' (n - j) from hpφ_succ 0 n]; simp_rw [hpφ0]
        rw [Finset.sum_eq_single 0]; · simp
        · intro j _ hj; simp [hj]
        · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
      have hb0 : b 0 k = ((k : ℚ) - 1) / ((k : ℚ) * ((k : ℚ) + 1)) := by
        dsimp only [b]; rw [Finset.sum_eq_single k]
        · simp [hpφ0, q₁, show 2 ≤ k by omega]
        · intro j hj hne; rw [Finset.mem_range] at hj; simp [hpφ0, show k - j ≠ 0 by omega]
        · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
      have hb1 : b 1 k = ∑ j ∈ Finset.Ico 2 k, (((j : ℚ) - 1) / ((j : ℚ) * ((j : ℚ) + 1))) * φ' (k - j) := by
        dsimp only [b]; simp_rw [hp1]
        rw [Finset.sum_range_succ, Nat.sub_self, hφ0, mul_zero, add_zero,
          ← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ k)]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte, q₁, zero_mul]
        apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_Ico] at hj; rw [if_pos hj.1]
      rw [hb0, hb1]
    have hA10_pos : 0 < M 1 0 := by
      have h4 : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      rw [hA10]; exact div_pos (by linarith only [h4]) (by linarith only [h4])
    rw [hA0, zero_mul, zero_add] at hxz'' ⊢
    have hz' : z' = M 0 1 / M 1 0 := by rw [eq_div_iff hA10_pos.ne', mul_comm]; exact hxz''.symm
    rw [hz']
    have hcancel_x : ∀ A2e : ℚ,
        2 * M 0 1 * x' + M 0 2 - 2 * (M 0 1 / M 1 0) * (M 1 0 * x' + M 1 1) + A2e * (M 0 1 / M 1 0) ^ 2 =
        M 0 2 - 2 * (M 0 1 / M 1 0) * M 1 1 + (M 0 1 / M 1 0) ^ 2 * A2e := by
      intro A2e; field_simp [hA10_pos.ne']; ring
    simp only [zero_add]
    rw [hcancel_x]
    have hc0 : c_q 0 k = ∑ i ∈ Finset.range (k + 1), q₁ i * q₁ (k - i) := by
      rw [show c_q 0 k = ∑ j ∈ Finset.range (k + 1), (∑ i ∈ Finset.range (j + 1), q₁ i * q₁ (j - i)) * pφ 0 (k - j) from
        (conv_assoc q₁ q₁ (pφ 0) k).symm, Finset.sum_eq_single k]
      · simp [hpφ0]
      · intro j hj hne; rw [Finset.mem_range] at hj; simp [hpφ0, show k - j ≠ 0 by omega]
      · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
    by_cases hk6 : k ≤ 6
    · dsimp only [A2eff]; rw [if_pos (by omega : 2 ≤ k / 2)]
      simp only [hE0, hB0, hA10, hB10]
      have hM20_raw : M 2 0 ≤ (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) *
          ∑ i ∈ Finset.range (k + 1), q₁ i * q₁ (k - i) := by
        have h1 := hM2_le 0; simp only [Nat.cast_zero, zero_mul, add_zero, hc0] at h1
        simpa using h1
      exact p0_r0_k456 φ' hφ_rec k hk hk6 (M 2 0) hM20_raw
    · have hk5 : 5 ≤ k := by omega
      have hA2eff_le : A2eff ≤ (((k : ℚ) + 1) * ((k : ℚ) + 2) / (k : ℚ)) * (H k - 2) := by
        dsimp only [A2eff]; rw [if_pos (by omega : 2 ≤ k / 2)]
        have hab := hp0_absorb 0 (by omega) hk5
        have hA10_eq : A1_ub 0 = M 1 0 := (hM1_eq 0).symm
        have hA20_eq : A2_ub 0 = (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * c_q 0 k := by dsimp only [A2_ub]; ring
        have hR_nn : 0 ≤ α k 1 ^ 2 / (α k 0 * α k 2) :=
          div_nonneg (sq_nonneg _) (mul_pos (hα_pos 0 (by omega)) (hα_pos 2 (by omega))).le
        have hM2_le' : M 2 0 ≤ A2_ub 0 := by simpa [A2_ub] using hM2_le 0
        have hc0_le : c_q 0 k ≤ (2 / (k : ℚ)) * (H k - 2) := by rw [hc0]; exact q1_sq_le_exact k hk
        have hA2_ub_le : A2_ub 0 ≤ (((k : ℚ) + 1) * ((k : ℚ) + 2) / (k : ℚ)) * (H k - 2) := by
          rw [hA20_eq]
          have h2 := mul_le_mul_of_nonneg_left hc0_le (by positivity : 0 ≤ ((k : ℚ) + 1) * ((k : ℚ) + 2) / 2)
          linarith only [h2, show (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * (2 / (k : ℚ) * (H k - 2)) =
            (((k : ℚ) + 1) * ((k : ℚ) + 2) / (k : ℚ)) * (H k - 2) by ring]
        have hmul := mul_le_mul_of_nonneg_left hM2_le' hR_nn
        rw [hA10_eq] at hab
        linarith only [hmul, hab, hA2_ub_le]
      have hstep : M 0 2 - 2 * (M 0 1 / M 1 0) * M 1 1 + (M 0 1 / M 1 0) ^ 2 *
          ((((k : ℚ) + 1) * ((k : ℚ) + 2) / (k : ℚ)) * (H k - 2)) ≤ 0 := by
        rw [hE0, hB0, hA10, hB10]
        exact p0_r0_ge7 φ' hφ0 hφ_rec k (by omega)
      linarith only [hstep, mul_le_mul_of_nonneg_left hA2eff_le (sq_nonneg (M 0 1 / M 1 0))]
  · have hr1 : 1 ≤ r := by omega
    obtain ⟨hd1, hd2, hdet⟩ := h1 φ' hφ0 hφ_rec k r hk hr1 hr
    have hA_pos : 0 < M 0 r := by rw [hM0_eq r]; exact hpφ_pos r k hr1 (by omega)
    have hA2eff_le : A2eff ≤ A2_ub r := by
      dsimp only [A2eff]; rw [if_pos (by omega : 2 ≤ k / 2), hM1_eq r]
      have hR_nn : 0 ≤ α k 1 ^ 2 / (α k 0 * α k 2) :=
        div_nonneg (sq_nonneg _) (mul_pos (hα_pos 0 (by omega)) (hα_pos 2 (by omega))).le
      by_cases hk4 : k = 4
      · subst hk4
        have hR4 : α 4 1 ^ 2 / (α 4 0 * α 4 2) = 2 := by norm_num [α]
        have hα14 : α 4 1 = 2 := by norm_num [α]
        rw [hR4, hα14]
        have hM2_le' : M 2 r ≤ A2_ub r := hM2_le r
        have hk4_ab := p0_absorb_k4 φ' hφ0 hφ_rec pφ hpφ0 hpφ_succ r hr1 hr
        have hk4_eq : ((4 : ℕ) : ℚ) + 1 = 4 + 1 := by norm_num
        rw [hk4_eq]
        dsimp only [A1_ub, A2_ub] at hM2_le' hk4_ab ⊢
        linarith only [hM2_le', hk4_ab]
      · have hab := hp0_absorb r hr (by omega)
        have hM2_le' : M 2 r ≤ A2_ub r := hM2_le r
        have hmul := mul_le_mul_of_nonneg_left hM2_le' hR_nn
        dsimp only [A1_ub] at hab ⊢
        linarith only [hmul, hab]
    have hM0r : M 0 r = pφ r k := hM0_eq r
    have hM0r1 : M 0 (r + 1) = pφ (r + 1) k := hM0_eq (r + 1)
    have hM0r2 : M 0 (r + 2) = pφ (r + 2) k := hM0_eq (r + 2)
    have hM1r : M 1 r = ((k : ℚ) + 1) * b r k + (r : ℚ) * b (r - 1) k := hM1_eq r
    have hM1r1 : M 1 (r + 1) = ((k : ℚ) + 1) * b (r + 1) k + ((r : ℚ) + 1) * b r k := by
      simpa [Nat.cast_add, Nat.cast_one] using hM1_eq (r + 1)
    rw [hM0r, hM0r1, hM1r] at hxz''
    rw [hM0r, hM0r1, hM0r2, hM1r, hM1r1]
    exact p0_rge1_psd (pφ r k) (pφ (r + 1) k) (pφ (r + 2) k)
      (((k : ℚ) + 1) * b r k + (r : ℚ) * b (r - 1) k)
      (((k : ℚ) + 1) * b (r + 1) k + ((r : ℚ) + 1) * b r k)
      (A2_ub r) A2eff
      (by rwa [← hM0r]) hd1 hd2 hdet hA2eff_le x' z' hxz''

end Helpers

theorem main : H1 → H2 → OMA.R_arxiv_2611_24563_R1_H2_R3.H2 := by
  intro h1 h2 k hk m L c W U hUpad hUrep r hr A B E p hp x z hxz
  let gd : ℕ → ℕ → ℕ → ℚ := fun n q i =>
    (if q ≤ i ∧ i ≤ n - q then (((n - 2 * q).choose (i - q) : ℕ) : ℚ) else 0) -
    (if q + 1 ≤ i ∧ i ≤ n - q then (((n - 2 * q).choose (i - q - 1) : ℕ) : ℚ) else 0)
  let α : ℕ → ℕ → ℚ := fun n q => ∏ i ∈ Finset.range q,
    ((4 * ((n + 1 - n / 2 - i : ℕ) : ℚ) - 6) / ((n + 1 - n / 2 - i : ℕ) : ℚ))
  -- Obtain canonical triangle P from R3.
  obtain ⟨P, hP0, hPbase, hPlow, hPdeg, hPrep⟩ := OMA.R_arxiv_2611_24563_R1_H2_R3.triangle
  -- Define g_{p, n} recursively from g 0 = P 0 using the clean gamma lowering recurrence.
  let gStep : ℕ → (ℕ → Polynomial ℚ) → ℕ → Polynomial ℚ := fun q prev n =>
    if 2 * (q + 1) ≤ n then
      C (((q : ℚ) + 1)⁻¹) * ((X + C ((n - 1 : ℕ) : ℚ)) * taylor 1 (prev (n - 1)) -
        C (2 * ((n : ℚ) - 2 * (q : ℚ))) * prev n)
    else 0
  let g : ℕ → ℕ → Polynomial ℚ := Nat.rec (P 0) gStep
  have hg00 : g 0 0 = 1 := hP0
  have hg0_rec : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (g 0 (n + 1)) =
      (X + 1) * g 0 (n + 1) + (X + C ((n : ℚ) + 1)) * taylor 1 (g 0 n) := hPbase
  have hg_low : ∀ n q : ℕ, 2 * (q + 1) ≤ n + 1 →
      C (2 * ((n : ℚ) + 1 - 2 * (q : ℚ))) * g q (n + 1) + C ((q : ℚ) + 1) * g (q + 1) (n + 1) =
        (X + C (n : ℚ)) * taylor 1 (g q n) := by
    intro n q hq
    change _ + C ((q : ℚ) + 1) * gStep q (g q) (n + 1) = _
    simp only [gStep, hq, ↓reduceIte, Nat.add_sub_cancel]
    rw [← mul_assoc (C ((q : ℚ) + 1)), ← map_mul, mul_inv_cancel₀ (by positivity),
      map_one, one_mul]; push_cast; ring
  have hg_zero : ∀ q n : ℕ, n < 2 * q → g q n = 0 := by
    intro q n hn; cases q with
    | zero => omega
    | succ q =>
      change gStep q (g q) n = 0
      simp only [gStep, show ¬ (2 * (q + 1) ≤ n) by omega, ↓reduceIte]
  -- Express P j n = ∑ q ≤ n/2, C (gd n q j) * g q n by induction on j!
  have hP_eq_g : ∀ j n : ℕ, 2 * j ≤ n →
      P j n = ∑ q ∈ Finset.range (n / 2 + 1), C (gd n q j) * g q n := by
    intro j; induction j with
    | zero =>
      intro n _
      rw [Finset.sum_eq_single 0]
      · simp [gd, g]
      · intro q _ hq
        have : gd n q 0 = 0 := by dsimp only [gd]; rw [if_neg (by omega), if_neg (by omega)]; ring
        simp [this]
      · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
    | succ j ih =>
      intro n hn
      cases n with
      | zero => omega
      | succ n =>
        have hlowP := hPlow n j hn
        rw [ih (n + 1) (by omega), ih n (by omega)] at hlowP
        have hLHS_exp : C ((n : ℚ) + 2 - (j : ℚ)) * (∑ q ∈ Finset.range ((n + 1) / 2 + 1), C (gd (n + 1) q j) * g q (n + 1)) +
            C ((j : ℚ) + 1) * (∑ q ∈ Finset.range ((n + 1) / 2 + 1), C (gd (n + 1) q (j + 1)) * g q (n + 1)) =
            ∑ q ∈ Finset.range ((n + 1) / 2 + 1),
              C (((n : ℚ) + 2 - (j : ℚ)) * gd (n + 1) q j + ((j : ℚ) + 1) * gd (n + 1) q (j + 1)) * g q (n + 1) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc, ← map_mul, ← add_mul, ← map_add]
        have hmid_eq : ∀ q ∈ Finset.range ((n + 1) / 2 + 1),
            ((n : ℚ) + 2 - (j : ℚ)) * gd (n + 1) q j + ((j : ℚ) + 1) * gd (n + 1) q (j + 1) =
              2 * ((n : ℚ) + 1 - 2 * (q : ℚ)) * gd n q j +
                (if 1 ≤ q then (q : ℚ) * gd n (q - 1) j else 0) :=
          fun q hq => gamma_lower_diff n q j (by have := Finset.mem_range.mp hq; omega) hn
        have hRHS_exp : (X + C (n : ℚ)) * taylor 1 (∑ q ∈ Finset.range (n / 2 + 1), C (gd n q j) * g q n) =
            ∑ q ∈ Finset.range (n / 2 + 1), C (gd n q j) * ((X + C (n : ℚ)) * taylor 1 (g q n)) := by
          rw [map_sum (taylor (1 : ℚ)), Finset.mul_sum]
          apply Finset.sum_congr rfl; intro q _
          rw [taylor_apply, mul_comp, C_comp, ← taylor_apply]; ring
        have hrew : ∑ q ∈ Finset.range ((n + 1) / 2 + 1),
              C (2 * ((n : ℚ) + 1 - 2 * (q : ℚ)) * gd n q j +
                (if 1 ≤ q then (q : ℚ) * gd n (q - 1) j else 0)) * g q (n + 1) =
            ∑ q ∈ Finset.range (n / 2 + 1), C (gd n q j) * ((X + C (n : ℚ)) * taylor 1 (g q n)) := by
          have htop : ∀ q : ℕ, 2 * q = n + 1 → gd n q j = 0 ∧ gd n (q - 1) j = gd n (q - 1) j := by
            intro q hq; constructor
            · dsimp only [gd]; rw [if_neg (by omega), if_neg (by omega)]; ring
            · rfl
          have hsplit : ∑ q ∈ Finset.range ((n + 1) / 2 + 1),
              C (2 * ((n : ℚ) + 1 - 2 * (q : ℚ)) * gd n q j +
                (if 1 ≤ q then (q : ℚ) * gd n (q - 1) j else 0)) * g q (n + 1) =
              (∑ q ∈ Finset.range ((n + 1) / 2 + 1), C (2 * ((n : ℚ) + 1 - 2 * (q : ℚ)) * gd n q j) * g q (n + 1)) +
              (∑ q ∈ Finset.range ((n + 1) / 2 + 1), C (if 1 ≤ q then (q : ℚ) * gd n (q - 1) j else 0) * g q (n + 1)) := by
            simp_rw [map_add, add_mul, Finset.sum_add_distrib]
          rw [hsplit]
          have hsum1 : ∑ q ∈ Finset.range ((n + 1) / 2 + 1), C (2 * ((n : ℚ) + 1 - 2 * (q : ℚ)) * gd n q j) * g q (n + 1) =
              ∑ q ∈ Finset.range (n / 2 + 1), C (gd n q j) * (C (2 * ((n : ℚ) + 1 - 2 * (q : ℚ))) * g q (n + 1)) := by
            have he : ∀ q ∈ Finset.range (n / 2 + 1),
                C (2 * ((n : ℚ) + 1 - 2 * (q : ℚ)) * gd n q j) * g q (n + 1) =
                  C (gd n q j) * (C (2 * ((n : ℚ) + 1 - 2 * (q : ℚ))) * g q (n + 1)) := by
              intro q _; rw [map_mul]; ring
            rw [← Finset.sum_congr rfl he]
            symm
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun q hq hq' => ?_
            rw [Finset.mem_range] at hq hq'
            have hgd0 : gd n q j = 0 := by dsimp only [gd]; rw [if_neg (by omega), if_neg (by omega)]; ring
            simp [hgd0]
          have hsum2 : ∑ q ∈ Finset.range ((n + 1) / 2 + 1), C (if 1 ≤ q then (q : ℚ) * gd n (q - 1) j else 0) * g q (n + 1) =
              ∑ q ∈ Finset.range (n / 2 + 1), C (gd n q j) * (C ((q : ℚ) + 1) * g (q + 1) (n + 1)) := by
            rw [Finset.sum_range_succ', if_neg (by omega : ¬ 1 ≤ 0)]
            simp only [map_zero, zero_mul, add_zero,
              Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            have hsub_eq : ∀ q : ℕ, 2 * (q + 1) ≤ n + 1 →
                C (((q : ℚ) + 1) * gd n q j) * g (q + 1) (n + 1) =
                  C (gd n q j) * (C ((q : ℚ) + 1) * g (q + 1) (n + 1)) := fun q _ => by rw [map_mul]; ring
            rw [show ∑ q ∈ Finset.range ((n + 1) / 2), C (((q : ℚ) + 1) * gd n q j) * g (q + 1) (n + 1) =
                ∑ q ∈ Finset.range ((n + 1) / 2), C (gd n q j) * (C ((q : ℚ) + 1) * g (q + 1) (n + 1)) from
              Finset.sum_congr rfl fun q hq => hsub_eq q (by have := Finset.mem_range.mp hq; omega)]
            by_cases hev : n % 2 = 0
            · have hlim : (n + 1) / 2 = n / 2 := by omega
              rw [hlim, Finset.sum_range_succ]
              have hz : g (n / 2 + 1) (n + 1) = 0 := hg_zero (n / 2 + 1) (n + 1) (by omega)
              simp [hz]
            · have hlim : (n + 1) / 2 = n / 2 + 1 := by omega
              rw [hlim]
          rw [hsum1, hsum2, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro q hq; rw [Finset.mem_range] at hq
          rw [← mul_add]
          by_cases h2q : 2 * (q + 1) ≤ n + 1
          · rw [hg_low n q h2q]
          · have hgd0 : gd n q j = 0 := by
              have : j < q := by omega
              dsimp only [gd]; rw [if_neg (by omega), if_neg (by omega)]; ring
            simp [hgd0]
        have hLHS_eq : C ((n : ℚ) + 2 - (j : ℚ)) * (∑ q ∈ Finset.range ((n + 1) / 2 + 1), C (gd (n + 1) q j) * g q (n + 1)) +
            C ((j : ℚ) + 1) * (∑ q ∈ Finset.range ((n + 1) / 2 + 1), C (gd (n + 1) q (j + 1)) * g q (n + 1)) =
            (X + C (n : ℚ)) * taylor 1 (∑ q ∈ Finset.range (n / 2 + 1), C (gd n q j) * g q n) := by
          rw [hLHS_exp, hRHS_exp, ← hrew]
          apply Finset.sum_congr rfl; intro q hq; rw [hmid_eq q hq]
        apply mul_left_cancel₀ (show C ((j : ℚ) + 1) ≠ (0 : Polynomial ℚ) by
          rw [Ne, C_eq_zero]; positivity)
        linear_combination hlowP - hLHS_eq
  have hg_deg : ∀ q : ℕ, q ≤ m → (g q k).natDegree ≤ k - q :=
    g_natDegree_le k hk g fun j hj d => by
      have hp := hPrep j k (by omega) d
      rw [hP_eq_g j k (by omega)] at hp
      exact hp
  -- Deduce U q = C ((α k q)⁻¹) * g q k for all q ≤ m by lower-triangular uniqueness!
  have hα_pos : ∀ q : ℕ, q ≤ m → 0 < α k q := by
    intro q hq; apply Finset.prod_pos; intro i hi; rw [Finset.mem_range] at hi
    have hti : (2 : ℚ) ≤ ((k + 1 - k / 2 - i : ℕ) : ℚ) := by
      exact_mod_cast (show 2 ≤ k + 1 - k / 2 - i by omega)
    exact div_pos (by linarith) (by linarith)
  have hU_eq_g : ∀ q : ℕ, q ≤ m → U q = C ((α k q)⁻¹) * g q k := by
    have hrow : ∀ j : ℕ, j ≤ m →
        ∑ q ∈ Finset.range (m + 1), C (gd k q j) * (C (α k q) * U q) =
          ∑ q ∈ Finset.range (m + 1), C (gd k q j) * g q k := by
      intro j hj
      have hsame := OMA.R_arxiv_2611_24563_R1_H2_R3.same_row (hUrep j hj) (hPrep j k (by omega))
      rw [← hP_eq_g j k (by omega), ← hsame, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q hq; rw [Finset.mem_range] at hq
      have hgd_eq := gdiff_eq k q j (by omega) hj
      have hα_eq := alpha_eq_simple k q (by omega)
      dsimp only at hgd_eq hα_eq
      rw [hα_eq] at hgd_eq
      change C (gd k q j) * (C (α k q) * U q) = C (c j) * (C (W j q) * U q)
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm (gd k q j) (α k q), hgd_eq]
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro hqm
      have hr' := hrow q hqm
      have hsum_cut : ∀ F : ℕ → Polynomial ℚ,
          ∑ i ∈ Finset.range (m + 1), C (gd k i q) * F i =
            (∑ i ∈ Finset.range q, C (gd k i q) * F i) + F q := by
        intro F
        have hsub : ∑ i ∈ Finset.range (m + 1), C (gd k i q) * F i =
            ∑ i ∈ Finset.range (q + 1), C (gd k i q) * F i := by
          symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hi' => ?_
          rw [Finset.mem_range] at hi hi'
          have : gd k i q = 0 := by dsimp only [gd]; rw [if_neg (by omega), if_neg (by omega)]; ring
          simp [this]
        rw [hsub, Finset.sum_range_succ]
        have hdiag : gd k q q = 1 := by
          dsimp only [gd]; rw [if_pos ⟨le_rfl, by omega⟩, if_neg (by omega)]; simp
        rw [hdiag, map_one, one_mul]
      rw [hsum_cut, hsum_cut] at hr'
      have hpref : ∑ i ∈ Finset.range q, C (gd k i q) * (C (α k i) * U i) =
          ∑ i ∈ Finset.range q, C (gd k i q) * g i k := by
        apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_range] at hi
        rw [ih i hi (by omega), ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul,
          mul_assoc (gd k i q), mul_inv_cancel₀ (hα_pos i (by omega)).ne', mul_one]
      rw [hpref] at hr'
      have hαU : C (α k q) * U q = g q k := add_left_cancel hr'
      rw [← hαU, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hα_pos q hqm).ne', map_one, one_mul]
  -- Now prove the boundary case r + p >= k unconditionally!
  by_cases hbound : k ≤ r + p
  · have hdeg_p : (g p k).natDegree ≤ k - p := hg_deg p hp
    have hcoeff0 : ∀ q s : ℕ, q ≤ m → k < s + q → (U q).coeff s = 0 := by
      intro q s hqm hlt
      rw [hU_eq_g q hqm, coeff_C_mul]
      have : (g q k).natDegree < s := lt_of_le_of_lt (hg_deg q hqm) (by omega)
      simp [coeff_eq_zero_of_natDegree_lt this]
    have hB0 : ((r : ℚ) + 1) * (U p).coeff (r + 1) = 0 := by simp [hcoeff0 p (r + 1) hp (by omega)]
    have hE0 : ((r : ℚ) + 1) * ((r : ℚ) + 2) * (U p).coeff (r + 2) = 0 := by simp [hcoeff0 p (r + 2) hp (by omega)]
    have hA10 : (U (p + 1)).coeff r = 0 := by
      by_cases h : p + 1 ≤ m
      · exact hcoeff0 (p + 1) r h (by omega)
      · rw [hUpad (p + 1) (by omega)]; simp
    have hB10 : ((r : ℚ) + 1) * (U (p + 1)).coeff (r + 1) = 0 := by
      by_cases h : p + 1 ≤ m
      · simp [hcoeff0 (p + 1) (r + 1) h (by omega)]
      · rw [hUpad (p + 1) (by omega)]; simp
    have hA20 : (U (p + 2)).coeff r = 0 := by
      by_cases h : p + 2 ≤ m
      · exact hcoeff0 (p + 2) r h (by omega)
      · rw [hUpad (p + 2) (by omega)]; simp
    simp only [A, B, E, hB0, hE0, hA10, hB10, hA20,
      add_zero, zero_mul, mul_zero, sub_zero] at hxz ⊢
    simp only [ite_self, sub_self, zero_mul, add_zero]
    have h0 : (U p).coeff r * x ^ 2 = 0 := by linear_combination x * hxz
    exact le_of_eq h0
  -- Now r + p < k!
  have hrp_lt : r + p < k := by omega
  -- Scale R3.H2 inequality by α k p > 0 into pure g coordinates M q s = s! * (g q k).coeff s!
  let M : ℕ → ℕ → ℚ := fun q s => if q ≤ m then (s.factorial : ℚ) * (g q k).coeff s else 0
  have hM_to_U : ∀ q s : ℕ, (s.factorial : ℚ) * (U q).coeff s = (if q ≤ m then (α k q)⁻¹ else 0) * M q s := by
    intro q s; by_cases hq : q ≤ m
    · rw [if_pos hq, hU_eq_g q hq, coeff_C_mul]; dsimp only [M]; rw [if_pos hq]; ring
    · rw [if_neg hq, hUpad q (by omega)]; dsimp only [M]; rw [if_neg hq]; simp
  have hfact_r : (0 : ℚ) < (r.factorial : ℚ) := by positivity
  -- Helper: rescale R3.H2 to M coordinates with z_g = (α k p / α k (p+1)) * z and multiply by α k p * r!
  have hrescale : ∀ (hp1m : p + 1 ≤ m) (A2eff : ℚ),
      A2eff = (if p + 2 ≤ m then (α k (p + 1) ^ 2 / (α k p * α k (p + 2))) * M (p + 2) r else 0) -
        (if p = 0 then α k 1 * M 1 r else 0) →
      (∀ x' z' : ℚ, M p r * x' + M p (r + 1) = M (p + 1) r * z' →
        M p r * x' ^ 2 + 2 * M p (r + 1) * x' + M p (r + 2) -
          2 * z' * (M (p + 1) r * x' + M (p + 1) (r + 1)) + A2eff * z' ^ 2 ≤ 0) →
      (U p).coeff r * x ^ 2 + 2 * (((r : ℚ) + 1) * (U p).coeff (r + 1)) * x +
        ((r : ℚ) + 1) * ((r : ℚ) + 2) * (U p).coeff (r + 2) -
        2 * z * ((U (p + 1)).coeff r * x + ((r : ℚ) + 1) * (U (p + 1)).coeff (r + 1)) +
        ((U (p + 2)).coeff r - if p = 0 then (U (p + 1)).coeff r else 0) * z ^ 2 ≤ 0 := by
    intro hp1m A2eff hA2eff hq
    have hαp := hα_pos p hp
    have hB_eq : ∀ q : ℕ, (r.factorial : ℚ) * (((r : ℚ) + 1) * (U q).coeff (r + 1)) =
        (if q ≤ m then (α k q)⁻¹ else 0) * M q (r + 1) := by
      intro q; have := hM_to_U q (r + 1); rw [Nat.factorial_succ] at this; push_cast at this; linarith
    have hE_eq : ∀ q : ℕ, (r.factorial : ℚ) * (((r : ℚ) + 1) * ((r : ℚ) + 2) * (U q).coeff (r + 2)) =
        (if q ≤ m then (α k q)⁻¹ else 0) * M q (r + 2) := by
      intro q; have := hM_to_U q (r + 2)
      rw [Nat.factorial_succ, Nat.factorial_succ] at this; push_cast at this; linarith
    let zg : ℚ := (α k p / α k (p + 1)) * z
    have hxz_g : M p r * x + M p (r + 1) = M (p + 1) r * zg := by
      have hm := congrArg (fun v => α k p * (r.factorial : ℚ) * v) hxz
      dsimp only [A, B] at hm
      rw [mul_add, mul_assoc (α k p) _ _,
        show (r.factorial : ℚ) * ((U p).coeff r * x) = ((r.factorial : ℚ) * (U p).coeff r) * x by ring,
        hM_to_U p r,
        mul_assoc (α k p) _ _, hB_eq p,
        mul_assoc (α k p) _ _,
        show (r.factorial : ℚ) * ((U (p + 1)).coeff r * z) = ((r.factorial : ℚ) * (U (p + 1)).coeff r) * z by ring,
        hM_to_U (p + 1) r] at hm
      simp only [hp, hp1m, ↓reduceIte] at hm
      dsimp only [zg]; field_simp at hm ⊢; linarith
    have hq' := hq x zg hxz_g
    have hscale_eq : α k p * (r.factorial : ℚ) *
        ((U p).coeff r * x ^ 2 + 2 * (((r : ℚ) + 1) * (U p).coeff (r + 1)) * x +
          ((r : ℚ) + 1) * ((r : ℚ) + 2) * (U p).coeff (r + 2) -
          2 * z * ((U (p + 1)).coeff r * x + ((r : ℚ) + 1) * (U (p + 1)).coeff (r + 1)) +
          ((U (p + 2)).coeff r - if p = 0 then (U (p + 1)).coeff r else 0) * z ^ 2) =
        M p r * x ^ 2 + 2 * M p (r + 1) * x + M p (r + 2) -
          2 * zg * (M (p + 1) r * x + M (p + 1) (r + 1)) + A2eff * zg ^ 2 := by
      have hα1p := hα_pos (p + 1) hp1m
      have hfr : (r.factorial : ℚ) ≠ 0 := hfact_r.ne'
      have hU_r : ∀ q : ℕ, q ≤ m → (U q).coeff r = (α k q)⁻¹ * (M q r / (r.factorial : ℚ)) := by
        intro q hq; have := hM_to_U q r; rw [if_pos hq] at this
        field_simp [hfr] at this ⊢; linarith
      have hU_r1 : ∀ q : ℕ, q ≤ m → ((r : ℚ) + 1) * (U q).coeff (r + 1) = (α k q)⁻¹ * (M q (r + 1) / (r.factorial : ℚ)) := by
        intro q hq; have := hB_eq q; rw [if_pos hq] at this
        field_simp [hfr] at this ⊢; linarith
      have hU_r2 : ∀ q : ℕ, q ≤ m → ((r : ℚ) + 1) * ((r : ℚ) + 2) * (U q).coeff (r + 2) = (α k q)⁻¹ * (M q (r + 2) / (r.factorial : ℚ)) := by
        intro q hq; have := hE_eq q; rw [if_pos hq] at this
        field_simp [hfr] at this ⊢; linarith
      rw [hU_r p hp, hU_r1 p hp, hU_r2 p hp, hU_r (p + 1) hp1m, hU_r1 (p + 1) hp1m, hA2eff]
      dsimp only [zg]
      by_cases hp2 : p + 2 ≤ m
      · rw [if_pos hp2, hU_r (p + 2) hp2]; have hα2p := hα_pos (p + 2) hp2
        by_cases hp0 : p = 0
        · subst hp0; rw [if_pos rfl, if_pos rfl]
          have hα0 : α k 0 = 1 := by simp [α]
          rw [hα0]; field_simp [hα1p.ne', hα2p.ne', hfr]
        · rw [if_neg hp0, if_neg hp0]
          field_simp [hαp.ne', hα1p.ne', hα2p.ne', hfr]; ring
      · rw [if_neg hp2, hUpad (p + 2) (by omega), coeff_zero]
        by_cases hp0 : p = 0
        · subst hp0; rw [if_pos rfl, if_pos rfl]
          have hα0 : α k 0 = 1 := by simp [α]
          rw [hα0]; field_simp [hα1p.ne', hfr]; ring
        · rw [if_neg hp0, if_neg hp0]
          field_simp [hαp.ne', hα1p.ne', hfr]; ring
    rw [← hscale_eq] at hq'
    exact nonpos_of_mul_nonpos_right hq' (mul_pos hαp hfact_r)
  -- Split p >= 1 (directly from H2!) vs p = 0!
  by_cases hp0 : p = 0
  · subst hp0
    refine hrescale (by omega : 0 + 1 ≤ m) ((if 2 ≤ m then (α k 1 ^ 2 / (α k 0 * α k 2)) * M 2 r else 0) - α k 1 * M 1 r) (by simp) ?_
    intro x' z' hxz'
    exact p0_case_close h1 k r hk hr g hg00 hg0_rec hg_low x' z'
      (by simpa only [M, m, zero_add, if_pos (by omega : 0 ≤ k / 2), if_pos (by omega : 1 ≤ k / 2)] using hxz')
  · -- p ≥ 1, p ≤ m, r + p < k, r + 2 ≤ k: apply H2 directly!
    have hp1 : 1 ≤ p := by omega
    obtain ⟨hA_pos, _, hd1, hd2, hdet⟩ := h2 g hg00 hg0_rec hg_low k p r hk hp1 hp hrp_lt hr
    by_cases hp1m : p + 1 ≤ m
    · let t : ℚ := ((k + 1 - k / 2 - p : ℕ) : ℚ)
      let R : ℚ := if p + 2 ≤ m then 1 + 3 / (t * (2 * t - 5)) else 0
      have hR_eq : R * M (p + 2) r =
          (if p + 2 ≤ m then (α k (p + 1) ^ 2 / (α k p * α k (p + 2))) * M (p + 2) r else 0) := by
        dsimp only [R]; by_cases hp2 : p + 2 ≤ m
        · rw [if_pos hp2, if_pos hp2, alpha_ratio_eq k p hp2]
        · rw [if_neg hp2, if_neg hp2, zero_mul]
      refine hrescale hp1m (R * M (p + 2) r) (by rw [if_neg hp0, sub_zero, hR_eq]) ?_
      intro x' z' hxz'
      have hmul_assoc : R * M p r * M (p + 2) r = M p r * (R * M (p + 2) r) := by ring
      rw [hmul_assoc] at hd2 hdet
      exact psd_to_quad _ _ _ _ _ _ hA_pos hd1 hd2 hdet x' z' hxz'
    · -- Boundary p = m: U (p + 1) = 0 and U (p + 2) = 0!
      simp only [A, B, E] at hxz ⊢
      rw [hUpad (p + 1) (by omega)] at hxz ⊢
      rw [hUpad (p + 2) (by omega), if_neg hp0]
      simp only [coeff_zero, mul_zero, zero_mul, add_zero, sub_zero] at hxz ⊢
      have h1 := hM_to_U p r
      have h2' : (r.factorial : ℚ) * (((r : ℚ) + 1) * (U p).coeff (r + 1)) = (α k p)⁻¹ * M p (r + 1) := by
        have := hM_to_U p (r + 1); rw [Nat.factorial_succ] at this; push_cast at this; rw [if_pos hp] at this; linarith
      have h3' : (r.factorial : ℚ) * (((r : ℚ) + 1) * ((r : ℚ) + 2) * (U p).coeff (r + 2)) = (α k p)⁻¹ * M p (r + 2) := by
        have := hM_to_U p (r + 2); rw [Nat.factorial_succ, Nat.factorial_succ] at this; push_cast at this; rw [if_pos hp] at this; linarith
      rw [if_pos hp] at h1
      have hαp := hα_pos p hp
      have hxz_m : M p r * x + M p (r + 1) = 0 := by
        have hstep : α k p * (x * ((r.factorial : ℚ) * (U p).coeff r) +
            (r.factorial : ℚ) * (((r : ℚ) + 1) * (U p).coeff (r + 1))) = 0 := by
          linear_combination α k p * (r.factorial : ℚ) * hxz
        rw [h1, h2'] at hstep
        have hmul : α k p * (α k p)⁻¹ = 1 := mul_inv_cancel₀ hαp.ne'
        linear_combination hstep - (M p r * x + M p (r + 1)) * hmul
      have hquad_m : M p r * x ^ 2 + 2 * M p (r + 1) * x + M p (r + 2) ≤ 0 := by
        have hsc : M p r * (M p r * x ^ 2 + 2 * M p (r + 1) * x + M p (r + 2)) =
            -(M p (r + 1) ^ 2 - M p r * M p (r + 2)) := by
          linear_combination (M p r * x + M p (r + 1)) * hxz_m
        nlinarith
      have hmul_eq : α k p * (r.factorial : ℚ) *
          ((U p).coeff r * x ^ 2 + 2 * (((r : ℚ) + 1) * (U p).coeff (r + 1)) * x +
            ((r : ℚ) + 1) * ((r : ℚ) + 2) * (U p).coeff (r + 2)) =
          M p r * x ^ 2 + 2 * M p (r + 1) * x + M p (r + 2) := by
        have hstep : α k p * (r.factorial : ℚ) *
            ((U p).coeff r * x ^ 2 + 2 * (((r : ℚ) + 1) * (U p).coeff (r + 1)) * x +
              ((r : ℚ) + 1) * ((r : ℚ) + 2) * (U p).coeff (r + 2)) =
            α k p * (x ^ 2 * ((r.factorial : ℚ) * (U p).coeff r) +
              2 * x * ((r.factorial : ℚ) * (((r : ℚ) + 1) * (U p).coeff (r + 1))) +
              (r.factorial : ℚ) * (((r : ℚ) + 1) * ((r : ℚ) + 2) * (U p).coeff (r + 2))) := by ring
        rw [hstep, h1, h2', h3']
        have hmul : α k p * (α k p)⁻¹ = 1 := mul_inv_cancel₀ hαp.ne'
        linear_combination (M p r * x ^ 2 + 2 * M p (r + 1) * x + M p (r + 2)) * hmul
      exact nonpos_of_mul_nonpos_right (by rw [hmul_eq]; exact hquad_m) (mul_pos hαp hfact_r)

end OMA.R_arxiv_2611_24563_R1_H2_R3_H2_R1
