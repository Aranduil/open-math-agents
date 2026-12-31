import OMAReductions.R_oeis_a379441_c2_R1

-- Proof of oeis-a379441-c2.R1.H3 (p >= 5 expansion bound)
-- Source: OEIS A379441, conjecture of Scott R. Shannon (Dec 2024), https://oeis.org/A379441
-- Source: Statement correction oeis-a379441-c2 (Credit: Sudharsan Rajendiran)
-- Source: Reduction oeis-a379441.R1 by @perturbedmuffin (PR #155880), step H1 by @mkahugu (radical witness also by @ANaka)
-- Source: Concentration argument adapted from @ilpoli (desk notes #2390656, #2390658, #2390659, #2390661, #2390662, #2390663),
--   @ddanila (PR #277639), and @cngilliland (PR #307735)
-- Source: Reduction oeis-a379441.R1.H3.R3 and Matching.md / LargePrime.md strategy by @Valdemar1703 (PR #393605)
-- Source: Proof oeis-a379441.R1.H3.R3.H3 (period-36 Euler-product kernel, Rankin large-n bounds,
--   certified BTree interval-max kernel for small n) from upstream origin/main (PR #396188)
--
-- Optimized H3 (Stage2 parametric logTestGo + abelFast/stepBlock; Stage3C pickCap/split + decide +kernel)

namespace H3Proof

open OMA.S_oeis_a379441_c2 (Adm)
open Finset BigOperators

/-! ### Shared Core Definitions -/

def rad (n : ℕ) : ℕ := ∏ q ∈ n.primeFactors, q

def D (h : ℕ) : ℕ := h / rad h

noncomputable def delta (n : ℕ) : ℝ := (Nat.totient n : ℝ) / (n : ℝ)

def tau (n : ℕ) : ℕ := 2 ^ n.primeFactors.card

def Pow32Free (j : ℕ) : Prop := ∀ q : ℕ, q.Prime → j.factorization q < 32

noncomputable def extraWeight (M j : ℕ) : ℝ :=
  if M = 10 ∧ j = 1 then 25 / 100
  else if M = 10 ∧ j = 3 then 18 / 100
  else if M = 15 ∧ j = 1 then 8 / 100
  else if (M = 22 ∨ M = 34 ∨ M = 46) ∧ j = 1 then 16 / 100
  else 0

noncomputable def wPrelim (M j : ℕ) : ℝ :=
  (if M ≤ 3 * j then 1 / (delta M * (j : ℝ)) else 0) + extraWeight M j

open scoped Classical in
noncomputable def weight (f : ℕ → ℕ) (h y : ℕ) : ℝ :=
  if D h ∣ y ∧ Nat.Coprime (y / D h) (rad h) ∧ Pow32Free (y / D h) ∧
     1 ≤ y / D h ∧ y / D h ≤ f h / D h
  then (101 / 100 : ℝ) * wPrelim (rad h) (y / D h)
  else 0

def coprimeCount (M t : ℕ) : ℕ :=
  ((Finset.Icc 1 t).filter (fun j => Nat.Coprime j M)).card

noncomputable def F_func (W : ℕ) (N : ℕ) : ℝ :=
  ∑ s ∈ (Finset.Icc 1 N).filter (fun s => Squarefree s ∧ Nat.Coprime s W), 1 / delta s

noncomputable def B_func (W : ℕ) (X : ℝ) : ℝ :=
  if X < 1 then 0 else (1 / X) * F_func W (Nat.floor X)

noncomputable def Ct23 (t : ℕ) : ℝ :=
  if t = 6 then 4 / 6 else if t = 2 then 6 / 6 else if t = 3 then 10 / 6 else 15 / 6

def jOf (v L : ℕ) : ℕ :=
  ∏ q ∈ v.primeFactors \ L.primeFactors, q ^ (v.factorization q)

noncomputable def extraBound (p K : ℕ) : ℝ :=
  if p = 5 then
    if K = 2 then 25 / 100
    else if K = 3 then 26 / 100
    else if K = 6 then 18 / 100
    else 0
  else if K = 2 then 16 / 100 else 0


namespace Stage1

/-! ### Part 1: Basic radical, D, delta, tau, Pow32Free and admissibility -/






lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hq => (Nat.prime_of_mem_primeFactors hq).pos

lemma rad_dvd (n : ℕ) : rad n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · exact Nat.prod_primeFactors_dvd n

lemma D_mul_rad (n : ℕ) : D n * rad n = n :=
  Nat.div_mul_cancel (rad_dvd n)

lemma rad_squarefree (n : ℕ) : Squarefree (rad n) := by
  unfold rad
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hq2
  have hmem : q ∈ n.primeFactors := by
    by_contra hnot
    have hcop : Nat.Coprime q (∏ r ∈ n.primeFactors, r) :=
      Nat.Coprime.prod_right fun r hr =>
        (hq.coprime_iff_not_dvd).mpr fun hd =>
          hnot ((Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hr)).mp hd ▸ hr)
    have h1 : q ∣ Nat.gcd q (∏ r ∈ n.primeFactors, r) :=
      Nat.dvd_gcd (dvd_refl q) (dvd_trans (dvd_mul_right q q) hq2)
    rw [hcop.gcd_eq_one] at h1
    exact hq.not_dvd_one h1
  have hsplit : ∏ r ∈ n.primeFactors, r = q * ∏ r ∈ n.primeFactors.erase q, r :=
    (Finset.mul_prod_erase n.primeFactors id hmem).symm
  rw [hsplit] at hq2
  have hdvd : q ∣ ∏ r ∈ n.primeFactors.erase q, r :=
    (mul_dvd_mul_iff_left hq.ne_zero).mp hq2
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd
  rw [Finset.mem_erase] at hr
  exact hr.1 ((Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hr.2)).mp hqr).symm

lemma rad_primeFactors {n : ℕ} : (rad n).primeFactors = n.primeFactors := by
  ext q
  simp only [Nat.mem_primeFactors, rad]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd
    have heq := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hr)).mp hqr
    subst heq
    exact Nat.mem_primeFactors.mp hr
  · rintro ⟨hq, hdvd, hn0⟩
    refine ⟨hq, ?_, (rad_pos n).ne'⟩
    exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq, hdvd, hn0⟩)

lemma factorization_eq_zero_of_notMem_pf {n q : ℕ} (hq : q ∉ n.primeFactors) :
    n.factorization q = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · by_cases hp : q.Prime
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hq (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)
    · exact Nat.factorization_eq_zero_of_not_prime n hp

lemma rad_factorization {n q : ℕ} :
    (rad n).factorization q = if q ∈ n.primeFactors then 1 else 0 := by
  split_ifs with hq
  · have hp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hd1 : q ∣ rad n := Finset.dvd_prod_of_mem id hq
    have hnd2 : ¬ q ^ 2 ∣ rad n := by
      intro h2
      exact hp.not_isUnit ((rad_squarefree n) q (by simpa [pow_two] using h2))
    have hge : 1 ≤ (rad n).factorization q :=
      (hp.pow_dvd_iff_le_factorization (rad_pos n).ne').mp (by simpa using hd1)
    have hlt : (rad n).factorization q < 2 := by
      by_contra hle
      exact hnd2 ((hp.pow_dvd_iff_le_factorization (rad_pos n).ne').mpr (by omega))
    omega
  · rw [← rad_primeFactors] at hq
    exact factorization_eq_zero_of_notMem_pf hq

lemma D_factorization {h q : ℕ} (hh : h ≠ 0) :
    (D h).factorization q = h.factorization q - 1 := by
  have hmul : D h * rad h = h := D_mul_rad h
  have hD0 : D h ≠ 0 := by intro hc; rw [hc, zero_mul] at hmul; exact hh hmul.symm
  have hadd : (D h * rad h).factorization q = (D h).factorization q + (rad h).factorization q :=
    Nat.factorization_mul hD0 (rad_pos h).ne' |> fun e => by simpa using congrArg (· q) e
  rw [hmul, rad_factorization] at hadd
  split_ifs at hadd with hq
  · omega
  · have hz : h.factorization q = 0 := factorization_eq_zero_of_notMem_pf hq
    omega

lemma D_pos_of_pos {h : ℕ} (hh : 0 < h) : 0 < D h := by
  have hmul := D_mul_rad h
  exact Nat.pos_of_ne_zero (fun hc => by rw [hc, zero_mul] at hmul; omega)

lemma D_dvd_of_Adm {h m : ℕ} (hh : 0 < h) (hadm : Adm h m) : D h ∣ m := by
  rw [← Nat.factorization_le_iff_dvd (D_pos_of_pos hh).ne' hadm.1.ne']
  intro q
  rw [D_factorization hh.ne']
  by_cases hq : q ∈ h.primeFactors
  · have hv := hadm.2.2 q hq
    omega
  · have hz : h.factorization q = 0 := factorization_eq_zero_of_notMem_pf hq
    omega

lemma Adm_quot_factorization {h m q : ℕ} (hh : 0 < h) (hadm : Adm h m)
    (hq : q ∈ h.primeFactors) :
    (m / D h).factorization q = 0 ∨ (m / D h).factorization q = 2 := by
  have hdvd := D_dvd_of_Adm hh hadm
  have hD0 : D h ≠ 0 := (D_pos_of_pos hh).ne'
  have hk0 : m / D h ≠ 0 := by
    intro hc
    have := Nat.mul_div_cancel' hdvd
    rw [hc, mul_zero] at this
    exact hadm.1.ne' this.symm
  have hadd : m.factorization q = (D h).factorization q + (m / D h).factorization q := by
    have := Nat.factorization_mul hD0 hk0
    rw [Nat.mul_div_cancel' hdvd] at this
    simpa using congrArg (· q) this
  rw [D_factorization hh.ne'] at hadd
  have hv := hadm.2.2 q hq
  have hp : 0 < h.factorization q :=
    Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq) hh.ne'
      (Nat.dvd_of_mem_primeFactors hq)
  omega

lemma Adm_D_mul_of_coprime {p h j : ℕ} (hp : p.Prime) (hhp : 33 ≤ h.factorization p)
    (hj : 0 < j) (hcop : Nat.Coprime j (rad h)) : Adm h (D h * j) := by
  have hh0 : h ≠ 0 := by intro hc; subst hc; simp at hhp
  have hhpos : 0 < h := Nat.pos_of_ne_zero hh0
  have hDpos : 0 < D h := D_pos_of_pos hhpos
  have hp_mem : p ∈ h.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_of_factorization_pos (by omega), hh0⟩
  have hp_D : p ∣ D h := by
    rw [hp.dvd_iff_one_le_factorization hDpos.ne', D_factorization hh0]
    omega
  refine ⟨Nat.mul_pos hDpos hj, ?_, ?_⟩
  · intro hg
    have hp_dvd : p ∣ Nat.gcd (D h * j) h :=
      Nat.dvd_gcd (dvd_mul_of_dvd_left hp_D j) (Nat.dvd_of_mem_primeFactors hp_mem)
    rw [hg] at hp_dvd
    exact hp.not_dvd_one hp_dvd
  · intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_not_j : ¬ q ∣ j := by
      intro hqj
      have hqr : q ∣ rad h := Finset.dvd_prod_of_mem id hq
      have h1 : q ∣ Nat.gcd j (rad h) := Nat.dvd_gcd hqj hqr
      rw [hcop.gcd_eq_one] at h1
      exact hqp.not_dvd_one h1
    have hjq : j.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_not_j
    have hmul : (D h * j).factorization q = (D h).factorization q + j.factorization q := by
      simpa using congrArg (· q) (Nat.factorization_mul hDpos.ne' hj.ne')
    rw [hmul, hjq, add_zero, D_factorization hh0]
    have hposq : 1 ≤ h.factorization q :=
      hqp.dvd_iff_one_le_factorization hh0 |>.mp (Nat.dvd_of_mem_primeFactors hq)
    omega

lemma cofactor_cond_D_mul {p h j : ℕ} (hhp : 33 ≤ h.factorization p)
    (hj : 0 < j) (hcop : Nat.Coprime j (rad h)) (h32 : Pow32Free j) :
    ∀ q : ℕ, q.Prime → q ≠ p →
      (D h * j).factorization q < 32 ∨ (D h * j).factorization q < h.factorization q := by
  have hh0 : h ≠ 0 := by intro hc; subst hc; simp at hhp
  have hDpos : 0 < D h := D_pos_of_pos (Nat.pos_of_ne_zero hh0)
  intro q hqp _
  have hmul : (D h * j).factorization q = (D h).factorization q + j.factorization q := by
    simpa using congrArg (· q) (Nat.factorization_mul hDpos.ne' hj.ne')
  rw [hmul, D_factorization hh0]
  by_cases hq : q ∈ h.primeFactors
  · have hq_not_j : ¬ q ∣ j := by
      intro hqj
      have hqr : q ∣ rad h := Finset.dvd_prod_of_mem id hq
      have h1 : q ∣ Nat.gcd j (rad h) := Nat.dvd_gcd hqj hqr
      rw [hcop.gcd_eq_one] at h1
      exact hqp.not_dvd_one h1
    rw [Nat.factorization_eq_zero_of_not_dvd hq_not_j, add_zero]
    have hposq : 1 ≤ h.factorization q :=
      hqp.dvd_iff_one_le_factorization hh0 |>.mp (Nat.dvd_of_mem_primeFactors hq)
    exact Or.inr (by omega)
  · have hz : h.factorization q = 0 := factorization_eq_zero_of_notMem_pf hq
    rw [hz]
    exact Or.inl (by simpa using h32 q hqp)

/-! ### Part 2: Weights and Double-Sum Reduction -/



lemma extraWeight_nonneg (M j : ℕ) : 0 ≤ extraWeight M j := by
  unfold extraWeight; split_ifs <;> norm_num

lemma delta_pos {M : ℕ} (hM : 0 < M) : 0 < delta M := by
  unfold delta
  exact div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)) (Nat.cast_pos.mpr hM)

lemma wPrelim_nonneg (M j : ℕ) : 0 ≤ wPrelim M j := by
  unfold wPrelim
  refine add_nonneg ?_ (extraWeight_nonneg M j)
  split_ifs
  · by_cases hM : M = 0
    · subst hM; simp [delta]
    · exact div_nonneg zero_le_one (mul_nonneg (delta_pos (Nat.pos_of_ne_zero hM)).le (Nat.cast_nonneg j))
  · exact le_refl 0


lemma weight_nonneg (f : ℕ → ℕ) (h y : ℕ) : 0 ≤ weight f h y := by
  unfold weight
  split_ifs
  · exact mul_nonneg (by norm_num) (wPrelim_nonneg _ _)
  · exact le_refl 0

open scoped Classical in
theorem double_sum_reduction {p : ℕ} (hp : p.Prime)
    (A B : Finset ℕ) (f : ℕ → ℕ)
    (high : ∀ h ∈ A, 33 ≤ h.factorization p)
    (legal : ∀ h ∈ A, Adm h (f h))
    (cover : ∀ h ∈ A, ∀ y, Adm h y → y ≤ f h →
      (∀ q : ℕ, q.Prime → q ≠ p →
        y.factorization q < 32 ∨ y.factorization q < h.factorization q) →
      y ∈ A ∨ y ∈ B)
    (hsrc : ∀ h ∈ A,
      Real.log (f h : ℝ) - Real.log (h : ℝ) + 9998 / 10000 ≤
        ∑ j ∈ (Finset.Icc 1 (f h / D h)).filter
            (fun j => Nat.Coprime j (rad h) ∧ Pow32Free j),
          (101 / 100 : ℝ) * wPrelim (rad h) j)
    (hrec : ∀ y ∈ A ∪ B, ∑ h ∈ A, weight f h y ≤ 9898 / 10000) :
    ∑ h ∈ A, (Real.log (f h : ℝ) - Real.log (h : ℝ) + 1 / 10000) ≤
      200 * (1 + (B.card : ℝ)) := by
  have hsrc_y : ∀ h ∈ A,
      Real.log (f h : ℝ) - Real.log (h : ℝ) + 9998 / 10000 ≤
        ∑ y ∈ A ∪ B, weight f h y := by
    intro h hh
    have hhp := high h hh
    have hh0 : h ≠ 0 := by intro hc; subst hc; simp at hhp
    have hhpos : 0 < h := Nat.pos_of_ne_zero hh0
    have hDpos : 0 < D h := D_pos_of_pos hhpos
    have hDdvd : D h ∣ f h := D_dvd_of_Adm hhpos (legal h hh)
    let J := (Finset.Icc 1 (f h / D h)).filter (fun j => Nat.Coprime j (rad h) ∧ Pow32Free j)
    refine (hsrc h hh).trans ?_
    have hinj : Set.InjOn (fun j => D h * j) (J : Set ℕ) :=
      fun j1 _ j2 _ heq => Nat.eq_of_mul_eq_mul_left hDpos heq
    have hsub : J.image (fun j => D h * j) ⊆ A ∪ B := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      simp only [J, Finset.mem_filter, Finset.mem_Icc] at hj
      rcases hj with ⟨⟨hj1, hjk⟩, hcop, h32⟩
      have hadm : Adm h (D h * j) := Adm_D_mul_of_coprime hp hhp (by omega) hcop
      have hle : D h * j ≤ f h :=
        (Nat.mul_le_mul_left (D h) hjk).trans (Nat.mul_div_cancel' hDdvd).le
      have hcof := cofactor_cond_D_mul hhp (by omega) hcop h32
      exact Finset.mem_union.mpr (cover h hh (D h * j) hadm hle hcof)
    calc
      ∑ j ∈ J, (101 / 100 : ℝ) * wPrelim (rad h) j
        = ∑ j ∈ J, weight f h (D h * j) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp only [J, Finset.mem_filter, Finset.mem_Icc] at hj
            rcases hj with ⟨⟨hj1, hjk⟩, hcop, h32⟩
            have hdiv : (D h * j) / D h = j := Nat.mul_div_right j hDpos
            unfold weight
            rw [if_pos ⟨dvd_mul_right _ _, by rwa [hdiv], by rwa [hdiv], by omega, by omega⟩, hdiv]
      _ = ∑ y ∈ J.image (fun j => D h * j), weight f h y :=
            (Finset.sum_image hinj).symm
      _ ≤ ∑ y ∈ A ∪ B, weight f h y :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => weight_nonneg f h y
  have h1 : ∑ h ∈ A, (Real.log (f h : ℝ) - Real.log (h : ℝ) + 1 / 10000) ≤
      ∑ h ∈ A, (∑ y ∈ A ∪ B, weight f h y - 9898 / 10000) := by
    refine Finset.sum_le_sum fun h hh => ?_
    linarith [hsrc_y h hh]
  have h2 : ∑ h ∈ A, (∑ y ∈ A ∪ B, weight f h y - 9898 / 10000) =
      ∑ y ∈ A ∪ B, (∑ h ∈ A, weight f h y) - (A.card : ℝ) * (9898 / 10000) := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
  have h3 : ∑ y ∈ A ∪ B, (∑ h ∈ A, weight f h y) ≤ ((A ∪ B).card : ℝ) * (9898 / 10000) := by
    calc
      ∑ y ∈ A ∪ B, (∑ h ∈ A, weight f h y)
        ≤ ∑ _y ∈ A ∪ B, (9898 / 10000 : ℝ) := Finset.sum_le_sum fun y hy => hrec y hy
      _ = ((A ∪ B).card : ℝ) * (9898 / 10000) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((A ∪ B).card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast Finset.card_union_le A B
  have hBnn : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  linarith

/-! ### Part 3A: Coprime counting discrepancy via Möbius inclusion-exclusion -/


lemma sum_moebius_divisors_eq {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.moebius_mul_coe_zeta
  have hv := congrArg (fun f => f n) h
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero] at hv
  rw [Nat.sum_divisorsAntidiagonal (f := fun d e => (ArithmeticFunction.moebius d : ℤ) * (if e = 0 then 0 else 1))] at hv
  have hsimp : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * (if n / d = 0 then 0 else 1) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdle : d ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hq : n / d ≠ 0 := (Nat.div_pos hdle hdpos).ne'
    simp [hq]
  rw [hsimp] at hv
  exact hv

lemma coprimeCount_eq_moebius_sum {M : ℕ} (hM : 0 < M) (t : ℕ) :
    (coprimeCount M t : ℤ) =
      ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℤ) * ((t / d : ℕ) : ℤ) := by
  unfold coprimeCount
  rw [Finset.card_filter, Nat.cast_sum]
  have h1 : ∀ j ∈ Finset.Icc 1 t,
      ((if Nat.Coprime j M then 1 else 0 : ℕ) : ℤ) =
        ∑ d ∈ M.divisors, if d ∣ j then (ArithmeticFunction.moebius d : ℤ) else 0 := by
    intro j _
    have hgcd_pos : 0 < Nat.gcd j M := Nat.gcd_pos_of_pos_right j hM
    have hmob := sum_moebius_divisors_eq hgcd_pos
    have hfilt : M.divisors.filter (fun d => d ∣ j) = (Nat.gcd j M).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨hdM, _⟩, hdj⟩ => ⟨⟨hdj, hdM⟩, hgcd_pos.ne'⟩,
        fun ⟨⟨hdj, hdM⟩, _⟩ => ⟨⟨hdM, hM.ne'⟩, hdj⟩⟩
    rw [← Finset.sum_filter, hfilt, hmob]
    unfold Nat.Coprime
    split_ifs <;> simp
  calc
    ∑ j ∈ Finset.Icc 1 t, ((if Nat.Coprime j M then 1 else 0 : ℕ) : ℤ)
      = ∑ j ∈ Finset.Icc 1 t, ∑ d ∈ M.divisors, if d ∣ j then (ArithmeticFunction.moebius d : ℤ) else 0 :=
          Finset.sum_congr rfl h1
    _ = ∑ d ∈ M.divisors, ∑ j ∈ Finset.Icc 1 t, if d ∣ j then (ArithmeticFunction.moebius d : ℤ) else 0 :=
          Finset.sum_comm
    _ = ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℤ) * ((t / d : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 2
          have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
          have hcard : ((Finset.Icc 1 t).filter (fun j => d ∣ j)).card = t / d := by
            have heq : (Finset.Icc 1 t).filter (fun j => d ∣ j) = (Finset.Icc 1 (t / d)).image (fun k => d * k) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
              constructor
              · rintro ⟨⟨hj1, hjt⟩, ⟨k, rfl⟩⟩
                refine ⟨k, ⟨?_, ?_⟩, rfl⟩
                · by_contra hk; push Not at hk; interval_cases k; simp at hj1
                · exact (Nat.le_div_iff_mul_le hdpos).mpr (by rwa [Nat.mul_comm])
              · rintro ⟨k, ⟨hk1, hkt⟩, rfl⟩
                refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
                · exact Nat.mul_pos hdpos hk1
                · rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hdpos).mp hkt
            rw [heq, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hdpos h)]
            simp
          exact hcard

end Stage1


namespace Stage2

/-! ### Core definitions (identical to Stage 1) -/





noncomputable def wPrelimSum (M k : ℕ) : ℝ :=
  ∑ j ∈ (Finset.Icc 1 k).filter (fun j => Nat.Coprime j M), wPrelim M j


/-! ### Helper lemmas from Stage 1 -/

lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hq => (Nat.prime_of_mem_primeFactors hq).pos

lemma rad_dvd (n : ℕ) : rad n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · exact Nat.prod_primeFactors_dvd n

lemma D_mul_rad (n : ℕ) : D n * rad n = n := Nat.div_mul_cancel (rad_dvd n)

lemma rad_squarefree (n : ℕ) : Squarefree (rad n) := by
  unfold rad
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hq2
  have hmem : q ∈ n.primeFactors := by
    by_contra hnot
    have hcop : Nat.Coprime q (∏ r ∈ n.primeFactors, r) :=
      Nat.Coprime.prod_right fun r hr =>
        (hq.coprime_iff_not_dvd).mpr fun hd =>
          hnot ((Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hr)).mp hd ▸ hr)
    have h1 : q ∣ Nat.gcd q (∏ r ∈ n.primeFactors, r) :=
      Nat.dvd_gcd (dvd_refl q) (dvd_trans (dvd_mul_right q q) hq2)
    rw [hcop.gcd_eq_one] at h1
    exact hq.not_dvd_one h1
  have hsplit : ∏ r ∈ n.primeFactors, r = q * ∏ r ∈ n.primeFactors.erase q, r :=
    (Finset.mul_prod_erase n.primeFactors id hmem).symm
  rw [hsplit] at hq2
  have hdvd : q ∣ ∏ r ∈ n.primeFactors.erase q, r :=
    (mul_dvd_mul_iff_left hq.ne_zero).mp hq2
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd
  rw [Finset.mem_erase] at hr
  exact hr.1 ((Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hr.2)).mp hqr).symm

lemma rad_primeFactors {n : ℕ} : (rad n).primeFactors = n.primeFactors := by
  ext q
  simp only [Nat.mem_primeFactors, rad]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd
    have heq := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hr)).mp hqr
    subst heq
    exact Nat.mem_primeFactors.mp hr
  · rintro ⟨hq, hdvd, hn0⟩
    refine ⟨hq, ?_, (rad_pos n).ne'⟩
    exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq, hdvd, hn0⟩)

lemma factorization_eq_zero_of_notMem_pf {n q : ℕ} (hq : q ∉ n.primeFactors) :
    n.factorization q = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · by_cases hp : q.Prime
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro hd; exact hq (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)
    · exact Nat.factorization_eq_zero_of_not_prime n hp

lemma rad_eq_self_of_squarefree {n : ℕ} (hn : 0 < n) (hsq : Squarefree n) : rad n = n := by
  apply Nat.eq_of_factorization_eq (rad_pos n).ne' hn.ne'
  intro q
  by_cases hq : q ∈ n.primeFactors
  · have hp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hd1 : q ∣ rad n := Finset.dvd_prod_of_mem id hq
    have hnd2_r : ¬ q ^ 2 ∣ rad n := fun h2 =>
      hp.not_isUnit ((rad_squarefree n) q (by simpa [pow_two] using h2))
    have hnd2_n : ¬ q ^ 2 ∣ n := fun h2 =>
      hp.not_isUnit (hsq q (by simpa [pow_two] using h2))
    have hge_r : 1 ≤ (rad n).factorization q :=
      (hp.pow_dvd_iff_le_factorization (rad_pos n).ne').mp (by simpa using hd1)
    have hlt_r : (rad n).factorization q < 2 := by
      by_contra hle; exact hnd2_r ((hp.pow_dvd_iff_le_factorization (rad_pos n).ne').mpr (by omega))
    have hge_n : 1 ≤ n.factorization q :=
      (hp.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using Nat.dvd_of_mem_primeFactors hq)
    have hlt_n : n.factorization q < 2 := by
      by_contra hle; exact hnd2_n ((hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega))
    omega
  · rw [factorization_eq_zero_of_notMem_pf (by rwa [rad_primeFactors]),
        factorization_eq_zero_of_notMem_pf hq]

lemma D_pos_of_pos {h : ℕ} (hh : 0 < h) : 0 < D h := by
  have hmul := D_mul_rad h
  exact Nat.pos_of_ne_zero (fun hc => by rw [hc, zero_mul] at hmul; omega)

lemma delta_pos {M : ℕ} (hM : 0 < M) : 0 < delta M :=
  div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)) (Nat.cast_pos.mpr hM)

lemma extraWeight_nonneg (M j : ℕ) : 0 ≤ extraWeight M j := by
  unfold extraWeight; split_ifs <;> norm_num

lemma wPrelim_nonneg (M j : ℕ) : 0 ≤ wPrelim M j := by
  unfold wPrelim
  refine add_nonneg ?_ (extraWeight_nonneg M j)
  split_ifs
  · by_cases hM : M = 0
    · subst hM; simp [delta]
    · exact div_nonneg zero_le_one (mul_nonneg (delta_pos (Nat.pos_of_ne_zero hM)).le (Nat.cast_nonneg j))
  · exact le_refl 0

lemma wPrelimSum_nonneg (M k : ℕ) : 0 ≤ wPrelimSum M k :=
  Finset.sum_nonneg fun j _ => wPrelim_nonneg M j

lemma sum_moebius_divisors_eq {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.moebius_mul_coe_zeta
  have hv := congrArg (fun f => f n) h
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero] at hv
  rw [Nat.sum_divisorsAntidiagonal (f := fun d e => (ArithmeticFunction.moebius d : ℤ) * (if e = 0 then 0 else 1))] at hv
  have hsimp : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * (if n / d = 0 then 0 else 1) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdle : d ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hq : n / d ≠ 0 := (Nat.div_pos hdle hdpos).ne'
    simp [hq]
  rw [hsimp] at hv
  exact hv

lemma coprimeCount_eq_moebius_sum {M : ℕ} (hM : 0 < M) (t : ℕ) :
    (coprimeCount M t : ℤ) =
      ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℤ) * ((t / d : ℕ) : ℤ) := by
  unfold coprimeCount
  rw [Finset.card_filter, Nat.cast_sum]
  have h1 : ∀ j ∈ Finset.Icc 1 t,
      ((if Nat.Coprime j M then 1 else 0 : ℕ) : ℤ) =
        ∑ d ∈ M.divisors, if d ∣ j then (ArithmeticFunction.moebius d : ℤ) else 0 := by
    intro j _
    have hgcd_pos : 0 < Nat.gcd j M := Nat.gcd_pos_of_pos_right j hM
    have hmob := sum_moebius_divisors_eq hgcd_pos
    have hfilt : M.divisors.filter (fun d => d ∣ j) = (Nat.gcd j M).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨hdM, _⟩, hdj⟩ => ⟨⟨hdj, hdM⟩, hgcd_pos.ne'⟩,
        fun ⟨⟨hdj, hdM⟩, _⟩ => ⟨⟨hdM, hM.ne'⟩, hdj⟩⟩
    rw [← Finset.sum_filter, hfilt, hmob]
    unfold Nat.Coprime
    split_ifs <;> simp
  calc
    ∑ j ∈ Finset.Icc 1 t, ((if Nat.Coprime j M then 1 else 0 : ℕ) : ℤ)
      = ∑ j ∈ Finset.Icc 1 t, ∑ d ∈ M.divisors, if d ∣ j then (ArithmeticFunction.moebius d : ℤ) else 0 :=
          Finset.sum_congr rfl h1
    _ = ∑ d ∈ M.divisors, ∑ j ∈ Finset.Icc 1 t, if d ∣ j then (ArithmeticFunction.moebius d : ℤ) else 0 :=
          Finset.sum_comm
    _ = ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℤ) * ((t / d : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 2
          have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
          have hcard : ((Finset.Icc 1 t).filter (fun j => d ∣ j)).card = t / d := by
            have heq : (Finset.Icc 1 t).filter (fun j => d ∣ j) = (Finset.Icc 1 (t / d)).image (fun k => d * k) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
              constructor
              · rintro ⟨⟨hj1, hjt⟩, ⟨k, rfl⟩⟩
                refine ⟨k, ⟨?_, ?_⟩, rfl⟩
                · by_contra hk; push Not at hk; interval_cases k; simp at hj1
                · exact (Nat.le_div_iff_mul_le hdpos).mpr (by rwa [Nat.mul_comm])
              · rintro ⟨k, ⟨hk1, hkt⟩, rfl⟩
                refine ⟨⟨Nat.mul_pos hdpos hk1, ?_⟩, dvd_mul_right d k⟩
                rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hdpos).mp hkt
            rw [heq, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hdpos h)]
            simp
          exact hcard

/-! ### Part 3B: Exact Periodicity and Discrepancy of coprimeCount -/

lemma coprimeCount_self {M : ℕ} (hM : 0 < M) : coprimeCount M M = M.totient := by
  unfold coprimeCount
  rw [Nat.totient_eq_card_coprime]
  rcases eq_or_ne M 1 with rfl | hM1
  · decide
  · have hM2 : 2 ≤ M := by omega
    have heq : (Finset.Icc 1 M).filter (fun j => Nat.Coprime j M) =
        (Finset.range M).filter (fun j => Nat.Coprime M j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨hj1, hjM⟩, hcop⟩
        refine ⟨?_, hcop.symm⟩
        rcases eq_or_lt_of_le hjM with rfl | hlt
        · exfalso; rw [Nat.coprime_self] at hcop; omega
        · exact hlt
      · rintro ⟨hjM, hcop⟩
        refine ⟨⟨?_, hjM.le⟩, hcop.symm⟩
        by_contra hj0
        have : j = 0 := by omega
        subst this
        rw [Nat.coprime_zero_right] at hcop; omega
    rw [heq]

lemma coprimeCount_mul {M : ℕ} (hM : 0 < M) (K : ℕ) :
    coprimeCount M (K * M) = K * M.totient := by
  induction K with
  | zero => simp [coprimeCount]
  | succ K ih =>
    unfold coprimeCount at ih ⊢
    have hsplit : Finset.Icc 1 ((K + 1) * M) =
        Finset.Icc 1 (K * M) ∪ Finset.Icc (K * M + 1) ((K + 1) * M) := by
      ext j; simp only [Finset.mem_union, Finset.mem_Icc]
      have : (K + 1) * M = K * M + M := by ring
      omega
    have hdisj : Disjoint (Finset.Icc 1 (K * M)) (Finset.Icc (K * M + 1) ((K + 1) * M)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_Icc] at hj1 hj2; omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih]
    have himg : (Finset.Icc (K * M + 1) ((K + 1) * M)).filter (fun j => Nat.Coprime j M) =
        ((Finset.Icc 1 M).filter (fun j => Nat.Coprime j M)).image (fun r => K * M + r) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hj1, hj2⟩, hcop⟩
        have hKM : (K + 1) * M = K * M + M := by ring
        refine ⟨j - K * M, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have heq : j = (j - K * M) + K * M := by omega
        rw [heq, Nat.coprime_add_mul_right_left] at hcop
        exact hcop
      · rintro ⟨r, ⟨⟨hr1, hrM⟩, hcop⟩, rfl⟩
        have hKM : (K + 1) * M = K * M + M := by ring
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [add_comm, Nat.coprime_add_mul_right_left]
        exact hcop
    rw [himg, Finset.card_image_of_injective _ (fun a b h => by omega)]
    have hself := coprimeCount_self hM
    unfold coprimeCount at hself
    rw [hself]; ring

lemma card_divisors_of_squarefree {M : ℕ} (hM : 0 < M) (hsq : Squarefree M) :
    M.divisors.card = tau M := by
  unfold tau
  rw [← Finset.card_powerset]
  refine Finset.card_bij (fun d _ => d.primeFactors) ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_powerset]
    intro q hq
    have hdM : d ∣ M := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq, dvd_trans (Nat.dvd_of_mem_primeFactors hq) hdM, hM.ne'⟩
  · intro d1 hd1 d2 hd2 heq
    have h1pos : 0 < d1 := Nat.pos_of_mem_divisors hd1
    have h2pos : 0 < d2 := Nat.pos_of_mem_divisors hd2
    have h1sq : Squarefree d1 := hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd1)
    have h2sq : Squarefree d2 := hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd2)
    rw [← rad_eq_self_of_squarefree h1pos h1sq, ← rad_eq_self_of_squarefree h2pos h2sq]
    unfold rad; rw [heq]
  · intro S hS
    rw [Finset.mem_powerset] at hS
    refine ⟨∏ q ∈ S, q, ?_, ?_⟩
    · rw [Nat.mem_divisors]
      refine ⟨?_, hM.ne'⟩
      have hprod_dvd : ∏ q ∈ S, q ∣ rad M :=
        Finset.prod_dvd_prod_of_subset S M.primeFactors id hS
      rwa [rad_eq_self_of_squarefree hM hsq] at hprod_dvd
    · ext q
      simp only [Nat.mem_primeFactors]
      have hpos : 0 < ∏ r ∈ S, r :=
        Finset.prod_pos fun r hr => (Nat.prime_of_mem_primeFactors (hS hr)).pos
      constructor
      · rintro ⟨hq, hdvd, _⟩
        obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd
        have heq := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (hS hr))).mp hqr
        rwa [heq]
      · intro hqS
        exact ⟨Nat.prime_of_mem_primeFactors (hS hqS), Finset.dvd_prod_of_mem id hqS, hpos.ne'⟩

lemma delta_eq_moebius_sum {M : ℕ} (hM : 0 < M) :
    delta M = ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) := by
  have h1 := coprimeCount_eq_moebius_sum hM M
  rw [coprimeCount_self hM] at h1
  have h1R : (M.totient : ℝ) = ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℝ) * ((M / d : ℕ) : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ)) h1
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h
    exact h
  have h2 : ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℝ) * ((M / d : ℕ) : ℝ) =
      (M : ℝ) * ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdM : d ∣ M := Nat.dvd_of_mem_divisors hd
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
    rw [Nat.cast_div hdM hdpos.ne']
    ring
  unfold delta
  rw [h1R, h2, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hM).ne']

lemma coprimeCount_discrepancy {M : ℕ} (hM : 0 < M) (hsq : Squarefree M) (t : ℕ) :
    |(coprimeCount M t : ℝ) - delta M * (t : ℝ)| ≤ (tau M : ℝ) / 2 := by
  rcases eq_or_ne M 1 with rfl | hM1
  · have hcc : coprimeCount 1 t = t := by
      unfold coprimeCount
      simp
    rw [hcc]; simp [delta, tau]
  · have hcc : (coprimeCount M t : ℝ) =
        ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℝ) * ((t / d : ℕ) : ℝ) := by
      have h := congrArg (Int.cast (R := ℝ)) (coprimeCount_eq_moebius_sum hM t)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h
      exact h
    rw [hcc, delta_eq_moebius_sum hM, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hrew : ∀ d ∈ M.divisors,
        (ArithmeticFunction.moebius d : ℝ) * ((t / d : ℕ) : ℝ) -
          (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * (t : ℝ) =
        -(ArithmeticFunction.moebius d : ℝ) * (((t % d : ℕ) : ℝ) / (d : ℝ)) := by
      intro d hd
      have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
      have hdivmod : (t : ℝ) = (d : ℝ) * ((t / d : ℕ) : ℝ) + ((t % d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod t d).symm
      field_simp [hdpos.ne']
      rw [hdivmod]; ring
    rw [Finset.sum_congr rfl hrew]
    let r : ℕ → ℝ := fun d => ((t % d : ℕ) : ℝ) / (d : ℝ)
    let Dp := M.divisors.filter (fun d => ArithmeticFunction.moebius d = 1)
    let Dm := M.divisors.filter (fun d => ArithmeticFunction.moebius d = -1)
    have hmoeb_pm : ∀ d ∈ M.divisors,
        ArithmeticFunction.moebius d = 1 ∨ ArithmeticFunction.moebius d = -1 := by
      intro d hd
      have hdsq : Squarefree d := hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
      rw [ArithmeticFunction.moebius_apply_of_squarefree hdsq]
      rcases Nat.even_or_odd (ArithmeticFunction.cardFactors d) with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; rw [hk, pow_add, ← mul_pow]; norm_num
      · right; rw [hk, pow_add, pow_mul]; norm_num
    have hunion : Dp ∪ Dm = M.divisors := by
      ext d; simp only [Dp, Dm, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hd => (hmoeb_pm d hd).imp (⟨hd, ·⟩) (⟨hd, ·⟩)⟩
    have hdisj : Disjoint Dp Dm := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [Dp, Dm, Finset.mem_filter] at h1 h2; omega
    have hcard_add : Dp.card + Dm.card = tau M := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, card_divisors_of_squarefree hM hsq]
    have hmob_zero : ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℤ) = 0 := by
      rw [sum_moebius_divisors_eq hM, if_neg hM1]
    have hcard_sub : (Dp.card : ℤ) - (Dm.card : ℤ) = 0 := by
      have hsplit : ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℤ) =
          ∑ d ∈ Dp, (ArithmeticFunction.moebius d : ℤ) + ∑ d ∈ Dm, (ArithmeticFunction.moebius d : ℤ) := by
        rw [← hunion, Finset.sum_union hdisj]
      rw [hsplit] at hmob_zero
      have hp1 : ∑ d ∈ Dp, (ArithmeticFunction.moebius d : ℤ) = (Dp.card : ℤ) := by
        calc ∑ d ∈ Dp, (ArithmeticFunction.moebius d : ℤ)
          = ∑ _d ∈ Dp, (1 : ℤ) := Finset.sum_congr rfl fun d hd => (Finset.mem_filter.mp hd).2
          _ = (Dp.card : ℤ) := by simp
      have hm1 : ∑ d ∈ Dm, (ArithmeticFunction.moebius d : ℤ) = -(Dm.card : ℤ) := by
        calc ∑ d ∈ Dm, (ArithmeticFunction.moebius d : ℤ)
          = ∑ _d ∈ Dm, (-1 : ℤ) := Finset.sum_congr rfl fun d hd => (Finset.mem_filter.mp hd).2
          _ = -(Dm.card : ℤ) := by simp
      linarith
    have hDp_eq : (Dp.card : ℝ) = (tau M : ℝ) / 2 := by
      have hEq : Dp.card = Dm.card := by omega
      have h2 : 2 * Dp.card = tau M := by omega
      have h2R : (2 : ℝ) * (Dp.card : ℝ) = (tau M : ℝ) := by exact_mod_cast h2
      linarith
    have hDm_eq : (Dm.card : ℝ) = (tau M : ℝ) / 2 := by
      have hEq : Dp.card = Dm.card := by omega
      rw [← hEq, hDp_eq]
    have hsum_split : ∑ d ∈ M.divisors, -(ArithmeticFunction.moebius d : ℝ) * r d =
        (∑ d ∈ Dm, r d) - (∑ d ∈ Dp, r d) := by
      rw [← hunion, Finset.sum_union hdisj]
      have hp : ∑ d ∈ Dp, -(ArithmeticFunction.moebius d : ℝ) * r d = -(∑ d ∈ Dp, r d) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have h1 : (ArithmeticFunction.moebius d : ℝ) = 1 := by exact_mod_cast (Finset.mem_filter.mp hd).2
        rw [h1]; ring
      have hm : ∑ d ∈ Dm, -(ArithmeticFunction.moebius d : ℝ) * r d = ∑ d ∈ Dm, r d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have h1 : (ArithmeticFunction.moebius d : ℝ) = -1 := by exact_mod_cast (Finset.mem_filter.mp hd).2
        rw [h1]; ring
      rw [hp, hm]; ring
    rw [show ∑ d ∈ M.divisors, -(ArithmeticFunction.moebius d : ℝ) * (((t % d : ℕ) : ℝ) / (d : ℝ)) =
        (∑ d ∈ Dm, r d) - (∑ d ∈ Dp, r d) from hsum_split]
    have hr0 : ∀ d ∈ M.divisors, 0 ≤ r d := fun d _ => by
      dsimp [r]; positivity
    have hr1 : ∀ d ∈ M.divisors, r d ≤ 1 := fun d hd => by
      dsimp [r]
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      rw [div_le_one (Nat.cast_pos.mpr hdpos)]
      exact_mod_cast (Nat.mod_lt t hdpos).le
    have hDp0 : 0 ≤ ∑ d ∈ Dp, r d := Finset.sum_nonneg fun d hd => hr0 d (Finset.mem_filter.mp hd).1
    have hDm0 : 0 ≤ ∑ d ∈ Dm, r d := Finset.sum_nonneg fun d hd => hr0 d (Finset.mem_filter.mp hd).1
    have hDp1 : ∑ d ∈ Dp, r d ≤ (tau M : ℝ) / 2 := by
      calc ∑ d ∈ Dp, r d ≤ ∑ _d ∈ Dp, (1 : ℝ) := Finset.sum_le_sum fun d hd => hr1 d (Finset.mem_filter.mp hd).1
        _ = (Dp.card : ℝ) := by simp
        _ = (tau M : ℝ) / 2 := hDp_eq
    have hDm1 : ∑ d ∈ Dm, r d ≤ (tau M : ℝ) / 2 := by
      calc ∑ d ∈ Dm, r d ≤ ∑ _d ∈ Dm, (1 : ℝ) := Finset.sum_le_sum fun d hd => hr1 d (Finset.mem_filter.mp hd).1
        _ = (Dm.card : ℝ) := by simp
        _ = (tau M : ℝ) / 2 := hDm_eq
    rw [abs_le]
    constructor <;> linarith

/-! ### Part 3C: Discrete Abel Summation and Harmonic Bounds (Zero Integrals) -/

lemma coprimeCount_succ (M j : ℕ) :
    (coprimeCount M (j + 1) : ℝ) - (coprimeCount M j : ℝ) =
      if Nat.Coprime (j + 1) M then 1 else 0 := by
  unfold coprimeCount
  have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : j + 1 ∉ Finset.Icc 1 j := by simp
  rw [hIcc, Finset.filter_insert]
  split_ifs with hcop
  · rw [Finset.card_insert_of_notMem (fun hc => hnotmem (Finset.mem_filter.mp hc).1)]
    push_cast; ring
  · ring

lemma abel_sum_coprime (M a k : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) :
    let E : ℕ → ℝ := fun t => (coprimeCount M t : ℝ) - delta M * (t : ℝ)
    (∑ j ∈ (Finset.Icc a k).filter (fun j => Nat.Coprime j M), (1 : ℝ) / (j : ℝ)) =
      delta M * (∑ j ∈ Finset.Icc a k, (1 : ℝ) / (j : ℝ)) +
      E k / (k : ℝ) - E (a - 1) / (a : ℝ) +
      ∑ j ∈ Finset.Ico a k, E j * ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
  intro E
  induction k, hak using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.Ico_self, Finset.sum_empty, add_zero, Finset.sum_singleton]
    have hstep : (if Nat.Coprime a M then (1 : ℝ) else 0) = delta M + E a - E (a - 1) := by
      have ha_eq : a = (a - 1) + 1 := by omega
      have hc := coprimeCount_succ M (a - 1)
      rw [← ha_eq] at hc
      dsimp [E]
      have hcast : (a : ℝ) = ((a - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast ha_eq
      rw [hcast]; linarith
    rw [Finset.sum_filter]
    simp only [Finset.sum_singleton]
    have hite : (if Nat.Coprime a M then (1 : ℝ) / (a : ℝ) else 0) =
        (if Nat.Coprime a M then (1 : ℝ) else 0) / (a : ℝ) := by split_ifs <;> simp
    rw [hite, hstep]
    ring
  | succ k hak ih =>
    have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot1 : k + 1 ∉ Finset.Icc a k := by simp
    have hnot2 : k ∉ Finset.Ico a k := by simp
    rw [hIcc, Finset.filter_insert, Finset.sum_insert hnot1, hIco, Finset.sum_insert hnot2]
    have hstep : (if Nat.Coprime (k + 1) M then (1 : ℝ) else 0) = delta M + E (k + 1) - E k := by
      have hc := coprimeCount_succ M k
      dsimp [E]; push_cast; linarith
    have hlhs : (∑ j ∈ (if Nat.Coprime (k + 1) M then insert (k + 1) ((Finset.Icc a k).filter (fun j => Nat.Coprime j M))
          else (Finset.Icc a k).filter (fun j => Nat.Coprime j M)), (1 : ℝ) / (j : ℝ)) =
        (if Nat.Coprime (k + 1) M then (1 : ℝ) else 0) / ((k + 1 : ℕ) : ℝ) +
          ∑ j ∈ (Finset.Icc a k).filter (fun j => Nat.Coprime j M), (1 : ℝ) / (j : ℝ) := by
      split_ifs with hcop
      · rw [Finset.sum_insert (fun hc => hnot1 (Finset.mem_filter.mp hc).1)]
      · ring
    rw [hlhs, ih, hstep]
    ring

lemma sum_inv_sub_succ {a k : ℕ} (hak : a ≤ k) :
    ∑ j ∈ Finset.Ico a k, ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) =
      (1 : ℝ) / (a : ℝ) - 1 / (k : ℝ) := by
  induction k, hak using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih]; ring

lemma abel_lower_bound {M a k : ℕ} (hM : 0 < M) (hsq : Squarefree M) (ha : 1 ≤ a) (hak : a ≤ k) :
    let E0 : ℝ := (coprimeCount M (a - 1) : ℝ) - delta M * ((a - 1 : ℕ) : ℝ)
    (∑ j ∈ Finset.Icc a k, (1 : ℝ) / (j : ℝ)) - ((tau M : ℝ) / 2 + E0) / (delta M * (a : ℝ)) ≤
      ∑ j ∈ (Finset.Icc a k).filter (fun j => Nat.Coprime j M), 1 / (delta M * (j : ℝ)) := by
  intro E0
  have hdpos : 0 < delta M := delta_pos hM
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_eq : ∑ j ∈ (Finset.Icc a k).filter (fun j => Nat.Coprime j M), 1 / (delta M * (j : ℝ)) =
      (1 / delta M) * ∑ j ∈ (Finset.Icc a k).filter (fun j => Nat.Coprime j M), (1 : ℝ) / (j : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_eq, abel_sum_coprime M a k ha hak]
  let E : ℕ → ℝ := fun t => (coprimeCount M t : ℝ) - delta M * (t : ℝ)
  have hEk : -(tau M : ℝ) / 2 ≤ E k := by
    have := (abs_le.mp (coprimeCount_discrepancy hM hsq k)).1; linarith
  have htail : -((tau M : ℝ) / 2) * ((1 : ℝ) / (a : ℝ) - 1 / (k : ℝ)) ≤
      ∑ j ∈ Finset.Ico a k, E j * ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
    rw [← sum_inv_sub_succ hak, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hj).1; omega)
    have hdiff_nn : 0 ≤ (1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
      rw [sub_nonneg, one_div_le_one_div (by positivity) hjpos]
      exact_mod_cast Nat.le_succ j
    have hEj : -((tau M : ℝ) / 2) ≤ E j := (abs_le.mp (coprimeCount_discrepancy hM hsq j)).1
    exact mul_le_mul_of_nonneg_right hEj hdiff_nn
  have hEk_div : -((tau M : ℝ) / 2) / (k : ℝ) ≤ E k / (k : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hkpos.le
  have hinner : delta M * (∑ j ∈ Finset.Icc a k, (1 : ℝ) / (j : ℝ)) - ((tau M : ℝ) / 2 + E0) / (a : ℝ) ≤
      delta M * (∑ j ∈ Finset.Icc a k, (1 : ℝ) / (j : ℝ)) +
        E k / (k : ℝ) - E0 / (a : ℝ) +
        ∑ j ∈ Finset.Ico a k, E j * ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
    have hlin : -((tau M : ℝ) / 2) / (k : ℝ) - E0 / (a : ℝ) +
        (-((tau M : ℝ) / 2) * ((1 : ℝ) / (a : ℝ) - 1 / (k : ℝ))) = -(((tau M : ℝ) / 2 + E0) / (a : ℝ)) := by
      ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 1 / delta M)
  have hsimp : (1 / delta M) * (delta M * (∑ j ∈ Finset.Icc a k, (1 : ℝ) / (j : ℝ)) - ((tau M : ℝ) / 2 + E0) / (a : ℝ)) =
      (∑ j ∈ Finset.Icc a k, (1 : ℝ) / (j : ℝ)) - ((tau M : ℝ) / 2 + E0) / (delta M * (a : ℝ)) := by
    field_simp [hdpos.ne', hapos.ne']
  dsimp only [E, E0] at hmul hsimp ⊢
  linarith

lemma abel_upper_bound {M a k : ℕ} (hM : 0 < M) (hsq : Squarefree M) (ha : 1 ≤ a) (hak : a ≤ k) :
    ∑ j ∈ (Finset.Icc a k).filter (fun j => Nat.Coprime j M), 1 / (delta M * (j : ℝ)) ≤
      (∑ j ∈ Finset.Icc a k, (1 : ℝ) / (j : ℝ)) + (tau M : ℝ) / (delta M * (a : ℝ)) := by
  have hdpos : 0 < delta M := delta_pos hM
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_eq : ∑ j ∈ (Finset.Icc a k).filter (fun j => Nat.Coprime j M), 1 / (delta M * (j : ℝ)) =
      (1 / delta M) * ∑ j ∈ (Finset.Icc a k).filter (fun j => Nat.Coprime j M), (1 : ℝ) / (j : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_eq, abel_sum_coprime M a k ha hak]
  let E : ℕ → ℝ := fun t => (coprimeCount M t : ℝ) - delta M * (t : ℝ)
  have hEk : E k ≤ (tau M : ℝ) / 2 := (abs_le.mp (coprimeCount_discrepancy hM hsq k)).2
  have hEa : -((tau M : ℝ) / 2) ≤ E (a - 1) := (abs_le.mp (coprimeCount_discrepancy hM hsq (a - 1))).1
  have htail : ∑ j ∈ Finset.Ico a k, E j * ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) ≤
      ((tau M : ℝ) / 2) * ((1 : ℝ) / (a : ℝ) - 1 / (k : ℝ)) := by
    rw [← sum_inv_sub_succ hak, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hj).1; omega)
    have hdiff_nn : 0 ≤ (1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
      rw [sub_nonneg, one_div_le_one_div (by positivity) hjpos]
      exact_mod_cast Nat.le_succ j
    have hEj : E j ≤ (tau M : ℝ) / 2 := (abs_le.mp (coprimeCount_discrepancy hM hsq j)).2
    exact mul_le_mul_of_nonneg_right hEj hdiff_nn
  have hEk_div : E k / (k : ℝ) ≤ ((tau M : ℝ) / 2) / (k : ℝ) :=
    div_le_div_of_nonneg_right hEk hkpos.le
  have hEa_div : -E (a - 1) / (a : ℝ) ≤ ((tau M : ℝ) / 2) / (a : ℝ) := by
    have : -E (a - 1) ≤ (tau M : ℝ) / 2 := by linarith
    exact div_le_div_of_nonneg_right this hapos.le
  have hinner : delta M * (∑ j ∈ Finset.Icc a k, (1 : ℝ) / (j : ℝ)) +
        E k / (k : ℝ) - E (a - 1) / (a : ℝ) +
        ∑ j ∈ Finset.Ico a k, E j * ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) ≤
      delta M * (∑ j ∈ Finset.Icc a k, (1 : ℝ) / (j : ℝ)) + (tau M : ℝ) / (a : ℝ) := by
    have hlin : ((tau M : ℝ) / 2) / (k : ℝ) + ((tau M : ℝ) / 2) / (a : ℝ) +
        ((tau M : ℝ) / 2) * ((1 : ℝ) / (a : ℝ) - 1 / (k : ℝ)) = (tau M : ℝ) / (a : ℝ) := by ring
    have : -(E (a - 1) / (a : ℝ)) = -E (a - 1) / (a : ℝ) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 1 / delta M)
  have hsimp : (1 / delta M) * (delta M * (∑ j ∈ Finset.Icc a k, (1 : ℝ) / (j : ℝ)) + (tau M : ℝ) / (a : ℝ)) =
      (∑ j ∈ Finset.Icc a k, (1 : ℝ) / (j : ℝ)) + (tau M : ℝ) / (delta M * (a : ℝ)) := by
    field_simp [hdpos.ne', hapos.ne']
  linarith

lemma harmonic_lower_simple {a k : ℕ} (ha : 1 ≤ a) (hak : a ≤ k) :
    Real.log (((k + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ ∑ j ∈ Finset.Icc a k, (1 : ℝ) / (j : ℝ) := by
  induction k, hak using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity) hapos : 0 < ((a + 1 : ℕ) : ℝ) / (a : ℝ))
    have h2 : ((a + 1 : ℕ) : ℝ) / (a : ℝ) - 1 = 1 / (a : ℝ) := by push_cast; field_simp [hapos.ne']; ring
    linarith
  | succ k hak ih =>
    have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep := Real.log_le_sub_one_of_pos
      (div_pos (by positivity) hk1pos : 0 < ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
    have hstep2 : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hk1pos.ne']; ring
    have hlog_add : Real.log (((k + 1 + 1 : ℕ) : ℝ) / (a : ℝ)) =
        Real.log (((k + 1 : ℕ) : ℝ) / (a : ℝ)) + Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.log_mul (div_pos hk1pos hapos).ne' (div_pos (by positivity) hk1pos).ne']
      congr 1; field_simp [hk1pos.ne', hapos.ne']
    linarith

lemma harmonic_lower_mid_step {j : ℕ} (hj : 2 ≤ j) :
    Real.log ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1)) ≤
      (1 : ℝ) / (j : ℝ) + (1 / (2 * ((j - 1 : ℕ) : ℝ) * (j : ℝ)) - 1 / (2 * (j : ℝ) * ((j + 1 : ℕ) : ℝ))) := by
  have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hjm1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    have : 1 ≤ j := by omega
    rw [Nat.cast_sub this]; simp
  have hjp1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  let x : ℝ := (1 : ℝ) / (j : ℝ) + (1 / (2 * ((j - 1 : ℕ) : ℝ) * (j : ℝ)) - 1 / (2 * (j : ℝ) * ((j + 1 : ℕ) : ℝ)))
  have hdiff : 1 / (2 * ((j - 1 : ℕ) : ℝ) * (j : ℝ)) - 1 / (2 * (j : ℝ) * ((j + 1 : ℕ) : ℝ)) =
      1 / (((j : ℝ) - 1) * (j : ℝ) * ((j : ℝ) + 1)) := by
    rw [hjm1, hjp1]
    have h1 : (j : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (j : ℝ) ≠ 0 := by linarith
    have h3 : (j : ℝ) + 1 ≠ 0 := by linarith
    field_simp [h1, h2, h3]; ring
  have hx_eq : x = 1 / (j : ℝ) + 1 / (((j : ℝ) - 1) * (j : ℝ) * ((j : ℝ) + 1)) := by
    dsimp [x]; rw [hdiff]
  have hjm1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hjp1_pos : (0 : ℝ) < (j : ℝ) + 1 := by linarith
  have h3_pos : (0 : ℝ) < ((j : ℝ) - 1) * (j : ℝ) * ((j : ℝ) + 1) := by positivity
  have hx_nn : 0 ≤ x := by
    rw [hx_eq]; positivity
  have hexp : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx_nn 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  have halg : (2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1) ≤ 1 + x + x ^ 2 / 2 := by
    have h1 : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
    have hx_ge : 1 / (j : ℝ) ≤ x := by rw [hx_eq]; linarith [div_pos one_pos h3_pos]
    have hx2 : (1 / (j : ℝ)) ^ 2 / 2 ≤ x ^ 2 / 2 := by
      have hinv_nn : (0 : ℝ) ≤ 1 / (j : ℝ) := by positivity
      nlinarith
    have hsub : (2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1) ≤
        1 + (1 / (j : ℝ) + 1 / (((j : ℝ) - 1) * (j : ℝ) * ((j : ℝ) + 1))) + (1 / (j : ℝ)) ^ 2 / 2 := by
      rw [div_le_iff₀ h1]
      have hclear : (1 + (1 / (j : ℝ) + 1 / (((j : ℝ) - 1) * (j : ℝ) * ((j : ℝ) + 1))) + (1 / (j : ℝ)) ^ 2 / 2) *
          (2 * (j : ℝ) - 1) - (2 * (j : ℝ) + 1) =
          (3 * (j : ℝ) ^ 3 - 2 * (j : ℝ) ^ 2 + (j : ℝ)) / (2 * (j : ℝ) ^ 2 * (((j : ℝ) - 1) * (j : ℝ) * ((j : ℝ) + 1))) := by
        field_simp [hj_pos.ne', hjm1_pos.ne', hjp1_pos.ne']
        ring
      have hnum_pos : 0 ≤ 3 * (j : ℝ) ^ 3 - 2 * (j : ℝ) ^ 2 + (j : ℝ) := by nlinarith
      have hden_pos : 0 < 2 * (j : ℝ) ^ 2 * (((j : ℝ) - 1) * (j : ℝ) * ((j : ℝ) + 1)) := by positivity
      linarith [div_nonneg hnum_pos hden_pos.le]
    rw [hx_eq] at hx2 ⊢
    linarith
  have hpos_frac : 0 < (2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1) := by
    exact div_pos (by linarith) (by linarith)
  calc Real.log ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1))
    ≤ Real.log (Real.exp x) := Real.log_le_log hpos_frac (halg.trans hexp)
    _ = x := Real.log_exp x

lemma harmonic_lower_mid {a k : ℕ} (ha : 2 ≤ a) (hak : a ≤ k) :
    Real.log ((2 * (k : ℝ) + 1) / (2 * (a : ℝ) - 1)) -
        1 / (2 * ((a - 1 : ℕ) : ℝ) * (a : ℝ)) ≤
      ∑ j ∈ Finset.Icc a k, (1 : ℝ) / (j : ℝ) := by
  have hlog_tele : ∑ j ∈ Finset.Icc a k, Real.log ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1)) =
      Real.log ((2 * (k : ℝ) + 1) / (2 * (a : ℝ) - 1)) := by
    induction k, hak using Nat.le_induction with
    | base => simp
    | succ k hak ih =>
      have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (ha.trans hak)
      have hnum : (0 : ℝ) < (2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ) - 1) := by
        push_cast; exact div_pos (by linarith) (by linarith)
      rw [← Real.log_mul hnum.ne' (div_pos (by linarith) (by linarith)).ne']
      congr 1; push_cast
      have h1 : 2 * (k : ℝ) + 1 ≠ 0 := by linarith
      have h2 : 2 * (a : ℝ) - 1 ≠ 0 := by linarith
      rw [show 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 by ring]
      field_simp [h1, h2]
  have hfrac_tele : ∑ j ∈ Finset.Icc a k,
        (1 / (2 * ((j - 1 : ℕ) : ℝ) * (j : ℝ)) - 1 / (2 * (j : ℝ) * ((j + 1 : ℕ) : ℝ))) =
      1 / (2 * ((a - 1 : ℕ) : ℝ) * (a : ℝ)) - 1 / (2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
    clear hlog_tele
    induction k, hak using Nat.le_induction with
    | base => simp
    | succ k hak ih =>
      have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hsum : ∑ j ∈ Finset.Icc a k, Real.log ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1)) ≤
      (∑ j ∈ Finset.Icc a k, (1 : ℝ) / (j : ℝ)) +
        ∑ j ∈ Finset.Icc a k,
          (1 / (2 * ((j - 1 : ℕ) : ℝ) * (j : ℝ)) - 1 / (2 * (j : ℝ) * ((j + 1 : ℕ) : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj => harmonic_lower_mid_step (by have := (Finset.mem_Icc.mp hj).1; omega)
  rw [hlog_tele, hfrac_tele] at hsum
  have hpos : (0 : ℝ) ≤ 1 / (2 * (k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by positivity
  linarith

lemma harmonic_upper {a k : ℕ} (ha : 1 ≤ a) (hak : a ≤ k) :
    ∑ j ∈ Finset.Icc a k, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log ((k : ℝ) / (a : ℝ)) := by
  induction k, hak using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_self hapos.ne', Real.log_one, add_zero]
    rw [one_div_le hapos zero_lt_one, div_one]
    exact_mod_cast ha
  | succ k hak ih =>
    have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep := Real.one_sub_inv_le_log_of_pos (div_pos hk1pos hkpos)
    have hstep2 : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hkpos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]; ring
    have hlog_add : Real.log (((k + 1 : ℕ) : ℝ) / (a : ℝ)) =
        Real.log ((k : ℝ) / (a : ℝ)) + Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      rw [← Real.log_mul (div_pos hkpos hapos).ne' (div_pos hk1pos hkpos).ne']
      congr 1; field_simp [hkpos.ne', hapos.ne']
    linarith

/-! ### Part 3D: Analytic bounds on e and log 3 -/

lemma exp_one_le : Real.exp 1 ≤ 2719 / 1000 := by
  have h := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 7) (by norm_num)
  rw [abs_le] at h
  have hsum : ∑ m ∈ Finset.range 7, (1 : ℝ) ^ m / (m.factorial : ℝ) +
      |(1 : ℝ)| ^ 7 * ((7 : ℕ).succ / ((7 : ℕ).factorial * (7 : ℕ))) ≤ 2719 / 1000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [h.2]

lemma log_three_le : Real.log 3 ≤ 11 / 10 := by
  have h := Real.sum_le_exp_of_nonneg (x := (11 / 10 : ℝ)) (by norm_num) 6
  have h3 : (3 : ℝ) ≤ ∑ i ∈ Finset.range 6, (11 / 10 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  calc Real.log 3 ≤ Real.log (Real.exp (11 / 10)) := Real.log_le_log (by norm_num) (h3.trans h)
    _ = 11 / 10 := Real.log_exp _

lemma log_three_ge : (10986 : ℝ) / 10000 ≤ Real.log 3 := by
  have h := Real.exp_bound (x := (5493 / 10000 : ℝ)) (by norm_num) (n := 7) (by norm_num)
  rw [abs_le] at h
  have hsum : ∑ m ∈ Finset.range 7, (5493 / 10000 : ℝ) ^ m / (m.factorial : ℝ) +
      |(5493 / 10000 : ℝ)| ^ 7 * ((7 : ℕ).succ / ((7 : ℕ).factorial * (7 : ℕ))) ≤ 173205 / 100000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_half : Real.exp (5493 / 10000) ≤ 173205 / 100000 := by linarith [h.2]
  have hexp_full : Real.exp (10986 / 10000) ≤ 3 := by
    have h2 : (10986 / 10000 : ℝ) = 5493 / 10000 + 5493 / 10000 := by norm_num
    rw [h2, Real.exp_add]
    have hpos : 0 ≤ Real.exp (5493 / 10000) := (Real.exp_pos _).le
    nlinarith
  calc (10986 : ℝ) / 10000 = Real.log (Real.exp (10986 / 10000)) := (Real.log_exp _).symm
    _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos _) hexp_full

/-! ### Part 3E: Non-exceptional Case (phi(M) >= 33 * tau(M)) -/

lemma wPrelimSum_nonexceptional {M k : ℕ} (hM : 5 ≤ M) (hsq : Squarefree M)
    (hphi : 33 * tau M ≤ M.totient) (hk : 1 ≤ k) :
    1 + Real.log ((k : ℝ) / (M : ℝ)) ≤ wPrelimSum M k := by
  have hMpos : 0 < M := by omega
  have hMge67 : 67 ≤ M := by
    have hpf : M.primeFactors.Nonempty := by
      rw [Nat.nonempty_primeFactors]; omega
    have htau2 : 2 ≤ tau M := by
      unfold tau
      exact Nat.le_self_pow (Finset.card_pos.mpr hpf).ne' 2
    have htot_lt : M.totient < M := Nat.totient_lt M (by omega)
    omega
  by_cases h3k : 3 * k < M
  · have hlt : (k : ℝ) / (M : ℝ) < 1 / 3 := by
      rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hMpos) (by norm_num)]
      have : (3 * k : ℝ) < (M : ℝ) := by exact_mod_cast h3k
      linarith
    have hlog : Real.log ((k : ℝ) / (M : ℝ)) < -Real.log 3 := by
      calc Real.log ((k : ℝ) / (M : ℝ)) < Real.log (1 / 3) :=
            Real.log_lt_log (div_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hMpos)) hlt
        _ = -Real.log 3 := by rw [one_div, Real.log_inv]
    linarith [log_three_ge, wPrelimSum_nonneg M k]
  · push Not at h3k
    let a := (M + 2) / 3
    have ha23 : 23 ≤ a := by dsimp [a]; omega
    have hak : a ≤ k := by dsimp [a]; omega
    have h3a_ge : M ≤ 3 * a := by dsimp [a]; omega
    have h3a_le : 3 * a ≤ M + 2 := by dsimp [a]; omega
    have hsub : (Finset.Icc a k).filter (fun j => Nat.Coprime j M) ⊆
        (Finset.Icc 1 k).filter (fun j => Nat.Coprime j M) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      exact ⟨⟨by omega, hj.1.2⟩, hj.2⟩
    have hw_ge : ∑ j ∈ (Finset.Icc a k).filter (fun j => Nat.Coprime j M), 1 / (delta M * (j : ℝ)) ≤
        wPrelimSum M k := by
      unfold wPrelimSum
      calc ∑ j ∈ (Finset.Icc a k).filter (fun j => Nat.Coprime j M), 1 / (delta M * (j : ℝ))
        ≤ ∑ j ∈ (Finset.Icc a k).filter (fun j => Nat.Coprime j M), wPrelim M j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hja : a ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
            unfold wPrelim
            rw [if_pos (by omega)]
            linarith [extraWeight_nonneg M j]
        _ ≤ ∑ j ∈ (Finset.Icc 1 k).filter (fun j => Nat.Coprime j M), wPrelim M j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => wPrelim_nonneg M j
    have habel := abel_lower_bound hMpos hsq (by omega : 1 ≤ a) hak
    have hE0 : (coprimeCount M (a - 1) : ℝ) - delta M * ((a - 1 : ℕ) : ℝ) ≤ (tau M : ℝ) / 2 :=
      (abs_le.mp (coprimeCount_discrepancy hMpos hsq (a - 1))).2
    have hharm := harmonic_lower_mid (by omega : 2 ≤ a) hak
    have hdpos : 0 < delta M := delta_pos hMpos
    have hapos : (0 : ℝ) < (a : ℝ) := by positivity
    have hMposR : (0 : ℝ) < (M : ℝ) := by positivity
    have hkposR : (0 : ℝ) < (k : ℝ) := by positivity
    have hphiR : (33 : ℝ) * (tau M : ℝ) ≤ (M.totient : ℝ) := by exact_mod_cast hphi
    have htotpos : (0 : ℝ) < (M.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hMpos)
    have herr_abel : ((tau M : ℝ) / 2 + ((coprimeCount M (a - 1) : ℝ) - delta M * ((a - 1 : ℕ) : ℝ))) /
        (delta M * (a : ℝ)) ≤ (M : ℝ) / (33 * (a : ℝ)) := by
      have h1 : (tau M : ℝ) / 2 + ((coprimeCount M (a - 1) : ℝ) - delta M * ((a - 1 : ℕ) : ℝ)) ≤ (tau M : ℝ) := by
        linarith
      have h2 : (tau M : ℝ) / (delta M * (a : ℝ)) = ((tau M : ℝ) / (M.totient : ℝ)) * ((M : ℝ) / (a : ℝ)) := by
        unfold delta; field_simp [hMposR.ne', htotpos.ne', hapos.ne']
      have h3 : (tau M : ℝ) / (M.totient : ℝ) ≤ 1 / 33 := by
        rw [div_le_div_iff₀ htotpos (by norm_num)]; linarith
      calc ((tau M : ℝ) / 2 + ((coprimeCount M (a - 1) : ℝ) - delta M * ((a - 1 : ℕ) : ℝ))) / (delta M * (a : ℝ))
        ≤ (tau M : ℝ) / (delta M * (a : ℝ)) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = ((tau M : ℝ) / (M.totient : ℝ)) * ((M : ℝ) / (a : ℝ)) := h2
        _ ≤ (1 / 33) * ((M : ℝ) / (a : ℝ)) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (M : ℝ) / (33 * (a : ℝ)) := by ring
    have hmid_err : 1 / (2 * ((a - 1 : ℕ) : ℝ) * (a : ℝ)) ≤ 1 / 1012 := by
      have h1 : (22 : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ a - 1 by omega)
      have h2 : (23 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha23
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      nlinarith
    have hlog_3kM : Real.log ((3 * (k : ℝ)) / (M : ℝ)) = Real.log 3 + Real.log ((k : ℝ) / (M : ℝ)) := by
      rw [show (3 * (k : ℝ)) / (M : ℝ) = 3 * ((k : ℝ) / (M : ℝ)) by ring,
          Real.log_mul (by norm_num) (div_pos hkposR hMposR).ne']
    by_cases hmod : 3 * a ≤ M + 1
    · have h2a : 2 * (a : ℝ) - 1 ≤ 2 * (M : ℝ) / 3 := by
        have : (3 * a : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hmod
        linarith
      have hfrac : (3 * (k : ℝ)) / (M : ℝ) ≤ (2 * (k : ℝ) + 1) / (2 * (a : ℝ) - 1) := by
        rw [div_le_div_iff₀ hMposR (by linarith [show (23 : ℝ) ≤ a from by exact_mod_cast ha23])]
        nlinarith
      have hlog_ge : Real.log ((3 * (k : ℝ)) / (M : ℝ)) ≤ Real.log ((2 * (k : ℝ) + 1) / (2 * (a : ℝ) - 1)) :=
        Real.log_le_log (by positivity) hfrac
      have hMa : (M : ℝ) / (33 * (a : ℝ)) ≤ 3 / 33 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (M : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast h3a_ge
        linarith
      linarith [log_three_ge]
    · have h3a_eq : 3 * a = M + 2 := by omega
      have h2a_eq : 2 * (a : ℝ) - 1 = (2 * (M : ℝ) + 1) / 3 := by
        have : (3 : ℝ) * (a : ℝ) = (M : ℝ) + 2 := by exact_mod_cast h3a_eq
        linarith
      have hfrac : ((3 * (k : ℝ)) / (M : ℝ)) / (1 + 1 / (2 * (M : ℝ))) ≤ (2 * (k : ℝ) + 1) / (2 * (a : ℝ) - 1) := by
        rw [h2a_eq]
        have h1 : ((3 * (k : ℝ)) / (M : ℝ)) / (1 + 1 / (2 * (M : ℝ))) = (6 * (k : ℝ)) / (2 * (M : ℝ) + 1) := by
          field_simp [hMposR.ne', (by linarith : 2 * (M : ℝ) + 1 ≠ 0)]; ring
        rw [h1, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      have hlog_ge : Real.log ((3 * (k : ℝ)) / (M : ℝ)) - 1 / (2 * (M : ℝ)) ≤
          Real.log ((2 * (k : ℝ) + 1) / (2 * (a : ℝ) - 1)) := by
        have h1 := Real.log_le_log (by positivity) hfrac
        rw [Real.log_div (by positivity) (by positivity)] at h1
        have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (2 * (M : ℝ)))
        linarith
      have hMa_plus : (M : ℝ) / (33 * (a : ℝ)) + 1 / (2 * (M : ℝ)) ≤ 96 / 1000 := by
        have ha_eq : (a : ℝ) = ((M : ℝ) + 2) / 3 := by
          have : (3 : ℝ) * (a : ℝ) = (M : ℝ) + 2 := by exact_mod_cast h3a_eq
          linarith
        rw [ha_eq]
        have hMR : (67 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMge67
        have hcomb : (M : ℝ) / (33 * (((M : ℝ) + 2) / 3)) + 1 / (2 * (M : ℝ)) =
            (2 * (M : ℝ) ^ 2 + 11 * (M : ℝ) + 22) / (22 * (M : ℝ) * ((M : ℝ) + 2)) := by
          field_simp [hMposR.ne', (by linarith : (M : ℝ) + 2 ≠ 0)]; ring
        rw [hcomb, div_le_iff₀ (by positivity)]
        nlinarith
      linarith [log_three_ge]

/-! ### Part 3F: Exceptional Case via Kernel Checker + Soundness -/

def U : ℕ := 1000000

def logTestGo (U z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, total => total
  | r + 1, idx, term, total =>
    let term' := term * z / (idx * U)
    logTestGo U z r (idx + 1) term' (total + term')

def logTest (z b M : ℕ) : Bool :=
  if 3 * b < M then true
  else if b ≤ M && z ≥ U then true
  else
    let terms := if z ≤ U then 6 else 12
    let total := logTestGo U z terms 1 U U
    1000 * M * total ≥ 2719 * b * U

def isAdmMod (b : ℕ) (ps : List ℕ) : Bool :=
  ps.all fun q => b % q ≠ 0 || (b % (q * q) == 0 && b % (q * q * q) ≠ 0)

def extra1 (M : ℕ) : ℕ :=
  if M == 10 then 25 * U / 100
  else if M == 15 then 8 * U / 100
  else if M == 22 || M == 34 || M == 46 then 16 * U / 100
  else 0

def stepRow (M phiM : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, curZ => some curZ
  | r + 1, curB, curZ =>
      let z0 := if curB == 1 then curZ + extra1 M else curZ
      let z1 := if M == 10 && curB == 3 then z0 + 18 * U / 100 else z0
      let z2 := if 3 * curB ≥ M && Nat.gcd curB M == 1 then z1 + M * U / (phiM * curB) else z1
      if isAdmMod curB ps && !logTest z2 curB M then none
      else stepRow M phiM ps r (curB + 1) z2

def tryCutRow (M phiM tauM : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, K_cut, b, z =>
      let target := K_cut * M
      match stepRow M phiM ps (target + 1 - b) b z with
      | none => false
      | some zEnd =>
        let err1 := (tauM * U + 2 * K_cut * phiM - 1) / (2 * K_cut * phiM)
        let err2 := (U + K_cut * M - 1) / (K_cut * M)
        if zEnd ≥ err1 + err2 && logTest (zEnd - err1 - err2) K_cut 1 then true
        else tryCutRow M phiM tauM ps f (K_cut + 1) (target + 1) zEnd

def coprimeCntGo (M : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => coprimeCntGo M n (if Nat.gcd (n + 1) M == 1 then acc + 1 else acc)

def abelFastOk (M phiM tauM : ℕ) : Bool :=
  if M < 67 then false
  else
    let a := (M + 2) / 3
    let cc := coprimeCntGo M (a - 1) 0
    let e2 := if 3 * a ≤ M + 1 then 0 else 500 / M + 1
    let num1 := tauM * M + 2 * (cc * M) - 2 * phiM * (a - 1)
    let rhs := (97 - e2) * 2 * phiM * a
    e2 ≤ 97 && num1 * 1000 ≤ rhs

def stepZ (M phiM : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, curZ => curZ
  | r + 1, curB, curZ =>
    let z2 := if 3 * curB ≥ M && Nat.gcd curB M == 1 then curZ + M * U / (phiM * curB) else curZ
    stepZ M phiM r (curB + 1) z2

def stepBlock (M phiM : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, curZ => some curZ
  | fuel + 1, curB, endB, curZ =>
    if curB > endB then some curZ
    else if 3 * curB < M then
      let hi := min endB ((M - 1) / 3)
      let z0 := if curB == 1 then curZ + extra1 M else curZ
      let z1 := if M == 10 && curB ≤ 3 && 3 ≤ hi then z0 + 18 * U / 100 else z0
      stepBlock M phiM ps fuel (hi + 1) endB z1
    else
      let step := max 1 (curB / 25)
      let hi := min endB (curB + step - 1)
      if logTest curZ hi M then
        stepBlock M phiM ps fuel (hi + 1) endB (stepZ M phiM (hi + 1 - curB) curB curZ)
      else
        let z2 := if Nat.gcd curB M == 1 then curZ + M * U / (phiM * curB) else curZ
        if isAdmMod curB ps && !logTest z2 curB M then none
        else stepBlock M phiM ps fuel (curB + 1) endB z2

def tryCutFast (M phiM tauM : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, K_cut, b, z =>
    let target := K_cut * M
    match stepBlock M phiM ps (target + 1 - b) b target z with
    | none => false
    | some zEnd =>
      let err1 := (tauM * U + 2 * K_cut * phiM - 1) / (2 * K_cut * phiM)
      let err2 := (U + K_cut * M - 1) / (K_cut * M)
      if zEnd ≥ err1 + err2 && logTest (zEnd - err1 - err2) K_cut 1 then true
      else tryCutFast M phiM tauM ps f (K_cut + 1) (target + 1) zEnd

def checkRowLoop (M phiM tauM : ℕ) (ps : List ℕ) : Bool :=
  abelFastOk M phiM tauM || tryCutFast M phiM tauM ps 9 1 1 0

def primesGe5Le131 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

def checkWith23 (M phiM tauM : ℕ) (ps : List ℕ) : Bool :=
  (if phiM < 33 * tauM then checkRowLoop M phiM tauM ps else true) &&
  (if phiM < 33 * (2 * tauM) then checkRowLoop (2 * M) phiM (2 * tauM) (2 :: ps) else true) &&
  (if 2 * phiM < 33 * (2 * tauM) then checkRowLoop (3 * M) (2 * phiM) (2 * tauM) (3 :: ps) else true) &&
  (if 2 * phiM < 33 * (4 * tauM) then checkRowLoop (6 * M) (2 * phiM) (4 * tauM) (2 :: 3 :: ps) else true)

def checkGo3 (p1 p2 : ℕ) : List ℕ → Bool
  | [] => true
  | p3 :: r3 =>
      if (p1 - 1) * (p2 - 1) * (p3 - 1) ≥ 33 * 16 then true
      else checkWith23 (p1 * p2 * p3) ((p1 - 1) * (p2 - 1) * (p3 - 1)) 8 [p1, p2, p3] && checkGo3 p1 p2 r3

def checkGo2 (p1 : ℕ) : List ℕ → Bool
  | [] => true
  | p2 :: r2 =>
      if (p1 - 1) * (p2 - 1) ≥ 33 * 8 then true
      else checkWith23 (p1 * p2) ((p1 - 1) * (p2 - 1)) 4 [p1, p2] && checkGo3 p1 p2 r2 && checkGo2 p1 r2

def checkGo1 : List ℕ → Bool
  | [] => true
  | p1 :: r1 =>
      checkWith23 p1 (p1 - 1) 2 [p1] && checkGo2 p1 r1 && checkGo1 r1

def checkAllRows : Bool := checkGo1 primesGe5Le131

lemma checkAllRows_of_parts (p1 p2 : ℕ) (r : List ℕ)
    (h1 : checkWith23 p1 (p1 - 1) 2 [p1] = true)
    (h2 : (checkWith23 (p1 * p2) ((p1 - 1) * (p2 - 1)) 4 [p1, p2] && checkGo3 p1 p2 r) = true)
    (h3 : checkGo2 p1 r = true)
    (h4 : checkGo1 (p2 :: r) = true) :
    checkGo1 (p1 :: p2 :: r) = true := by
  change (checkWith23 p1 (p1 - 1) 2 [p1] && checkGo2 p1 (p2 :: r) && checkGo1 (p2 :: r)) = true
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨h1, ?_⟩, h4⟩
  change (if (p1 - 1) * (p2 - 1) ≥ 33 * 8 then true
    else (checkWith23 (p1 * p2) ((p1 - 1) * (p2 - 1)) 4 [p1, p2] && checkGo3 p1 p2 r) && checkGo2 p1 r) = true
  split_ifs
  · rfl
  · rw [Bool.and_eq_true]; exact ⟨h2, h3⟩

theorem rows_p5_1 : checkWith23 5 (5 - 1) 2 [5] = true := by decide +kernel
theorem rows_p5_7 : (checkWith23 (5 * 7) ((5 - 1) * (7 - 1)) 4 [5, 7] && checkGo3 5 7 (primesGe5Le131.drop 2)) = true := by decide +kernel
theorem rows_p5_rest : checkGo2 5 (primesGe5Le131.drop 2) = true := by decide +kernel
theorem rp_7 : (checkWith23 7 (7 - 1) 2 [7] && checkGo2 7 (primesGe5Le131.drop 2)) = true := by decide +kernel
theorem rp_11 : (checkWith23 11 (11 - 1) 2 [11] && checkGo2 11 (primesGe5Le131.drop 3)) = true := by decide +kernel
theorem rp_13 : (checkWith23 13 (13 - 1) 2 [13] && checkGo2 13 (primesGe5Le131.drop 4)) = true := by decide +kernel
theorem rp_17 : (checkWith23 17 (17 - 1) 2 [17] && checkGo2 17 (primesGe5Le131.drop 5)) = true := by decide +kernel
theorem rp_19_rest : checkGo1 (primesGe5Le131.drop 5) = true := by decide +kernel

private lemma checkGo1_cons_of {p : ℕ} {r : List ℕ}
    (h1 : (checkWith23 p (p - 1) 2 [p] && checkGo2 p r) = true)
    (h2 : checkGo1 r = true) : checkGo1 (p :: r) = true := by
  change (checkWith23 p (p - 1) 2 [p] && checkGo2 p r && checkGo1 r) = true
  rw [Bool.and_eq_true]; exact ⟨h1, h2⟩

theorem rows_p7_rest : checkGo1 (7 :: primesGe5Le131.drop 2) = true := by
  have h17 : checkGo1 (17 :: primesGe5Le131.drop 5) = true := checkGo1_cons_of rp_17 rp_19_rest
  have h13 : checkGo1 (13 :: primesGe5Le131.drop 4) = true := by
    have hd : primesGe5Le131.drop 4 = 17 :: primesGe5Le131.drop 5 := rfl
    exact checkGo1_cons_of rp_13 (hd ▸ h17)
  have h11 : checkGo1 (11 :: primesGe5Le131.drop 3) = true := by
    have hd : primesGe5Le131.drop 3 = 13 :: primesGe5Le131.drop 4 := rfl
    exact checkGo1_cons_of rp_11 (hd ▸ h13)
  have hd : primesGe5Le131.drop 2 = 11 :: primesGe5Le131.drop 3 := rfl
  exact checkGo1_cons_of rp_7 (hd ▸ h11)

theorem all_rows_ok : checkAllRows = true := by
  have hp : primesGe5Le131 = 5 :: 7 :: primesGe5Le131.drop 2 := rfl
  unfold checkAllRows; rw [hp]
  exact checkAllRows_of_parts 5 7 (primesGe5Le131.drop 2) rows_p5_1 rows_p5_7 rows_p5_rest rows_p7_rest

lemma logTest_go_le (U z : ℕ) (hU : 0 < U) :
    ∀ rem idx term total : ℕ, 1 ≤ idx →
      (term : ℝ) ≤ (U : ℝ) * ((z : ℝ) / (U : ℝ)) ^ (idx - 1) / (((idx - 1).factorial : ℕ) : ℝ) →
      (total : ℝ) ≤ (U : ℝ) * ∑ j ∈ Finset.range idx, ((z : ℝ) / (U : ℝ)) ^ j / ((j.factorial : ℕ) : ℝ) →
      (logTestGo U z rem idx term total : ℝ) ≤
        (U : ℝ) * ∑ j ∈ Finset.range (idx + rem), ((z : ℝ) / (U : ℝ)) ^ j / ((j.factorial : ℕ) : ℝ) := by
  intro rem
  induction rem with
  | zero =>
    intro idx term total _ _ htot
    rw [logTestGo, add_zero]; exact htot
  | succ r ih =>
    intro idx term total hidx hterm htot
    rw [logTestGo]
    have hUpos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU
    have hidxpos : (0 : ℝ) < (idx : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv : ((term * z / (idx * U) : ℕ) : ℝ) ≤ (term : ℝ) * (z : ℝ) / ((idx : ℝ) * (U : ℝ)) := by
      have h1 : ((term * z / (idx * U) * (idx * U) : ℕ) : ℝ) ≤ ((term * z : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (term * z) (idx * U)
      push_cast at h1; rw [le_div_iff₀ (by positivity)]; exact h1
    have hidx_eq : idx = (idx - 1) + 1 := by omega
    have hfac : (idx.factorial : ℝ) = (idx : ℝ) * ((idx - 1).factorial : ℝ) := by
      have hcast : ((idx - 1 : ℕ) : ℝ) + 1 = (idx : ℝ) := by exact_mod_cast hidx_eq.symm
      conv_lhs => rw [hidx_eq]
      rw [Nat.factorial_succ]; push_cast; rw [hcast]
    have hpow : ((z : ℝ) / (U : ℝ)) ^ idx = ((z : ℝ) / (U : ℝ)) ^ (idx - 1) * ((z : ℝ) / (U : ℝ)) := by
      conv_lhs => rw [hidx_eq]
      rw [pow_succ]
    have hterm' : ((term * z / (idx * U) : ℕ) : ℝ) ≤
        (U : ℝ) * ((z : ℝ) / (U : ℝ)) ^ idx / ((idx.factorial : ℕ) : ℝ) := by
      calc ((term * z / (idx * U) : ℕ) : ℝ)
        ≤ (term : ℝ) * (z : ℝ) / ((idx : ℝ) * (U : ℝ)) := hdiv
        _ ≤ ((U : ℝ) * ((z : ℝ) / (U : ℝ)) ^ (idx - 1) / (((idx - 1).factorial : ℕ) : ℝ)) *
              (z : ℝ) / ((idx : ℝ) * (U : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hterm (Nat.cast_nonneg z)) (by positivity)
        _ = (U : ℝ) * ((z : ℝ) / (U : ℝ)) ^ idx / ((idx.factorial : ℕ) : ℝ) := by
            rw [hfac, hpow]
            have hfpos : (((idx - 1).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hUpos.ne', hidxpos.ne', hfpos]
    have htot' : ((total + term * z / (idx * U) : ℕ) : ℝ) ≤
        (U : ℝ) * ∑ j ∈ Finset.range (idx + 1), ((z : ℝ) / (U : ℝ)) ^ j / ((j.factorial : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, mul_add, ← mul_div_assoc]; push_cast; linarith
    have heq : idx + 1 + r = idx + (r + 1) := by omega
    rw [← heq]
    exact ih (idx + 1) (term * z / (idx * U)) (total + term * z / (idx * U)) (by omega)
      (by rwa [Nat.add_sub_cancel]) htot'

lemma logTest_sound {z b M : ℕ} (hb : 0 < b) (hM : 0 < M) (h : logTest z b M = true) :
    1 + Real.log ((b : ℝ) / (M : ℝ)) ≤ (z : ℝ) / (U : ℝ) := by
  have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  unfold logTest at h
  by_cases h3b : 3 * b < M
  · have hlt : (b : ℝ) / (M : ℝ) < 1 / 3 := by
      rw [div_lt_div_iff₀ hMpos (by norm_num)]
      have : (3 * b : ℝ) < (M : ℝ) := by exact_mod_cast h3b
      linarith
    have hlog_lt : Real.log ((b : ℝ) / (M : ℝ)) < -Real.log 3 := by
      calc Real.log ((b : ℝ) / (M : ℝ)) < Real.log (1 / 3) := Real.log_lt_log (div_pos hbpos hMpos) hlt
        _ = -Real.log 3 := by rw [one_div, Real.log_inv]
    have hz_nn : (0 : ℝ) ≤ (z : ℝ) / (U : ℝ) := by positivity
    linarith [log_three_ge]
  · rw [if_neg h3b] at h
    by_cases hbm : b ≤ M ∧ z ≥ U
    · have hle1 : (b : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast hbm.1)
      have hlog0 : Real.log ((b : ℝ) / (M : ℝ)) ≤ 0 := Real.log_nonpos (div_pos hbpos hMpos).le hle1
      have hz1 : (1 : ℝ) ≤ (z : ℝ) / (U : ℝ) := (one_le_div hUpos).mpr (by exact_mod_cast hbm.2)
      linarith
    · have hbm_f : ¬ (decide (b ≤ M) && decide (z ≥ U)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hbm
      rw [if_neg hbm_f] at h
      simp only [ge_iff_le, decide_eq_true_eq] at h
      set terms := if z ≤ U then 6 else 12
      have hgo := logTest_go_le U z (by norm_num [U]) terms 1 U U (le_refl 1) (by simp) (by simp)
      have hexp_ge : (logTestGo U z terms 1 U U : ℝ) / (U : ℝ) ≤ Real.exp ((z : ℝ) / (U : ℝ)) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (z : ℝ) / (U : ℝ)) (1 + terms)
        rw [div_le_iff₀ hUpos]
        linarith [mul_le_mul_of_nonneg_left hsum hUpos.le]
      have hnatR : (2719 : ℝ) * (b : ℝ) * (U : ℝ) ≤ 1000 * (M : ℝ) * (logTestGo U z terms 1 U U : ℝ) := by
        exact_mod_cast h
      have hratio : (2719 / 1000 : ℝ) * ((b : ℝ) / (M : ℝ)) ≤ (logTestGo U z terms 1 U U : ℝ) / (U : ℝ) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hUpos]
        linarith
      have he1 := exp_one_le
      have hexp_lhs : Real.exp (1 + Real.log ((b : ℝ) / (M : ℝ))) ≤ Real.exp ((z : ℝ) / (U : ℝ)) := by
        rw [Real.exp_add, Real.exp_log (div_pos hbpos hMpos)]
        calc Real.exp 1 * ((b : ℝ) / (M : ℝ))
          ≤ (2719 / 1000 : ℝ) * ((b : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_right he1 (by positivity)
          _ ≤ (logTestGo U z terms 1 U U : ℝ) / (U : ℝ) := hratio
          _ ≤ Real.exp ((z : ℝ) / (U : ℝ)) := hexp_ge
      exact Real.exp_le_exp.mp hexp_lhs

lemma extra1_le_extraWeight (M : ℕ) : (extra1 M : ℝ) / (U : ℝ) ≤ extraWeight M 1 := by
  unfold extra1 extraWeight U
  by_cases h10 : M = 10
  · subst h10; norm_num
  · by_cases h15 : M = 15
    · subst h15; norm_num
    · by_cases h22 : M = 22
      · subst h22; norm_num
      · by_cases h34 : M = 34
        · subst h34; norm_num
        · by_cases h46 : M = 46
          · subst h46; norm_num
          · simp [h10, h15, h22, h34, h46]

lemma stepRow_sound {M : ℕ} (hM : 0 < M) (ps : List ℕ) :
    ∀ rem b z zEnd : ℕ, 1 ≤ b →
      (z : ℝ) / (U : ℝ) ≤ wPrelimSum M (b - 1) →
      stepRow M M.totient ps rem b z = some zEnd →
      (zEnd : ℝ) / (U : ℝ) ≤ wPrelimSum M (b + rem - 1) ∧
      (∀ k, b ≤ k → k < b + rem → isAdmMod k ps = true →
        1 + Real.log ((k : ℝ) / (M : ℝ)) ≤ wPrelimSum M k) := by
  intro rem
  induction rem with
  | zero =>
    intro b z zEnd _ hz hstep
    simp only [stepRow, Option.some.injEq] at hstep
    subst hstep
    exact ⟨by simpa using hz, fun k h1 h2 => by omega⟩
  | succ r ih =>
    intro b z zEnd hb hz hstep
    simp only [stepRow] at hstep
    set z0 := if (b == 1) = true then z + extra1 M else z
    set z1 := if ((M == 10) && (b == 3)) = true then z0 + 18 * U / 100 else z0
    set z2 := if (decide (3 * b ≥ M) && (Nat.gcd b M == 1)) = true then z1 + M * U / (M.totient * b) else z1
    have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have htotpos : (0 : ℝ) < (M.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_succ : wPrelimSum M b = wPrelimSum M (b - 1) +
        if Nat.Coprime b M then wPrelim M b else 0 := by
      unfold wPrelimSum
      have hIcc : Finset.Icc 1 b = insert b (Finset.Icc 1 (b - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : b ∉ Finset.Icc 1 (b - 1) := by simp; omega
      rw [hIcc, Finset.filter_insert]
      split_ifs with hcop
      · rw [Finset.sum_insert (fun hc => hnot (Finset.mem_filter.mp hc).1)]; ring
      · ring
    have hz2_le : (z2 : ℝ) / (U : ℝ) ≤ wPrelimSum M b := by
      rw [hsum_succ]
      have hstep_add : ((z2 : ℝ) - (z : ℝ)) / (U : ℝ) ≤ if Nat.Coprime b M then wPrelim M b else 0 := by
        have hpart1 : ((z1 : ℝ) - (z : ℝ)) / (U : ℝ) ≤ if Nat.Coprime b M then extraWeight M b else 0 := by
          dsimp [z1, z0]
          by_cases hb1 : b = 1
          · subst hb1
            rw [if_neg (by simp), if_pos (by simp), if_pos (Nat.coprime_one_left M)]
            push_cast
            have : ((z : ℝ) + (extra1 M : ℝ) - (z : ℝ)) / (U : ℝ) = (extra1 M : ℝ) / (U : ℝ) := by ring
            rw [this]
            exact extra1_le_extraWeight M
          · by_cases h103 : M = 10 ∧ b = 3
            · rcases h103 with ⟨rfl, rfl⟩
              have hcop310 : Nat.Coprime 3 10 := by decide
              rw [if_pos (by decide), if_neg (by decide), if_pos hcop310]
              unfold extraWeight U; norm_num
            · have hcondB : ¬ (((M == 10) && (b == 3)) = true) := by simp [h103]
              rw [if_neg hcondB, if_neg (by simpa using hb1)]
              have : ((z : ℝ) - (z : ℝ)) / (U : ℝ) = 0 := by ring
              rw [this]
              split_ifs
              · exact extraWeight_nonneg M b
              · exact le_refl 0
        have hpart2 : ((z2 : ℝ) - (z1 : ℝ)) / (U : ℝ) ≤
            if Nat.Coprime b M then (if M ≤ 3 * b then 1 / (delta M * (b : ℝ)) else 0) else 0 := by
          dsimp [z2]
          by_cases hcond : (decide (3 * b ≥ M) && (Nat.gcd b M == 1)) = true
          · rw [if_pos hcond]
            rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            have hcop : Nat.Coprime b M := Nat.coprime_iff_gcd_eq_one.mpr hcond.2
            rw [if_pos hcop, if_pos hcond.1]
            have h1 : ((M * U / (M.totient * b) : ℕ) : ℝ) * ((M.totient : ℝ) * (b : ℝ)) ≤ (M : ℝ) * (U : ℝ) := by
              exact_mod_cast Nat.div_mul_le_self (M * U) (M.totient * b)
            push_cast
            have h2 : ((z1 : ℝ) + ((M * U / (M.totient * b) : ℕ) : ℝ) - (z1 : ℝ)) / (U : ℝ) =
                ((M * U / (M.totient * b) : ℕ) : ℝ) / (U : ℝ) := by ring
            rw [h2]
            unfold delta
            rw [div_le_iff₀ hUpos]
            have h3 : (1 / ((M.totient : ℝ) / (M : ℝ) * (b : ℝ))) * (U : ℝ) =
                (M : ℝ) * (U : ℝ) / ((M.totient : ℝ) * (b : ℝ)) := by
              field_simp [hMposR.ne', htotpos.ne', hbpos.ne']
            rw [h3, le_div_iff₀ (by positivity)]
            exact h1
          · rw [if_neg hcond]
            have : ((z1 : ℝ) - (z1 : ℝ)) / (U : ℝ) = 0 := by ring
            rw [this]
            split_ifs
            · exact div_nonneg zero_le_one (mul_nonneg (delta_pos hM).le hbpos.le)
            · exact le_refl 0
            · exact le_refl 0
        have hsum_ite : (if Nat.Coprime b M then (if M ≤ 3 * b then 1 / (delta M * (b : ℝ)) else 0) else 0) +
            (if Nat.Coprime b M then extraWeight M b else 0) =
            if Nat.Coprime b M then wPrelim M b else 0 := by
          by_cases hcop : Nat.Coprime b M
          · rw [if_pos hcop, if_pos hcop, if_pos hcop]; rfl
          · rw [if_neg hcop, if_neg hcop, if_neg hcop, add_zero]
        have hadd_eq : ((z2 : ℝ) - (z : ℝ)) / (U : ℝ) =
            ((z2 : ℝ) - (z1 : ℝ)) / (U : ℝ) + ((z1 : ℝ) - (z : ℝ)) / (U : ℝ) := by ring
        linarith
      have hsplit_z : (z2 : ℝ) / (U : ℝ) = (z : ℝ) / (U : ℝ) + ((z2 : ℝ) - (z : ℝ)) / (U : ℝ) := by ring
      linarith
    have hstep' : (if (isAdmMod b ps && !logTest z2 b M) = true then none else stepRow M M.totient ps r (b + 1) z2) = some zEnd := hstep
    have hcheck : ¬ ((isAdmMod b ps && !logTest z2 b M) = true) := by
      intro hfail
      rw [if_pos hfail] at hstep'
      cases hstep'
    rw [if_neg hcheck] at hstep'
    have hrec := ih (b + 1) z2 zEnd (by omega) (by simpa using hz2_le) hstep'
    refine ⟨?_, ?_⟩
    · have : b + 1 + r - 1 = b + (r + 1) - 1 := by omega
      rw [← this]; exact hrec.1
    · intro k hbk hkb hadm
      rcases eq_or_lt_of_le hbk with rfl | hlt
      · have hlogt : logTest z2 b M = true := by
          cases hltb : logTest z2 b M
          · exfalso; apply hcheck; simp [hadm, hltb]
          · rfl
        exact (logTest_sound (by omega) hM hlogt).trans hz2_le
      · exact hrec.2 k (by omega) (by omega) hadm

lemma tryCutRow_sound {M : ℕ} (hM : 0 < M) (hsq : Squarefree M) (ps : List ℕ) :
    ∀ fuel K_cut b z : ℕ, 1 ≤ K_cut → 1 ≤ b → b ≤ K_cut * M + 1 →
      (z : ℝ) / (U : ℝ) ≤ wPrelimSum M (b - 1) →
      tryCutRow M M.totient (tau M) ps fuel K_cut b z = true →
      ∀ k, b ≤ k → isAdmMod k ps = true →
        1 + Real.log ((k : ℝ) / (M : ℝ)) ≤ wPrelimSum M k := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [tryCutRow] at h
  | succ f ih =>
    intro K_cut b z hK hb hb_le hz htry k hbk hadm
    simp only [tryCutRow] at htry
    cases hst : stepRow M M.totient ps (K_cut * M + 1 - b) b z with
    | none => rw [hst] at htry; simp at htry
    | some zEnd =>
      rw [hst] at htry
      have hstep_res := stepRow_sound hM ps (K_cut * M + 1 - b) b z zEnd hb hz hst
      have hEnd_idx : b + (K_cut * M + 1 - b) - 1 = K_cut * M := by omega
      rw [hEnd_idx] at hstep_res
      by_cases hkle : k ≤ K_cut * M
      · exact hstep_res.2 k hbk (by omega) hadm
      · push Not at hkle
        set err1 := (tau M * U + 2 * K_cut * M.totient - 1) / (2 * K_cut * M.totient)
        set err2 := (U + K_cut * M - 1) / (K_cut * M)
        dsimp only at htry
        split_ifs at htry with hcut
        · rw [Bool.and_eq_true, decide_eq_true_eq] at hcut
          have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
          have hKpos : 0 < K_cut := by omega
          have hkpos : 0 < k := by omega
          have hKMpos : 0 < K_cut * M := Nat.mul_pos hKpos hM
          have hKposR : (0 : ℝ) < (K_cut : ℝ) := Nat.cast_pos.mpr hKpos
          have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
          have hkposR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
          have hlog_cut := logTest_sound hKpos zero_lt_one hcut.2
          rw [Nat.cast_one, div_one] at hlog_cut
          -- Bound err1 and err2 from below in ℝ
          have herr1_ge : (tau M : ℝ) / (2 * (K_cut : ℝ) * (M.totient : ℝ)) ≤ (err1 : ℝ) / (U : ℝ) := by
            have hd : 0 < 2 * K_cut * M.totient := by
              have := Nat.totient_pos.mpr hM; positivity
            have hceil : tau M * U ≤ err1 * (2 * K_cut * M.totient) := by
              dsimp [err1]
              have hdm := Nat.div_add_mod (tau M * U + 2 * K_cut * M.totient - 1) (2 * K_cut * M.totient)
              rw [Nat.mul_comm (2 * K_cut * M.totient)] at hdm
              have hlt := Nat.mod_lt (tau M * U + 2 * K_cut * M.totient - 1) hd
              omega
            have hceilR : (tau M : ℝ) * (U : ℝ) ≤ (err1 : ℝ) * (2 * (K_cut : ℝ) * (M.totient : ℝ)) := by
              exact_mod_cast hceil
            rw [div_le_div_iff₀ (by positivity) hUpos]
            linarith
          have herr2_ge : (1 : ℝ) / ((K_cut : ℝ) * (M : ℝ)) ≤ (err2 : ℝ) / (U : ℝ) := by
            have hceil : U ≤ err2 * (K_cut * M) := by
              dsimp [err2]
              have hdm := Nat.div_add_mod (U + K_cut * M - 1) (K_cut * M)
              rw [Nat.mul_comm (K_cut * M)] at hdm
              have hlt := Nat.mod_lt (U + K_cut * M - 1) hKMpos
              omega
            have hceilR : (U : ℝ) ≤ (err2 : ℝ) * ((K_cut : ℝ) * (M : ℝ)) := by exact_mod_cast hceil
            rw [div_le_div_iff₀ (by positivity) hUpos]
            linarith
          -- Split wPrelimSum M k = wPrelimSum M (K_cut * M) + tail
          have hsplit : wPrelimSum M (K_cut * M) +
              ∑ j ∈ (Finset.Icc (K_cut * M + 1) k).filter (fun j => Nat.Coprime j M), 1 / (delta M * (j : ℝ)) ≤
              wPrelimSum M k := by
            unfold wPrelimSum
            have hU_Icc : Finset.Icc 1 k = Finset.Icc 1 (K_cut * M) ∪ Finset.Icc (K_cut * M + 1) k := by
              ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
            have hdisj : Disjoint (Finset.Icc 1 (K_cut * M)) (Finset.Icc (K_cut * M + 1) k) := by
              rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
            rw [hU_Icc, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
            refine add_le_add (le_refl _) ?_
            refine Finset.sum_le_sum fun j hj => ?_
            have hge : K_cut * M + 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
            unfold wPrelim
            rw [if_pos (by nlinarith)]
            linarith [extraWeight_nonneg M j]
          -- Apply abel_lower_bound on [K_cut * M + 1, k] where E(K_cut * M) = 0!
          have habel := abel_lower_bound hM hsq (by omega : 1 ≤ K_cut * M + 1) hkle
          have hE0_zero : (coprimeCount M (K_cut * M) : ℝ) - delta M * ((K_cut * M : ℕ) : ℝ) = 0 := by
            rw [coprimeCount_mul hM K_cut]
            unfold delta
            push_cast; field_simp [hMposR.ne']; ring
          simp only [Nat.add_sub_cancel] at habel
          rw [hE0_zero, add_zero] at habel
          have hharm := harmonic_lower_simple (by omega : 1 ≤ K_cut * M + 1) hkle
          have hlog_tail : Real.log ((k : ℝ) / ((K_cut : ℝ) * (M : ℝ))) - 1 / ((K_cut : ℝ) * (M : ℝ)) ≤
              Real.log (((k + 1 : ℕ) : ℝ) / ((K_cut * M + 1 : ℕ) : ℝ)) := by
            have h1 : Real.log (((k : ℝ) / ((K_cut : ℝ) * (M : ℝ))) / (1 + 1 / ((K_cut : ℝ) * (M : ℝ)))) ≤
                Real.log (((k + 1 : ℕ) : ℝ) / ((K_cut * M + 1 : ℕ) : ℝ)) := by
              refine Real.log_le_log (by positivity) ?_
              have h2 : ((k : ℝ) / ((K_cut : ℝ) * (M : ℝ))) / (1 + 1 / ((K_cut : ℝ) * (M : ℝ))) =
                  (k : ℝ) / ((K_cut : ℝ) * (M : ℝ) + 1) := by
                field_simp [(by positivity : (K_cut : ℝ) * (M : ℝ) ≠ 0),
                  (by positivity : (K_cut : ℝ) * (M : ℝ) + 1 ≠ 0)]
              rw [h2]; push_cast
              exact div_le_div_of_nonneg_right (by linarith) (by positivity)
            rw [Real.log_div (by positivity) (by positivity)] at h1
            have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((K_cut : ℝ) * (M : ℝ)))
            linarith
          have herr_abel_le : ((tau M : ℝ) / 2) / (delta M * ((K_cut * M + 1 : ℕ) : ℝ)) ≤
              (tau M : ℝ) / (2 * (K_cut : ℝ) * (M.totient : ℝ)) := by
            have hdpos := delta_pos hM
            have h1 : delta M * ((K_cut * M : ℕ) : ℝ) ≤ delta M * ((K_cut * M + 1 : ℕ) : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ hdpos.le
              exact_mod_cast Nat.le_succ _
            have h2 : delta M * ((K_cut * M : ℕ) : ℝ) = (K_cut : ℝ) * (M.totient : ℝ) := by
              unfold delta; push_cast
              field_simp [hMposR.ne']
            calc ((tau M : ℝ) / 2) / (delta M * ((K_cut * M + 1 : ℕ) : ℝ))
              ≤ ((tau M : ℝ) / 2) / (delta M * ((K_cut * M : ℕ) : ℝ)) :=
                  div_le_div_of_nonneg_left (by positivity) (mul_pos hdpos (by positivity)) h1
              _ = (tau M : ℝ) / (2 * (K_cut : ℝ) * (M.totient : ℝ)) := by rw [h2]; ring
          have hsub_cast : ((zEnd - err1 - err2 : ℕ) : ℝ) = (zEnd : ℝ) - (err1 : ℝ) - (err2 : ℝ) := by
            have h1 : err1 + err2 ≤ zEnd := hcut.1
            rw [Nat.sub_sub, Nat.cast_sub h1, Nat.cast_add]; ring
          have hlog_split : Real.log ((k : ℝ) / (M : ℝ)) =
              Real.log (K_cut : ℝ) + Real.log ((k : ℝ) / ((K_cut : ℝ) * (M : ℝ))) := by
            rw [← Real.log_mul hKposR.ne' (div_pos hkposR (mul_pos hKposR hMposR)).ne']
            congr 1; field_simp [hKposR.ne', hMposR.ne']
          have hzEnd_le := hstep_res.1
          have hdiv_sub : ((zEnd - err1 - err2 : ℕ) : ℝ) / (U : ℝ) =
              (zEnd : ℝ) / (U : ℝ) - (err1 : ℝ) / (U : ℝ) - (err2 : ℝ) / (U : ℝ) := by
            rw [hsub_cast]; ring
          linarith
        · exact ih (K_cut + 1) (K_cut * M + 1) zEnd (by omega) (by omega) (by nlinarith)
            (by simpa using hstep_res.1) htry k hkle hadm


lemma coprimeCntGo_eq (M : ℕ) : ∀ n acc : ℕ, coprimeCntGo M n acc = acc + coprimeCount M n
  | 0, acc => by simp [coprimeCntGo, coprimeCount]
  | n + 1, acc => by
    rw [coprimeCntGo, coprimeCntGo_eq M n]
    have hsucc := coprimeCount_succ M n
    by_cases hcop : Nat.gcd (n + 1) M = 1
    · have hc : Nat.Coprime (n + 1) M := Nat.coprime_iff_gcd_eq_one.mpr hcop
      rw [if_pos (by simp [hcop])]
      rw [if_pos hc] at hsucc
      have hcc : coprimeCount M (n + 1) = coprimeCount M n + 1 := by
        have : (coprimeCount M (n + 1) : ℝ) = (coprimeCount M n : ℝ) + 1 := by linarith
        exact_mod_cast this
      omega
    · have hc : ¬ Nat.Coprime (n + 1) M := fun h => hcop (Nat.coprime_iff_gcd_eq_one.mp h)
      rw [if_neg (by simp [hcop])]
      rw [if_neg hc] at hsucc
      have hcc : coprimeCount M (n + 1) = coprimeCount M n := by
        have : (coprimeCount M (n + 1) : ℝ) = (coprimeCount M n : ℝ) := by linarith
        exact_mod_cast this
      omega

lemma abelFastOk_sound {M k : ℕ} (hM : 0 < M) (hsq : Squarefree M) (hk : 1 ≤ k)
    (hok : abelFastOk M M.totient (tau M) = true) :
    1 + Real.log ((k : ℝ) / (M : ℝ)) ≤ wPrelimSum M k := by
  unfold abelFastOk at hok
  split_ifs at hok with hlt67
  have hMge67 : 67 ≤ M := by omega
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨he2_le, hnum_le⟩
  set a := (M + 2) / 3
  set cc := coprimeCntGo M (a - 1) 0
  set e2 := if 3 * a ≤ M + 1 then 0 else 500 / M + 1
  have hcc_eq : cc = coprimeCount M (a - 1) := by dsimp [cc]; rw [coprimeCntGo_eq, zero_add]
  have ha23 : 23 ≤ a := by dsimp [a]; omega
  have h3a_ge : M ≤ 3 * a := by dsimp [a]; omega
  have h3a_le : 3 * a ≤ M + 2 := by dsimp [a]; omega
  by_cases h3k : 3 * k < M
  · have hlt : (k : ℝ) / (M : ℝ) < 1 / 3 := by
      rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hM) (by norm_num)]
      have : (3 * k : ℝ) < (M : ℝ) := by exact_mod_cast h3k
      linarith
    have hlog : Real.log ((k : ℝ) / (M : ℝ)) < -Real.log 3 := by
      calc Real.log ((k : ℝ) / (M : ℝ)) < Real.log (1 / 3) :=
            Real.log_lt_log (div_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hM)) hlt
        _ = -Real.log 3 := by rw [one_div, Real.log_inv]
    linarith [log_three_ge, wPrelimSum_nonneg M k]
  · push Not at h3k
    have hak : a ≤ k := by dsimp [a]; omega
    have hsub : (Finset.Icc a k).filter (fun j => Nat.Coprime j M) ⊆
        (Finset.Icc 1 k).filter (fun j => Nat.Coprime j M) := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; exact ⟨⟨by omega, hj.1.2⟩, hj.2⟩
    have hw_ge : ∑ j ∈ (Finset.Icc a k).filter (fun j => Nat.Coprime j M), 1 / (delta M * (j : ℝ)) ≤
        wPrelimSum M k := by
      unfold wPrelimSum
      calc ∑ j ∈ (Finset.Icc a k).filter (fun j => Nat.Coprime j M), 1 / (delta M * (j : ℝ))
        ≤ ∑ j ∈ (Finset.Icc a k).filter (fun j => Nat.Coprime j M), wPrelim M j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hja : a ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
            unfold wPrelim; rw [if_pos (by omega)]; linarith [extraWeight_nonneg M j]
        _ ≤ ∑ j ∈ (Finset.Icc 1 k).filter (fun j => Nat.Coprime j M), wPrelim M j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => wPrelim_nonneg M j
    have habel := abel_lower_bound hM hsq (by omega : 1 ≤ a) hak
    have hharm := harmonic_lower_mid (by omega : 2 ≤ a) hak
    have hMposR : (0 : ℝ) < (M : ℝ) := by positivity
    have hkposR : (0 : ℝ) < (k : ℝ) := by positivity
    have hapos : (0 : ℝ) < (a : ℝ) := by positivity
    have htotpos : (0 : ℝ) < (M.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)
    have hdpos : 0 < delta M := delta_pos hM
    have hnum_sub : (tau M : ℝ) * (M : ℝ) + 2 * ((cc : ℝ) * (M : ℝ)) - 2 * (M.totient : ℝ) * ((a - 1 : ℕ) : ℝ) ≤
        ((tau M * M + 2 * (cc * M) - 2 * M.totient * (a - 1) : ℕ) : ℝ) := by
      by_cases hle : 2 * M.totient * (a - 1) ≤ tau M * M + 2 * (cc * M)
      · rw [Nat.cast_sub hle]; push_cast; linarith
      · have hzero : (tau M : ℝ) * (M : ℝ) + 2 * ((cc : ℝ) * (M : ℝ)) < 2 * (M.totient : ℝ) * ((a - 1 : ℕ) : ℝ) := by
          have : tau M * M + 2 * (cc * M) < 2 * M.totient * (a - 1) := by omega
          exact_mod_cast this
        have hnn : (0 : ℝ) ≤ ((tau M * M + 2 * (cc * M) - 2 * M.totient * (a - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
    have hnum_R : ((tau M * M + 2 * (cc * M) - 2 * M.totient * (a - 1) : ℕ) : ℝ) * 1000 ≤
        ((97 - e2 : ℕ) : ℝ) * 2 * (M.totient : ℝ) * (a : ℝ) := by exact_mod_cast hnum_le
    have herr_abel : ((tau M : ℝ) / 2 + ((coprimeCount M (a - 1) : ℝ) - delta M * ((a - 1 : ℕ) : ℝ))) /
        (delta M * (a : ℝ)) ≤ (97 - (e2 : ℝ)) / 1000 := by
      rw [← hcc_eq]
      have hrew : ((tau M : ℝ) / 2 + ((cc : ℝ) - delta M * ((a - 1 : ℕ) : ℝ))) / (delta M * (a : ℝ)) =
          ((tau M : ℝ) * (M : ℝ) + 2 * ((cc : ℝ) * (M : ℝ)) - 2 * (M.totient : ℝ) * ((a - 1 : ℕ) : ℝ)) /
            (2 * (M.totient : ℝ) * (a : ℝ)) := by
        unfold delta; field_simp [hMposR.ne', htotpos.ne', hapos.ne']; ring
      rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hsub_e2 : ((97 - e2 : ℕ) : ℝ) = 97 - (e2 : ℝ) := by rw [Nat.cast_sub he2_le]; norm_num
      rw [hsub_e2] at hnum_R; linarith
    have hmid_err : 1 / (2 * ((a - 1 : ℕ) : ℝ) * (a : ℝ)) ≤ 1 / 1000 := by
      have h1 : (22 : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ a - 1 by omega)
      have h2 : (23 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha23
      rw [one_div_le_one_div (by positivity) (by norm_num)]; nlinarith
    have hlog_3kM : Real.log ((3 * (k : ℝ)) / (M : ℝ)) = Real.log 3 + Real.log ((k : ℝ) / (M : ℝ)) := by
      rw [show (3 * (k : ℝ)) / (M : ℝ) = 3 * ((k : ℝ) / (M : ℝ)) by ring,
          Real.log_mul (by norm_num) (div_pos hkposR hMposR).ne']
    by_cases hmod : 3 * a ≤ M + 1
    · have he2_0 : (e2 : ℝ) = 0 := by dsimp [e2]; rw [if_pos hmod]; norm_num
      have h2a : 2 * (a : ℝ) - 1 ≤ 2 * (M : ℝ) / 3 := by
        have : (3 * a : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hmod
        linarith
      have hfrac : (3 * (k : ℝ)) / (M : ℝ) ≤ (2 * (k : ℝ) + 1) / (2 * (a : ℝ) - 1) := by
        rw [div_le_div_iff₀ hMposR (by linarith [show (23 : ℝ) ≤ a from by exact_mod_cast ha23])]
        nlinarith
      have hlog_ge := Real.log_le_log (by positivity) hfrac
      have hlog3 := log_three_ge
      rw [he2_0] at herr_abel
      linarith only [hw_ge, habel, hharm, herr_abel, hmid_err, hlog_3kM, hlog_ge, hlog3]
    · have h3a_eq : 3 * a = M + 2 := by omega
      have h2a_eq : 2 * (a : ℝ) - 1 = (2 * (M : ℝ) + 1) / 3 := by
        have : (3 : ℝ) * (a : ℝ) = (M : ℝ) + 2 := by exact_mod_cast h3a_eq
        linarith
      have hfrac : ((3 * (k : ℝ)) / (M : ℝ)) / (1 + 1 / (2 * (M : ℝ))) ≤ (2 * (k : ℝ) + 1) / (2 * (a : ℝ) - 1) := by
        rw [h2a_eq]
        have h1 : ((3 * (k : ℝ)) / (M : ℝ)) / (1 + 1 / (2 * (M : ℝ))) = (6 * (k : ℝ)) / (2 * (M : ℝ) + 1) := by
          field_simp [hMposR.ne', (by linarith : 2 * (M : ℝ) + 1 ≠ 0)]; ring
        rw [h1, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      have hlog_ge : Real.log ((3 * (k : ℝ)) / (M : ℝ)) - 1 / (2 * (M : ℝ)) ≤
          Real.log ((2 * (k : ℝ) + 1) / (2 * (a : ℝ) - 1)) := by
        have h1 := Real.log_le_log (by positivity) hfrac
        rw [Real.log_div (by positivity) (by positivity)] at h1
        have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (2 * (M : ℝ)))
        linarith
      have he2_ge : 1 / (2 * (M : ℝ)) ≤ (e2 : ℝ) / 1000 := by
        have hnat : 500 ≤ (500 / M + 1) * M := by
          have := Nat.div_add_mod 500 M
          have := Nat.mod_lt 500 hM
          nlinarith
        have hnatR : (500 : ℝ) ≤ ((500 / M + 1 : ℕ) : ℝ) * (M : ℝ) := by exact_mod_cast hnat
        dsimp [e2]; rw [if_neg hmod, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hlog3 := log_three_ge
      linarith only [hw_ge, habel, hharm, herr_abel, hmid_err, hlog_3kM, hlog_ge, he2_ge, hlog3]

lemma wPrelimSum_mono {M a b : ℕ} (hab : a ≤ b) : wPrelimSum M a ≤ wPrelimSum M b := by
  unfold wPrelimSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => wPrelim_nonneg M j
  intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; exact ⟨⟨hj.1.1, hj.1.2.trans hab⟩, hj.2⟩

lemma stepZ_sound {M : ℕ} (hM : 0 < M) :
    ∀ rem b z : ℕ, 1 ≤ b →
      (z : ℝ) / (U : ℝ) ≤ wPrelimSum M (b - 1) →
      (stepZ M M.totient rem b z : ℝ) / (U : ℝ) ≤ wPrelimSum M (b + rem - 1) := by
  intro rem
  induction rem with
  | zero => intro b z _ hz; simpa [stepZ] using hz
  | succ r ih =>
    intro b z hb hz
    rw [stepZ]
    have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have htotpos : (0 : ℝ) < (M.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_succ : wPrelimSum M b = wPrelimSum M (b - 1) +
        if Nat.Coprime b M then wPrelim M b else 0 := by
      unfold wPrelimSum
      have hIcc : Finset.Icc 1 b = insert b (Finset.Icc 1 (b - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : b ∉ Finset.Icc 1 (b - 1) := by simp; omega
      rw [hIcc, Finset.filter_insert]
      split_ifs with hcop
      · rw [Finset.sum_insert (fun hc => hnot (Finset.mem_filter.mp hc).1)]; ring
      · ring
    have hz2_le : ((if (decide (3 * b ≥ M) && (Nat.gcd b M == 1)) = true then z + M * U / (M.totient * b) else z : ℕ) : ℝ) / (U : ℝ) ≤
        wPrelimSum M b := by
      rw [hsum_succ]
      by_cases hcond : (decide (3 * b ≥ M) && (Nat.gcd b M == 1)) = true
      · rw [if_pos hcond]
        rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        have hcop : Nat.Coprime b M := Nat.coprime_iff_gcd_eq_one.mpr hcond.2
        rw [if_pos hcop]; unfold wPrelim; rw [if_pos hcond.1]
        have h1 : ((M * U / (M.totient * b) : ℕ) : ℝ) * ((M.totient : ℝ) * (b : ℝ)) ≤ (M : ℝ) * (U : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self (M * U) (M.totient * b)
        have hdiv_le : ((M * U / (M.totient * b) : ℕ) : ℝ) / (U : ℝ) ≤ 1 / (delta M * (b : ℝ)) := by
          unfold delta; rw [div_le_div_iff₀ hUpos (by positivity)]
          field_simp [hMposR.ne', htotpos.ne', hbpos.ne']; linarith
        push_cast; rw [add_div]
        linarith [extraWeight_nonneg M b]
      · rw [if_neg hcond]
        have : 0 ≤ if Nat.Coprime b M then wPrelim M b else 0 := by split_ifs; exact wPrelim_nonneg M b; exact le_refl 0
        linarith
    have heq : b + 1 + r - 1 = b + (r + 1) - 1 := by omega
    rw [← heq]
    exact ih (b + 1) _ (by omega) (by simpa using hz2_le)

lemma stepBlock_sound {M : ℕ} (hM : 0 < M) (ps : List ℕ) :
    ∀ fuel b endB z zEnd : ℕ, 1 ≤ b → endB + 1 - b ≤ fuel →
      (z : ℝ) / (U : ℝ) ≤ wPrelimSum M (b - 1) →
      stepBlock M M.totient ps fuel b endB z = some zEnd →
      (zEnd : ℝ) / (U : ℝ) ≤ wPrelimSum M (max (b - 1) endB) ∧
      (∀ k, b ≤ k → k ≤ endB → isAdmMod k ps = true →
        1 + Real.log ((k : ℝ) / (M : ℝ)) ≤ wPrelimSum M k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b endB z zEnd _ hfuel hz hst
    have hgt : endB < b := by omega
    simp only [stepBlock, Option.some.injEq] at hst; subst hst
    refine ⟨?_, fun k h1 h2 => by omega⟩
    have : max (b - 1) endB = b - 1 := max_eq_left (by omega)
    rw [this]; exact hz
  | succ f ih =>
    intro b endB z zEnd hb hfuel hz hst
    simp only [stepBlock] at hst
    by_cases hgt : b > endB
    · rw [if_pos hgt, Option.some.injEq] at hst; subst hst
      refine ⟨?_, fun k h1 h2 => by omega⟩
      have : max (b - 1) endB = b - 1 := max_eq_left (by omega)
      rw [this]; exact hz
    · rw [if_neg hgt] at hst
      have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
      have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      by_cases h3b : 3 * b < M
      · rw [if_pos h3b] at hst
        set hi := min endB ((M - 1) / 3)
        have hhi_ge : b ≤ hi := by dsimp [hi]; omega
        have h3hi : 3 * hi < M := by dsimp [hi]; omega
        set z0 := if (b == 1) = true then z + extra1 M else z
        set z1 := if ((M == 10) && decide (b ≤ 3) && decide (3 ≤ hi)) = true then z0 + 18 * U / 100 else z0
        have hz1_le : (z1 : ℝ) / (U : ℝ) ≤ wPrelimSum M hi := by
          have h0 : (z0 : ℝ) / (U : ℝ) ≤ wPrelimSum M b := by
            have hsum_succ : wPrelimSum M b = wPrelimSum M (b - 1) +
                if Nat.Coprime b M then wPrelim M b else 0 := by
              unfold wPrelimSum
              have hIcc : Finset.Icc 1 b = insert b (Finset.Icc 1 (b - 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot : b ∉ Finset.Icc 1 (b - 1) := by simp; omega
              rw [hIcc, Finset.filter_insert]
              split_ifs with hcop
              · rw [Finset.sum_insert (fun hc => hnot (Finset.mem_filter.mp hc).1)]; ring
              · ring
            dsimp [z0]
            by_cases hb1 : b = 1
            · subst hb1
              rw [if_pos (by simp), hsum_succ, if_pos (Nat.coprime_one_left M)]
              unfold wPrelim; push_cast; rw [add_div]
              have hex := extra1_le_extraWeight M
              have hnn : 0 ≤ if M ≤ 3 * 1 then 1 / (delta M * ((1 : ℕ) : ℝ)) else 0 := by
                split_ifs
                · exact div_nonneg zero_le_one (mul_nonneg (delta_pos hM).le (by positivity))
                · exact le_refl 0
              linarith
            · rw [if_neg (by simpa using hb1)]
              exact hz.trans (wPrelimSum_mono (by omega))
          dsimp [z1]
          by_cases h10 : ((M == 10) && decide (b ≤ 3) && decide (3 ≤ hi)) = true
          · rw [if_pos h10]
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h10
            rcases h10 with ⟨⟨rfl, hb3⟩, h3hi'⟩
            have hsplit : wPrelimSum 10 2 + wPrelim 10 3 ≤ wPrelimSum 10 3 := by
              unfold wPrelimSum
              have hIcc : Finset.Icc 1 3 = insert 3 (Finset.Icc 1 2) := by decide
              have hcop310 : Nat.Coprime 3 10 := by decide
              rw [hIcc, Finset.filter_insert, if_pos hcop310, Finset.sum_insert (by decide)]; linarith
            have hz0_2 : (z0 : ℝ) / (U : ℝ) ≤ wPrelimSum 10 2 := by
              by_cases hb1 : b = 1
              · subst hb1; exact h0.trans (wPrelimSum_mono (by decide))
              · dsimp [z0]; rw [if_neg (by simpa using hb1)]; exact hz.trans (wPrelimSum_mono (by omega))
            have hw3 : (18 * U / 100 : ℕ) / (U : ℝ) ≤ wPrelim 10 3 := by
              unfold wPrelim extraWeight U; norm_num
            have h3_le : wPrelimSum 10 3 ≤ wPrelimSum 10 hi := wPrelimSum_mono h3hi'
            push_cast; rw [add_div]; linarith
          · rw [if_neg h10]
            exact h0.trans (wPrelimSum_mono hhi_ge)
        have hrec := ih (hi + 1) endB z1 zEnd (by omega) (by omega) (by simpa using hz1_le) hst
        refine ⟨?_, ?_⟩
        · have hmax : max (hi + 1 - 1) endB = max (b - 1) endB := by
            simp only [Nat.add_sub_cancel]; omega
          rw [← hmax]; exact hrec.1
        · intro k hbk hke hadm
          by_cases hkhi : k ≤ hi
          · have h3k : 3 * k < M := by omega
            have hlt : (k : ℝ) / (M : ℝ) < 1 / 3 := by
              rw [div_lt_div_iff₀ hMposR (by norm_num)]
              have : (3 * k : ℝ) < (M : ℝ) := by exact_mod_cast h3k
              linarith
            have hlog : Real.log ((k : ℝ) / (M : ℝ)) < -Real.log 3 := by
              calc Real.log ((k : ℝ) / (M : ℝ)) < Real.log (1 / 3) :=
                    Real.log_lt_log (div_pos (Nat.cast_pos.mpr (by omega)) hMposR) hlt
                _ = -Real.log 3 := by rw [one_div, Real.log_inv]
            linarith [log_three_ge, wPrelimSum_nonneg M k]
          · exact hrec.2 k (by omega) hke hadm
      · rw [if_neg h3b] at hst
        set step := max 1 (b / 25)
        set hi := min endB (b + step - 1)
        have hhi_ge : b ≤ hi := by dsimp [hi, step]; omega
        by_cases hlt : logTest z hi M = true
        · rw [if_pos hlt] at hst
          set zN := stepZ M M.totient (hi + 1 - b) b z
          have hzN_le : (zN : ℝ) / (U : ℝ) ≤ wPrelimSum M hi := by
            have := stepZ_sound hM (hi + 1 - b) b z hb hz
            rwa [show b + (hi + 1 - b) - 1 = hi by omega] at this
          have hrec := ih (hi + 1) endB zN zEnd (by omega) (by omega) (by simpa using hzN_le) hst
          refine ⟨?_, ?_⟩
          · have hmax : max (hi + 1 - 1) endB = max (b - 1) endB := by
              simp only [Nat.add_sub_cancel]; omega
            rw [← hmax]; exact hrec.1
          · intro k hbk hke hadm
            by_cases hkhi : k ≤ hi
            · have hhi_ok := logTest_sound (by omega : 0 < hi) hM hlt
              have hlog_mono : Real.log ((k : ℝ) / (M : ℝ)) ≤ Real.log ((hi : ℝ) / (M : ℝ)) :=
                Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) hMposR)
                  (div_le_div_of_nonneg_right (by exact_mod_cast hkhi) hMposR.le)
              have hw_mono := wPrelimSum_mono (M := M) (by omega : b - 1 ≤ k)
              linarith
            · exact hrec.2 k (by omega) hke hadm
        · rw [if_neg hlt] at hst
          set z2 := if (Nat.gcd b M == 1) = true then z + M * U / (M.totient * b) else z
          have hz2_le : (z2 : ℝ) / (U : ℝ) ≤ wPrelimSum M b := by
            have htotpos : (0 : ℝ) < (M.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)
            have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
            have hsum_succ : wPrelimSum M b = wPrelimSum M (b - 1) +
                if Nat.Coprime b M then wPrelim M b else 0 := by
              unfold wPrelimSum
              have hIcc : Finset.Icc 1 b = insert b (Finset.Icc 1 (b - 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot : b ∉ Finset.Icc 1 (b - 1) := by simp; omega
              rw [hIcc, Finset.filter_insert]
              split_ifs with hcop
              · rw [Finset.sum_insert (fun hc => hnot (Finset.mem_filter.mp hc).1)]; ring
              · ring
            rw [hsum_succ]; dsimp [z2]
            by_cases hg : (Nat.gcd b M == 1) = true
            · rw [if_pos hg]
              have hcop : Nat.Coprime b M := Nat.coprime_iff_gcd_eq_one.mpr (beq_iff_eq.mp hg)
              rw [if_pos hcop]; unfold wPrelim; rw [if_pos (by omega)]
              have h1 : ((M * U / (M.totient * b) : ℕ) : ℝ) * ((M.totient : ℝ) * (b : ℝ)) ≤ (M : ℝ) * (U : ℝ) := by
                exact_mod_cast Nat.div_mul_le_self (M * U) (M.totient * b)
              have hdiv_le : ((M * U / (M.totient * b) : ℕ) : ℝ) / (U : ℝ) ≤ 1 / (delta M * (b : ℝ)) := by
                unfold delta; rw [div_le_div_iff₀ hUpos (by positivity)]
                field_simp [hMposR.ne', htotpos.ne', hbpos.ne']; linarith
              push_cast; rw [add_div]; linarith [extraWeight_nonneg M b]
            · rw [if_neg hg]
              have : 0 ≤ if Nat.Coprime b M then wPrelim M b else 0 := by split_ifs; exact wPrelim_nonneg M b; exact le_refl 0
              linarith
          have hcheck : ¬ ((isAdmMod b ps && !logTest z2 b M) = true) := by
            intro hfail; rw [if_pos hfail] at hst; cases hst
          rw [if_neg hcheck] at hst
          have hrec := ih (b + 1) endB z2 zEnd (by omega) (by omega) (by simpa using hz2_le) hst
          refine ⟨?_, ?_⟩
          · have hmax : max (b + 1 - 1) endB = max (b - 1) endB := by
              simp only [Nat.add_sub_cancel]; omega
            rw [← hmax]; exact hrec.1
          · intro k hbk hke hadm
            rcases eq_or_lt_of_le hbk with rfl | hlt'
            · have hlogt : logTest z2 b M = true := by
                cases hlb : logTest z2 b M
                · exfalso; apply hcheck; simp [hadm, hlb]
                · rfl
              exact (logTest_sound (by omega) hM hlogt).trans hz2_le
            · exact hrec.2 k (by omega) hke hadm

lemma tryCutFast_sound {M : ℕ} (hM : 0 < M) (hsq : Squarefree M) (ps : List ℕ) :
    ∀ fuel K_cut b z : ℕ, 1 ≤ K_cut → 1 ≤ b → b ≤ K_cut * M + 1 →
      (z : ℝ) / (U : ℝ) ≤ wPrelimSum M (b - 1) →
      tryCutFast M M.totient (tau M) ps fuel K_cut b z = true →
      ∀ k, b ≤ k → isAdmMod k ps = true →
        1 + Real.log ((k : ℝ) / (M : ℝ)) ≤ wPrelimSum M k := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [tryCutFast] at h
  | succ f ih =>
    intro K_cut b z hK hb hb_le hz htry k hbk hadm
    simp only [tryCutFast] at htry
    cases hst : stepBlock M M.totient ps (K_cut * M + 1 - b) b (K_cut * M) z with
    | none => rw [hst] at htry; simp at htry
    | some zEnd =>
      rw [hst] at htry
      have hstep_res := stepBlock_sound hM ps (K_cut * M + 1 - b) b (K_cut * M) z zEnd hb (le_refl _) hz hst
      have hmax : max (b - 1) (K_cut * M) = K_cut * M := max_eq_right (by omega)
      rw [hmax] at hstep_res
      by_cases hkle : k ≤ K_cut * M
      · exact hstep_res.2 k hbk hkle hadm
      · push Not at hkle
        set err1 := (tau M * U + 2 * K_cut * M.totient - 1) / (2 * K_cut * M.totient)
        set err2 := (U + K_cut * M - 1) / (K_cut * M)
        dsimp only at htry
        split_ifs at htry with hcut
        · rw [Bool.and_eq_true, decide_eq_true_eq] at hcut
          have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
          have hKpos : 0 < K_cut := by omega
          have hkpos : 0 < k := by omega
          have hKMpos : 0 < K_cut * M := Nat.mul_pos hKpos hM
          have hKposR : (0 : ℝ) < (K_cut : ℝ) := Nat.cast_pos.mpr hKpos
          have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
          have hkposR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
          have hlog_cut := logTest_sound hKpos zero_lt_one hcut.2
          rw [Nat.cast_one, div_one] at hlog_cut
          have herr1_ge : (tau M : ℝ) / (2 * (K_cut : ℝ) * (M.totient : ℝ)) ≤ (err1 : ℝ) / (U : ℝ) := by
            have hd : 0 < 2 * K_cut * M.totient := by have := Nat.totient_pos.mpr hM; positivity
            have hceil : tau M * U ≤ err1 * (2 * K_cut * M.totient) := by
              dsimp [err1]
              have hdm := Nat.div_add_mod (tau M * U + 2 * K_cut * M.totient - 1) (2 * K_cut * M.totient)
              rw [Nat.mul_comm (2 * K_cut * M.totient)] at hdm
              have hlt := Nat.mod_lt (tau M * U + 2 * K_cut * M.totient - 1) hd; omega
            have hceilR : (tau M : ℝ) * (U : ℝ) ≤ (err1 : ℝ) * (2 * (K_cut : ℝ) * (M.totient : ℝ)) := by exact_mod_cast hceil
            rw [div_le_div_iff₀ (by positivity) hUpos]; linarith
          have herr2_ge : (1 : ℝ) / ((K_cut : ℝ) * (M : ℝ)) ≤ (err2 : ℝ) / (U : ℝ) := by
            have hceil : U ≤ err2 * (K_cut * M) := by
              dsimp [err2]
              have hdm := Nat.div_add_mod (U + K_cut * M - 1) (K_cut * M)
              rw [Nat.mul_comm (K_cut * M)] at hdm
              have hlt := Nat.mod_lt (U + K_cut * M - 1) hKMpos; omega
            have hceilR : (U : ℝ) ≤ (err2 : ℝ) * ((K_cut : ℝ) * (M : ℝ)) := by exact_mod_cast hceil
            rw [div_le_div_iff₀ (by positivity) hUpos]; linarith
          have hsplit : wPrelimSum M (K_cut * M) +
              ∑ j ∈ (Finset.Icc (K_cut * M + 1) k).filter (fun j => Nat.Coprime j M), 1 / (delta M * (j : ℝ)) ≤
              wPrelimSum M k := by
            unfold wPrelimSum
            have hU_Icc : Finset.Icc 1 k = Finset.Icc 1 (K_cut * M) ∪ Finset.Icc (K_cut * M + 1) k := by
              ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
            have hdisj : Disjoint (Finset.Icc 1 (K_cut * M)) (Finset.Icc (K_cut * M + 1) k) := by
              rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
            rw [hU_Icc, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
            refine add_le_add (le_refl _) (Finset.sum_le_sum fun j hj => ?_)
            have hge : K_cut * M + 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
            unfold wPrelim; rw [if_pos (by nlinarith)]; linarith [extraWeight_nonneg M j]
          have habel := abel_lower_bound hM hsq (by omega : 1 ≤ K_cut * M + 1) hkle
          have hE0_zero : (coprimeCount M (K_cut * M) : ℝ) - delta M * ((K_cut * M : ℕ) : ℝ) = 0 := by
            rw [coprimeCount_mul hM K_cut]; unfold delta; push_cast; field_simp [hMposR.ne']; ring
          simp only [Nat.add_sub_cancel] at habel; rw [hE0_zero, add_zero] at habel
          have hharm := harmonic_lower_simple (by omega : 1 ≤ K_cut * M + 1) hkle
          have hlog_tail : Real.log ((k : ℝ) / ((K_cut : ℝ) * (M : ℝ))) - 1 / ((K_cut : ℝ) * (M : ℝ)) ≤
              Real.log (((k + 1 : ℕ) : ℝ) / ((K_cut * M + 1 : ℕ) : ℝ)) := by
            have h1 : Real.log (((k : ℝ) / ((K_cut : ℝ) * (M : ℝ))) / (1 + 1 / ((K_cut : ℝ) * (M : ℝ)))) ≤
                Real.log (((k + 1 : ℕ) : ℝ) / ((K_cut * M + 1 : ℕ) : ℝ)) := by
              refine Real.log_le_log (by positivity) ?_
              have h2 : ((k : ℝ) / ((K_cut : ℝ) * (M : ℝ))) / (1 + 1 / ((K_cut : ℝ) * (M : ℝ))) =
                  (k : ℝ) / ((K_cut : ℝ) * (M : ℝ) + 1) := by
                field_simp [(by positivity : (K_cut : ℝ) * (M : ℝ) ≠ 0),
                  (by positivity : (K_cut : ℝ) * (M : ℝ) + 1 ≠ 0)]
              rw [h2]; push_cast; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
            rw [Real.log_div (by positivity) (by positivity)] at h1
            have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((K_cut : ℝ) * (M : ℝ)))
            linarith
          have herr_abel_le : ((tau M : ℝ) / 2) / (delta M * ((K_cut * M + 1 : ℕ) : ℝ)) ≤
              (tau M : ℝ) / (2 * (K_cut : ℝ) * (M.totient : ℝ)) := by
            have hdpos := delta_pos hM
            have h1 : delta M * ((K_cut * M : ℕ) : ℝ) ≤ delta M * ((K_cut * M + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ _) hdpos.le
            have h2 : delta M * ((K_cut * M : ℕ) : ℝ) = (K_cut : ℝ) * (M.totient : ℝ) := by
              unfold delta; push_cast; field_simp [hMposR.ne']
            calc ((tau M : ℝ) / 2) / (delta M * ((K_cut * M + 1 : ℕ) : ℝ))
              ≤ ((tau M : ℝ) / 2) / (delta M * ((K_cut * M : ℕ) : ℝ)) :=
                  div_le_div_of_nonneg_left (by positivity) (mul_pos hdpos (by positivity)) h1
              _ = (tau M : ℝ) / (2 * (K_cut : ℝ) * (M.totient : ℝ)) := by rw [h2]; ring
          have hsub_cast : ((zEnd - err1 - err2 : ℕ) : ℝ) = (zEnd : ℝ) - (err1 : ℝ) - (err2 : ℝ) := by
            have h1 : err1 + err2 ≤ zEnd := hcut.1
            rw [Nat.sub_sub, Nat.cast_sub h1, Nat.cast_add]; ring
          have hlog_split : Real.log ((k : ℝ) / (M : ℝ)) =
              Real.log (K_cut : ℝ) + Real.log ((k : ℝ) / ((K_cut : ℝ) * (M : ℝ))) := by
            rw [← Real.log_mul hKposR.ne' (div_pos hkposR (mul_pos hKposR hMposR)).ne']
            congr 1; field_simp [hKposR.ne', hMposR.ne']
          have hzEnd_le := hstep_res.1
          have hdiv_sub : ((zEnd - err1 - err2 : ℕ) : ℝ) / (U : ℝ) =
              (zEnd : ℝ) / (U : ℝ) - (err1 : ℝ) / (U : ℝ) - (err2 : ℝ) / (U : ℝ) := by
            rw [hsub_cast]; ring
          linarith
        · exact ih (K_cut + 1) (K_cut * M + 1) zEnd (by omega) (by omega) (by nlinarith)
            (by simpa using hstep_res.1) htry k hkle hadm

lemma checkRowLoop_sound {M : ℕ} (hM : 0 < M) (hsq : Squarefree M) (ps : List ℕ)
    (hrow : checkRowLoop M M.totient (tau M) ps = true)
    (k : ℕ) (hk : 1 ≤ k) (hadm : isAdmMod k ps = true) :
    1 + Real.log ((k : ℝ) / (M : ℝ)) ≤ wPrelimSum M k := by
  unfold checkRowLoop at hrow
  rw [Bool.or_eq_true] at hrow
  rcases hrow with habel | htry
  · exact abelFastOk_sound hM hsq hk habel
  · exact tryCutFast_sound hM hsq ps 9 1 1 0 (le_refl 1) (le_refl 1) (by omega)
      (by simp [wPrelimSum]) htry k hk hadm

/-! ### Part 3F (continued): Every exceptional squarefree M with prime p >= 5 is covered by checkAllRows -/

lemma prime_ge5_le131_mem {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hq131 : q ≤ 131) :
    q ∈ primesGe5Le131 := by
  have hdec : ∀ n ≤ 131, Nat.Prime n → 5 ≤ n → n ∈ primesGe5Le131 := by decide +kernel
  exact hdec q hq131 hq hq5

lemma checkGo3_sound {p1 p2 p3 : ℕ} {l : List ℕ}
    (hgo : checkGo3 p1 p2 l = true) (hsort : l.Pairwise (· < ·)) (hmem : p3 ∈ l)
    (hlt : (p1 - 1) * (p2 - 1) * (p3 - 1) < 33 * 16) :
    checkWith23 (p1 * p2 * p3) ((p1 - 1) * (p2 - 1) * (p3 - 1)) 8 [p1, p2, p3] = true := by
  induction l with
  | nil => simp at hmem
  | cons x xs ih =>
    simp only [checkGo3] at hgo
    rw [List.pairwise_cons] at hsort
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [if_neg (by omega), Bool.and_eq_true] at hgo
      exact hgo.1
    · have hxlt : x < p3 := hsort.1 p3 hmem'
      have hx_le : (p1 - 1) * (p2 - 1) * (x - 1) ≤ (p1 - 1) * (p2 - 1) * (p3 - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [if_neg (by omega), Bool.and_eq_true] at hgo
      exact ih hgo.2 hsort.2 hmem'

lemma checkGo2_sound_pair {p1 p2 : ℕ} {l : List ℕ}
    (hgo : checkGo2 p1 l = true) (hsort : l.Pairwise (· < ·)) (hmem : p2 ∈ l)
    (hlt : (p1 - 1) * (p2 - 1) < 33 * 8) :
    checkWith23 (p1 * p2) ((p1 - 1) * (p2 - 1)) 4 [p1, p2] = true := by
  induction l with
  | nil => simp at hmem
  | cons x xs ih =>
    simp only [checkGo2] at hgo
    rw [List.pairwise_cons] at hsort
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [if_neg (by omega), Bool.and_eq_true, Bool.and_eq_true] at hgo
      exact hgo.1.1
    · have hxlt : x < p2 := hsort.1 p2 hmem'
      have hx_le : (p1 - 1) * (x - 1) ≤ (p1 - 1) * (p2 - 1) := Nat.mul_le_mul_left _ (by omega)
      rw [if_neg (by omega), Bool.and_eq_true] at hgo
      exact ih hgo.2 hsort.2 hmem'

lemma checkGo2_sound_triple {p1 p2 p3 : ℕ} {l : List ℕ}
    (hgo : checkGo2 p1 l = true) (hsort : l.Pairwise (· < ·))
    (hmem2 : p2 ∈ l) (hmem3 : p3 ∈ l) (h23 : p2 < p3) (hp3 : 5 ≤ p3)
    (hlt : (p1 - 1) * (p2 - 1) * (p3 - 1) < 33 * 16) :
    checkWith23 (p1 * p2 * p3) ((p1 - 1) * (p2 - 1) * (p3 - 1)) 8 [p1, p2, p3] = true := by
  have hp3m : 4 ≤ p3 - 1 := by omega
  have h12 : (p1 - 1) * (p2 - 1) < 33 * 8 := by nlinarith
  induction l with
  | nil => simp at hmem2
  | cons x xs ih =>
    simp only [checkGo2] at hgo
    rw [List.pairwise_cons] at hsort
    rcases List.mem_cons.mp hmem2 with rfl | hmem2'
    · rw [if_neg (by omega), Bool.and_eq_true, Bool.and_eq_true] at hgo
      have hmem3' : p3 ∈ xs := by
        rcases List.mem_cons.mp hmem3 with h | h
        · omega
        · exact h
      exact checkGo3_sound hgo.1.2 hsort.2 hmem3' hlt
    · have hxlt : x < p2 := hsort.1 p2 hmem2'
      have hx_le : (p1 - 1) * (x - 1) ≤ (p1 - 1) * (p2 - 1) := Nat.mul_le_mul_left _ (by omega)
      rw [if_neg (by omega), Bool.and_eq_true] at hgo
      have hmem3' : p3 ∈ xs := by
        rcases List.mem_cons.mp hmem3 with h | h
        · omega
        · exact h
      exact ih hgo.2 hsort.2 hmem2' hmem3'

lemma checkGo1_sound_one {p1 : ℕ} {l : List ℕ} (hgo : checkGo1 l = true) (hmem : p1 ∈ l) :
    checkWith23 p1 (p1 - 1) 2 [p1] = true := by
  induction l with
  | nil => simp at hmem
  | cons x xs ih =>
    simp only [checkGo1, Bool.and_eq_true] at hgo
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hgo.1.1
    · exact ih hgo.2 hmem'

lemma checkGo1_sound_two {p1 p2 : ℕ} {l : List ℕ}
    (hgo : checkGo1 l = true) (hsort : l.Pairwise (· < ·))
    (hmem1 : p1 ∈ l) (hmem2 : p2 ∈ l) (h12 : p1 < p2)
    (hlt : (p1 - 1) * (p2 - 1) < 33 * 8) :
    checkWith23 (p1 * p2) ((p1 - 1) * (p2 - 1)) 4 [p1, p2] = true := by
  induction l with
  | nil => simp at hmem1
  | cons x xs ih =>
    simp only [checkGo1, Bool.and_eq_true] at hgo
    rw [List.pairwise_cons] at hsort
    rcases List.mem_cons.mp hmem1 with rfl | hmem1'
    · have hmem2' : p2 ∈ xs := by rcases List.mem_cons.mp hmem2 with h | h <;> [omega; exact h]
      exact checkGo2_sound_pair hgo.1.2 hsort.2 hmem2' hlt
    · have hmem2' : p2 ∈ xs := by
        rcases List.mem_cons.mp hmem2 with rfl | h
        · exfalso; have := hsort.1 p1 hmem1'; omega
        · exact h
      exact ih hgo.2 hsort.2 hmem1' hmem2'

lemma checkGo1_sound_three {p1 p2 p3 : ℕ} {l : List ℕ}
    (hgo : checkGo1 l = true) (hsort : l.Pairwise (· < ·))
    (hmem1 : p1 ∈ l) (hmem2 : p2 ∈ l) (hmem3 : p3 ∈ l)
    (h12 : p1 < p2) (h23 : p2 < p3) (hp3 : 5 ≤ p3)
    (hlt : (p1 - 1) * (p2 - 1) * (p3 - 1) < 33 * 16) :
    checkWith23 (p1 * p2 * p3) ((p1 - 1) * (p2 - 1) * (p3 - 1)) 8 [p1, p2, p3] = true := by
  induction l with
  | nil => simp at hmem1
  | cons x xs ih =>
    simp only [checkGo1, Bool.and_eq_true] at hgo
    rw [List.pairwise_cons] at hsort
    rcases List.mem_cons.mp hmem1 with rfl | hmem1'
    · have hmem2' : p2 ∈ xs := by rcases List.mem_cons.mp hmem2 with h | h <;> [omega; exact h]
      have hmem3' : p3 ∈ xs := by rcases List.mem_cons.mp hmem3 with h | h <;> [omega; exact h]
      exact checkGo2_sound_triple hgo.1.2 hsort.2 hmem2' hmem3' h23 hp3 hlt
    · have hmem2' : p2 ∈ xs := by
        rcases List.mem_cons.mp hmem2 with rfl | h
        · exfalso; have := hsort.1 p1 hmem1'; omega
        · exact h
      have hmem3' : p3 ∈ xs := by
        rcases List.mem_cons.mp hmem3 with rfl | h
        · exfalso; have := hsort.1 p1 hmem1'; omega
        · exact h
      exact ih hgo.2 hsort.2 hmem1' hmem2' hmem3'

lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q).totient = ∏ q ∈ S, (q - 1) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have haP : a.Prime := hS a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (haP.coprime_iff_not_dvd).mpr fun hd =>
          ha ((Nat.prime_dvd_prime_iff_eq haP (hS q (Finset.mem_insert_of_mem hq))).mp hd ▸ hq)
    rw [Nat.totient_mul hcop, Nat.totient_prime haP, ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))]

lemma prod_prime_ge5_ge_four_pow {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime ∧ 5 ≤ q) :
    4 ^ S.card ≤ ∏ q ∈ S, (q - 1) := by
  calc 4 ^ S.card = ∏ _q ∈ S, 4 := by simp
    _ ≤ ∏ q ∈ S, (q - 1) := Finset.prod_le_prod' fun q hq => by have := (hS q hq).2; omega

lemma mem_exceptional_rows {M p : ℕ} (hM : 0 < M) (hsq : Squarefree M)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hpM : p ∣ M)
    (hphi : M.totient < 33 * tau M) (hall : checkAllRows = true) :
    ∃ ps : List ℕ, (∀ q ∈ ps, q ∈ M.primeFactors) ∧ checkRowLoop M M.totient (tau M) ps = true := by
  let S := M.primeFactors.filter (fun q => 5 ≤ q)
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpM, hM.ne'⟩, hp5⟩
  have hS_prime : ∀ q ∈ S, q.Prime ∧ 5 ≤ q := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  -- Decompose M.primeFactors into ({2} ∩ M.pf) ∪ ({3} ∩ M.pf) ∪ S
  have hpf_part : ∀ q ∈ M.primeFactors, q = 2 ∨ q = 3 ∨ q ∈ S := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    by_cases h5 : 5 ≤ q
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hq, h5⟩))
    · have h2 := hqp.two_le
      interval_cases q
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exfalso; exact absurd hqp (by decide)
  let M0 := ∏ q ∈ S, q
  let phi0 := ∏ q ∈ S, (q - 1)
  let tau0 := 2 ^ S.card
  have h2notS : 2 ∉ S := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have h3notS : 3 ∉ S := fun h => by have := (Finset.mem_filter.mp h).2; omega
  -- Express M, M.totient, tau M via (2 ∈ M.pf), (3 ∈ M.pf), M0, phi0, tau0
  have hM_rad : M = ∏ q ∈ M.primeFactors, q := (rad_eq_self_of_squarefree hM hsq).symm
  have hphi_eq : M.totient = ∏ q ∈ M.primeFactors, (q - 1) := by
    conv_lhs => rw [hM_rad]
    exact totient_prod_primes fun q hq => Nat.prime_of_mem_primeFactors hq
  -- Derive phi0 < 66 * tau0
  have hphi0_lt : phi0 < 66 * tau0 := by
    by_cases h2 : 2 ∈ M.primeFactors <;> by_cases h3 : 3 ∈ M.primeFactors
    · have hpf : M.primeFactors = insert 2 (insert 3 S) := by
        ext q; simp only [Finset.mem_insert]
        exact ⟨hpf_part q, fun h => h.elim (· ▸ h2) (fun h => h.elim (· ▸ h3) (fun hs => (Finset.mem_filter.mp hs).1))⟩
      rw [hphi_eq, hpf, Finset.prod_insert (by simp [h2notS]), Finset.prod_insert h3notS] at hphi
      unfold tau at hphi
      rw [hpf, Finset.card_insert_of_notMem (by simp [h2notS]), Finset.card_insert_of_notMem h3notS] at hphi
      have : 2 ^ (S.card + 1 + 1) = 4 * tau0 := by dsimp [tau0]; ring
      dsimp [phi0] at *; omega
    · have hpf : M.primeFactors = insert 2 S := by
        ext q; simp only [Finset.mem_insert]
        exact ⟨fun hq => (hpf_part q hq).elim Or.inl (fun h => h.elim (fun hq3 => (h3 (hq3 ▸ hq)).elim) Or.inr),
          fun h => h.elim (· ▸ h2) (fun hs => (Finset.mem_filter.mp hs).1)⟩
      rw [hphi_eq, hpf, Finset.prod_insert h2notS] at hphi
      unfold tau at hphi
      rw [hpf, Finset.card_insert_of_notMem h2notS] at hphi
      have : 2 ^ (S.card + 1) = 2 * tau0 := by dsimp [tau0]; ring
      dsimp [phi0] at *; omega
    · have hpf : M.primeFactors = insert 3 S := by
        ext q; simp only [Finset.mem_insert]
        exact ⟨fun hq => (hpf_part q hq).elim (fun hq2 => (h2 (hq2 ▸ hq)).elim) id,
          fun h => h.elim (· ▸ h3) (fun hs => (Finset.mem_filter.mp hs).1)⟩
      rw [hphi_eq, hpf, Finset.prod_insert h3notS] at hphi
      unfold tau at hphi
      rw [hpf, Finset.card_insert_of_notMem h3notS] at hphi
      have : 2 ^ (S.card + 1) = 2 * tau0 := by dsimp [tau0]; ring
      dsimp [phi0] at *; omega
    · have hpf : M.primeFactors = S := by
        ext q
        exact ⟨fun hq => (hpf_part q hq).elim (fun hq2 => (h2 (hq2 ▸ hq)).elim)
          (fun h => h.elim (fun hq3 => (h3 (hq3 ▸ hq)).elim) id),
          fun hs => (Finset.mem_filter.mp hs).1⟩
      rw [hphi_eq, hpf] at hphi
      unfold tau at hphi; rw [hpf] at hphi
      dsimp [phi0, tau0] at *; omega
  -- Helper: checkWith23 M0 phi0 tau0 L = true implies checkRowLoop M M.totient (tau M) ps = true
  have hlift : ∀ L : List ℕ, (∀ q ∈ L, q ∈ S) →
      checkWith23 M0 phi0 tau0 L = true →
      ∃ ps : List ℕ, (∀ q ∈ ps, q ∈ M.primeFactors) ∧ checkRowLoop M M.totient (tau M) ps = true := by
    intro L hL hcw
    unfold checkWith23 at hcw
    simp only [Bool.and_eq_true] at hcw
    rcases hcw with ⟨⟨⟨hc0, hc2⟩, hc3⟩, hc6⟩
    by_cases h2 : 2 ∈ M.primeFactors <;> by_cases h3 : 3 ∈ M.primeFactors
    · have hpf : M.primeFactors = insert 2 (insert 3 S) := by
        ext q; simp only [Finset.mem_insert]
        exact ⟨hpf_part q, fun h => h.elim (· ▸ h2) (fun h => h.elim (· ▸ h3) (fun hs => (Finset.mem_filter.mp hs).1))⟩
      have hMeq : M = 6 * M0 := by
        rw [hM_rad, hpf, Finset.prod_insert (by simp [h2notS]), Finset.prod_insert h3notS]; dsimp [M0]; ring
      have hpeq : M.totient = 2 * phi0 := by
        rw [hphi_eq, hpf, Finset.prod_insert (by simp [h2notS]), Finset.prod_insert h3notS]; dsimp [phi0]; ring
      have hteq : tau M = 4 * tau0 := by
        unfold tau; rw [hpf, Finset.card_insert_of_notMem (by simp [h2notS]), Finset.card_insert_of_notMem h3notS]
        dsimp [tau0]; ring
      refine ⟨2 :: 3 :: L, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact h2
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact h3
          · exact (Finset.mem_filter.mp (hL q hq)).1
      · rw [hpeq, hteq] at hphi ⊢; rw [hMeq]
        rwa [if_pos hphi] at hc6
    · have hpf : M.primeFactors = insert 2 S := by
        ext q; simp only [Finset.mem_insert]
        exact ⟨fun hq => (hpf_part q hq).elim Or.inl (fun h => h.elim (fun hq3 => (h3 (hq3 ▸ hq)).elim) Or.inr),
          fun h => h.elim (· ▸ h2) (fun hs => (Finset.mem_filter.mp hs).1)⟩
      have hMeq : M = 2 * M0 := by
        rw [hM_rad, hpf, Finset.prod_insert h2notS]
      have hpeq : M.totient = phi0 := by
        rw [hphi_eq, hpf, Finset.prod_insert h2notS]; dsimp [phi0]; ring
      have hteq : tau M = 2 * tau0 := by
        unfold tau; rw [hpf, Finset.card_insert_of_notMem h2notS]; dsimp [tau0]; ring
      refine ⟨2 :: L, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact h2
        · exact (Finset.mem_filter.mp (hL q hq)).1
      · rw [hpeq, hteq] at hphi ⊢; rw [hMeq]
        rwa [if_pos hphi] at hc2
    · have hpf : M.primeFactors = insert 3 S := by
        ext q; simp only [Finset.mem_insert]
        exact ⟨fun hq => (hpf_part q hq).elim (fun hq2 => (h2 (hq2 ▸ hq)).elim) id,
          fun h => h.elim (· ▸ h3) (fun hs => (Finset.mem_filter.mp hs).1)⟩
      have hMeq : M = 3 * M0 := by
        rw [hM_rad, hpf, Finset.prod_insert h3notS]
      have hpeq : M.totient = 2 * phi0 := by
        rw [hphi_eq, hpf, Finset.prod_insert h3notS]
      have hteq : tau M = 2 * tau0 := by
        unfold tau; rw [hpf, Finset.card_insert_of_notMem h3notS]; dsimp [tau0]; ring
      refine ⟨3 :: L, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact h3
        · exact (Finset.mem_filter.mp (hL q hq)).1
      · rw [hpeq, hteq] at hphi ⊢; rw [hMeq]
        rwa [if_pos hphi] at hc3
    · have hpf : M.primeFactors = S := by
        ext q
        exact ⟨fun hq => (hpf_part q hq).elim (fun hq2 => (h2 (hq2 ▸ hq)).elim)
          (fun h => h.elim (fun hq3 => (h3 (hq3 ▸ hq)).elim) id),
          fun hs => (Finset.mem_filter.mp hs).1⟩
      have hMeq : M = M0 := by rw [hM_rad, hpf]
      have hpeq : M.totient = phi0 := by rw [hphi_eq, hpf]
      have hteq : tau M = tau0 := by unfold tau; rw [hpf]
      refine ⟨L, fun q hq => (Finset.mem_filter.mp (hL q hq)).1, ?_⟩
      rw [hpeq, hteq] at hphi ⊢; rw [hMeq]
      rwa [if_pos hphi] at hc0
  -- Every q ∈ S satisfies q ≤ 131
  have hS_le131 : ∀ q ∈ S, q ≤ 131 := by
    intro q hq
    have hsplit : phi0 = (q - 1) * ∏ r ∈ S.erase q, (r - 1) :=
      (Finset.mul_prod_erase S (fun r => r - 1) hq).symm
    have hge4 : 4 ^ (S.erase q).card ≤ ∏ r ∈ S.erase q, (r - 1) :=
      prod_prime_ge5_ge_four_pow fun r hr => hS_prime r (Finset.mem_of_mem_erase hr)
    have hcard_er : (S.erase q).card = S.card - 1 := Finset.card_erase_of_mem hq
    have hpow2 : 2 ^ (S.card - 1) ≤ 4 ^ (S.erase q).card := by
      rw [hcard_er]; exact Nat.pow_le_pow_left (by omega) _
    have htau_eq : tau0 = 2 * 2 ^ (S.card - 1) := by
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨q, hq⟩
      dsimp [tau0]; conv_lhs => rw [show S.card = (S.card - 1) + 1 by omega, pow_succ]
      exact Nat.mul_comm _ 2
    have hbound : (q - 1) * 2 ^ (S.card - 1) < 66 * (2 * 2 ^ (S.card - 1)) := by
      calc (q - 1) * 2 ^ (S.card - 1)
        ≤ (q - 1) * ∏ r ∈ S.erase q, (r - 1) := Nat.mul_le_mul_left _ (hpow2.trans hge4)
        _ = phi0 := hsplit.symm
        _ < 66 * tau0 := hphi0_lt
        _ = 66 * (2 * 2 ^ (S.card - 1)) := by rw [htau_eq]
    have hq_lt133 : q - 1 < 132 := by
      have h1 : (q - 1) * 2 ^ (S.card - 1) < 132 * 2 ^ (S.card - 1) := by
        simpa [show 66 * (2 * 2 ^ (S.card - 1)) = 132 * 2 ^ (S.card - 1) by ring] using hbound
      exact Nat.lt_of_mul_lt_mul_right h1
    have hqp := (hS_prime q hq).1
    by_contra hgt
    have : q = 132 := by omega
    subst this; exact absurd hqp (by decide)
  -- Sort S into strictly increasing list L
  let L := S.sort (· ≤ ·)
  have hL_len : L.length = S.card := Finset.length_sort _
  have hL_mem : ∀ q, q ∈ L ↔ q ∈ S := fun q => Finset.mem_sort _
  have hL_pair : L.Pairwise (· < ·) := by
    have h1 : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have h2 : L.Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup S (· ≤ ·))
    rw [List.pairwise_iff_getElem] at h1 h2 ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (h1 i j hi hj hij) (h2 i j hi hj hij)
  have hL_coe : (L : Multiset ℕ) = S.val := Finset.sort_eq S (· ≤ ·)
  have hL_prod : M0 = L.prod := by
    dsimp [M0]
    rw [← Multiset.prod_coe, hL_coe, Finset.prod_eq_multiset_prod]
    simp
  have hL_phi : phi0 = (L.map (fun q => q - 1)).prod := by
    dsimp [phi0]
    rw [← Multiset.prod_coe, ← Multiset.map_coe, hL_coe, Finset.prod_eq_multiset_prod]
  have hprimes_sort : primesGe5Le131.Pairwise (· < ·) := by decide
  have hL_in_p : ∀ q ∈ L, q ∈ primesGe5Le131 := fun q hq =>
    let hqS := (hL_mem q).mp hq
    prime_ge5_le131_mem (hS_prime q hqS).1 (hS_prime q hqS).2 (hS_le131 q hqS)
  -- Show L.length ≤ 3 (if ≥ 4, 4 smallest primes >= 5 give phi0 >= 180 * tau0)
  have hL_card_le3 : L.length ≤ 3 := by
    by_contra hgt
    push Not at hgt
    match hL_eq : L with
    | a :: b :: c :: d :: rest =>
      simp only [List.length_cons] at hL_len
      have hab : a < b := (List.pairwise_cons.mp hL_pair).1 b (by simp)
      have hbc : b < c := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_pair).2).1 c (by simp)
      have hcd : c < d := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hL_pair).2).2).1 d (by simp)
      have haP := hS_prime a ((hL_mem a).mp (by simp))
      have hbP := hS_prime b ((hL_mem b).mp (by simp))
      have hcP := hS_prime c ((hL_mem c).mp (by simp))
      have hdP := hS_prime d ((hL_mem d).mp (by simp))
      have ha5 : 5 ≤ a := haP.2
      have hb7 : 7 ≤ b := by
        by_contra hb; have : b = 6 := by omega
        subst this; exact absurd hbP.1 (by decide)
      have hc11 : 11 ≤ c := by
        by_contra hc; interval_cases c <;> try omega
        all_goals exact absurd hcP.1 (by decide)
      have hd13 : 13 ≤ d := by
        by_contra hd; have : d = 12 := by omega
        subst this; exact absurd hdP.1 (by decide)
      have hrest_ge : 2 ^ rest.length ≤ (rest.map (fun q => q - 1)).prod := by
        have hmem_rest : ∀ q ∈ rest, 2 ≤ q - 1 := fun q hq => by
          have := (hS_prime q ((hL_mem q).mp (by simp [hq]))).2; omega
        clear hL_eq hL_pair hL_phi hL_len hphi0_lt hL_mem hL_in_p hL_prod hL_coe hgt
        induction rest with
        | nil => simp
        | cons x xs ih =>
          simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
          exact Nat.mul_le_mul (hmem_rest x (by simp)) (ih fun q hq => hmem_rest q (by simp [hq]))
      have hphi_ge : 4 * 6 * 10 * 12 * 2 ^ rest.length ≤ phi0 := by
        rw [hL_phi]
        simp only [List.map_cons, List.prod_cons]
        have h1 : 4 * 6 * 10 * 12 ≤ (a - 1) * (b - 1) * (c - 1) * (d - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
        have h2 : (a - 1) * ((b - 1) * ((c - 1) * ((d - 1) * (rest.map (fun q => q - 1)).prod))) =
            ((a - 1) * (b - 1) * (c - 1) * (d - 1)) * (rest.map (fun q => q - 1)).prod := by ring
        rw [h2]
        exact Nat.mul_le_mul h1 hrest_ge
      have htau_eq : tau0 = 16 * 2 ^ rest.length := by
        dsimp [tau0]; rw [← hL_len]; ring
      rw [htau_eq] at hphi0_lt
      have hlt : 2880 * 2 ^ rest.length < 1056 * 2 ^ rest.length := by
        calc 2880 * 2 ^ rest.length = 4 * 6 * 10 * 12 * 2 ^ rest.length := by ring
          _ ≤ phi0 := hphi_ge
          _ < 66 * (16 * 2 ^ rest.length) := hphi0_lt
          _ = 1056 * 2 ^ rest.length := by ring
      have := Nat.lt_of_mul_lt_mul_right hlt
      omega
    | [] | [_] | [_, _] | [_, _, _] => simp at hgt
  have hL_pos : 1 ≤ L.length := by rw [hL_len]; exact Finset.card_pos.mpr ⟨p, hpS⟩
  match hL_eq : L with
  | [p1] =>
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil, List.length_singleton] at hL_prod hL_phi hL_len
    have hcw := checkGo1_sound_one hall (hL_in_p p1 (by simp))
    have htau2 : tau0 = 2 := by dsimp [tau0]; rw [← hL_len]; norm_num
    have hcw' : checkWith23 M0 phi0 tau0 [p1] = true := by
      rw [hL_prod, hL_phi, htau2]; exact hcw
    exact hlift [p1] (fun q hq => (hL_mem q).mp hq) hcw'
  | [p1, p2] =>
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil, List.length_cons, List.length_nil] at hL_prod hL_phi hL_len
    have h12 : p1 < p2 := (List.pairwise_cons.mp hL_pair).1 p2 (by simp)
    have htau4 : tau0 = 4 := by dsimp [tau0]; rw [← hL_len]; norm_num
    have hlt : (p1 - 1) * (p2 - 1) < 33 * 8 := by rw [← hL_phi]; rw [htau4] at hphi0_lt; omega
    have hcw := checkGo1_sound_two hall hprimes_sort
      (hL_in_p p1 (by simp)) (hL_in_p p2 (by simp)) h12 hlt
    rw [← hL_phi, ← hL_prod, ← htau4] at hcw
    exact hlift [p1, p2] (fun q hq => (hL_mem q).mp hq) hcw
  | [p1, p2, p3] =>
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil, List.length_cons, List.length_nil] at hL_prod hL_phi hL_len
    have h12 : p1 < p2 := (List.pairwise_cons.mp hL_pair).1 p2 (by simp)
    have h23 : p2 < p3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_pair).2).1 p3 (by simp)
    have hp3 : 5 ≤ p3 := (hS_prime p3 ((hL_mem p3).mp (by simp))).2
    have htau8 : tau0 = 8 := by dsimp [tau0]; rw [← hL_len]; norm_num
    have hprod_eq : p1 * p2 * p3 = M0 := by rw [hL_prod]; ring
    have hphi_eq3 : (p1 - 1) * (p2 - 1) * (p3 - 1) = phi0 := by rw [hL_phi]; ring
    have hlt : (p1 - 1) * (p2 - 1) * (p3 - 1) < 33 * 16 := by rw [hphi_eq3]; rw [htau8] at hphi0_lt; omega
    have hcw := checkGo1_sound_three hall hprimes_sort
      (hL_in_p p1 (by simp)) (hL_in_p p2 (by simp))
      (hL_in_p p3 (by simp)) h12 h23 hp3 hlt
    rw [hphi_eq3, hprod_eq, ← htau8] at hcw
    exact hlift [p1, p2, p3] (fun q hq => (hL_mem q).mp hq) hcw
  | [] => simp at hL_pos
  | _ :: _ :: _ :: _ :: _ => simp at hL_card_le3; omega

/-! ### Part 3G: 32-Power-Free Deletion Loss and Complete Source Lower Bound -/

lemma tau_div_phi_delta_le_six {M : ℕ} (hM : 0 < M) (hsq : Squarefree M) :
    (tau M : ℝ) / ((M.totient : ℝ) * delta M) ≤ 6 := by
  have hM_rad : M = ∏ q ∈ M.primeFactors, q := (rad_eq_self_of_squarefree hM hsq).symm
  have hphi_eq : M.totient = ∏ q ∈ M.primeFactors, (q - 1) := by
    conv_lhs => rw [hM_rad]
    exact totient_prod_primes fun q hq => Nat.prime_of_mem_primeFactors hq
  have hrew : (tau M : ℝ) / ((M.totient : ℝ) * delta M) =
      ∏ q ∈ M.primeFactors, (2 * (q : ℝ)) / (((q : ℝ) - 1) ^ 2) := by
    unfold tau delta
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have htotpos : (0 : ℝ) < (M.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)
    have h1 : ((2 ^ M.primeFactors.card : ℕ) : ℝ) = ∏ _q ∈ M.primeFactors, (2 : ℝ) := by simp
    have h2 : (M : ℝ) = ∏ q ∈ M.primeFactors, (q : ℝ) := by conv_lhs => rw [hM_rad]; simp
    have h3 : (M.totient : ℝ) = ∏ q ∈ M.primeFactors, ((q : ℝ) - 1) := by
      rw [hphi_eq]; push_cast
      refine Finset.prod_congr rfl fun q hq => ?_
      have := (Nat.prime_of_mem_primeFactors hq).one_lt
      rw [Nat.cast_sub (by omega)]; simp
    rw [show ((2 ^ M.primeFactors.card : ℕ) : ℝ) / ((M.totient : ℝ) * ((M.totient : ℝ) / (M : ℝ))) =
        ((2 ^ M.primeFactors.card : ℕ) : ℝ) * (M : ℝ) / ((M.totient : ℝ) ^ 2) by
      field_simp [hMposR.ne', htotpos.ne']]
    rw [h1, h2, h3, ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  rw [hrew]
  -- Bound product over M.primeFactors by product over {2, 3}
  have hfactor_le : ∀ q ∈ M.primeFactors, q ≠ 2 → q ≠ 3 →
      (2 * (q : ℝ)) / (((q : ℝ) - 1) ^ 2) ≤ 1 := by
    intro q hq h2 h3
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hq5 : 5 ≤ q := by
      have := hqp.two_le; by_contra h; interval_cases q <;> try omega
      exact absurd hqp (by decide)
    have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
    rw [div_le_one (by nlinarith)]
    nlinarith
  have hfactor_nn : ∀ q ∈ M.primeFactors, 0 ≤ (2 * (q : ℝ)) / (((q : ℝ) - 1) ^ 2) := fun q hq => by
    have := (Nat.prime_of_mem_primeFactors hq).two_le
    positivity
  let f : ℕ → ℝ := fun q => (2 * (q : ℝ)) / (((q : ℝ) - 1) ^ 2)
  have hsub : ∏ q ∈ M.primeFactors, f q ≤ ∏ q ∈ M.primeFactors.filter (fun q => q = 2 ∨ q = 3), f q := by
    rw [← Finset.prod_filter_mul_prod_filter_not M.primeFactors (fun q => q = 2 ∨ q = 3)]
    have h1 : ∏ q ∈ M.primeFactors.filter (fun q => ¬(q = 2 ∨ q = 3)), f q ≤ 1 :=
      Finset.prod_le_one (fun q hq => hfactor_nn q (Finset.mem_filter.mp hq).1)
        (fun q hq => let ⟨hqm, hqn⟩ := Finset.mem_filter.mp hq
                     hfactor_le q hqm (fun h => hqn (Or.inl h)) (fun h => hqn (Or.inr h)))
    have h2 : 0 ≤ ∏ q ∈ M.primeFactors.filter (fun q => q = 2 ∨ q = 3), f q :=
      Finset.prod_nonneg fun q hq => hfactor_nn q (Finset.mem_filter.mp hq).1
    nlinarith
  have hsub2 : ∏ q ∈ M.primeFactors.filter (fun q => q = 2 ∨ q = 3), f q ≤ ∏ q ∈ ({2, 3} : Finset ℕ), f q := by
    have hss : M.primeFactors.filter (fun q => q = 2 ∨ q = 3) ⊆ ({2, 3} : Finset ℕ) := by
      intro q hq; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢; exact hq.2
    rw [← Finset.prod_sdiff hss]
    have h1 : 1 ≤ ∏ q ∈ ({2, 3} : Finset ℕ) \ M.primeFactors.filter (fun q => q = 2 ∨ q = 3), f q := by
      have hge1 : ∀ q ∈ ({2, 3} : Finset ℕ) \ M.primeFactors.filter (fun q => q = 2 ∨ q = 3), 1 ≤ f q := by
        intro q hq
        have hq23 := (Finset.mem_sdiff.mp hq).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq23
        rcases hq23 with rfl | rfl <;> norm_num [f]
      generalize ({2, 3} : Finset ℕ) \ M.primeFactors.filter (fun q => q = 2 ∨ q = 3) = T at hge1 ⊢
      induction T using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 : 1 ≤ f a := hge1 a (Finset.mem_insert_self a s)
        have hs1 : 1 ≤ ∏ x ∈ s, f x := ih fun x hx => hge1 x (Finset.mem_insert_of_mem hx)
        nlinarith
    have h2 : 0 ≤ ∏ q ∈ M.primeFactors.filter (fun q => q = 2 ∨ q = 3), f q :=
      Finset.prod_nonneg fun q hq => hfactor_nn q (Finset.mem_filter.mp hq).1
    nlinarith
  have hval : ∏ q ∈ ({2, 3} : Finset ℕ), f q = 6 := by
    rw [Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]; norm_num [f]
  linarith

lemma sum_inv_pow16_le (k : ℕ) :
    ∑ q ∈ Finset.Icc 2 k, (1 : ℝ) / ((q : ℝ) ^ 16) ≤ 2 / 100000 := by
  by_cases hk : k < 2
  · have : Finset.Icc 2 k = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this]; norm_num
  · push Not at hk
    have hsplit : Finset.Icc 2 k = insert 2 (Finset.Icc 3 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail : ∑ q ∈ Finset.Icc 3 k, (1 : ℝ) / ((q : ℝ) ^ 16) ≤
        ((1 : ℝ) / (3 : ℝ) ^ 14) * ∑ q ∈ Finset.Icc 3 k, ((1 : ℝ) / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have hq3 : 3 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      have hqm1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp
      rw [hqm1]
      have hdiff : (1 : ℝ) / ((q : ℝ) - 1) - 1 / (q : ℝ) = 1 / (((q : ℝ) - 1) * (q : ℝ)) := by
        field_simp [hqm1_pos.ne', hq_pos.ne']; ring
      rw [hdiff, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (3 : ℝ) ^ 14 ≤ (q : ℝ) ^ 14 := pow_le_pow_left₀ (by norm_num) hqR 14
      have h2 : ((q : ℝ) - 1) * (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      have h3 : (q : ℝ) ^ 16 = (q : ℝ) ^ 14 * (q : ℝ) ^ 2 := by ring
      rw [h3]; nlinarith [pow_pos hq_pos 14]
    have htele : ∑ q ∈ Finset.Icc 3 k, ((1 : ℝ) / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) ≤ 1 / 2 := by
      clear htail hk hsplit
      by_cases hk3 : k < 3
      · have : Finset.Icc 3 k = ∅ := Finset.Icc_eq_empty (by omega)
        rw [this]; norm_num
      · push Not at hk3
        have heq : ∑ q ∈ Finset.Icc 3 k, ((1 : ℝ) / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) =
            (1 : ℝ) / 2 - 1 / (k : ℝ) := by
          induction k, hk3 using Nat.le_induction with
          | base => norm_num
          | succ k hk3 ih =>
            have hIcc : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih]
            simp only [Nat.add_sub_cancel]; ring
        rw [heq]; linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
    have h1 : ((1 : ℝ) / (3 : ℝ) ^ 14) * (1 / 2) + 1 / (2 : ℝ) ^ 16 ≤ 2 / 100000 := by norm_num
    nlinarith [show (0 : ℝ) ≤ 1 / (3 : ℝ) ^ 14 by positivity]

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg (t a) (s.biUnion t) f hf).trans (add_le_add (le_refl _) ih)

open scoped Classical in
lemma pow32_loss_bound {M k : ℕ} (hM : 0 < M) (hsq : Squarefree M) (h3k : M ≤ 3 * k) :
    ∑ j ∈ (Finset.Icc 1 k).filter (fun j => Nat.Coprime j M ∧ ¬ Pow32Free j), wPrelim M j ≤
      (12 / 100000 : ℝ) * (1 + Real.log ((3 * (k : ℝ)) / (M : ℝ))) := by
  have hkpos : 0 < k := by omega
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hkposR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
  have hdpos := delta_pos hM
  have hYge1 : 1 ≤ (3 * (k : ℝ)) / (M : ℝ) := by
    rw [le_div_iff₀ hMposR]
    have : (M : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast h3k
    linarith
  have hlogY_nn : 0 ≤ Real.log ((3 * (k : ℝ)) / (M : ℝ)) := Real.log_nonneg hYge1
  set Ylog : ℝ := 1 + Real.log ((3 * (k : ℝ)) / (M : ℝ))
  have hYlog_ge1 : 1 ≤ Ylog := by linarith
  have hYlog_nn : 0 ≤ Ylog := by linarith
  -- Every j with ¬ Pow32Free j has some prime q ∈ [2, k] with q^32 ∣ j, and j ≥ 2^32 > 3 so extraWeight = 0
  let S_bad := (Finset.Icc 1 k).filter (fun j => Nat.Coprime j M ∧ ¬ Pow32Free j)
  let S_q : ℕ → Finset ℕ := fun q =>
    (Finset.Icc 1 k).filter (fun j => Nat.Coprime j M ∧ M ≤ 3 * j ∧ q ^ 32 ∣ j)
  have hsub_union : S_bad ⊆ (Finset.Icc 2 k).biUnion S_q ∪
      S_bad.filter (fun j => 3 * j < M) := by
    intro j hj
    rw [Finset.mem_union]
    by_cases h3j : M ≤ 3 * j
    · left
      simp only [S_bad, Finset.mem_filter, Finset.mem_Icc] at hj
      rcases hj with ⟨⟨hj1, hjk⟩, hcop, hnot32⟩
      unfold Pow32Free at hnot32; push Not at hnot32
      rcases hnot32 with ⟨q, hqp, hq32⟩
      have hdvd : q ^ 32 ∣ j := (hqp.pow_dvd_iff_le_factorization (by omega)).mpr hq32
      have hqle : q ≤ k := by
        have h1 : q ^ 32 ≤ j := Nat.le_of_dvd (by omega) hdvd
        have h2 : q ≤ q ^ 32 := Nat.le_self_pow (by decide) q
        exact (h2.trans h1).trans hjk
      rw [Finset.mem_biUnion]
      exact ⟨q, Finset.mem_Icc.mpr ⟨hqp.two_le, hqle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjk⟩, hcop, h3j, hdvd⟩⟩
    · right
      exact Finset.mem_filter.mpr ⟨hj, by omega⟩
  have hbad_extra : ∀ j ∈ S_bad, extraWeight M j = 0 := by
    intro j hj
    simp only [S_bad, Finset.mem_filter, Finset.mem_Icc] at hj
    rcases hj with ⟨⟨hj1, _⟩, _, hnot32⟩
    unfold Pow32Free at hnot32; push Not at hnot32
    rcases hnot32 with ⟨q, hqp, hq32⟩
    have hdvd : q ^ 32 ∣ j := (hqp.pow_dvd_iff_le_factorization (by omega)).mpr hq32
    have h4 : 4 ≤ 2 ^ 32 := by norm_num
    have hj_ge : 4 ≤ j :=
      (h4.trans (Nat.pow_le_pow_left hqp.two_le 32)).trans (Nat.le_of_dvd (by omega) hdvd)
    unfold extraWeight
    split_ifs <;> first | rfl | omega
  have hsum_le_bi : ∑ j ∈ S_bad, wPrelim M j ≤
      ∑ q ∈ Finset.Icc 2 k, ∑ j ∈ S_q q, 1 / (delta M * (j : ℝ)) := by
    calc ∑ j ∈ S_bad, wPrelim M j
      = ∑ j ∈ S_bad, (if M ≤ 3 * j then 1 / (delta M * (j : ℝ)) else 0) := by
          refine Finset.sum_congr rfl fun j hj => by unfold wPrelim; rw [hbad_extra j hj, add_zero]
      _ ≤ ∑ j ∈ (Finset.Icc 2 k).biUnion S_q ∪ S_bad.filter (fun j => 3 * j < M),
            (if M ≤ 3 * j then 1 / (delta M * (j : ℝ)) else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun j _ _ => ?_
          split_ifs
          · exact div_nonneg zero_le_one (mul_nonneg hdpos.le (Nat.cast_nonneg j))
          · exact le_refl 0
      _ ≤ (∑ j ∈ (Finset.Icc 2 k).biUnion S_q, (if M ≤ 3 * j then 1 / (delta M * (j : ℝ)) else 0)) +
            ∑ j ∈ S_bad.filter (fun j => 3 * j < M), (if M ≤ 3 * j then 1 / (delta M * (j : ℝ)) else 0) :=
          sum_union_le_of_nonneg _ _ _ (fun j => by split_ifs <;> [exact div_nonneg zero_le_one (mul_nonneg hdpos.le (Nat.cast_nonneg j)); exact le_refl 0])
      _ = ∑ j ∈ (Finset.Icc 2 k).biUnion S_q, (if M ≤ 3 * j then 1 / (delta M * (j : ℝ)) else 0) := by
          have hz : ∑ j ∈ S_bad.filter (fun j => 3 * j < M), (if M ≤ 3 * j then 1 / (delta M * (j : ℝ)) else 0) = 0 :=
            Finset.sum_eq_zero fun j hj => if_neg (by have := (Finset.mem_filter.mp hj).2; omega)
          rw [hz, add_zero]
      _ ≤ ∑ q ∈ Finset.Icc 2 k, ∑ j ∈ S_q q, (if M ≤ 3 * j then 1 / (delta M * (j : ℝ)) else 0) :=
          sum_biUnion_le_of_nonneg _ _ _ (fun j => by split_ifs <;> [exact div_nonneg zero_le_one (mul_nonneg hdpos.le (Nat.cast_nonneg j)); exact le_refl 0])
      _ = ∑ q ∈ Finset.Icc 2 k, ∑ j ∈ S_q q, 1 / (delta M * (j : ℝ)) := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j hj => ?_
          rw [if_pos (Finset.mem_filter.mp hj).2.2.1]
  -- Bound each L_q ≤ 6 / q^16 * Ylog
  have hLq_bound : ∀ q ∈ Finset.Icc 2 k,
      ∑ j ∈ S_q q, 1 / (delta M * (j : ℝ)) ≤ (6 : ℝ) / ((q : ℝ) ^ 16) * Ylog := by
    intro q hq
    have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqpos : 0 < q ^ 32 := by positivity
    set Q := q ^ 32
    set u := k / Q
    set m0 := max 1 ((M + 3 * Q - 1) / (3 * Q))
    by_cases hmu : u < m0
    · -- S_q q is empty!
      have hemp : S_q q = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        simp only [S_q, Finset.mem_filter, Finset.mem_Icc] at hj
        rcases hj with ⟨⟨hj1, hjk⟩, _, h3j, ⟨m, rfl⟩⟩
        have hm1 : 1 ≤ m := by
          by_contra h
          have hm0 : m = 0 := by omega
          rw [hm0, mul_zero] at hj1; omega
        have hmu1 : m ≤ u := (Nat.le_div_iff_mul_le hqpos).mpr (by rw [Nat.mul_comm]; exact hjk)
        have h3m : M ≤ 3 * Q * m := by
          have : 3 * (Q * m) = 3 * Q * m := (Nat.mul_assoc 3 Q m).symm
          exact h3j.trans_eq this
        have hm02 : (M + 3 * Q - 1) / (3 * Q) ≤ m := by
          have h3Q : 0 < 3 * Q := by positivity
          exact (Nat.div_le_iff_le_mul_add_pred h3Q).mpr (by omega)
        have : m0 ≤ m := max_le hm1 hm02
        omega
      rw [hemp, Finset.sum_empty]
      positivity
    · push Not at hmu
      have hm0_ge1 : 1 ≤ m0 := le_max_left _ _
      have h3Qm0 : M ≤ 3 * Q * m0 := by
        have h1 : (M + 3 * Q - 1) / (3 * Q) ≤ m0 := le_max_right _ _
        have h3Q : 0 < 3 * Q := by positivity
        have h2 := Nat.div_add_mod (M + 3 * Q - 1) (3 * Q)
        have h3 := Nat.mod_lt (M + 3 * Q - 1) h3Q
        have h4 : 3 * Q * ((M + 3 * Q - 1) / (3 * Q)) ≤ 3 * Q * m0 := Nat.mul_le_mul_left _ h1
        omega
      -- Map S_q q injectively into (Icc m0 u).filter (Coprime · M) via j = Q * m
      let Tq := (Finset.Icc m0 u).filter (fun m => Nat.Coprime m M)
      have hsub_img : S_q q ⊆ Tq.image (fun m => Q * m) := by
        intro j hj
        simp only [S_q, Finset.mem_filter, Finset.mem_Icc] at hj
        rcases hj with ⟨⟨hj1, hjk⟩, hcop, h3j, ⟨m, rfl⟩⟩
        rw [Finset.mem_image]
        refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
        · have hm1 : 1 ≤ m := by
            by_contra h
            have hm0 : m = 0 := by omega
            rw [hm0, mul_zero] at hj1; omega
          have h3Q : 0 < 3 * Q := by positivity
          have h3m : M ≤ 3 * Q * m := by
            have : 3 * (Q * m) = 3 * Q * m := (Nat.mul_assoc 3 Q m).symm
            exact h3j.trans_eq this
          have hm02 : (M + 3 * Q - 1) / (3 * Q) ≤ m :=
            (Nat.div_le_iff_le_mul_add_pred h3Q).mpr (by omega)
          exact max_le hm1 hm02
        · exact (Nat.le_div_iff_mul_le hqpos).mpr (by rw [Nat.mul_comm]; exact hjk)
        · exact (Nat.coprime_mul_iff_left.mp hcop).2
      have hLq_le : ∑ j ∈ S_q q, 1 / (delta M * (j : ℝ)) ≤
          ((1 : ℝ) / ((q : ℝ) ^ 32)) *
            ∑ m ∈ Tq, 1 / (delta M * (m : ℝ)) := by
        calc ∑ j ∈ S_q q, 1 / (delta M * (j : ℝ))
          ≤ ∑ j ∈ Tq.image (fun m => Q * m), 1 / (delta M * (j : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun j _ _ =>
                div_nonneg zero_le_one (mul_nonneg hdpos.le (Nat.cast_nonneg j))
          _ = ∑ m ∈ Tq, 1 / (delta M * ((Q * m : ℕ) : ℝ)) :=
              Finset.sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hqpos h
          _ = ((1 : ℝ) / ((q : ℝ) ^ 32)) * ∑ m ∈ Tq, 1 / (delta M * (m : ℝ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
              have hQR_eq : (Q : ℝ) = (q : ℝ) ^ 32 := by dsimp [Q]; norm_cast
              rw [Nat.cast_mul, hQR_eq]; ring
      -- Bound ∑_{m ∈ Icc m0 u} 1/m ≤ Ylog
      have hu_div_m0 : (u : ℝ) / (m0 : ℝ) ≤ (3 * (k : ℝ)) / (M : ℝ) := by
        have hm0pos : (0 : ℝ) < (m0 : ℝ) := Nat.cast_pos.mpr (by omega)
        have hQR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hqpos
        have huQ : (u : ℝ) * (Q : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self k Q
        have hMle : (M : ℝ) ≤ 3 * (Q : ℝ) * (m0 : ℝ) := by exact_mod_cast h3Qm0
        rw [div_le_div_iff₀ hm0pos hMposR]
        nlinarith
      have hharm_le : ∑ m ∈ Finset.Icc m0 u, (1 : ℝ) / (m : ℝ) ≤ Ylog := by
        have h1 := harmonic_upper hm0_ge1 hmu
        have h2 : Real.log ((u : ℝ) / (m0 : ℝ)) ≤ Real.log ((3 * (k : ℝ)) / (M : ℝ)) :=
          Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))) hu_div_m0
        linarith
      set S_cop := ∑ m ∈ Tq, 1 / (delta M * (m : ℝ))
      set Lq := ∑ j ∈ S_q q, 1 / (delta M * (j : ℝ))
      -- Bound 1: Lq ≤ (1 / delta M) * (1 / q^32) * Ylog
      have hB1 : Lq ≤ (1 / delta M) * ((1 : ℝ) / ((q : ℝ) ^ 32)) * Ylog := by
        have hS1 : S_cop ≤ (1 / delta M) * ∑ m ∈ Finset.Icc m0 u, (1 : ℝ) / (m : ℝ) := by
          dsimp [S_cop, Tq]
          rw [Finset.mul_sum]
          calc ∑ m ∈ (Finset.Icc m0 u).filter (fun m => Nat.Coprime m M), 1 / (delta M * (m : ℝ))
            ≤ ∑ m ∈ Finset.Icc m0 u, 1 / (delta M * (m : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ =>
                  div_nonneg zero_le_one (mul_nonneg hdpos.le (Nat.cast_nonneg m))
            _ = ∑ m ∈ Finset.Icc m0 u, 1 / delta M * (1 / (m : ℝ)) :=
                Finset.sum_congr rfl fun m _ => by ring
        have hS1' : S_cop ≤ (1 / delta M) * Ylog :=
          hS1.trans (mul_le_mul_of_nonneg_left hharm_le (by positivity))
        have := mul_le_mul_of_nonneg_left hS1' (by positivity : (0 : ℝ) ≤ 1 / ((q : ℝ) ^ 32))
        linarith
      -- Bound 2: Lq ≤ (1 / q^32) * Ylog + 3 * tau M / M.totient
      have hB2 : Lq ≤ ((1 : ℝ) / ((q : ℝ) ^ 32)) * Ylog + 3 * (tau M : ℝ) / (M.totient : ℝ) := by
        have hab := abel_upper_bound hM hsq hm0_ge1 hmu
        have hS2 : S_cop ≤ Ylog + (tau M : ℝ) / (delta M * (m0 : ℝ)) := by
          dsimp [S_cop, Tq]; linarith
        have h1 : ((1 : ℝ) / ((q : ℝ) ^ 32)) * ((tau M : ℝ) / (delta M * (m0 : ℝ))) ≤
            3 * (tau M : ℝ) / (M.totient : ℝ) := by
          have htotpos : (0 : ℝ) < (M.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)
          have hm0pos : (0 : ℝ) < (m0 : ℝ) := Nat.cast_pos.mpr (by omega)
          have hQR : (0 : ℝ) < (q : ℝ) ^ 32 := by positivity
          have hMle : (M : ℝ) ≤ 3 * ((q : ℝ) ^ 32) * (m0 : ℝ) := by exact_mod_cast h3Qm0
          have hrew : ((1 : ℝ) / ((q : ℝ) ^ 32)) * ((tau M : ℝ) / (delta M * (m0 : ℝ))) =
              ((tau M : ℝ) * (M : ℝ)) / ((M.totient : ℝ) * ((q : ℝ) ^ 32) * (m0 : ℝ)) := by
            unfold delta; field_simp [hMposR.ne', htotpos.ne', hm0pos.ne', hQR.ne']
          rw [hrew, div_le_div_iff₀ (by positivity) htotpos]
          have htau_nn : (0 : ℝ) ≤ (tau M : ℝ) := Nat.cast_nonneg _
          have hmul_tt := mul_le_mul_of_nonneg_left hMle (mul_nonneg htau_nn htotpos.le)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ 1 / ((q : ℝ) ^ 32))
        linarith
      -- Combine Bound 1 and Bound 2 via X_q^2 ≤ A * B (no sqrt needed!)
      set Xq := Lq - ((1 : ℝ) / ((q : ℝ) ^ 32)) * Ylog
      have hXq_le : Xq ≤ (5 : ℝ) / ((q : ℝ) ^ 16) * Ylog := by
        by_cases hXpos : Xq ≤ 0
        · linarith [show (0 : ℝ) ≤ 5 / ((q : ℝ) ^ 16) * Ylog by positivity]
        · push Not at hXpos
          have hX1 : Xq ≤ (1 / delta M) * ((1 : ℝ) / ((q : ℝ) ^ 32)) * Ylog := by
            have : (0 : ℝ) ≤ ((1 : ℝ) / ((q : ℝ) ^ 32)) * Ylog := by positivity
            linarith
          have hX2 : Xq ≤ 3 * (tau M : ℝ) / (M.totient : ℝ) := by linarith
          have hXsq : Xq ^ 2 ≤ ((5 : ℝ) / ((q : ℝ) ^ 16) * Ylog) ^ 2 := by
            have hA_nn : 0 ≤ (1 / delta M) * ((1 : ℝ) / ((q : ℝ) ^ 32)) * Ylog := by positivity
            have hprod : Xq * Xq ≤ ((1 / delta M) * ((1 : ℝ) / ((q : ℝ) ^ 32)) * Ylog) *
                (3 * (tau M : ℝ) / (M.totient : ℝ)) :=
              mul_le_mul hX1 hX2 hXpos.le hA_nn
            have hsix := tau_div_phi_delta_le_six hM hsq
            have hrew : ((1 / delta M) * ((1 : ℝ) / ((q : ℝ) ^ 32)) * Ylog) *
                (3 * (tau M : ℝ) / (M.totient : ℝ)) =
                3 * ((tau M : ℝ) / ((M.totient : ℝ) * delta M)) *
                  (((1 : ℝ) / ((q : ℝ) ^ 32)) * Ylog) := by ring
            have hbound18 : 3 * ((tau M : ℝ) / ((M.totient : ℝ) * delta M)) *
                (((1 : ℝ) / ((q : ℝ) ^ 32)) * Ylog) ≤
                18 * (((1 : ℝ) / ((q : ℝ) ^ 32)) * Ylog) := by
              have h1 : 3 * ((tau M : ℝ) / ((M.totient : ℝ) * delta M)) ≤ 18 := by linarith
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
            have hYsq : Ylog ≤ Ylog ^ 2 := by nlinarith
            have h25 : 18 * (((1 : ℝ) / ((q : ℝ) ^ 32)) * Ylog) ≤
                ((5 : ℝ) / ((q : ℝ) ^ 16) * Ylog) ^ 2 := by
              have hqpow : ((5 : ℝ) / ((q : ℝ) ^ 16) * Ylog) ^ 2 =
                  25 * (((1 : ℝ) / ((q : ℝ) ^ 32)) * Ylog ^ 2) := by
                rw [mul_pow, div_pow, ← pow_mul]
                norm_num; ring
              rw [hqpow]
              have hpos : (0 : ℝ) ≤ (1 : ℝ) / ((q : ℝ) ^ 32) := by positivity
              nlinarith
            nlinarith
          nlinarith [show (0 : ℝ) ≤ (5 : ℝ) / ((q : ℝ) ^ 16) * Ylog by positivity]
      have hq16 : (1 : ℝ) / ((q : ℝ) ^ 32) ≤ (1 : ℝ) / ((q : ℝ) ^ 16) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) (by omega)
      have : ((1 : ℝ) / ((q : ℝ) ^ 32)) * Ylog ≤ ((1 : ℝ) / ((q : ℝ) ^ 16)) * Ylog :=
        mul_le_mul_of_nonneg_right hq16 hYlog_nn
      dsimp only [Xq] at hXq_le
      have h6 : (5 : ℝ) / ((q : ℝ) ^ 16) * Ylog + (1 : ℝ) / ((q : ℝ) ^ 16) * Ylog =
          (6 : ℝ) / ((q : ℝ) ^ 16) * Ylog := by ring
      linarith
  calc ∑ j ∈ S_bad, wPrelim M j
    ≤ ∑ q ∈ Finset.Icc 2 k, ∑ j ∈ S_q q, 1 / (delta M * (j : ℝ)) := hsum_le_bi
    _ ≤ ∑ q ∈ Finset.Icc 2 k, (6 : ℝ) / ((q : ℝ) ^ 16) * Ylog := Finset.sum_le_sum hLq_bound
    _ = 6 * Ylog * ∑ q ∈ Finset.Icc 2 k, (1 : ℝ) / ((q : ℝ) ^ 16) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    _ ≤ 6 * Ylog * (2 / 100000) := mul_le_mul_of_nonneg_left (sum_inv_pow16_le k) (by positivity)
    _ = (12 / 100000 : ℝ) * Ylog := by ring

lemma Adm_isAdmMod {h m : ℕ} (hh : 0 < h) (hadm : Adm h m) (ps : List ℕ)
    (hps : ∀ q ∈ ps, q ∈ (rad h).primeFactors) :
    isAdmMod (m / D h) ps = true := by
  unfold isAdmMod
  rw [List.all_eq_true]
  intro q hq
  have hqpf : q ∈ h.primeFactors := by
    have := hps q hq; rwa [rad_primeFactors] at this
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
  -- Prove (m / D h).factorization q = 0 ∨ (m / D h).factorization q = 2
  have hDpos : 0 < D h := D_pos_of_pos hh
  have hDdvd : D h ∣ m := by
    rw [← Nat.factorization_le_iff_dvd hDpos.ne' hadm.1.ne']
    intro r
    have hmul : D h * rad h = h := D_mul_rad h
    have hadd : (D h).factorization r + (rad h).factorization r = h.factorization r := by
      have := Nat.factorization_mul hDpos.ne' (rad_pos h).ne'
      rw [hmul] at this
      simpa using (congrArg (· r) this).symm
    by_cases hr : r ∈ h.primeFactors
    · have hv := hadm.2.2 r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrad1 : (rad h).factorization r = 1 := by
        have hd1 : r ∣ rad h := Finset.dvd_prod_of_mem id hr
        have hnd2 : ¬ r ^ 2 ∣ rad h := fun h2 =>
          hrp.not_isUnit ((rad_squarefree h) r (by simpa [pow_two] using h2))
        have hge : 1 ≤ (rad h).factorization r :=
          (hrp.pow_dvd_iff_le_factorization (rad_pos h).ne').mp (by simpa using hd1)
        have hlt : (rad h).factorization r < 2 := by
          by_contra hle; exact hnd2 ((hrp.pow_dvd_iff_le_factorization (rad_pos h).ne').mpr (by omega))
        omega
      omega
    · have hz : h.factorization r = 0 := factorization_eq_zero_of_notMem_pf hr
      omega
  have hk0 : m / D h ≠ 0 := by
    intro hc; have := Nat.mul_div_cancel' hDdvd; rw [hc, mul_zero] at this; exact hadm.1.ne' this.symm
  have hadd_m : m.factorization q = (D h).factorization q + (m / D h).factorization q := by
    have := Nat.factorization_mul hDpos.ne' hk0
    rw [Nat.mul_div_cancel' hDdvd] at this
    simpa using congrArg (· q) this
  have hadd_h : h.factorization q = (D h).factorization q + (rad h).factorization q := by
    have := Nat.factorization_mul hDpos.ne' (rad_pos h).ne'
    rw [D_mul_rad h] at this
    simpa using congrArg (· q) this
  have hrad1 : (rad h).factorization q = 1 := by
    have hd1 : q ∣ rad h := Finset.dvd_prod_of_mem id hqpf
    have hnd2 : ¬ q ^ 2 ∣ rad h := fun h2 =>
      hqp.not_isUnit ((rad_squarefree h) q (by simpa [pow_two] using h2))
    have hge : 1 ≤ (rad h).factorization q :=
      (hqp.pow_dvd_iff_le_factorization (rad_pos h).ne').mp (by simpa using hd1)
    have hlt : (rad h).factorization q < 2 := by
      by_contra hle; exact hnd2 ((hqp.pow_dvd_iff_le_factorization (rad_pos h).ne').mpr (by omega))
    omega
  have hv := hadm.2.2 q hqpf
  have hcase : (m / D h).factorization q = 0 ∨ (m / D h).factorization q = 2 := by omega
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  rcases hcase with h0 | h2
  · left
    intro hdvd
    have hge : 1 ≤ (m / D h).factorization q :=
      (hqp.dvd_iff_one_le_factorization hk0).mp (Nat.dvd_of_mod_eq_zero hdvd)
    omega
  · right
    constructor
    · apply Nat.mod_eq_zero_of_dvd
      have : q ^ 2 ∣ m / D h := (hqp.pow_dvd_iff_le_factorization hk0).mpr (by omega)
      simpa [pow_two] using this
    · intro h3
      have hd3 : q ^ 3 ∣ m / D h := by
        have := Nat.dvd_of_mod_eq_zero h3
        simpa [pow_succ, pow_two] using this
      have hge3 : 3 ≤ (m / D h).factorization q := (hqp.pow_dvd_iff_le_factorization hk0).mp hd3
      omega

open scoped Classical in
theorem source_lower_bound {p h m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hhp : 33 ≤ h.factorization p) (hadm : Adm h m) (hall : checkAllRows = true) :
    Real.log (m : ℝ) - Real.log (h : ℝ) + 9998 / 10000 ≤
      ∑ j ∈ (Finset.Icc 1 (m / D h)).filter (fun j => Nat.Coprime j (rad h) ∧ Pow32Free j),
        (101 / 100 : ℝ) * wPrelim (rad h) j := by
  have hh0 : h ≠ 0 := by intro hc; subst hc; simp at hhp
  have hhpos : 0 < h := Nat.pos_of_ne_zero hh0
  have hDpos : 0 < D h := D_pos_of_pos hhpos
  set M := rad h
  set k := m / D h
  have hMpos : 0 < M := rad_pos h
  have hMsq : Squarefree M := rad_squarefree h
  have hpM : p ∣ M := by
    have hph : p ∣ h := Nat.dvd_of_factorization_pos (by omega)
    exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hph, hh0⟩)
  have hMge5 : 5 ≤ M := hp5.trans (Nat.le_of_dvd hMpos hpM)
  have hDdvd : D h ∣ m := by
    rw [← Nat.factorization_le_iff_dvd hDpos.ne' hadm.1.ne']
    intro r
    have hadd : (D h).factorization r + M.factorization r = h.factorization r := by
      have := Nat.factorization_mul hDpos.ne' hMpos.ne'
      rw [D_mul_rad h] at this; simpa using (congrArg (· r) this).symm
    by_cases hr : r ∈ h.primeFactors
    · have hv := hadm.2.2 r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrad1 : M.factorization r = 1 := by
        have hd1 : r ∣ M := Finset.dvd_prod_of_mem id hr
        have hnd2 : ¬ r ^ 2 ∣ M := fun h2 =>
          hrp.not_isUnit (hMsq r (by simpa [pow_two] using h2))
        have hge : 1 ≤ M.factorization r :=
          (hrp.pow_dvd_iff_le_factorization hMpos.ne').mp (by simpa using hd1)
        have hlt : M.factorization r < 2 := by
          by_contra hle; exact hnd2 ((hrp.pow_dvd_iff_le_factorization hMpos.ne').mpr (by omega))
        omega
      omega
    · have hz : h.factorization r = 0 := factorization_eq_zero_of_notMem_pf hr
      omega
  have hkpos : 1 ≤ k := by
    by_contra hc
    have hk0 : k = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hc)
    have := Nat.mul_div_cancel' hDdvd
    change D h * k = m at this
    rw [hk0, mul_zero] at this
    exact hadm.1.ne' this.symm
  -- Rewrite log m - log h = log (k / M)
  have hlog_eq : Real.log (m : ℝ) - Real.log (h : ℝ) = Real.log ((k : ℝ) / (M : ℝ)) := by
    have hm_eq : (m : ℝ) = (D h : ℝ) * (k : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hDdvd).symm
    have hh_eq : (h : ℝ) = (D h : ℝ) * (M : ℝ) := by exact_mod_cast (D_mul_rad h).symm
    rw [hm_eq, hh_eq, Real.log_mul (Nat.cast_pos.mpr hDpos).ne' (Nat.cast_pos.mpr hkpos).ne',
        Real.log_mul (Nat.cast_pos.mpr hDpos).ne' (Nat.cast_pos.mpr hMpos).ne',
        Real.log_div (Nat.cast_pos.mpr hkpos).ne' (Nat.cast_pos.mpr hMpos).ne']
    ring
  rw [hlog_eq, ← Finset.mul_sum]
  by_cases h3k : 3 * k < M
  · -- Trivial case: log(k/M) < -log 3 <= -1.0986, so LHS < 0 <= RHS
    have hlt : (k : ℝ) / (M : ℝ) < 1 / 3 := by
      rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hMpos) (by norm_num)]
      have : (3 * k : ℝ) < (M : ℝ) := by exact_mod_cast h3k
      linarith
    have hlog_lt : Real.log ((k : ℝ) / (M : ℝ)) < -Real.log 3 := by
      calc Real.log ((k : ℝ) / (M : ℝ)) < Real.log (1 / 3) :=
            Real.log_lt_log (div_pos (Nat.cast_pos.mpr hkpos) (Nat.cast_pos.mpr hMpos)) hlt
        _ = -Real.log 3 := by rw [one_div, Real.log_inv]
    have hrhs_nn : 0 ≤ (101 / 100 : ℝ) *
        ∑ j ∈ (Finset.Icc 1 k).filter (fun j => Nat.Coprime j M ∧ Pow32Free j), wPrelim M j :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => wPrelim_nonneg M j)
    linarith [log_three_ge]
  · push Not at h3k
    -- First obtain wPrelimSum M k >= 1 + log(k / M)
    have hg_ge : 1 + Real.log ((k : ℝ) / (M : ℝ)) ≤ wPrelimSum M k := by
      by_cases hphi : 33 * tau M ≤ M.totient
      · exact wPrelimSum_nonexceptional hMge5 hMsq hphi hkpos
      · push Not at hphi
        obtain ⟨ps, hps_mem, hrow⟩ := mem_exceptional_rows hMpos hMsq hp hp5 hpM hphi hall
        have hadm_mod : isAdmMod k ps = true := Adm_isAdmMod hhpos hadm ps hps_mem
        exact checkRowLoop_sound hMpos hMsq ps hrow k hkpos hadm_mod
    -- Split wPrelimSum M k into Pow32Free + ¬ Pow32Free
    have hsplit : wPrelimSum M k =
        (∑ j ∈ (Finset.Icc 1 k).filter (fun j => Nat.Coprime j M ∧ Pow32Free j), wPrelim M j) +
        (∑ j ∈ (Finset.Icc 1 k).filter (fun j => Nat.Coprime j M ∧ ¬ Pow32Free j), wPrelim M j) := by
      unfold wPrelimSum
      have h1 : (Finset.Icc 1 k).filter (fun j => Nat.Coprime j M ∧ Pow32Free j) =
          ((Finset.Icc 1 k).filter (fun j => Nat.Coprime j M)).filter Pow32Free := by
        ext j; simp [and_assoc]
      have h2 : (Finset.Icc 1 k).filter (fun j => Nat.Coprime j M ∧ ¬ Pow32Free j) =
          ((Finset.Icc 1 k).filter (fun j => Nat.Coprime j M)).filter (fun j => ¬ Pow32Free j) := by
        ext j; simp [and_assoc]
      rw [h1, h2, Finset.sum_filter_add_sum_filter_not]
    have hloss := pow32_loss_bound hMpos hMsq h3k
    have hlog3kM : Real.log ((3 * (k : ℝ)) / (M : ℝ)) = Real.log 3 + Real.log ((k : ℝ) / (M : ℝ)) := by
      rw [show (3 * (k : ℝ)) / (M : ℝ) = 3 * ((k : ℝ) / (M : ℝ)) by ring,
          Real.log_mul (by norm_num) (div_pos (Nat.cast_pos.mpr hkpos) (Nat.cast_pos.mpr hMpos)).ne']
    have hgnn : 0 ≤ wPrelimSum M k := wPrelimSum_nonneg M k
    have h3le := log_three_le
    linarith

end Stage2


namespace Stage3A

/-! ### Core definitions shared with Stages 1-2 -/







/-! ### Part 4A: Period-36 Kernel and Euler Product Bounds -/

def f23Num (s : ℕ) : ℕ :=
  if s % 4 = 0 ∨ s % 9 = 0 then 0
  else (if s % 2 = 0 then 2 else 1) * (if s % 3 = 0 then 3 else 2)

def checkPeriod36One (t numT denT boundNum : ℕ) : Bool :=
  let rec go (i acc : ℕ) : Bool :=
    match i with
    | 0 => acc * denT == 72 * numT
    | n + 1 =>
      let j := 36 - n
      let acc' := if Nat.gcd j t = 1 then acc + f23Num j else acc
      let lhs1 := 3 * denT * acc
      let rhs1 := 6 * numT * j
      let diff1 := if lhs1 ≥ rhs1 then lhs1 - rhs1 else rhs1 - lhs1
      let lhs2 := 3 * denT * acc'
      let diff2 := if lhs2 ≥ rhs1 then lhs2 - rhs1 else rhs1 - lhs2
      if diff1 ≤ boundNum * denT && diff2 ≤ boundNum * denT then
        go n acc'
      else false
  go 36 0

def period36Ok : Bool :=
  checkPeriod36One 1 1 1 15 &&
  checkPeriod36One 2 1 2 6 &&
  checkPeriod36One 3 2 3 10 &&
  checkPeriod36One 6 1 3 4

theorem period36_ok : period36Ok = true := by decide +kernel

def primes5to109 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

def eulerProdNum : ℕ := primes5to109.foldl (fun acc q => acc * (q * (q - 1) + 1)) 1
def eulerProdDen : ℕ := primes5to109.foldl (fun acc q => acc * (q * (q - 1))) 1

theorem euler_prod_lt : eulerProdNum * 109 * 25 < eulerProdDen * 108 * 28 := by decide +kernel

/-! ### Helper arithmetic lemmas -/

lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hq => (Nat.prime_of_mem_primeFactors hq).pos

lemma rad_dvd (n : ℕ) : rad n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · exact Nat.prod_primeFactors_dvd n

lemma D_mul_rad (n : ℕ) : D n * rad n = n := Nat.div_mul_cancel (rad_dvd n)

lemma delta_pos {n : ℕ} (hn : 0 < n) : 0 < delta n :=
  div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)) (Nat.cast_pos.mpr hn)

lemma delta_mul {a b : ℕ} (hcop : Nat.Coprime a b) : delta (a * b) = delta a * delta b := by
  unfold delta
  rw [Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul]
  ring

lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q).totient = ∏ q ∈ S, (q - 1) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have haP : a.Prime := hS a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (haP.coprime_iff_not_dvd).mpr fun hd =>
          ha ((Nat.prime_dvd_prime_iff_eq haP (hS q (Finset.mem_insert_of_mem hq))).mp hd ▸ hq)
    rw [Nat.totient_mul hcop, Nat.totient_prime haP, ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))]

lemma rad_eq_self_of_squarefree {n : ℕ} (hn : 0 < n) (hsq : Squarefree n) : rad n = n := by
  apply Nat.eq_of_factorization_eq (rad_pos n).ne' hn.ne'
  intro q
  by_cases hq : q ∈ n.primeFactors
  · have hp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hd1 : q ∣ rad n := Finset.dvd_prod_of_mem id hq
    have hrad_sq : Squarefree (rad n) := by
      unfold rad
      rw [Nat.squarefree_iff_prime_squarefree]
      intro r hr hr2
      have hrmem : r ∈ n.primeFactors := by
        by_contra hnot
        have hcop : Nat.Coprime r (∏ u ∈ n.primeFactors, u) :=
          Nat.Coprime.prod_right fun u hu =>
            (hr.coprime_iff_not_dvd).mpr fun hd =>
              hnot ((Nat.prime_dvd_prime_iff_eq hr (Nat.prime_of_mem_primeFactors hu)).mp hd ▸ hu)
        have h1 : r ∣ Nat.gcd r (∏ u ∈ n.primeFactors, u) :=
          Nat.dvd_gcd (dvd_refl r) (dvd_trans (dvd_mul_right r r) hr2)
        rw [hcop.gcd_eq_one] at h1
        exact hr.not_dvd_one h1
      have hsplit : ∏ u ∈ n.primeFactors, u = r * ∏ u ∈ n.primeFactors.erase r, u :=
        (Finset.mul_prod_erase n.primeFactors id hrmem).symm
      rw [hsplit] at hr2
      have hdvd : r ∣ ∏ u ∈ n.primeFactors.erase r, u := (mul_dvd_mul_iff_left hr.ne_zero).mp hr2
      obtain ⟨u, hu, hru⟩ := (Prime.dvd_finsetProd_iff hr.prime id).mp hdvd
      rw [Finset.mem_erase] at hu
      exact hu.1 ((Nat.prime_dvd_prime_iff_eq hr (Nat.prime_of_mem_primeFactors hu.2)).mp hru).symm
    have hnd2_r : ¬ q ^ 2 ∣ rad n := fun h2 => hp.not_isUnit (hrad_sq q (by simpa [pow_two] using h2))
    have hnd2_n : ¬ q ^ 2 ∣ n := fun h2 => hp.not_isUnit (hsq q (by simpa [pow_two] using h2))
    have hge_r : 1 ≤ (rad n).factorization q :=
      (hp.pow_dvd_iff_le_factorization (rad_pos n).ne').mp (by simpa using hd1)
    have hlt_r : (rad n).factorization q < 2 := by
      by_contra hle; exact hnd2_r ((hp.pow_dvd_iff_le_factorization (rad_pos n).ne').mpr (by omega))
    have hge_n : 1 ≤ n.factorization q :=
      (hp.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using Nat.dvd_of_mem_primeFactors hq)
    have hlt_n : n.factorization q < 2 := by
      by_contra hle; exact hnd2_n ((hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega))
    omega
  · have hnot_rad : q ∉ (rad n).primeFactors := by
      intro hc
      have ⟨hqp, hdvd, _⟩ := Nat.mem_primeFactors.mp hc
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hqp.prime id).mp hdvd
      have heq := (Nat.prime_dvd_prime_iff_eq hqp (Nat.prime_of_mem_primeFactors hr)).mp hqr
      exact hq (heq ▸ hr)
    have hz1 : (rad n).factorization q = 0 := by
      by_cases hp : q.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hnot_rad (Nat.mem_primeFactors.mpr ⟨hp, hd, (rad_pos n).ne'⟩)
      · exact Nat.factorization_eq_zero_of_not_prime _ hp
    have hz2 : n.factorization q = 0 := by
      by_cases hp : q.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hq (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩)
      · exact Nat.factorization_eq_zero_of_not_prime _ hp
    rw [hz1, hz2]

lemma inv_delta_eq_sum_inv_totient {s : ℕ} (hs : 0 < s) (hsq : Squarefree s) :
    1 / delta s = ∑ d ∈ s.divisors, (1 : ℝ) / (d.totient : ℝ) := by
  have hprod : s = ∏ q ∈ s.primeFactors, q := (rad_eq_self_of_squarefree hs hsq).symm
  have htot : s.totient = ∏ q ∈ s.primeFactors, (q - 1) := by
    conv_lhs => rw [hprod]
    exact totient_prod_primes fun q hq => Nat.prime_of_mem_primeFactors hq
  have hlhs : 1 / delta s = ∏ q ∈ s.primeFactors, (1 + (1 : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
    unfold delta
    rw [one_div_div]
    have h1 : (s : ℝ) = ∏ q ∈ s.primeFactors, (q : ℝ) := by conv_lhs => rw [hprod]; simp
    have h2 : (s.totient : ℝ) = ∏ q ∈ s.primeFactors, ((q - 1 : ℕ) : ℝ) := by rw [htot]; simp
    rw [h1, h2, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hq2 : 2 ≤ q := hqp.two_le
    have hqm1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp
    have hpos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hqm1] at hpos ⊢
    field_simp [hpos.ne']; ring
  rw [hlhs, Finset.prod_one_add]
  symm
  refine Finset.sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_powerset]
    intro q hq
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq, dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_divisors hd), hs.ne'⟩
  · intro d1 hd1 d2 hd2 heq
    have h1 := rad_eq_self_of_squarefree (Nat.pos_of_mem_divisors hd1) (hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd1))
    have h2 := rad_eq_self_of_squarefree (Nat.pos_of_mem_divisors hd2) (hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd2))
    rw [← h1, ← h2]; unfold rad; rw [heq]
  · intro T hT
    rw [Finset.mem_powerset] at hT
    refine ⟨∏ q ∈ T, q, ?_, ?_⟩
    · rw [Nat.mem_divisors]
      refine ⟨?_, hs.ne'⟩
      have hdv : ∏ q ∈ T, q ∣ rad s := Finset.prod_dvd_prod_of_subset T s.primeFactors id hT
      rwa [rad_eq_self_of_squarefree hs hsq] at hdv
    · ext q
      simp only [Nat.mem_primeFactors]
      have hpos : 0 < ∏ r ∈ T, r := Finset.prod_pos fun r hr => (Nat.prime_of_mem_primeFactors (hT hr)).pos
      constructor
      · rintro ⟨hq, hdvd, _⟩
        obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd
        have heq := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (hT hr))).mp hqr
        rwa [heq]
      · intro hqT
        exact ⟨Nat.prime_of_mem_primeFactors (hT hqT), Finset.dvd_prod_of_mem id hqT, hpos.ne'⟩
  · intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdsq : Squarefree d := hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    have hdtot : d.totient = ∏ q ∈ d.primeFactors, (q - 1) := by
      conv_lhs => rw [← rad_eq_self_of_squarefree hdpos hdsq]
      exact totient_prod_primes fun q hq => Nat.prime_of_mem_primeFactors hq
    rw [hdtot, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    simp only [one_div]

/-! ### Euler Product <= 28/25 for primes >= 5 -/

lemma sum_sqfree_inv_mul_totient_ge5_le (N : ℕ) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => Squarefree d ∧ Nat.Coprime d 6),
      (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤ 28 / 25 := by
  let P_all := (Finset.Icc 5 (max N 109)).filter Nat.Prime
  have hsum_le_prod : ∑ d ∈ (Finset.Icc 1 N).filter (fun d => Squarefree d ∧ Nat.Coprime d 6),
        (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤
      ∏ q ∈ P_all, (1 + (1 : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ))) := by
    rw [Finset.prod_one_add]
    have hsub : ((Finset.Icc 1 N).filter (fun d => Squarefree d ∧ Nat.Coprime d 6)).image Nat.primeFactors ⊆
        P_all.powerset := by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨d, hd, rfl⟩
      rw [Finset.mem_powerset]
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqle : q ≤ N := (Nat.le_of_dvd hd.1.1 (Nat.dvd_of_mem_primeFactors hq)).trans hd.1.2
      have hq5 : 5 ≤ q := by
        have h2 := hqp.two_le
        have hnd2 : ¬ 2 ∣ d := fun h2d => by
          have : 2 ∣ Nat.gcd d 6 := Nat.dvd_gcd h2d (by decide)
          rw [hd.2.2.gcd_eq_one] at this; omega
        have hnd3 : ¬ 3 ∣ d := fun h3d => by
          have : 3 ∣ Nat.gcd d 6 := Nat.dvd_gcd h3d (by decide)
          rw [hd.2.2.gcd_eq_one] at this; omega
        by_contra hlt
        interval_cases q <;> try omega
        · exact hnd2 (Nat.dvd_of_mem_primeFactors hq)
        · exact hnd3 (Nat.dvd_of_mem_primeFactors hq)
        · exact absurd hqp (by decide)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq5, hqle.trans (le_max_left _ _)⟩, hqp⟩
    have hinj : Set.InjOn Nat.primeFactors ((Finset.Icc 1 N).filter (fun d => Squarefree d ∧ Nat.Coprime d 6) : Set ℕ) := by
      intro d1 hd1 d2 hd2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hd1 hd2
      rw [← rad_eq_self_of_squarefree hd1.1.1 hd1.2.1, ← rad_eq_self_of_squarefree hd2.1.1 hd2.2.1]
      unfold rad; rw [heq]
    have hterm : ∀ d ∈ (Finset.Icc 1 N).filter (fun d => Squarefree d ∧ Nat.Coprime d 6),
        (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) =
          ∏ q ∈ d.primeFactors, (1 : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      have hrad := (rad_eq_self_of_squarefree hd.1.1 hd.2.1).symm
      have htot : d.totient = ∏ q ∈ d.primeFactors, (q - 1) := by
        conv_lhs => rw [hrad]
        exact totient_prod_primes fun q hq => Nat.prime_of_mem_primeFactors hq
      have h1 : (d : ℝ) = ∏ q ∈ d.primeFactors, (q : ℝ) := by conv_lhs => rw [hrad]; unfold rad; simp
      have h2 : (d.totient : ℝ) = ∏ q ∈ d.primeFactors, ((q - 1 : ℕ) : ℝ) := by rw [htot]; simp
      rw [h1, h2, ← Finset.prod_mul_distrib, one_div, ← Finset.prod_inv_distrib]
      simp only [one_div]
    calc ∑ d ∈ (Finset.Icc 1 N).filter (fun d => Squarefree d ∧ Nat.Coprime d 6),
          (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))
      = ∑ d ∈ (Finset.Icc 1 N).filter (fun d => Squarefree d ∧ Nat.Coprime d 6),
          ∏ q ∈ d.primeFactors, (1 : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) := Finset.sum_congr rfl hterm
      _ = ∑ T ∈ ((Finset.Icc 1 N).filter (fun d => Squarefree d ∧ Nat.Coprime d 6)).image Nat.primeFactors,
          ∏ q ∈ T, (1 : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) :=
          (Finset.sum_image (f := fun (T : Finset ℕ) => ∏ q ∈ T, (1 : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ))) hinj).symm
      _ ≤ ∑ T ∈ P_all.powerset, ∏ q ∈ T, (1 : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun T _ _ => Finset.prod_nonneg fun q _ => by positivity
  -- Split P_all into P_lo (<= 109) and P_hi (>= 110)
  let f : ℕ → ℝ := fun q => 1 + (1 : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ))
  have hf_ge1 : ∀ q, 1 ≤ f q := fun q => by dsimp [f]; linarith [show (0 : ℝ) ≤ 1 / ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) by positivity]
  have hf_nn : ∀ q, 0 ≤ f q := fun q => by linarith [hf_ge1 q]
  let P_lo := P_all.filter (· ≤ 109)
  let P_hi := P_all.filter (fun q => ¬ q ≤ 109)
  have hsplit : ∏ q ∈ P_all, f q = (∏ q ∈ P_lo, f q) * (∏ q ∈ P_hi, f q) :=
    (Finset.prod_filter_mul_prod_filter_not P_all (· ≤ 109) f).symm
  -- P_lo = primes5to109.toFinset
  have hPlo_eq : P_lo = primes5to109.toFinset := by
    ext q
    simp only [P_lo, P_all, Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset]
    have hdec : ∀ n ≤ 109, (5 ≤ n ∧ Nat.Prime n) ↔ n ∈ primes5to109 := by decide +kernel
    constructor
    · rintro ⟨⟨⟨h5, _⟩, hp⟩, h109⟩; exact (hdec q h109).mp ⟨h5, hp⟩
    · intro hm
      have h109 : q ≤ 109 := by
        have : ∀ x ∈ primes5to109, x ≤ 109 := by decide
        exact this q hm
      have ⟨h5, hp⟩ := (hdec q h109).mpr hm
      exact ⟨⟨⟨h5, h109.trans (le_max_right _ _)⟩, hp⟩, h109⟩
  have hPlo_val : ∏ q ∈ P_lo, f q = (eulerProdNum : ℝ) / (eulerProdDen : ℝ) := by
    rw [hPlo_eq]
    have hnodup : primes5to109.Nodup := by decide
    have hpos_list : ∀ q ∈ primes5to109, 2 ≤ q := by decide
    -- Prove by induction on list that foldl produces exact numerator / denominator
    have hgen : ∀ (l : List ℕ) (a b : ℕ), l.Nodup → (∀ q ∈ l, 2 ≤ q) → 0 < b →
        ((l.foldl (fun acc q => acc * (q * (q - 1) + 1)) a : ℕ) : ℝ) /
          ((l.foldl (fun acc q => acc * (q * (q - 1))) b : ℕ) : ℝ) =
        ((a : ℝ) / (b : ℝ)) * ∏ q ∈ l.toFinset, f q := by
      intro l
      induction l with
      | nil => intro a b _ _ _; simp
      | cons x xs ih =>
        intro a b hnd hge2 hb
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, List.toFinset_cons]
        rw [Finset.prod_insert (by simpa using hnd.1)]
        have hx2 : 2 ≤ x := hge2 x (by simp)
        have hb' : 0 < b * (x * (x - 1)) := Nat.mul_pos hb (Nat.mul_pos (by omega) (by omega))
        rw [ih _ _ hnd.2 (fun q hq => hge2 q (by simp [hq])) hb']
        have hxR : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
        have hxm1 : (0 : ℝ) < ((x - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
        dsimp [f]
        push_cast
        field_simp [hbR.ne', hxR.ne', hxm1.ne']
    have hres := hgen primes5to109 1 1 hnodup hpos_list zero_lt_one
    simpa [eulerProdNum, eulerProdDen] using hres.symm
  -- Bound P_hi via telescoping product over Icc 110 (max N 109)
  have hPhi_le : ∏ q ∈ P_hi, f q ≤ 109 / 108 := by
    have hss : P_hi ⊆ Finset.Icc 110 (max N 109) := by
      intro q hq
      simp only [P_hi, P_all, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      omega
    have hle1 : ∏ q ∈ P_hi, f q ≤ ∏ q ∈ Finset.Icc 110 (max N 109), f q := by
      rw [← Finset.prod_sdiff hss]
      have hge : 1 ≤ ∏ q ∈ Finset.Icc 110 (max N 109) \ P_hi, f q := by
        generalize Finset.Icc 110 (max N 109) \ P_hi = T
        induction T using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have h1 := hf_ge1 a
          nlinarith
      have hnn : 0 ≤ ∏ q ∈ P_hi, f q := Finset.prod_nonneg fun q _ => hf_nn q
      nlinarith
    have hstep : ∀ q ∈ Finset.Icc 110 (max N 109),
        f q ≤ (((q - 1 : ℕ) : ℝ) / ((q - 2 : ℕ) : ℝ)) / ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
      intro q hq
      have hq110 : 110 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqR : (110 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq110
      have hm1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp
      have hm2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ q)]; simp
      dsimp [f]; rw [hm1, hm2]
      have h0 : (0 : ℝ) < (q : ℝ) := by linarith
      have h1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      have h2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
      have hrew1 : 1 + 1 / ((q : ℝ) * ((q : ℝ) - 1)) = ((q : ℝ) ^ 2 - (q : ℝ) + 1) / ((q : ℝ) * ((q : ℝ) - 1)) := by
        field_simp [h0.ne', h1.ne']
      have hrew2 : (((q : ℝ) - 1) / ((q : ℝ) - 2)) / ((q : ℝ) / ((q : ℝ) - 1)) =
          ((q : ℝ) - 1) ^ 2 / ((q : ℝ) * ((q : ℝ) - 2)) := by
        field_simp [h0.ne', h1.ne', h2.ne']
      rw [hrew1, hrew2, div_le_div_iff₀ (mul_pos h0 h1) (mul_pos h0 h2)]
      have hdiff : ((q : ℝ) - 1) ^ 2 * ((q : ℝ) * ((q : ℝ) - 1)) -
          ((q : ℝ) ^ 2 - (q : ℝ) + 1) * ((q : ℝ) * ((q : ℝ) - 2)) = (q : ℝ) := by ring
      linarith
    have htele : ∀ M : ℕ, ∏ q ∈ Finset.Icc 110 M,
        (((q - 1 : ℕ) : ℝ) / ((q - 2 : ℕ) : ℝ)) / ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) ≤ 109 / 108 := by
      intro M
      by_cases hM : M < 110
      · rw [Finset.Icc_eq_empty (by omega)]; norm_num
      · push Not at hM
        have heq : ∏ q ∈ Finset.Icc 110 M,
              (((q - 1 : ℕ) : ℝ) / ((q - 2 : ℕ) : ℝ)) / ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) =
            (109 / 108 : ℝ) / ((M : ℝ) / ((M - 1 : ℕ) : ℝ)) := by
          induction M, hM using Nat.le_induction with
          | base => norm_num
          | succ M hM ih =>
            have hIcc : Finset.Icc 110 (M + 1) = insert (M + 1) (Finset.Icc 110 M) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.prod_insert (by simp), ih]
            simp only [Nat.add_sub_cancel]
            have hM1 : (M + 1) - 2 = M - 1 := by omega
            rw [hM1]
            have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
            have hMm1 : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hMp1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
            field_simp [hMpos.ne', hMm1.ne', hMp1.ne']
        rw [heq]
        have hMge : (1 : ℝ) ≤ (M : ℝ) / ((M - 1 : ℕ) : ℝ) := by
          rw [one_le_div (Nat.cast_pos.mpr (by omega))]
          exact_mod_cast Nat.sub_le M 1
        exact div_le_self (by norm_num) hMge
    calc ∏ q ∈ P_hi, f q
      ≤ ∏ q ∈ Finset.Icc 110 (max N 109), f q := hle1
      _ ≤ ∏ q ∈ Finset.Icc 110 (max N 109),
            (((q - 1 : ℕ) : ℝ) / ((q - 2 : ℕ) : ℝ)) / ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) :=
          Finset.prod_le_prod (fun q _ => hf_nn q) hstep
      _ ≤ 109 / 108 := htele (max N 109)
  have hden_pos : (0 : ℝ) < (eulerProdDen : ℝ) := by
    have : 0 < eulerProdDen := by decide
    exact Nat.cast_pos.mpr this
  have hlt_real : (eulerProdNum : ℝ) / (eulerProdDen : ℝ) * (109 / 108) ≤ 28 / 25 := by
    have hnat : (eulerProdNum : ℝ) * 109 * 25 < (eulerProdDen : ℝ) * 108 * 28 := by
      exact_mod_cast euler_prod_lt
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hPlo_nn : 0 ≤ ∏ q ∈ P_lo, f q := Finset.prod_nonneg fun q _ => hf_nn q
  calc ∑ d ∈ (Finset.Icc 1 N).filter (fun d => Squarefree d ∧ Nat.Coprime d 6),
        (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))
    ≤ (∏ q ∈ P_lo, f q) * (∏ q ∈ P_hi, f q) := by rw [← hsplit]; exact hsum_le_prod
    _ ≤ ((eulerProdNum : ℝ) / (eulerProdDen : ℝ)) * (109 / 108) := by
        rw [hPlo_val]; exact mul_le_mul_of_nonneg_left hPhi_le (by positivity)
    _ ≤ 28 / 25 := hlt_real

/-! ### B_func W X <= 2 for all W, X -/

lemma sum_sqfree_inv_mul_totient_all_le (N : ℕ) :
    ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤ 49 / 25 := by
  -- Every squarefree d splits uniquely as g * d' where g = gcd d 6 ∈ {1, 2, 3, 6} and d' = d / g coprime to 6
  let S_all := (Finset.Icc 1 N).filter Squarefree
  let S_ge5 := (Finset.Icc 1 N).filter (fun d => Squarefree d ∧ Nat.Coprime d 6)
  let G : Finset ℕ := {1, 2, 3, 6}
  have hsub : S_all ⊆ (G ×ˢ S_ge5).image (fun p => p.1 * p.2) := by
    intro d hd
    simp only [S_all, Finset.mem_filter, Finset.mem_Icc] at hd
    let g := Nat.gcd d 6
    let d' := d / g
    have hg_dvd : g ∣ d := Nat.gcd_dvd_left d 6
    have hg_dvd6 : g ∣ 6 := Nat.gcd_dvd_right d 6
    have hg_mem : g ∈ G := by
      have : g ≤ 6 := Nat.le_of_dvd (by decide) hg_dvd6
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_right d (by decide)
      interval_cases g <;> simp [G] at *
    have hmul : g * d' = d := Nat.mul_div_cancel' hg_dvd
    have hd'_pos : 1 ≤ d' := by
      have hd1 := hd.1.1
      by_contra h
      have hd'0 : d' = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h)
      rw [hd'0, mul_zero] at hmul; omega
    have hd'_le : d' ≤ N := (Nat.div_le_self d g).trans hd.1.2
    have hd'_sq : Squarefree d' := hd.2.squarefree_of_dvd ⟨g, by rw [mul_comm, hmul]⟩
    have hd'_cop6 : Nat.Coprime d' 6 := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hne
      have hr_d' : r ∣ d' := dvd_trans hrd (Nat.gcd_dvd_left d' 6)
      have hr_6 : r ∣ 6 := dvd_trans hrd (Nat.gcd_dvd_right d' 6)
      have hr_d : r ∣ d := by rw [← hmul]; exact dvd_mul_of_dvd_right hr_d' g
      have hr_g : r ∣ g := Nat.dvd_gcd hr_d hr_6
      have hr2_d : r * r ∣ d := by rw [← hmul]; exact mul_dvd_mul hr_g hr_d'
      exact hrp.not_isUnit (hd.2 r hr2_d)
    rw [Finset.mem_image]
    exact ⟨(g, d'), Finset.mem_product.mpr ⟨hg_mem, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd'_pos, hd'_le⟩, hd'_sq, hd'_cop6⟩⟩, hmul⟩
  have hcop_G : ∀ p ∈ G ×ˢ S_ge5, Nat.Coprime p.1 p.2 := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hg, hd'⟩
    have hcop6 : Nat.Coprime p.2 6 := (Finset.mem_filter.mp hd').2.2
    have hg6 : p.1 ∣ 6 := by
      simp only [G, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with h | h | h | h <;> rw [h] <;> decide
    exact (hcop6.coprime_dvd_right hg6).symm
  have hinj_G : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((G ×ˢ S_ge5 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_coe] at hp1 hp2
    dsimp only at heq
    have hg6 : ∀ p ∈ G ×ˢ S_ge5, p.1 = Nat.gcd (p.1 * p.2) 6 := fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨hg, hd'⟩
      have hcop6 : Nat.Coprime p.2 6 := (Finset.mem_filter.mp hd').2.2
      have h1 : p.1 ∣ 6 := by
        simp only [G, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with h | h | h | h <;> rw [h] <;> decide
      exact Nat.dvd_antisymm (Nat.dvd_gcd (dvd_mul_right _ _) h1)
        ((hcop6.coprime_dvd_right (Nat.gcd_dvd_right _ _)).symm.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _))
    have h1eq : p1.1 = p2.1 := by rw [hg6 p1 hp1, hg6 p2 hp2, heq]
    have hp1_pos : 0 < p1.1 := by
      have hg := (Finset.mem_product.mp hp1).1
      simp only [G, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with h | h | h | h <;> rw [h] <;> decide
    have h2eq : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [← h1eq] at heq; exact heq)
    exact Prod.ext h1eq h2eq
  have hsum_le : ∑ d ∈ S_all, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤
      (∑ g ∈ G, (1 : ℝ) / ((g : ℝ) * (g.totient : ℝ))) *
      (∑ d' ∈ S_ge5, (1 : ℝ) / ((d' : ℝ) * (d'.totient : ℝ))) := by
    let invTerm : ℕ → ℝ := fun d => (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))
    have h1 : ∑ d ∈ S_all, invTerm d ≤
        ∑ d ∈ (G ×ˢ S_ge5).image (fun p : ℕ × ℕ => p.1 * p.2), invTerm d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by dsimp [invTerm]; positivity
    have h2 : ∑ d ∈ (G ×ˢ S_ge5).image (fun p : ℕ × ℕ => p.1 * p.2), invTerm d =
        ∑ p ∈ G ×ˢ S_ge5, invTerm (p.1 * p.2) :=
      Finset.sum_image (f := invTerm) hinj_G
    have h3 : ∑ p ∈ G ×ˢ S_ge5, invTerm (p.1 * p.2) =
        (∑ g ∈ G, invTerm g) * (∑ d' ∈ S_ge5, invTerm d') := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d' hd' => ?_
      have hcop := hcop_G (g, d') (Finset.mem_product.mpr ⟨hg, hd'⟩)
      dsimp [invTerm]; rw [Nat.totient_mul hcop]; push_cast; ring
    dsimp [invTerm] at h1 h2 h3
    linarith
  have hG_val : ∑ g ∈ G, (1 : ℝ) / ((g : ℝ) * (g.totient : ℝ)) = 7 / 4 := by
    have h1 : Nat.totient 1 = 1 := by decide
    have h2 : Nat.totient 2 = 1 := by decide
    have h3 : Nat.totient 3 = 2 := by decide
    have h6 : Nat.totient 6 = 2 := by decide
    simp only [G, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({6} : Finset ℕ)),
      Finset.sum_singleton, h1, h2, h3, h6]
    norm_num
  have hge5 := sum_sqfree_inv_mul_totient_ge5_le N
  rw [hG_val] at hsum_le
  linarith

lemma B_func_le_two (W : ℕ) (X : ℝ) : B_func W X ≤ 2 := by
  unfold B_func
  split_ifs with hX
  · norm_num
  · push Not at hX
    set N := Nat.floor X
    have hN_le : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
    have hF_le : F_func W N ≤ (49 / 25 : ℝ) * (N : ℝ) := by
      unfold F_func
      have hsub : (Finset.Icc 1 N).filter (fun s => Squarefree s ∧ Nat.Coprime s W) ⊆
          (Finset.Icc 1 N).filter Squarefree := fun s hs =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.1⟩
      have h1 : ∑ s ∈ (Finset.Icc 1 N).filter (fun s => Squarefree s ∧ Nat.Coprime s W), 1 / delta s ≤
          ∑ s ∈ (Finset.Icc 1 N).filter Squarefree, 1 / delta s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun s hs _ =>
          div_nonneg zero_le_one (delta_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1).le
      have h2 : ∑ s ∈ (Finset.Icc 1 N).filter Squarefree, 1 / delta s =
          ∑ s ∈ (Finset.Icc 1 N).filter Squarefree,
            ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, if d ∣ s then (1 : ℝ) / (d.totient : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
        have hssq : Squarefree s := (Finset.mem_filter.mp hs).2
        rw [inv_delta_eq_sum_inv_totient hs1 hssq, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hdvd, _⟩
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hs1
          have hdle : d ≤ N := (Nat.le_of_dvd hs1 hdvd).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
          exact ⟨⟨⟨hdpos, hdle⟩, hssq.squarefree_of_dvd hdvd⟩, hdvd⟩
        · rintro ⟨_, hdvd⟩; exact ⟨hdvd, by omega⟩
      have h3 : (∑ s ∈ (Finset.Icc 1 N).filter Squarefree,
            ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, if d ∣ s then (1 : ℝ) / (d.totient : ℝ) else 0) ≤
          (N : ℝ) * ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hdpos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hcard_le : (((Finset.Icc 1 N).filter Squarefree).filter (fun s => d ∣ s)).card ≤ N / d := by
          have hsub_m : ((Finset.Icc 1 N).filter Squarefree).filter (fun s => d ∣ s) ⊆
              (Finset.Icc 1 (N / d)).image (fun k => d * k) := by
            intro s hs
            simp only [Finset.mem_filter, Finset.mem_Icc] at hs
            rcases hs.2 with ⟨k, rfl⟩
            rw [Finset.mem_image]
            refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
            · by_contra hk
              have hk0 : k = 0 := by omega
              rw [hk0, mul_zero] at hs; have h1 := hs.1.1.1; omega
            · exact (Nat.le_div_iff_mul_le hdpos).mpr (by rw [Nat.mul_comm]; exact hs.1.1.2)
          calc (((Finset.Icc 1 N).filter Squarefree).filter (fun s => d ∣ s)).card
            ≤ ((Finset.Icc 1 (N / d)).image (fun k => d * k)).card := Finset.card_le_card hsub_m
            _ ≤ (Finset.Icc 1 (N / d)).card := Finset.card_image_le
            _ = N / d := by simp
        have hcardR : ((((Finset.Icc 1 N).filter Squarefree).filter (fun s => d ∣ s)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
          have h1 : ((((Finset.Icc 1 N).filter Squarefree).filter (fun s => d ∣ s)).card : ℝ) ≤ ((N / d : ℕ) : ℝ) := by
            exact_mod_cast hcard_le
          have h2 : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N d
          have h3 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hdpos)).mpr h2
          exact h1.trans h3
        have hrew : (N : ℝ) / (d : ℝ) * ((1 : ℝ) / (d.totient : ℝ)) = (N : ℝ) * ((1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))) := by ring
        rw [← hrew]
        exact mul_le_mul_of_nonneg_right hcardR (by positivity)
      have h4 := sum_sqfree_inv_mul_totient_all_le N
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have hXpos : 0 < X := by linarith
    calc (1 / X) * F_func W N
      ≤ (1 / X) * ((49 / 25 : ℝ) * (N : ℝ)) := mul_le_mul_of_nonneg_left hF_le (by positivity)
      _ ≤ (1 / X) * ((49 / 25 : ℝ) * X) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 49 / 25 := by field_simp [hXpos.ne']
      _ ≤ 2 := by norm_num

/-! ### Coprime-to-6 harmonic sum <= 1 + (1/3) * log M -/

lemma sum_inv_coprime6_step_5 (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) / ((6 * m - 1 : ℕ) : ℝ) ≤ (1 / 3 : ℝ) * Real.log (((6 * m - 2 : ℕ) : ℝ) / ((6 * m - 5 : ℕ) : ℝ)) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc1 : ((6 * m - 1 : ℕ) : ℝ) = 6 * (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ 6 * m)]; push_cast; ring
  have hc2 : ((6 * m - 2 : ℕ) : ℝ) = 6 * (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ 6 * m)]; push_cast; ring
  have hc5 : ((6 * m - 5 : ℕ) : ℝ) = 6 * (m : ℝ) - 5 := by rw [Nat.cast_sub (by omega : 5 ≤ 6 * m)]; push_cast; ring
  rw [hc1, hc2, hc5]
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith : (0 : ℝ) < 6 * (m : ℝ) - 2) (by linarith : (0 : ℝ) < 6 * (m : ℝ) - 5))
  have h2 : 1 - ((6 * (m : ℝ) - 2) / (6 * (m : ℝ) - 5))⁻¹ = 3 * (1 / (6 * (m : ℝ) - 2)) := by
    field_simp [(by linarith : 6 * (m : ℝ) - 2 ≠ 0), (by linarith : 6 * (m : ℝ) - 5 ≠ 0)]; ring
  have h3 : (1 : ℝ) / (6 * (m : ℝ) - 1) ≤ (1 : ℝ) / (6 * (m : ℝ) - 2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

lemma sum_inv_coprime6_step_1 (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) / ((6 * m + 1 : ℕ) : ℝ) ≤ (1 / 3 : ℝ) * Real.log (((6 * m + 1 : ℕ) : ℝ) / ((6 * m - 2 : ℕ) : ℝ)) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc2 : ((6 * m - 2 : ℕ) : ℝ) = 6 * (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ 6 * m)]; push_cast; ring
  have hc1 : ((6 * m + 1 : ℕ) : ℝ) = 6 * (m : ℝ) + 1 := by push_cast; ring
  rw [hc1, hc2]
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith : (0 : ℝ) < 6 * (m : ℝ) + 1) (by linarith : (0 : ℝ) < 6 * (m : ℝ) - 2))
  have h2 : 1 - ((6 * (m : ℝ) + 1) / (6 * (m : ℝ) - 2))⁻¹ = 3 * (1 / (6 * (m : ℝ) + 1)) := by
    field_simp [(by linarith : 6 * (m : ℝ) + 1 ≠ 0), (by linarith : 6 * (m : ℝ) - 2 ≠ 0)]; ring
  linarith

lemma sum_inv_coprime6_block (m : ℕ) :
    (∑ k ∈ (Finset.Icc 1 (6 * m + 1)).filter (fun k => Nat.Coprime k 6), (1 : ℝ) / (k : ℝ)) ≤
      1 + (1 / 3 : ℝ) * Real.log ((6 * m + 1 : ℕ) : ℝ) := by
  induction m with
  | zero =>
    have h : (Finset.Icc 1 1).filter (fun k => Nat.Coprime k 6) = {1} := by decide
    rw [show 6 * 0 + 1 = 1 by rfl, h]; simp
  | succ m ih =>
    have hsplit : (Finset.Icc 1 (6 * (m + 1) + 1)).filter (fun k => Nat.Coprime k 6) =
        insert (6 * (m + 1) + 1) (insert (6 * (m + 1) - 1) ((Finset.Icc 1 (6 * m + 1)).filter (fun k => Nat.Coprime k 6))) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, hcop⟩
        by_cases hle : k ≤ 6 * m + 1
        · exact Or.inr (Or.inr ⟨⟨hk1, hle⟩, hcop⟩)
        · have hnot2 : k % 2 ≠ 0 := fun h2 => by
            have : 2 ∣ Nat.gcd k 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2) (by decide)
            rw [hcop.gcd_eq_one] at this; omega
          have hnot3 : k % 3 ≠ 0 := fun h3 => by
            have : 3 ∣ Nat.gcd k 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3) (by decide)
            rw [hcop.gcd_eq_one] at this; omega
          omega
      · intro h
        rcases h with rfl | rfl | ⟨⟨hk1, hk2⟩, hcop⟩
        · refine ⟨⟨by omega, by omega⟩, ?_⟩
          have : Nat.gcd (6 * (m + 1) + 1) 6 = Nat.gcd 1 6 := by
            rw [add_comm, mul_comm 6 (m + 1), Nat.gcd_add_mul_right_left]
          exact Nat.coprime_iff_gcd_eq_one.mpr (by rw [this]; decide)
        · refine ⟨⟨by omega, by omega⟩, ?_⟩
          have hrew : 6 * (m + 1) - 1 = 5 + m * 6 := by omega
          have : Nat.gcd (6 * (m + 1) - 1) 6 = Nat.gcd 5 6 := by
            rw [hrew, Nat.gcd_add_mul_right_left]
          exact Nat.coprime_iff_gcd_eq_one.mpr (by rw [this]; decide)
        · exact ⟨⟨hk1, by omega⟩, hcop⟩
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
    have h5 := sum_inv_coprime6_step_5 (m + 1) (by omega)
    have h1 := sum_inv_coprime6_step_1 (m + 1) (by omega)
    have h6m5 : 6 * (m + 1) - 5 = 6 * m + 1 := by omega
    rw [h6m5] at h5
    have hlog_add : Real.log ((6 * (m + 1) + 1 : ℕ) : ℝ) =
        Real.log ((6 * m + 1 : ℕ) : ℝ) +
        Real.log (((6 * (m + 1) - 2 : ℕ) : ℝ) / ((6 * m + 1 : ℕ) : ℝ)) +
        Real.log (((6 * (m + 1) + 1 : ℕ) : ℝ) / ((6 * (m + 1) - 2 : ℕ) : ℝ)) := by
      have hp1 : (0 : ℝ) < ((6 * m + 1 : ℕ) : ℝ) := by positivity
      have hp2 : (0 : ℝ) < ((6 * (m + 1) - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hp3 : (0 : ℝ) < ((6 * (m + 1) + 1 : ℕ) : ℝ) := by positivity
      rw [Real.log_div hp2.ne' hp1.ne', Real.log_div hp3.ne' hp2.ne']
      ring
    linarith

lemma sum_inv_coprime6_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ (Finset.Icc 1 M).filter (fun k => Nat.Coprime k 6), (1 : ℝ) / (k : ℝ) ≤
      1 + (1 / 3 : ℝ) * Real.log (M : ℝ) := by
  let m := M / 6
  have hmod : M % 6 < 6 := Nat.mod_lt M (by decide)
  have hdm : 6 * m + M % 6 = M := Nat.div_add_mod M 6
  by_cases hr : M % 6 = 5 ∨ M % 6 = 0
  · -- M = 6*(q+1) - 1 or 6*(q+1): let M5 = 6*(q+1) - 1 ≤ M, same coprime-to-6 elements!
    let q := (M - 1) / 6
    let M5 := 6 * (q + 1) - 1
    have hM5_le : M5 ≤ M := by dsimp [M5, q]; omega
    have hM5_ge : 5 ≤ M5 := by dsimp [M5, q]; omega
    have hsplit : (Finset.Icc 1 M).filter (fun k => Nat.Coprime k 6) =
        insert M5 ((Finset.Icc 1 (6 * q + 1)).filter (fun k => Nat.Coprime k 6)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, hcop⟩
        by_cases hle : k ≤ 6 * q + 1
        · exact Or.inr ⟨⟨hk1, hle⟩, hcop⟩
        · have hnot2 : k % 2 ≠ 0 := fun h2 => by
            have : 2 ∣ Nat.gcd k 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2) (by decide)
            rw [hcop.gcd_eq_one] at this; omega
          have hnot3 : k % 3 ≠ 0 := fun h3 => by
            have : 3 ∣ Nat.gcd k 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3) (by decide)
            rw [hcop.gcd_eq_one] at this; omega
          left; dsimp [M5, q]; omega
      · intro h
        rcases h with hEq | ⟨⟨hk1, hk2⟩, hcop⟩
        · rw [hEq]; refine ⟨⟨by omega, hM5_le⟩, ?_⟩
          have hrew : M5 = 5 + q * 6 := by dsimp [M5]; omega
          have : Nat.gcd M5 6 = Nat.gcd 5 6 := by rw [hrew, Nat.gcd_add_mul_right_left]
          exact Nat.coprime_iff_gcd_eq_one.mpr (by rw [this]; decide)
        · exact ⟨⟨hk1, by dsimp [q] at hk2; omega⟩, hcop⟩
    rw [hsplit, Finset.sum_insert (by simp [M5]; omega)]
    have hblk := sum_inv_coprime6_block q
    have h5 := sum_inv_coprime6_step_5 (q + 1) (by omega)
    have h6q5 : 6 * (q + 1) - 5 = 6 * q + 1 := by omega
    rw [h6q5] at h5
    have hM5_eq : 6 * (q + 1) - 1 = M5 := rfl
    rw [hM5_eq] at h5
    have hlog_le : Real.log ((6 * (q + 1) - 2 : ℕ) : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by dsimp [M5, q] at hM5_le ⊢; omega : 6 * (q + 1) - 2 ≤ M))
    have hlog_div : Real.log (((6 * (q + 1) - 2 : ℕ) : ℝ) / ((6 * q + 1 : ℕ) : ℝ)) =
        Real.log ((6 * (q + 1) - 2 : ℕ) : ℝ) - Real.log ((6 * q + 1 : ℕ) : ℝ) :=
      Real.log_div (Nat.cast_pos.mpr (by omega)).ne' (by positivity)
    linarith
  · -- M % 6 ∈ {1, 2, 3, 4}: no coprime-to-6 elements in (6*m+1, M]!
    have hm_le : 6 * m + 1 ≤ M := by omega
    have hfilt : (Finset.Icc 1 M).filter (fun k => Nat.Coprime k 6) =
        (Finset.Icc 1 (6 * m + 1)).filter (fun k => Nat.Coprime k 6) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, hcop⟩
        refine ⟨⟨hk1, ?_⟩, hcop⟩
        have hnot2 : k % 2 ≠ 0 := fun h2 => by
          have : 2 ∣ Nat.gcd k 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2) (by decide)
          rw [hcop.gcd_eq_one] at this; omega
        have hnot3 : k % 3 ≠ 0 := fun h3 => by
          have : 3 ∣ Nat.gcd k 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3) (by decide)
          rw [hcop.gcd_eq_one] at this; omega
        have hk6 : k % 6 = 1 ∨ k % 6 = 5 := by omega
        omega
      · rintro ⟨⟨hk1, hk2⟩, hcop⟩; exact ⟨⟨hk1, hk2.trans hm_le⟩, hcop⟩
    rw [hfilt]
    have hblk := sum_inv_coprime6_block m
    have hlog_le : Real.log ((6 * m + 1 : ℕ) : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hm_le)
    linarith

lemma sum_sqfree_inv_totient_ge5_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => Squarefree d ∧ Nat.Coprime d 6), (1 : ℝ) / (d.totient : ℝ) ≤
      (28 / 25 : ℝ) * (1 + (1 / 3 : ℝ) * Real.log (N : ℝ)) := by
  let S := (Finset.Icc 1 N).filter (fun d => Squarefree d ∧ Nat.Coprime d 6)
  have h1 : ∑ d ∈ S, (1 : ℝ) / (d.totient : ℝ) =
      ∑ d ∈ S, ∑ c ∈ S, if c ∣ d then (1 : ℝ) / ((d : ℝ) * (c.totient : ℝ)) else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.1.1
    have hrew : (1 : ℝ) / (d.totient : ℝ) = (1 / (d : ℝ)) * (1 / delta d) := by
      unfold delta; field_simp [hdpos.ne', (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd.1.1)).ne']
    rw [hrew, inv_delta_eq_sum_inv_totient hd.1.1 hd.2.1, Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun c _ => by ring
    ext c
    simp only [S, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hcd, _⟩
      have hcpos : 0 < c := Nat.pos_of_dvd_of_pos hcd hd.1.1
      have hcle : c ≤ N := (Nat.le_of_dvd hd.1.1 hcd).trans hd.1.2
      exact ⟨⟨⟨hcpos, hcle⟩, hd.2.1.squarefree_of_dvd hcd, hd.2.2.coprime_dvd_left hcd⟩, hcd⟩
    · rintro ⟨_, hcd⟩; exact ⟨hcd, by omega⟩
  rw [h1, Finset.sum_comm]
  have h2 : ∑ c ∈ S, ∑ d ∈ S, (if c ∣ d then (1 : ℝ) / ((d : ℝ) * (c.totient : ℝ)) else 0) ≤
      (∑ c ∈ S, (1 : ℝ) / ((c : ℝ) * (c.totient : ℝ))) * (1 + (1 / 3 : ℝ) * Real.log (N : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c hc => ?_
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hc
    rw [← Finset.sum_filter]
    have hsub : S.filter (fun d => c ∣ d) ⊆
        ((Finset.Icc 1 N).filter (fun k => Nat.Coprime k 6)).image (fun k => c * k) := by
      intro d hd
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd
      rcases hd.2 with ⟨k, rfl⟩
      rw [Finset.mem_image]
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
      · by_contra hk
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hd; have h1 := hd.1.1.1; omega
      · exact (Nat.le_mul_of_pos_left k hc.1.1).trans hd.1.1.2
      · exact (Nat.coprime_mul_iff_left.mp hd.1.2.2).2
    calc ∑ d ∈ S.filter (fun d => c ∣ d), (1 : ℝ) / ((d : ℝ) * (c.totient : ℝ))
      ≤ ∑ d ∈ ((Finset.Icc 1 N).filter (fun k => Nat.Coprime k 6)).image (fun k => c * k),
          (1 : ℝ) / ((d : ℝ) * (c.totient : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by positivity
      _ = ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Nat.Coprime k 6),
          (1 : ℝ) / (((c * k : ℕ) : ℝ) * (c.totient : ℝ)) :=
          Finset.sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hc.1.1 h
      _ = ((1 : ℝ) / ((c : ℝ) * (c.totient : ℝ))) *
          ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Nat.Coprime k 6), (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      _ ≤ ((1 : ℝ) / ((c : ℝ) * (c.totient : ℝ))) * (1 + (1 / 3 : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_coprime6_le hN) (by positivity)
  have hlog_nn : 0 ≤ 1 + (1 / 3 : ℝ) * Real.log (N : ℝ) := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_right (sum_sqfree_inv_mul_totient_ge5_le N) hlog_nn)

/-! ### Period-36 Discrepancy and B_func Upper Bound -/


def f23SumNat (t M : ℕ) : ℕ :=
  ∑ r ∈ (Finset.Icc 1 M).filter (fun r => Nat.Coprime r t), f23Num r

lemma f23Num_mod36 (r : ℕ) : f23Num (r + 36) = f23Num r := by
  unfold f23Num
  have h4 : (r + 36) % 4 = r % 4 := by omega
  have h9 : (r + 36) % 9 = r % 9 := by omega
  have h2 : (r + 36) % 2 = r % 2 := by omega
  have h3 : (r + 36) % 3 = r % 3 := by omega
  rw [h4, h9, h2, h3]

lemma f23Num_mul_coprime6 {d m : ℕ} (hd : Nat.Coprime d 6) : f23Num (d * m) = f23Num m := by
  have hd2 : Nat.Coprime d 2 := hd.coprime_dvd_right (by decide)
  have hd3 : Nat.Coprime d 3 := hd.coprime_dvd_right (by decide)
  have hd4 : Nat.Coprime d 4 := by
    have : (4 : ℕ) = 2 * 2 := rfl; rw [this]; exact hd2.mul_right hd2
  have hd9 : Nat.Coprime d 9 := by
    have : (9 : ℕ) = 3 * 3 := rfl; rw [this]; exact hd3.mul_right hd3
  have hiff : ∀ k, Nat.Coprime d k → ((d * m) % k = 0 ↔ m % k = 0) := fun k hdk => by
    rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
    exact hdk.symm.dvd_mul_left
  unfold f23Num
  simp only [hiff 4 hd4, hiff 9 hd9, hiff 2 hd2, hiff 3 hd3]

lemma f23Num_eq_two_div_delta_gcd6 {s : ℕ} (_hs : 0 < s) (hsq : Squarefree s) :
    (f23Num s : ℝ) / 2 = 1 / delta (Nat.gcd s 6) := by
  have hnd4 : s % 4 ≠ 0 := fun h4 => by
    have hd : 2 * 2 ∣ s := by simpa using Nat.dvd_of_mod_eq_zero h4
    exact (by decide : Nat.Prime 2).not_isUnit (hsq 2 hd)
  have hnd9 : s % 9 ≠ 0 := fun h9 => by
    have hd : 3 * 3 ∣ s := by simpa using Nat.dvd_of_mod_eq_zero h9
    exact (by decide : Nat.Prime 3).not_isUnit (hsq 3 hd)
  have hg_le : Nat.gcd s 6 ≤ 6 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right s 6)
  have hg_pos : 0 < Nat.gcd s 6 := Nat.gcd_pos_of_pos_right s (by decide)
  unfold f23Num
  rw [if_neg (by tauto)]
  by_cases h2 : s % 2 = 0 <;> by_cases h3 : s % 3 = 0
  · have hg : Nat.gcd s 6 = 6 := by
      have h6 : 6 ∣ s := by
        have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3)
          (Nat.dvd_of_mod_eq_zero h2) (Nat.dvd_of_mod_eq_zero h3)
        simpa using this
      exact Nat.dvd_antisymm (Nat.gcd_dvd_right s 6) (Nat.dvd_gcd h6 (dvd_refl 6))
    rw [if_pos h2, if_pos h3, hg]; unfold delta
    have : Nat.totient 6 = 2 := by decide
    rw [this]; norm_num
  · have hg : Nat.gcd s 6 = 2 := by
      have hd2 : 2 ∣ Nat.gcd s 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2) (by decide)
      have hnd3 : ¬ 3 ∣ Nat.gcd s 6 := fun h => h3 (Nat.mod_eq_zero_of_dvd (dvd_trans h (Nat.gcd_dvd_left s 6)))
      have hg6 : Nat.gcd s 6 ∣ 6 := Nat.gcd_dvd_right s 6
      interval_cases h : Nat.gcd s 6 <;> simp_all
    rw [if_pos h2, if_neg h3, hg]; unfold delta
    have : Nat.totient 2 = 1 := by decide
    rw [this]; norm_num
  · have hg : Nat.gcd s 6 = 3 := by
      have hd3 : 3 ∣ Nat.gcd s 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3) (by decide)
      have hnd2 : ¬ 2 ∣ Nat.gcd s 6 := fun h => h2 (Nat.mod_eq_zero_of_dvd (dvd_trans h (Nat.gcd_dvd_left s 6)))
      have hg6 : Nat.gcd s 6 ∣ 6 := Nat.gcd_dvd_right s 6
      interval_cases h : Nat.gcd s 6 <;> simp_all
    rw [if_neg h2, if_pos h3, hg]; unfold delta
    have : Nat.totient 3 = 2 := by decide
    rw [this]; norm_num
  · have hg : Nat.gcd s 6 = 1 := by
      have hnd2 : ¬ 2 ∣ Nat.gcd s 6 := fun h => h2 (Nat.mod_eq_zero_of_dvd (dvd_trans h (Nat.gcd_dvd_left s 6)))
      have hnd3 : ¬ 3 ∣ Nat.gcd s 6 := fun h => h3 (Nat.mod_eq_zero_of_dvd (dvd_trans h (Nat.gcd_dvd_left s 6)))
      have hg6 : Nat.gcd s 6 ∣ 6 := Nat.gcd_dvd_right s 6
      interval_cases h : Nat.gcd s 6 <;> simp_all
    rw [if_neg h2, if_neg h3, hg]; unfold delta
    have : Nat.totient 1 = 1 := by decide
    rw [this]; norm_num

lemma f23SumNat_add36 {t : ℕ} (ht : t ∣ 36) (m : ℕ) :
    f23SumNat t (m + 36) = f23SumNat t m + f23SumNat t 36 := by
  unfold f23SumNat
  have hsplit : Finset.Icc 1 (m + 36) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (m + 36) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (m + 36)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
  congr 1
  -- Show ∑_{r ∈ Icc (m+1) (m+36), (r,t)=1} f23Num r = ∑_{r ∈ Icc 1 36, (r,t)=1} f23Num r
  -- Induction on m using f23Num (r + 36) = f23Num r and Coprime (r + 36) t ↔ Coprime r t
  clear hsplit hdisj
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Finset.Icc (m + 1 + 1) (m + 1 + 36) =
        insert (m + 1 + 36) ((Finset.Icc (m + 1) (m + 36)).erase (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_erase]; omega
    have h2 : Finset.Icc (m + 1) (m + 36) =
        insert (m + 1) ((Finset.Icc (m + 1) (m + 36)).erase (m + 1)) :=
      (Finset.insert_erase (Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩)).symm
    have hcop_iff : Nat.Coprime (m + 1 + 36) t ↔ Nat.Coprime (m + 1) t := by
      rcases ht with ⟨k, hk⟩
      have hrew : m + 1 + 36 = (m + 1) + k * t := by linarith
      rw [hrew, Nat.coprime_add_mul_right_left]
    rw [← ih, h1]
    conv_rhs => rw [h2]
    rw [Finset.filter_insert, Finset.filter_insert]
    have hnot1 : m + 1 + 36 ∉ (Finset.Icc (m + 1) (m + 36)).erase (m + 1) := by simp
    have hnot2 : m + 1 ∉ (Finset.Icc (m + 1) (m + 36)).erase (m + 1) := Finset.notMem_erase _ _
    by_cases hc : Nat.Coprime (m + 1) t
    · rw [if_pos (hcop_iff.mpr hc), if_pos hc,
          Finset.sum_insert (fun h => hnot1 (Finset.mem_filter.mp h).1),
          Finset.sum_insert (fun h => hnot2 (Finset.mem_filter.mp h).1),
          f23Num_mod36]
    · rw [if_neg (fun h => hc (hcop_iff.mp h)), if_neg hc]

lemma checkPeriod36One_go_sound (t numT denT boundNum : ℕ) (_hden : 0 < denT) :
    ∀ i acc : ℕ, i ≤ 36 →
      acc = f23SumNat t (36 - i) →
      checkPeriod36One.go t numT denT boundNum i acc = true →
      f23SumNat t 36 * denT = 72 * numT ∧
      (∀ j, 36 - i < j → j ≤ 36 →
        |(3 * (denT : ℝ) * (f23SumNat t (j - 1) : ℝ) - 6 * (numT : ℝ) * (j : ℝ))| ≤ (boundNum : ℝ) * (denT : ℝ) ∧
        |(3 * (denT : ℝ) * (f23SumNat t j : ℝ) - 6 * (numT : ℝ) * (j : ℝ))| ≤ (boundNum : ℝ) * (denT : ℝ)) := by
  intro i
  induction i with
  | zero =>
    intro acc _ hacc hgo
    simp only [checkPeriod36One.go, beq_iff_eq] at hgo
    exact ⟨by simpa [hacc] using hgo, fun j h1 h2 => by omega⟩
  | succ n ih =>
    intro acc hle hacc hgo
    simp only [checkPeriod36One.go] at hgo
    set j := 36 - n
    have hjm1 : j - 1 = 36 - (n + 1) := by omega
    have hstep : f23SumNat t j = f23SumNat t (j - 1) + if Nat.gcd j t = 1 then f23Num j else 0 := by
      unfold f23SumNat
      have hIcc : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : j ∉ Finset.Icc 1 (j - 1) := by simp; omega
      rw [hIcc, Finset.filter_insert]
      by_cases hc : Nat.Coprime j t
      · rw [if_pos hc, if_pos hc.gcd_eq_one, Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1)]; ring
      · rw [if_neg hc, if_neg (fun h => hc (Nat.coprime_iff_gcd_eq_one.mpr h)), add_zero]
    set acc' := if Nat.gcd j t = 1 then acc + f23Num j else acc
    have hacc_j : acc = f23SumNat t (j - 1) := by rw [hacc, hjm1]
    have hacc' : acc' = f23SumNat t j := by
      dsimp [acc']
      rw [hstep, ← hacc_j]
      split_ifs <;> omega
    have hgo' : (if (decide ((if 3 * denT * acc ≥ 6 * numT * j then 3 * denT * acc - 6 * numT * j else 6 * numT * j - 3 * denT * acc) ≤ boundNum * denT) &&
        decide ((if 3 * denT * acc' ≥ 6 * numT * j then 3 * denT * acc' - 6 * numT * j else 6 * numT * j - 3 * denT * acc') ≤ boundNum * denT)) = true
      then checkPeriod36One.go t numT denT boundNum n acc' else false) = true := hgo
    by_cases hcond : (decide ((if 3 * denT * acc ≥ 6 * numT * j then 3 * denT * acc - 6 * numT * j else 6 * numT * j - 3 * denT * acc) ≤ boundNum * denT) &&
        decide ((if 3 * denT * acc' ≥ 6 * numT * j then 3 * denT * acc' - 6 * numT * j else 6 * numT * j - 3 * denT * acc') ≤ boundNum * denT)) = true
    · rw [if_pos hcond] at hgo'
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hcond
      have hrec := ih acc' (by omega) (by rw [hacc']) hgo'
      refine ⟨hrec.1, fun k hk1 hk2 => ?_⟩
      rcases eq_or_lt_of_le (show j ≤ k by omega) with rfl | hlt
      · have habs : ∀ a b c : ℕ, (if a ≥ b then a - b else b - a) ≤ c → |(a : ℝ) - (b : ℝ)| ≤ (c : ℝ) := by
          intro a b c h
          rw [abs_le]
          by_cases hab : a ≥ b
          · rw [if_pos hab] at h
            have hR : (a : ℝ) - (b : ℝ) ≤ (c : ℝ) := by
              have : a ≤ b + c := by omega
              have : (a : ℝ) ≤ (b : ℝ) + (c : ℝ) := by exact_mod_cast this
              linarith
            have hL : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hab
            constructor <;> linarith
          · rw [if_neg hab] at h
            have hR : (b : ℝ) - (a : ℝ) ≤ (c : ℝ) := by
              have : b ≤ a + c := by omega
              have : (b : ℝ) ≤ (a : ℝ) + (c : ℝ) := by exact_mod_cast this
              linarith
            have hL : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : a ≤ b)
            constructor <;> linarith
        have h1 := habs (3 * denT * acc) (6 * numT * j) (boundNum * denT) hcond.1
        have h2 := habs (3 * denT * acc') (6 * numT * j) (boundNum * denT) hcond.2
        rw [hacc_j] at h1
        rw [hacc'] at h2
        push_cast at h1 h2
        exact ⟨h1, h2⟩
      · exact hrec.2 k hlt hk2
    · rw [if_neg hcond] at hgo'; exact absurd hgo' (by decide)

lemma f23_discrepancy_real {t : ℕ} (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 6) {z : ℝ} (hz : 0 ≤ z) :
    |((f23SumNat t (Nat.floor z) : ℝ) / 2) - delta t * z| ≤ Ct23 t := by
  have hp36 := period36_ok
  unfold period36Ok at hp36
  simp only [Bool.and_eq_true] at hp36
  -- Extract (numT, denT, boundNum) for each t ∈ {1, 2, 3, 6}
  have hparams : ∃ numT denT boundNum : ℕ, 0 < denT ∧
      delta t = (numT : ℝ) / (denT : ℝ) ∧
      Ct23 t = (boundNum : ℝ) / 6 ∧
      t ∣ 36 ∧
      checkPeriod36One t numT denT boundNum = true := by
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨1, 1, 15, by decide, ?_, ?_, by decide, hp36.1.1.1⟩
      · unfold delta; norm_num
      · unfold Ct23; norm_num
    · refine ⟨1, 2, 6, by decide, ?_, ?_, by decide, hp36.1.1.2⟩
      · simp [delta, show Nat.totient 2 = 1 by decide]
      · unfold Ct23; norm_num
    · refine ⟨2, 3, 10, by decide, ?_, ?_, by decide, hp36.1.2⟩
      · simp [delta, show Nat.totient 3 = 2 by decide]
      · unfold Ct23; norm_num
    · refine ⟨1, 3, 4, by decide, ?_, ?_, by decide, hp36.2⟩
      · unfold delta; rw [show Nat.totient 6 = 2 by decide]; norm_num
      · unfold Ct23; norm_num
  rcases hparams with ⟨numT, denT, boundNum, hden, hdt, hct, ht36, hchk⟩
  have hgo := checkPeriod36One_go_sound t numT denT boundNum hden 36 0 (le_refl 36) (by simp [f23SumNat]) hchk
  have hper_mul : ∀ q r : ℕ, f23SumNat t (36 * q + r) = q * f23SumNat t 36 + f23SumNat t r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have hrew : 36 * (q + 1) + r = (36 * q + r) + 36 := by ring
      rw [hrew, f23SumNat_add36 ht36, ih]; ring
  set n := Nat.floor z
  set q := n / 36
  set r := n % 36
  have hn_eq : n = 36 * q + r := (Nat.div_add_mod n 36).symm
  have hr_lt : r < 36 := Nat.mod_lt n (by decide)
  have hdenR : (0 : ℝ) < (denT : ℝ) := Nat.cast_pos.mpr hden
  have h36_val : (f23SumNat t 36 : ℝ) / 2 = delta t * 36 := by
    rw [hdt]
    have hnat : (f23SumNat t 36 : ℝ) * (denT : ℝ) = 72 * (numT : ℝ) := by exact_mod_cast hgo.1
    field_simp [hdenR.ne']; linarith
  have hn_val : (f23SumNat t n : ℝ) / 2 = (q : ℝ) * (delta t * 36) + (f23SumNat t r : ℝ) / 2 := by
    rw [hn_eq, hper_mul]; push_cast; rw [← h36_val]; ring
  have hle_z : (n : ℝ) ≤ z := Nat.floor_le hz
  have hz_lt : z < (n : ℝ) + 1 := Nat.lt_floor_add_one z
  have hdt_nn : 0 ≤ delta t := by rw [hdt]; positivity
  -- Upper bound: F(n) - delta*z ≤ F(n) - delta*n = F(r) - delta*r ≤ Ct
  have hupper : (f23SumNat t n : ℝ) / 2 - delta t * z ≤ Ct23 t := by
    have h1 : (f23SumNat t n : ℝ) / 2 - delta t * z ≤ (f23SumNat t r : ℝ) / 2 - delta t * (r : ℝ) := by
      have hnR : (n : ℝ) = 36 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hn_eq
      rw [hn_val]; nlinarith
    rcases eq_or_ne r 0 with hr0 | hrpos
    · have hf0 : f23SumNat t 0 = 0 := by simp [f23SumNat]
      rw [hr0, hf0] at h1
      simp only [Nat.cast_zero, zero_div, mul_zero, sub_zero] at h1
      have hct_nn : 0 ≤ Ct23 t := by rw [hct]; positivity
      linarith
    · have h2 := (hgo.2 r (by omega) (by omega)).2
      rw [abs_le] at h2
      have h3 : (f23SumNat t r : ℝ) / 2 - delta t * (r : ℝ) ≤ Ct23 t := by
        rw [hdt, hct]
        have h4 : 3 * (denT : ℝ) * (f23SumNat t r : ℝ) - 6 * (numT : ℝ) * (r : ℝ) ≤ (boundNum : ℝ) * (denT : ℝ) := h2.2
        have hdiv := div_le_div_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 6 * (denT : ℝ))
        have hrew1 : (3 * (denT : ℝ) * (f23SumNat t r : ℝ) - 6 * (numT : ℝ) * (r : ℝ)) / (6 * (denT : ℝ)) =
            (f23SumNat t r : ℝ) / 2 - (numT : ℝ) / (denT : ℝ) * (r : ℝ) := by
          field_simp [hdenR.ne']; ring
        have hrew2 : ((boundNum : ℝ) * (denT : ℝ)) / (6 * (denT : ℝ)) = (boundNum : ℝ) / 6 := by
          field_simp [hdenR.ne']
        linarith
      linarith
  -- Lower bound: F(n) - delta*z ≥ F(n) - delta*(n+1) = F(r) - delta*(r+1) ≥ -Ct (from diff1 at j = r + 1!)
  have hlower : -Ct23 t ≤ (f23SumNat t n : ℝ) / 2 - delta t * z := by
    have h1 : (f23SumNat t r : ℝ) / 2 - delta t * ((r + 1 : ℕ) : ℝ) ≤ (f23SumNat t n : ℝ) / 2 - delta t * z := by
      have hnR : (n : ℝ) = 36 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hn_eq
      rw [hn_val]; push_cast; nlinarith
    have h2 := (hgo.2 (r + 1) (by omega) (by omega)).1
    simp only [Nat.add_sub_cancel] at h2
    rw [abs_le] at h2
    have h3 : -Ct23 t ≤ (f23SumNat t r : ℝ) / 2 - delta t * ((r + 1 : ℕ) : ℝ) := by
      rw [hdt, hct]
      have h4 : -((boundNum : ℝ) * (denT : ℝ)) ≤
          3 * (denT : ℝ) * (f23SumNat t r : ℝ) - 6 * (numT : ℝ) * ((r + 1 : ℕ) : ℝ) := h2.1
      have hdiv := div_le_div_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 6 * (denT : ℝ))
      have hrew1 : (3 * (denT : ℝ) * (f23SumNat t r : ℝ) - 6 * (numT : ℝ) * ((r + 1 : ℕ) : ℝ)) / (6 * (denT : ℝ)) =
          (f23SumNat t r : ℝ) / 2 - (numT : ℝ) / (denT : ℝ) * ((r + 1 : ℕ) : ℝ) := by
        field_simp [hdenR.ne']; ring
      have hrew2 : -((boundNum : ℝ) * (denT : ℝ)) / (6 * (denT : ℝ)) = -((boundNum : ℝ) / 6) := by
        field_simp [hdenR.ne']
      linarith
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

lemma sum_moebius_divisors_eq {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.moebius_mul_coe_zeta
  have hv := congrArg (fun f => f n) h
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero] at hv
  rw [Nat.sum_divisorsAntidiagonal (f := fun d e => (ArithmeticFunction.moebius d : ℤ) * (if e = 0 then 0 else 1))] at hv
  have hsimp : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * (if n / d = 0 then 0 else 1) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdle : d ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hq : n / d ≠ 0 := (Nat.div_pos hdle hdpos).ne'
    simp [hq]
  rw [hsimp] at hv
  exact hv

lemma delta_eq_rad_delta {W : ℕ} (hW : 0 < W) : delta W = delta (rad W) := by
  have h1 : delta W = ∏ q ∈ W.primeFactors, ((q - 1 : ℕ) : ℝ) / (q : ℝ) := by
    unfold delta
    have hW_eq : W = ∏ q ∈ W.primeFactors, q ^ (W.factorization q) := by
      have h := Nat.prod_factorization_pow_eq_self hW.ne'
      rw [Finsupp.prod] at h
      simpa [Nat.support_factorization] using h.symm
    have htot_eq : W.totient = ∏ q ∈ W.primeFactors, (q ^ (W.factorization q - 1) * (q - 1)) := by
      have h := Nat.totient_eq_prod_factorization hW.ne'
      rw [Finsupp.prod] at h
      simpa [Nat.support_factorization] using h
    have hWR : (W : ℝ) = ∏ q ∈ W.primeFactors, (q : ℝ) ^ (W.factorization q) := by
      conv_lhs => rw [hW_eq]; simp
    have htotR : (W.totient : ℝ) = ∏ q ∈ W.primeFactors, ((q : ℝ) ^ (W.factorization q - 1) * ((q - 1 : ℕ) : ℝ)) := by
      rw [htot_eq]; simp
    rw [hWR, htotR, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hpos : 1 ≤ W.factorization q :=
      (hqp.dvd_iff_one_le_factorization hW.ne').mp (Nat.dvd_of_mem_primeFactors hq)
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqp.pos
    have hpow : (q : ℝ) ^ (W.factorization q) = (q : ℝ) ^ (W.factorization q - 1) * (q : ℝ) := by
      conv_lhs => rw [show W.factorization q = (W.factorization q - 1) + 1 by omega, pow_succ]
    rw [hpow]
    have hpow_ne : (q : ℝ) ^ (W.factorization q - 1) ≠ 0 := pow_ne_zero _ hqR.ne'
    field_simp [hqR.ne', hpow_ne]
  have h2 : delta (rad W) = ∏ q ∈ W.primeFactors, ((q - 1 : ℕ) : ℝ) / (q : ℝ) := by
    unfold delta
    have htot : (rad W).totient = ∏ q ∈ W.primeFactors, (q - 1) :=
      totient_prod_primes fun q hq => Nat.prime_of_mem_primeFactors hq
    have hrR : (rad W : ℝ) = ∏ q ∈ W.primeFactors, (q : ℝ) := by unfold rad; simp
    have htotR : ((rad W).totient : ℝ) = ∏ q ∈ W.primeFactors, ((q - 1 : ℕ) : ℝ) := by rw [htot]; simp
    rw [hrR, htotR, ← Finset.prod_div_distrib]
  rw [h1, h2]

lemma delta_eq_moebius_sum_sqfree {M : ℕ} (hM : 0 < M) (hsq : Squarefree M) :
    delta M = ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) := by
  have hrad := (rad_eq_self_of_squarefree hM hsq).symm
  have htot : M.totient = ∏ q ∈ M.primeFactors, (q - 1) := by
    conv_lhs => rw [hrad]
    exact totient_prod_primes fun q hq => Nat.prime_of_mem_primeFactors hq
  have hlhs : delta M = ∏ q ∈ M.primeFactors, (1 + (-(1 : ℝ) / (q : ℝ))) := by
    unfold delta
    have h1 : (M : ℝ) = ∏ q ∈ M.primeFactors, (q : ℝ) := by conv_lhs => rw [hrad]; unfold rad; simp
    have h2 : (M.totient : ℝ) = ∏ q ∈ M.primeFactors, ((q - 1 : ℕ) : ℝ) := by rw [htot]; simp
    rw [h1, h2, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqp.pos
    have hqm1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by have := hqp.two_le; omega : 1 ≤ q)]; simp
    rw [hqm1]; field_simp [hqR.ne']; ring
  rw [hlhs, Finset.prod_one_add]
  symm
  refine Finset.sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_powerset]
    intro q hq
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq, dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_divisors hd), hM.ne'⟩
  · intro d1 hd1 d2 hd2 heq
    have h1 := rad_eq_self_of_squarefree (Nat.pos_of_mem_divisors hd1) (hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd1))
    have h2 := rad_eq_self_of_squarefree (Nat.pos_of_mem_divisors hd2) (hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd2))
    rw [← h1, ← h2]; unfold rad; rw [heq]
  · intro T hT
    rw [Finset.mem_powerset] at hT
    refine ⟨∏ q ∈ T, q, ?_, ?_⟩
    · rw [Nat.mem_divisors]
      refine ⟨?_, hM.ne'⟩
      have hdv : ∏ q ∈ T, q ∣ rad M := Finset.prod_dvd_prod_of_subset T M.primeFactors id hT
      rwa [rad_eq_self_of_squarefree hM hsq] at hdv
    · ext q
      simp only [Nat.mem_primeFactors]
      have hpos : 0 < ∏ r ∈ T, r := Finset.prod_pos fun r hr => (Nat.prime_of_mem_primeFactors (hT hr)).pos
      constructor
      · rintro ⟨hq, hdvd, _⟩
        obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd
        have heq := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (hT hr))).mp hqr
        rwa [heq]
      · intro hqT
        exact ⟨Nat.prime_of_mem_primeFactors (hT hqT), Finset.dvd_prod_of_mem id hqT, hpos.ne'⟩
  · intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdsq : Squarefree d := hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    have hcard_prod : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
        ArithmeticFunction.cardFactors (∏ q ∈ S, q) = S.card := by
      intro S
      induction S using Finset.induction with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hpr
        have hap : a.Prime := hpr a (Finset.mem_insert_self a s)
        have hspr : ∀ q ∈ s, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
        have hspos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hspr q hq).pos
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
            ArithmeticFunction.cardFactors_mul hap.ne_zero hspos.ne',
            ArithmeticFunction.cardFactors_apply_prime hap, ih hspr, add_comm]
    have hcard : ArithmeticFunction.cardFactors d = d.primeFactors.card := by
      conv_lhs => rw [← rad_eq_self_of_squarefree hdpos hdsq]
      exact hcard_prod d.primeFactors fun q hq => Nat.prime_of_mem_primeFactors hq
    rw [ArithmeticFunction.moebius_apply_of_squarefree hdsq, hcard]
    have hdR : (d : ℝ) = ∏ q ∈ d.primeFactors, (q : ℝ) := by
      conv_lhs => rw [← rad_eq_self_of_squarefree hdpos hdsq]; unfold rad; simp
    rw [hdR]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
    have h1 : ((-1 : ℝ) ^ d.primeFactors.card) / (∏ q ∈ d.primeFactors, (q : ℝ)) =
        ∏ q ∈ d.primeFactors, (-(1 : ℝ) / (q : ℝ)) := by
      rw [← Finset.prod_const, ← Finset.prod_div_distrib]
    exact h1

lemma B_func_period36_bound {W : ℕ} (hW : 0 < W) {X : ℝ} (hX : 1 ≤ X) :
    let t := Nat.gcd W 6
    let ell := (W.primeFactors.filter (fun q => 5 ≤ q)).card
    B_func W X ≤ (28 / 25 : ℝ) * delta W +
      (Ct23 t * (28 / 25 : ℝ) * ((2 ^ ell : ℕ) : ℝ)) * (1 + (1 / 3 : ℝ) * Real.log X) / X := by
  intro t ell
  have hXpos : 0 < X := by linarith
  set N := Nat.floor X
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hX)
  have hN_le : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
  have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 6 := by
    have ht6 : t ∣ 6 := Nat.gcd_dvd_right W 6
    have htpos : 0 < t := Nat.gcd_pos_of_pos_right W (by decide)
    have htle : t ≤ 6 := Nat.le_of_dvd (by decide) ht6
    interval_cases t <;> simp_all
  let S5 := W.primeFactors.filter (fun q => 5 ≤ q)
  let W5 := ∏ q ∈ S5, q
  have hW5_pos : 0 < W5 := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
  have hW5_sq : Squarefree W5 := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro r hr hr2
    have hrmem : r ∈ S5 := by
      by_contra hnot
      have hcop : Nat.Coprime r W5 := Nat.Coprime.prod_right fun u hu =>
        (hr.coprime_iff_not_dvd).mpr fun hd =>
          hnot ((Nat.prime_dvd_prime_iff_eq hr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hu).1)).mp hd ▸ hu)
      have h1 : r ∣ Nat.gcd r W5 := Nat.dvd_gcd (dvd_refl r) (dvd_trans (dvd_mul_right r r) hr2)
      rw [hcop.gcd_eq_one] at h1; exact hr.not_dvd_one h1
    have hsplit : W5 = r * ∏ u ∈ S5.erase r, u := (Finset.mul_prod_erase S5 id hrmem).symm
    rw [hsplit] at hr2
    have hdvd : r ∣ ∏ u ∈ S5.erase r, u := (mul_dvd_mul_iff_left hr.ne_zero).mp hr2
    obtain ⟨u, hu, hru⟩ := (Prime.dvd_finsetProd_iff hr.prime id).mp hdvd
    rw [Finset.mem_erase] at hu
    exact hu.1 ((Nat.prime_dvd_prime_iff_eq hr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hu.2).1)).mp hru).symm
  have hW5_pf : W5.primeFactors = S5 := by
    ext q; simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq, hdvd, _⟩
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd
      have heq := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)).mp hqr
      rwa [heq]
    · intro hqS
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1, Finset.dvd_prod_of_mem id hqS, hW5_pos.ne'⟩
  have hW5_cop6 : Nat.Coprime W5 6 := by
    refine Nat.Coprime.prod_left fun q hq => ?_
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hq5 : 5 ≤ q := (Finset.mem_filter.mp hq).2
    rw [hqp.coprime_iff_not_dvd]
    intro hd
    have hqle : q ≤ 6 := Nat.le_of_dvd (by decide) hd
    interval_cases q
    · exact absurd hd (by decide)
    · exact absurd hqp (by decide)
  have hW5_div_card : W5.divisors.card = 2 ^ ell := by
    have hbij : W5.divisors.card = S5.powerset.card := by
      refine Finset.card_bij (fun d _ => d.primeFactors) ?_ ?_ ?_
      · intro d hd; rw [Finset.mem_powerset, ← hW5_pf]
        intro q hq; exact Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hq, dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_divisors hd), hW5_pos.ne'⟩
      · intro d1 hd1 d2 hd2 heq
        rw [← rad_eq_self_of_squarefree (Nat.pos_of_mem_divisors hd1) (hW5_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd1)),
            ← rad_eq_self_of_squarefree (Nat.pos_of_mem_divisors hd2) (hW5_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd2))]
        unfold rad; rw [heq]
      · intro T hT
        rw [Finset.mem_powerset] at hT
        refine ⟨∏ q ∈ T, q, Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_subset T S5 id hT, hW5_pos.ne'⟩, ?_⟩
        ext q; simp only [Nat.mem_primeFactors]
        have hpos : 0 < ∏ r ∈ T, r := Finset.prod_pos fun r hr => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hT hr)).1).pos
        constructor
        · rintro ⟨hq, hdvd, _⟩
          obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd
          have heq := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hT hr)).1)).mp hqr
          rwa [heq]
        · intro hqT
          exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hT hqT)).1, Finset.dvd_prod_of_mem id hqT, hpos.ne'⟩
    rw [hbij, Finset.card_powerset]
  have hdelta_W : delta W = delta t * delta W5 := by
    have ht_cop : Nat.Coprime t W5 := (hW5_cop6.coprime_dvd_right (Nat.gcd_dvd_right W 6)).symm
    have hrad_eq : rad W = t * W5 := by
      have hsq6 : Squarefree 6 := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro r hr hr2
        have hle : r * r ≤ 6 := Nat.le_of_dvd (by decide) hr2
        have h2 := hr.two_le
        have : r ≤ 2 := by nlinarith
        interval_cases r; exact absurd hr2 (by decide)
      have htsq : Squarefree t := hsq6.squarefree_of_dvd (Nat.gcd_dvd_right W 6)
      have htpos : 0 < t := Nat.gcd_pos_of_pos_right W (by decide)
      apply Nat.eq_of_factorization_eq (rad_pos W).ne' (Nat.mul_pos htpos hW5_pos).ne'
      intro q
      -- Compare prime divisors of rad W and t * W5 (both squarefree!)
      have hsq_tw : Squarefree (t * W5) := (Nat.squarefree_mul ht_cop).mpr ⟨htsq, hW5_sq⟩
      have hpf_eq : (rad W).primeFactors = (t * W5).primeFactors := by
        ext r
        simp only [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hrp, hrdvd, _⟩
          have hrW : r ∣ W := dvd_trans hrdvd (rad_dvd W)
          refine ⟨hrp, ?_, (Nat.mul_pos htpos hW5_pos).ne'⟩
          by_cases h5 : 5 ≤ r
          · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hrp, hrW, hW.ne'⟩, h5⟩)) t
          · have h2 := hrp.two_le
            have hr6 : r ∣ 6 := by
              interval_cases r
              · decide
              · decide
              · exact absurd hrp (by decide)
            exact dvd_mul_of_dvd_left (Nat.dvd_gcd hrW hr6) W5
        · rintro ⟨hrp, hrdvd, _⟩
          refine ⟨hrp, ?_, (rad_pos W).ne'⟩
          have hrW : r ∣ W := by
            rcases hrp.dvd_mul.mp hrdvd with hrt | hrw
            · exact dvd_trans hrt (Nat.gcd_dvd_left W 6)
            · obtain ⟨u, hu, hru⟩ := (Prime.dvd_finsetProd_iff hrp.prime id).mp hrw
              have heq := (Nat.prime_dvd_prime_iff_eq hrp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hu).1)).mp hru
              exact heq ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hu).1
          exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hrp, hrW, hW.ne'⟩)
      have h1 : rad W = rad (t * W5) := by
        have hpfW : W.primeFactors = (t * W5).primeFactors := by
          have : (rad W).primeFactors = W.primeFactors := by
            ext r; simp only [Nat.mem_primeFactors, rad]
            constructor
            · rintro ⟨hrp, hdvd, _⟩
              obtain ⟨u, hu, hru⟩ := (Prime.dvd_finsetProd_iff hrp.prime id).mp hdvd
              have heq := (Nat.prime_dvd_prime_iff_eq hrp (Nat.prime_of_mem_primeFactors hu)).mp hru
              subst heq; exact Nat.mem_primeFactors.mp hu
            · rintro ⟨hrp, hdvd, hW0⟩
              exact ⟨hrp, Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hrp, hdvd, hW0⟩), (rad_pos W).ne'⟩
          rw [← this, hpf_eq]
        unfold rad; rw [hpfW]
      rw [rad_eq_self_of_squarefree (Nat.mul_pos htpos hW5_pos) hsq_tw] at h1
      rw [h1]
    rw [delta_eq_rad_delta hW, hrad_eq, delta_mul ht_cop]
  -- Coprime m W ↔ Coprime m t ∧ Coprime m W5
  have hcop_iff : ∀ m : ℕ, Nat.Coprime m W ↔ Nat.Coprime m t ∧ Nat.Coprime m W5 := by
    intro m
    have hW_pf : ∀ q : ℕ, q.Prime → (q ∣ W ↔ q ∣ t ∨ q ∣ W5) := fun q hqp => by
      constructor
      · intro hqW
        by_cases h5 : 5 ≤ q
        · right; exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqW, hW.ne'⟩, h5⟩)
        · left
          have h2 := hqp.two_le
          have hq6 : q ∣ 6 := by
            interval_cases q
            · decide
            · decide
            · exact absurd hqp (by decide)
          exact Nat.dvd_gcd hqW hq6
      · rintro (hqt | hqw)
        · exact dvd_trans hqt (Nat.gcd_dvd_left W 6)
        · obtain ⟨u, hu, hqu⟩ := (Prime.dvd_finsetProd_iff hqp.prime id).mp hqw
          have heq := (Nat.prime_dvd_prime_iff_eq hqp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hu).1)).mp hqu
          exact heq ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hu).1
    constructor
    · intro hm
      refine ⟨hm.coprime_dvd_right (Nat.gcd_dvd_left W 6), ?_⟩
      refine Nat.Coprime.prod_right fun q hq => hm.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
    · rintro ⟨hmt, hmw⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne
      have hqm : q ∣ m := dvd_trans hqd (Nat.gcd_dvd_left m W)
      have hqW : q ∣ W := dvd_trans hqd (Nat.gcd_dvd_right m W)
      rcases (hW_pf q hqp).mp hqW with hqt | hqw
      · have : q ∣ Nat.gcd m t := Nat.dvd_gcd hqm hqt
        rw [hmt.gcd_eq_one] at this; exact hqp.not_dvd_one this
      · have : q ∣ Nat.gcd m W5 := Nat.dvd_gcd hqm hqw
        rw [hmw.gcd_eq_one] at this; exact hqp.not_dvd_one this
  -- Inner sum bound: for any real Y ≥ 0, ∑_{m ≤ ⌊Y⌋, (m, W)=1} f23Num m / 2 ≤ delta W * Y + 2^ell * Ct23 t
  have hinner : ∀ Y : ℝ, 0 ≤ Y →
      ∑ m ∈ (Finset.Icc 1 (Nat.floor Y)).filter (fun m => Nat.Coprime m W), (f23Num m : ℝ) / 2 ≤
        delta W * Y + ((2 ^ ell : ℕ) : ℝ) * Ct23 t := by
    intro Y hY
    set M := Nat.floor Y
    have hmob_ind : ∀ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m t),
        (if Nat.Coprime m W5 then (1 : ℝ) else 0) =
          ∑ e ∈ W5.divisors, if e ∣ m then (ArithmeticFunction.moebius e : ℝ) else 0 := by
      intro m _
      have hgpos : 0 < Nat.gcd m W5 := Nat.gcd_pos_of_pos_right m hW5_pos
      have hmob := sum_moebius_divisors_eq hgpos
      have hfilt : W5.divisors.filter (fun e => e ∣ m) = (Nat.gcd m W5).divisors := by
        ext e; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        exact ⟨fun ⟨⟨heW, _⟩, hem⟩ => ⟨⟨hem, heW⟩, hgpos.ne'⟩, fun ⟨⟨hem, heW⟩, _⟩ => ⟨⟨heW, hW5_pos.ne'⟩, hem⟩⟩
      have hmobR : ∑ e ∈ (Nat.gcd m W5).divisors, (ArithmeticFunction.moebius e : ℝ) = if Nat.gcd m W5 = 1 then 1 else 0 := by
        have h := congrArg (Int.cast (R := ℝ)) hmob
        simp only [Int.cast_sum] at h
        by_cases h1 : Nat.gcd m W5 = 1
        · simp only [h1, ↓reduceIte, Int.cast_one] at h ⊢; exact h
        · simp only [h1, ↓reduceIte, Int.cast_zero] at h ⊢; exact h
      rw [← Finset.sum_filter, hfilt, hmobR]
    have hswap : ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m W), (f23Num m : ℝ) / 2 =
        ∑ e ∈ W5.divisors, (ArithmeticFunction.moebius e : ℝ) * ((f23SumNat t (M / e) : ℝ) / 2) := by
      have hfilt_eq : (Finset.Icc 1 M).filter (fun m => Nat.Coprime m W) =
          ((Finset.Icc 1 M).filter (fun m => Nat.Coprime m t)).filter (fun m => Nat.Coprime m W5) := by
        ext m; simp only [Finset.mem_filter, hcop_iff]; tauto
      rw [hfilt_eq, Finset.sum_filter]
      calc ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m t),
            (if Nat.Coprime m W5 then (f23Num m : ℝ) / 2 else 0)
        = ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m t),
            ((f23Num m : ℝ) / 2) * ∑ e ∈ W5.divisors, if e ∣ m then (ArithmeticFunction.moebius e : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [← hmob_ind m hm]; split_ifs <;> ring
        _ = ∑ e ∈ W5.divisors, ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m t),
            if e ∣ m then (ArithmeticFunction.moebius e : ℝ) * ((f23Num m : ℝ) / 2) else 0 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
        _ = ∑ e ∈ W5.divisors, (ArithmeticFunction.moebius e : ℝ) * ((f23SumNat t (M / e) : ℝ) / 2) := by
            refine Finset.sum_congr rfl fun e he => ?_
            rw [← Finset.sum_filter]
            have hepos : 0 < e := Nat.pos_of_mem_divisors he
            have hecop6 : Nat.Coprime e 6 := hW5_cop6.coprime_dvd_left (Nat.dvd_of_mem_divisors he)
            have hecopt : Nat.Coprime e t := hecop6.coprime_dvd_right (Nat.gcd_dvd_right W 6)
            have himg : ((Finset.Icc 1 M).filter (fun m => Nat.Coprime m t)).filter (fun m => e ∣ m) =
                ((Finset.Icc 1 (M / e)).filter (fun r => Nat.Coprime r t)).image (fun r => e * r) := by
              ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
              constructor
              · rintro ⟨⟨⟨hm1, hmM⟩, hmt⟩, ⟨r, rfl⟩⟩
                refine ⟨r, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
                · by_contra hr
                  have hr0 : r = 0 := by omega
                  rw [hr0, mul_zero] at hm1; omega
                · exact (Nat.le_div_iff_mul_le hepos).mpr (by rw [Nat.mul_comm]; exact hmM)
                · exact (Nat.coprime_mul_iff_left.mp hmt).2
              · rintro ⟨r, ⟨⟨hr1, hrM⟩, hrt⟩, rfl⟩
                refine ⟨⟨⟨Nat.mul_pos hepos hr1, ?_⟩, hecopt.mul_left hrt⟩, dvd_mul_right e r⟩
                rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hepos).mp hrM
            rw [himg, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hepos h)]
            unfold f23SumNat
            rw [Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [f23Num_mul_coprime6 hecop6]
    rw [hswap]
    have hfloor_div : ∀ (Z : ℝ) (e : ℕ), 0 ≤ Z → 0 < e → Nat.floor Z / e = Nat.floor (Z / (e : ℝ)) := by
      intro Z e hZ he
      have heR : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
      symm
      rw [Nat.floor_eq_iff (div_nonneg hZ heR.le)]
      constructor
      · rw [le_div_iff₀ heR]
        exact (by exact_mod_cast Nat.div_mul_le_self (Nat.floor Z) e : ((Nat.floor Z / e : ℕ) : ℝ) * (e : ℝ) ≤ (Nat.floor Z : ℝ)).trans (Nat.floor_le hZ)
      · rw [div_lt_iff₀ heR]
        have h1 : Nat.floor Z + 1 ≤ (Nat.floor Z / e + 1) * e := by
          have hdm := Nat.div_add_mod (Nat.floor Z) e
          have hlt := Nat.mod_lt (Nat.floor Z) he
          nlinarith
        have h2 : (Nat.floor Z : ℝ) + 1 ≤ ((Nat.floor Z / e : ℕ) + 1 : ℝ) * (e : ℝ) := by exact_mod_cast h1
        linarith [Nat.lt_floor_add_one Z]
    -- Replace M / e with Nat.floor (Y / e) and apply f23_discrepancy_real!
    have hfloor_eq : ∀ e ∈ W5.divisors, M / e = Nat.floor (Y / (e : ℝ)) := fun e he =>
      hfloor_div Y e hY (Nat.pos_of_mem_divisors he)
    have hterm_le : ∀ e ∈ W5.divisors,
        (ArithmeticFunction.moebius e : ℝ) * ((f23SumNat t (M / e) : ℝ) / 2) ≤
          ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) * (delta t * Y) + Ct23 t := by
      intro e he
      have hepos : 0 < e := Nat.pos_of_mem_divisors he
      rw [hfloor_eq e he]
      have hdisc := f23_discrepancy_real ht_cases (div_nonneg hY (Nat.cast_nonneg e))
      have hdsq : Squarefree e := hW5_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)
      have hmob_abs : |(ArithmeticFunction.moebius e : ℝ)| = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hdsq]
        simp [abs_pow]
      have hmul_abs : |(ArithmeticFunction.moebius e : ℝ) *
            (((f23SumNat t (Nat.floor (Y / (e : ℝ))) : ℝ) / 2) - delta t * (Y / (e : ℝ)))| ≤ Ct23 t := by
        rw [abs_mul, hmob_abs, one_mul]; exact hdisc
      have hupper := (abs_le.mp hmul_abs).2
      have hrew : (ArithmeticFunction.moebius e : ℝ) * (delta t * (Y / (e : ℝ))) =
          ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) * (delta t * Y) := by ring
      linarith
    calc ∑ e ∈ W5.divisors, (ArithmeticFunction.moebius e : ℝ) * ((f23SumNat t (M / e) : ℝ) / 2)
      ≤ ∑ e ∈ W5.divisors, (((ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) * (delta t * Y) + Ct23 t) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ e ∈ W5.divisors, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ)) * (delta t * Y) +
          (W5.divisors.card : ℝ) * Ct23 t := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      _ = delta W * Y + ((2 ^ ell : ℕ) : ℝ) * Ct23 t := by
          rw [← delta_eq_moebius_sum_sqfree hW5_pos hW5_sq, hW5_div_card, hdelta_W]; ring
  -- Now bound F_func W N by splitting each s = s23 * s5 and summing over d ∣ s5
  have hF_le : F_func W N ≤ (28 / 25 : ℝ) * delta W * X +
      Ct23 t * (28 / 25 : ℝ) * ((2 ^ ell : ℕ) : ℝ) * (1 + (1 / 3 : ℝ) * Real.log X) := by
    let D5 := (Finset.Icc 1 N).filter (fun d => Squarefree d ∧ Nat.Coprime d 6)
    have hF_rew : F_func W N =
        ∑ s ∈ (Finset.Icc 1 N).filter (fun s => Squarefree s ∧ Nat.Coprime s W),
          ∑ d ∈ D5, if d ∣ s then ((f23Num s : ℝ) / 2) * ((1 : ℝ) / (d.totient : ℝ)) else 0 := by
      unfold F_func
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hs
      let g := Nat.gcd s 6
      let s5 := s / g
      have hmul : g * s5 = s := Nat.mul_div_cancel' (Nat.gcd_dvd_left s 6)
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_right s (by decide)
      have hs5pos : 0 < s5 := by
        have hs1 := hs.1.1
        by_contra h
        have hs50 : s5 = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h)
        rw [hs50, mul_zero] at hmul; omega
      have hs5sq : Squarefree s5 := hs.2.1.squarefree_of_dvd ⟨g, by rw [mul_comm, hmul]⟩
      have hs5cop6 : Nat.Coprime s5 6 := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hne
        have hr_s5 : r ∣ s5 := dvd_trans hrd (Nat.gcd_dvd_left s5 6)
        have hr_6 : r ∣ 6 := dvd_trans hrd (Nat.gcd_dvd_right s5 6)
        have hr_g : r ∣ g := Nat.dvd_gcd (by rw [← hmul]; exact dvd_mul_of_dvd_right hr_s5 g) hr_6
        exact hrp.not_isUnit (hs.2.1 r (by rw [← hmul]; exact mul_dvd_mul hr_g hr_s5))
      have hcop_gs5 : Nat.Coprime g s5 := (hs5cop6.coprime_dvd_right (Nat.gcd_dvd_right s 6)).symm
      have hdelta_split : 1 / delta s = ((f23Num s : ℝ) / 2) * (1 / delta s5) := by
        conv_lhs => rw [← hmul, delta_mul hcop_gs5]
        rw [← one_div_mul_one_div_rev, mul_comm, ← f23Num_eq_two_div_delta_gcd6 hs.1.1 hs.2.1]
      rw [hdelta_split, inv_delta_eq_sum_inv_totient hs5pos hs5sq, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [D5, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hds5, _⟩
        have hds : d ∣ s := by rw [← hmul]; exact dvd_mul_of_dvd_right hds5 g
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hds hs.1.1, (Nat.le_of_dvd hs.1.1 hds).trans hs.1.2⟩,
          hs5sq.squarefree_of_dvd hds5, hs5cop6.coprime_dvd_left hds5⟩, hds⟩
      · rintro ⟨⟨_, _, hdcop6⟩, hds⟩
        have hcop_dg : Nat.Coprime d g := hdcop6.coprime_dvd_right (Nat.gcd_dvd_right s 6)
        have hds5 : d ∣ s5 := hcop_dg.dvd_of_dvd_mul_left (hmul.symm ▸ hds)
        exact ⟨hds5, hs5pos.ne'⟩
    rw [hF_rew, Finset.sum_comm]
    have hstep1 : ∑ d ∈ D5, ∑ s ∈ (Finset.Icc 1 N).filter (fun s => Squarefree s ∧ Nat.Coprime s W),
          (if d ∣ s then ((f23Num s : ℝ) / 2) * ((1 : ℝ) / (d.totient : ℝ)) else 0) ≤
        ∑ d ∈ D5, ((1 : ℝ) / (d.totient : ℝ)) *
          (delta W * (X / (d : ℝ)) + ((2 ^ ell : ℕ) : ℝ) * Ct23 t) := by
      refine Finset.sum_le_sum fun d hd => ?_
      simp only [D5, Finset.mem_filter, Finset.mem_Icc] at hd
      rw [← Finset.sum_filter]
      have hdpos : 0 < d := hd.1.1
      have hsub : ((Finset.Icc 1 N).filter (fun s => Squarefree s ∧ Nat.Coprime s W)).filter (fun s => d ∣ s) ⊆
          ((Finset.Icc 1 (Nat.floor (X / (d : ℝ)))).filter (fun m => Nat.Coprime m W)).image (fun m => d * m) := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_Icc] at hs
        rcases hs.2 with ⟨m, rfl⟩
        rw [Finset.mem_image]
        refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
        · by_contra hm
          have hm0 : m = 0 := by omega
          rw [hm0, mul_zero] at hs; have hs1 := hs.1.1.1; omega
        · have hfl : N / d = Nat.floor (X / (d : ℝ)) := by
            have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
            symm
            rw [Nat.floor_eq_iff (div_nonneg hXpos.le hdR.le)]
            constructor
            · rw [le_div_iff₀ hdR]
              exact (by exact_mod_cast Nat.div_mul_le_self N d : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ)).trans hN_le
            · rw [div_lt_iff₀ hdR]
              have h1 : N + 1 ≤ (N / d + 1) * d := by
                have hdm := Nat.div_add_mod N d
                have hlt := Nat.mod_lt N hdpos
                nlinarith
              have h2 : (N : ℝ) + 1 ≤ ((N / d : ℕ) + 1 : ℝ) * (d : ℝ) := by exact_mod_cast h1
              linarith [Nat.lt_floor_add_one X]
          rw [← hfl]
          exact (Nat.le_div_iff_mul_le hdpos).mpr (by rw [Nat.mul_comm]; exact hs.1.1.2)
        · exact (Nat.coprime_mul_iff_left.mp hs.1.2.2).2
      calc ∑ s ∈ ((Finset.Icc 1 N).filter (fun s => Squarefree s ∧ Nat.Coprime s W)).filter (fun s => d ∣ s),
            ((f23Num s : ℝ) / 2) * ((1 : ℝ) / (d.totient : ℝ))
        ≤ ∑ s ∈ ((Finset.Icc 1 (Nat.floor (X / (d : ℝ)))).filter (fun m => Nat.Coprime m W)).image (fun m => d * m),
            ((f23Num s : ℝ) / 2) * ((1 : ℝ) / (d.totient : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => by positivity
        _ = ∑ m ∈ (Finset.Icc 1 (Nat.floor (X / (d : ℝ)))).filter (fun m => Nat.Coprime m W),
            ((f23Num (d * m) : ℝ) / 2) * ((1 : ℝ) / (d.totient : ℝ)) :=
            Finset.sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hdpos h
        _ = ((1 : ℝ) / (d.totient : ℝ)) *
            ∑ m ∈ (Finset.Icc 1 (Nat.floor (X / (d : ℝ)))).filter (fun m => Nat.Coprime m W), (f23Num m : ℝ) / 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by rw [f23Num_mul_coprime6 hd.2.2]; ring
        _ ≤ ((1 : ℝ) / (d.totient : ℝ)) * (delta W * (X / (d : ℝ)) + ((2 ^ ell : ℕ) : ℝ) * Ct23 t) :=
            mul_le_mul_of_nonneg_left (hinner (X / (d : ℝ)) (by positivity)) (by positivity)
    have hstep2 : ∑ d ∈ D5, ((1 : ℝ) / (d.totient : ℝ)) *
          (delta W * (X / (d : ℝ)) + ((2 ^ ell : ℕ) : ℝ) * Ct23 t) =
        delta W * X * (∑ d ∈ D5, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))) +
        ((2 ^ ell : ℕ) : ℝ) * Ct23 t * (∑ d ∈ D5, (1 : ℝ) / (d.totient : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    have he1 := sum_sqfree_inv_mul_totient_ge5_le N
    have he2 := sum_sqfree_inv_totient_ge5_le hN1
    have hlog_le : Real.log (N : ℝ) ≤ Real.log X := Real.log_le_log (Nat.cast_pos.mpr hN1) hN_le
    have hct_nn : 0 ≤ Ct23 t := by unfold Ct23; split_ifs <;> norm_num
    have hdW_nn : 0 ≤ delta W := (delta_pos hW).le
    have hmul1 : delta W * X * (∑ d ∈ D5, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))) ≤ (28 / 25 : ℝ) * delta W * X := by
      have := mul_le_mul_of_nonneg_left he1 (mul_nonneg hdW_nn hXpos.le)
      linarith
    have hmul2 : ((2 ^ ell : ℕ) : ℝ) * Ct23 t * (∑ d ∈ D5, (1 : ℝ) / (d.totient : ℝ)) ≤
        Ct23 t * (28 / 25 : ℝ) * ((2 ^ ell : ℕ) : ℝ) * (1 + (1 / 3 : ℝ) * Real.log X) := by
      have he2' : ∑ d ∈ D5, (1 : ℝ) / (d.totient : ℝ) ≤ (28 / 25 : ℝ) * (1 + (1 / 3 : ℝ) * Real.log X) := by linarith
      have := mul_le_mul_of_nonneg_left he2' (mul_nonneg (Nat.cast_nonneg (2 ^ ell)) hct_nn)
      linarith
    linarith
  unfold B_func
  rw [if_neg (by linarith)]
  have hdiv := mul_le_mul_of_nonneg_left hF_le (by positivity : (0 : ℝ) ≤ 1 / X)
  have hrew : (1 / X) * ((28 / 25 : ℝ) * delta W * X +
      Ct23 t * (28 / 25 : ℝ) * ((2 ^ ell : ℕ) : ℝ) * (1 + (1 / 3 : ℝ) * Real.log X)) =
      (28 / 25 : ℝ) * delta W +
      (Ct23 t * (28 / 25 : ℝ) * ((2 ^ ell : ℕ) : ℝ)) * (1 + (1 / 3 : ℝ) * Real.log X) / X := by
    field_simp [hXpos.ne']
  linarith

/-! ### Part 4B: Recipient Structural Decomposition and p >= 7 Monotonicity -/



lemma F_func_mono_N {W N1 N2 : ℕ} (h : N1 ≤ N2) : F_func W N1 ≤ F_func W N2 := by
  unfold F_func
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s hs _ =>
    div_nonneg zero_le_one (delta_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1).le
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_Icc] at hs ⊢
  exact ⟨⟨hs.1.1, hs.1.2.trans h⟩, hs.2⟩

lemma F_func_anti_W {W1 W2 N : ℕ} (h : W1 ∣ W2) : F_func W2 N ≤ F_func W1 N := by
  unfold F_func
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s hs _ =>
    div_nonneg zero_le_one (delta_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1).le
  intro s hs
  simp only [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, hs.2.1, hs.2.2.coprime_dvd_right h⟩

lemma B_func_anti_W {W1 W2 : ℕ} (h : W1 ∣ W2) (X : ℝ) : B_func W2 X ≤ B_func W1 X := by
  unfold B_func
  split_ifs with hX
  · exact le_refl 0
  · push Not at hX
    have hXpos : 0 < X := by linarith
    exact mul_le_mul_of_nonneg_left (F_func_anti_W h) (by positivity)

lemma B_func_nonneg (W : ℕ) (X : ℝ) : 0 ≤ B_func W X := by
  unfold B_func
  split_ifs with hX
  · exact le_refl 0
  · push Not at hX
    have hXpos : 0 < X := by linarith
    refine mul_nonneg (by positivity) ?_
    unfold F_func
    exact Finset.sum_nonneg fun s hs =>
      div_nonneg zero_le_one (delta_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1).le

lemma p_ge_seven_reduction {p K j L : ℕ} (hp7 : 7 ≤ p) (hL : 0 < L) (hj : 0 < j) :
    (3 / ((p - 1 : ℕ) : ℝ)) * B_func (p * K) ((3 * (j : ℝ)) / ((p : ℝ) * (L : ℝ))) ≤
      (3 / 6 : ℝ) * B_func K ((3 * (j : ℝ)) / (7 * (L : ℝ))) := by
  set Xp : ℝ := (3 * (j : ℝ)) / ((p : ℝ) * (L : ℝ))
  set X7 : ℝ := (3 * (j : ℝ)) / (7 * (L : ℝ))
  have hpR : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
  have hpR0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
  have hXp_le_X7 : Xp ≤ X7 := by
    dsimp [Xp, X7]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (by norm_num) hLpos) (by nlinarith)
  by_cases hXp1 : Xp < 1
  · unfold B_func; rw [if_pos hXp1, mul_zero]
    exact mul_nonneg (by norm_num) (B_func_nonneg K X7)
  · push Not at hXp1
    have hX71 : 1 ≤ X7 := hXp1.trans hXp_le_X7
    unfold B_func
    rw [if_neg (by linarith), if_neg (by linarith)]
    have hFp : F_func (p * K) (Nat.floor Xp) ≤ F_func K (Nat.floor X7) :=
      (F_func_anti_W (dvd_mul_left K p)).trans (F_func_mono_N (Nat.floor_mono hXp_le_X7))
    have hFnn : 0 ≤ F_func K (Nat.floor X7) := by
      unfold F_func
      exact Finset.sum_nonneg fun s hs =>
        div_nonneg zero_le_one (delta_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1).le
    have hpratio : (p : ℝ) / ((p : ℝ) - 1) ≤ 7 / 6 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hrew1 : (3 / ((p - 1 : ℕ) : ℝ)) * ((1 / Xp) * F_func (p * K) (Nat.floor Xp)) =
        ((p : ℝ) / ((p : ℝ) - 1)) * ((L : ℝ) / (j : ℝ)) * F_func (p * K) (Nat.floor Xp) := by
      rw [hpm1]; dsimp [Xp]; field_simp [hLpos.ne', hjpos.ne', hpR0.ne', (by linarith : (p : ℝ) - 1 ≠ 0)]
    have hrew2 : (3 / 6 : ℝ) * ((1 / X7) * F_func K (Nat.floor X7)) =
        (7 / 6 : ℝ) * ((L : ℝ) / (j : ℝ)) * F_func K (Nat.floor X7) := by
      dsimp [X7]; field_simp [hLpos.ne', hjpos.ne']
    rw [hrew1, hrew2]
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hcoeff_nn : 0 ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ((L : ℝ) / (j : ℝ)) :=
      mul_nonneg (div_nonneg hpR0.le hpm1_pos.le) (div_nonneg hLpos.le hjpos.le)
    calc ((p : ℝ) / ((p : ℝ) - 1)) * ((L : ℝ) / (j : ℝ)) * F_func (p * K) (Nat.floor Xp)
      ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ((L : ℝ) / (j : ℝ)) * F_func K (Nat.floor X7) :=
          mul_le_mul_of_nonneg_left hFp hcoeff_nn
      _ ≤ (7 / 6 : ℝ) * ((L : ℝ) / (j : ℝ)) * F_func K (Nat.floor X7) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpratio (div_nonneg hLpos.le hjpos.le)) hFnn

lemma rad_squarefree (n : ℕ) : Squarefree (rad n) := by
  unfold rad
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hq2
  have hmem : q ∈ n.primeFactors := by
    by_contra hnot
    have hcop : Nat.Coprime q (∏ r ∈ n.primeFactors, r) :=
      Nat.Coprime.prod_right fun r hr =>
        (hq.coprime_iff_not_dvd).mpr fun hd =>
          hnot ((Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hr)).mp hd ▸ hr)
    have h1 : q ∣ Nat.gcd q (∏ r ∈ n.primeFactors, r) :=
      Nat.dvd_gcd (dvd_refl q) (dvd_trans (dvd_mul_right q q) hq2)
    rw [hcop.gcd_eq_one] at h1
    exact hq.not_dvd_one h1
  have hsplit : ∏ r ∈ n.primeFactors, r = q * ∏ r ∈ n.primeFactors.erase q, r :=
    (Finset.mul_prod_erase n.primeFactors id hmem).symm
  rw [hsplit] at hq2
  have hdvd : q ∣ ∏ r ∈ n.primeFactors.erase q, r := (mul_dvd_mul_iff_left hq.ne_zero).mp hq2
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd
  rw [Finset.mem_erase] at hr
  exact hr.1 ((Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hr.2)).mp hqr).symm

lemma rad_primeFactors {n : ℕ} : (rad n).primeFactors = n.primeFactors := by
  ext q
  simp only [Nat.mem_primeFactors, rad]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd
    have heq := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hr)).mp hqr
    subst heq; exact Nat.mem_primeFactors.mp hr
  · rintro ⟨hq, hdvd, hn0⟩
    exact ⟨hq, Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq, hdvd, hn0⟩), (rad_pos n).ne'⟩

lemma extraWeight_nonneg (M j : ℕ) : 0 ≤ extraWeight M j := by
  unfold extraWeight; split_ifs <;> norm_num

lemma wPrelim_nonneg (M j : ℕ) : 0 ≤ wPrelim M j := by
  unfold wPrelim
  refine add_nonneg ?_ (extraWeight_nonneg M j)
  split_ifs
  · by_cases hM : M = 0
    · subst hM; simp [delta]
    · exact div_nonneg zero_le_one (mul_nonneg (delta_pos (Nat.pos_of_ne_zero hM)).le (Nat.cast_nonneg j))
  · exact le_refl 0

lemma jOf_pos {v L : ℕ} : 0 < jOf v L :=
  Finset.prod_pos fun _ hq => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos _

lemma jOf_factorization {v L q : ℕ} (_hv : 0 < v) :
    (jOf v L).factorization q = if q ∈ v.primeFactors \ L.primeFactors then v.factorization q else 0 := by
  unfold jOf
  have hdisj : ∀ r ∈ v.primeFactors \ L.primeFactors, r ^ v.factorization r ≠ 0 := fun r hr =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1).ne_zero
  rw [Nat.factorization_prod hdisj]
  simp only [Finsupp.finsetSum_apply]
  split_ifs with hq
  · rw [Finset.sum_eq_single q]
    · have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
      rw [Nat.Prime.factorization_pow hqp, Finsupp.single_eq_same]
    · intro r hr hrne
      have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1
      rw [Nat.Prime.factorization_pow hrp, Finsupp.single_eq_of_ne (Ne.symm hrne)]
    · intro hnot; exact (hnot hq).elim
  · refine Finset.sum_eq_zero fun r hr => ?_
    have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1
    have hne : r ≠ q := fun heq => hq (heq ▸ hr)
    rw [Nat.Prime.factorization_pow hrp, Finsupp.single_eq_of_ne (Ne.symm hne)]

open scoped Classical in
theorem recipient_decomp {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (A : Finset ℕ) (f : ℕ → ℕ) (high : ∀ h ∈ A, 33 ≤ h.factorization p) (y : ℕ) :
    (∑ h ∈ A, weight f h y ≤ 9898 / 10000) ∨
    ∃ v : ℕ, 0 < v ∧ ¬ p ∣ v ∧ 2 ≤ rad v ∧
      ∑ h ∈ A, weight f h y ≤ (101 / 100 : ℝ) *
        ((3 / ((p - 1 : ℕ) : ℝ)) *
          (∑ L ∈ (rad v).divisors.erase (rad v),
            (1 / (L.totient : ℝ)) * B_func (p * rad v) ((3 * (jOf v L : ℝ)) / ((p : ℝ) * (L : ℝ)))) +
          extraBound p (rad v)) := by
  let Ay := A.filter (fun h => D h ∣ y ∧ Nat.Coprime (y / D h) (rad h) ∧ 1 ≤ y / D h)
  have hsum_Ay : ∑ h ∈ A, weight f h y ≤ (101 / 100 : ℝ) * ∑ h ∈ Ay, wPrelim (rad h) (y / D h) := by
    rw [Finset.mul_sum]
    have h1 : ∑ h ∈ A, weight f h y = ∑ h ∈ Ay, weight f h y := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun h hh hnot => ?_
      simp only [Ay, Finset.mem_filter] at hnot
      unfold weight
      rw [if_neg]; intro hc; exact hnot ⟨hh, hc.1, hc.2.1, hc.2.2.2.1⟩
    rw [h1]
    refine Finset.sum_le_sum fun h hh => ?_
    unfold weight
    split_ifs
    · exact le_refl _
    · exact mul_nonneg (by norm_num) (wPrelim_nonneg _ _)
  by_cases hAy_emp : Ay = ∅
  · left; rw [hAy_emp, Finset.sum_empty, mul_zero] at hsum_Ay; linarith
  · obtain ⟨h0, hh0⟩ := Finset.nonempty_iff_ne_empty.mpr hAy_emp
    have hh0A : h0 ∈ A := (Finset.mem_filter.mp hh0).1
    have hh0_cond := (Finset.mem_filter.mp hh0).2
    have hh0_pos : 0 < h0 := by
      have hhigh := high h0 hh0A
      by_contra hc
      have hh00 : h0 = 0 := by omega
      rw [hh00] at hhigh; simp at hhigh
    have hD0_pos : 0 < D h0 := by
      have hmul := D_mul_rad h0; exact Nat.pos_of_ne_zero fun hc => by rw [hc, zero_mul] at hmul; omega
    have hy_pos : 0 < y := by
      have := Nat.mul_div_cancel' hh0_cond.1
      have : 0 < D h0 * (y / D h0) := Nat.mul_pos hD0_pos hh0_cond.2.2
      omega
    -- Factor y = p^a * v with p ∤ v
    let a := y.factorization p
    let v := y / p ^ a
    have hpa_dvd : p ^ a ∣ y := Nat.ordProj_dvd y p
    have hv_mul : p ^ a * v = y := Nat.mul_div_cancel' hpa_dvd
    have hv_pos : 0 < v := by
      have hy0 := hy_pos
      by_contra hc
      have hv0 : v = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hc)
      rw [hv0, mul_zero] at hv_mul; omega
    have hp_not_v : ¬ p ∣ v := by
      intro hpv
      have hpa1 : p ^ (a + 1) ∣ y := by
        rw [pow_succ, ← hv_mul]; exact mul_dvd_mul_left (p ^ a) hpv
      have hle : a + 1 ≤ y.factorization p := (hp.pow_dvd_iff_le_factorization hy_pos.ne').mp hpa1
      dsimp [a] at hle; omega
    have hcop_pv : Nat.Coprime (p ^ a) v := (hp.coprime_iff_not_dvd.mpr hp_not_v).pow_left a
    have hv_fact : ∀ q, v.factorization q = if q = p then 0 else y.factorization q := by
      intro q
      have hadd : y.factorization q = (p ^ a).factorization q + v.factorization q := by
        have := Nat.factorization_mul (pow_ne_zero a hp.ne_zero) hv_pos.ne'
        rw [hv_mul] at this; simpa using congrArg (· q) this
      rw [hp.factorization_pow] at hadd
      split_ifs with hqp
      · subst hqp; simp [a] at hadd; omega
      · simp only [Finsupp.single_apply, if_neg (Ne.symm hqp), zero_add] at hadd; exact hadd.symm
    let K := rad v
    have hK_pos : 0 < K := rad_pos v
    have hK_sq : Squarefree K := rad_squarefree v
    have hK_pf : K.primeFactors = v.primeFactors := rad_primeFactors
    have hp_not_K : ¬ p ∣ K := fun hpK => by
      have : p ∈ K.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpK, hK_pos.ne'⟩
      rw [hK_pf] at this
      exact hp_not_v (Nat.dvd_of_mem_primeFactors this)
    -- Every h ∈ Ay has h uniquely determined by rad h, and rad h = p * L * s with L ∣ K, (s, p*K) = 1, y / D h = jOf v L!
    have hchar : ∀ h ∈ Ay,
        (∀ q, h.factorization q = if q ∈ (rad h).primeFactors then y.factorization q + 1 else 0) ∧
        p ∣ rad h ∧
        ∃ L s : ℕ, L ∣ K ∧ Squarefree s ∧ 0 < s ∧ Nat.Coprime s (p * K) ∧
          rad h = p * L * s ∧ y / D h = jOf v L := by
      intro h hh
      have hhA : h ∈ A := (Finset.mem_filter.mp hh).1
      have ⟨hDdvd, hcop_jM, hj1⟩ := (Finset.mem_filter.mp hh).2
      have hhp := high h hhA
      have hh0' : h ≠ 0 := by intro hc; subst hc; simp at hhp
      have hhpos : 0 < h := Nat.pos_of_ne_zero hh0'
      have hDpos : 0 < D h := by
        have hmul := D_mul_rad h; exact Nat.pos_of_ne_zero fun hc => by rw [hc, zero_mul] at hmul; omega
      have hrad_fact : ∀ q, (rad h).factorization q = if q ∈ h.primeFactors then 1 else 0 := by
        intro q
        split_ifs with hq
        · have hqp := Nat.prime_of_mem_primeFactors hq
          have hd1 : q ∣ rad h := Finset.dvd_prod_of_mem id hq
          have hnd2 : ¬ q ^ 2 ∣ rad h := fun h2 => hqp.not_isUnit ((rad_squarefree h) q (by simpa [pow_two] using h2))
          have hge : 1 ≤ (rad h).factorization q := (hqp.pow_dvd_iff_le_factorization (rad_pos h).ne').mp (by simpa using hd1)
          have hlt : (rad h).factorization q < 2 := by
            by_contra hle; exact hnd2 ((hqp.pow_dvd_iff_le_factorization (rad_pos h).ne').mpr (by omega))
          omega
        · by_cases hqp : q.Prime
          · exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
              hq (rad_primeFactors ▸ Nat.mem_primeFactors.mpr ⟨hqp, hd, (rad_pos h).ne'⟩)
          · exact Nat.factorization_eq_zero_of_not_prime _ hqp
      have hD_fact : ∀ q, (D h).factorization q = h.factorization q - 1 := by
        intro q
        have hadd : h.factorization q = (D h).factorization q + (rad h).factorization q := by
          have := Nat.factorization_mul hDpos.ne' (rad_pos h).ne'
          rw [D_mul_rad h] at this; simpa using congrArg (· q) this
        rw [hrad_fact q] at hadd
        split_ifs at hadd with hq
        · omega
        · have hz : h.factorization q = 0 := by
            by_cases hqp : q.Prime
            · exact Nat.factorization_eq_zero_of_not_dvd fun hd => hq (Nat.mem_primeFactors.mpr ⟨hqp, hd, hh0'⟩)
            · exact Nat.factorization_eq_zero_of_not_prime _ hqp
          omega
      have hy_fact : ∀ q, y.factorization q = (D h).factorization q + (y / D h).factorization q := by
        intro q
        have := Nat.factorization_mul hDpos.ne' (by omega : y / D h ≠ 0)
        rw [Nat.mul_div_cancel' hDdvd] at this; simpa using congrArg (· q) this
      have hfact_h : ∀ q, h.factorization q = if q ∈ (rad h).primeFactors then y.factorization q + 1 else 0 := by
        intro q
        rw [rad_primeFactors]
        split_ifs with hq
        · have hqp := Nat.prime_of_mem_primeFactors hq
          have hq_not_j : ¬ q ∣ y / D h := fun hqj => by
            have : q ∣ Nat.gcd (y / D h) (rad h) := Nat.dvd_gcd hqj (Finset.dvd_prod_of_mem id hq)
            rw [hcop_jM.gcd_eq_one] at this; exact hqp.not_dvd_one this
          have hjq : (y / D h).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_not_j
          have h1 := hy_fact q; rw [hD_fact q, hjq, add_zero] at h1
          have hge1 : 1 ≤ h.factorization q :=
            (hqp.dvd_iff_one_le_factorization hh0').mp (Nat.dvd_of_mem_primeFactors hq)
          omega
        · by_cases hqp : q.Prime
          · exact Nat.factorization_eq_zero_of_not_dvd fun hd => hq (Nat.mem_primeFactors.mpr ⟨hqp, hd, hh0'⟩)
          · exact Nat.factorization_eq_zero_of_not_prime _ hqp
      have hp_rad : p ∣ rad h :=
        Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_of_factorization_pos (by omega), hh0'⟩)
      -- Split rad h = p * L * s
      let M1 := rad h / p
      have hM1_mul : p * M1 = rad h := Nat.mul_div_cancel' hp_rad
      let L := Nat.gcd M1 K
      let s := M1 / L
      have hL_dvd_K : L ∣ K := Nat.gcd_dvd_right M1 K
      have hL_dvd_M1 : L ∣ M1 := Nat.gcd_dvd_left M1 K
      have hs_mul : L * s = M1 := Nat.mul_div_cancel' hL_dvd_M1
      have hrad_eq : rad h = p * L * s := by rw [← hM1_mul, ← hs_mul]; ring
      have hM1_pos : 0 < M1 := by
        by_contra hc
        have hM10 : M1 = 0 := by omega
        rw [hM10, mul_zero] at hM1_mul; exact (rad_pos h).ne' hM1_mul.symm
      have hs_pos : 0 < s := by
        have hM1p := hM1_pos
        by_contra hc
        have hs0 : s = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hc)
        rw [hs0, mul_zero] at hs_mul; omega
      have hs_sq : Squarefree s := (rad_squarefree h).squarefree_of_dvd ⟨p * L, by rw [hrad_eq, mul_comm]⟩
      have hs_cop_pK : Nat.Coprime s (p * K) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne
        have hqs : q ∣ s := dvd_trans hqd (Nat.gcd_dvd_left s (p * K))
        have hqpK : q ∣ p * K := dvd_trans hqd (Nat.gcd_dvd_right s (p * K))
        rcases hqp.dvd_mul.mp hqpK with hqp' | hqK
        · have heq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp).mp hqp'
          rw [heq] at hqs
          have hp2 : p * p ∣ rad h := by rw [hrad_eq]; exact mul_dvd_mul (dvd_mul_right p L) hqs
          exact hp.not_isUnit ((rad_squarefree h) p hp2)
        · have hqM1 : q ∣ M1 := by rw [← hs_mul]; exact dvd_mul_of_dvd_right hqs L
          have hqL : q ∣ L := Nat.dvd_gcd hqM1 hqK
          have hq2 : q * q ∣ rad h := by
            rw [hrad_eq, mul_assoc]; exact dvd_mul_of_dvd_right (mul_dvd_mul hqL hqs) p
          exact hqp.not_isUnit ((rad_squarefree h) q hq2)
      -- Prove y / D h = jOf v L by comparing factorizations at every prime q!
      have hj_eq : y / D h = jOf v L := by
        apply Nat.eq_of_factorization_eq (by omega) jOf_pos.ne'
        intro q
        rw [jOf_factorization hv_pos]
        by_cases hqp : q.Prime
        · by_cases hqM : q ∈ (rad h).primeFactors
          · have hq_not_j : ¬ q ∣ y / D h := fun hqj => by
              have : q ∣ Nat.gcd (y / D h) (rad h) := Nat.dvd_gcd hqj (Nat.dvd_of_mem_primeFactors hqM)
              rw [hcop_jM.gcd_eq_one] at this; exact hqp.not_dvd_one this
            have hlhs : (y / D h).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_not_j
            rw [hlhs]
            by_cases hqv : q ∈ v.primeFactors
            · -- Then q ≠ p and q ∣ K, and q ∣ p * L * s with (s, p*K) = 1 → q ∣ L!
              have hq_ne_p : q ≠ p := fun heq => hp_not_v (heq ▸ Nat.dvd_of_mem_primeFactors hqv)
              have hqK : q ∣ K := by rw [← hK_pf] at hqv; exact Nat.dvd_of_mem_primeFactors hqv
              have hqM_dvd : q ∣ p * L * s := by rw [← hrad_eq]; exact Nat.dvd_of_mem_primeFactors hqM
              have hq_not_s : ¬ q ∣ s := fun hqs => by
                have : q ∣ Nat.gcd s (p * K) := Nat.dvd_gcd hqs (dvd_mul_of_dvd_right hqK p)
                rw [hs_cop_pK.gcd_eq_one] at this; exact hqp.not_dvd_one this
              have hq_pL : q ∣ p * L := (hqp.dvd_mul.mp hqM_dvd).resolve_right hq_not_s
              have hqL : q ∣ L := (hqp.dvd_mul.mp hq_pL).resolve_left fun hqp' =>
                hq_ne_p ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hqp')
              have hLpos : 0 < L := Nat.pos_of_dvd_of_pos hL_dvd_K hK_pos
              have hqL_mem : q ∈ L.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqL, hLpos.ne'⟩
              rw [if_neg (by simp [hqL_mem])]
            · rw [if_neg (by simp [hqv])]
          · -- q ∉ (rad h).primeFactors -> q ≠ p, (D h).factorization q = 0, q ∉ L.primeFactors
            have hq_ne_p : q ≠ p := fun heq => hqM (heq ▸ Nat.mem_primeFactors.mpr ⟨hp, hp_rad, (rad_pos h).ne'⟩)
            have hD0 : (D h).factorization q = 0 := by
              rw [hD_fact q, hfact_h q, if_neg hqM]
            have hjq : (y / D h).factorization q = y.factorization q := by
              have := hy_fact q; rw [hD0, zero_add] at this; exact this.symm
            have hq_not_L : q ∉ L.primeFactors := fun hqL => by
              have hqM_dvd : q ∣ rad h := by
                rw [hrad_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hqL) p) s
              exact hqM (Nat.mem_primeFactors.mpr ⟨hqp, hqM_dvd, (rad_pos h).ne'⟩)
            have hvq := hv_fact q
            rw [if_neg hq_ne_p] at hvq
            rw [hjq, ← hvq]
            by_cases hqv : q ∈ v.primeFactors
            · rw [if_pos (Finset.mem_sdiff.mpr ⟨hqv, hq_not_L⟩)]
            · rw [if_neg (by simp [hqv])]
              exact Nat.factorization_eq_zero_of_not_dvd fun hd => hqv (Nat.mem_primeFactors.mpr ⟨hqp, hd, hv_pos.ne'⟩)
        · rw [Nat.factorization_eq_zero_of_not_prime _ hqp, if_neg]
          intro hc; exact hqp (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hc).1)
      exact ⟨hfact_h, hp_rad, L, s, hL_dvd_K, hs_sq, hs_pos, hs_cop_pK, hrad_eq, hj_eq⟩
    -- Injectivity of h ↦ rad h on Ay!
    have hrad_inj : Set.InjOn rad (Ay : Set ℕ) := by
      intro h1 hh1 h2 hh2 heq
      have h1pos : 0 < h1 := by
        have hhigh := high h1 (Finset.mem_filter.mp hh1).1
        by_contra hc
        have h10 : h1 = 0 := by omega
        rw [h10] at hhigh; simp at hhigh
      have h2pos : 0 < h2 := by
        have hhigh := high h2 (Finset.mem_filter.mp hh2).1
        by_contra hc
        have h20 : h2 = 0 := by omega
        rw [h20] at hhigh; simp at hhigh
      apply Nat.eq_of_factorization_eq h1pos.ne' h2pos.ne'
      intro q
      rw [(hchar h1 hh1).1 q, (hchar h2 hh2).1 q, heq]
    -- Split ∑_{h ∈ Ay} wPrelim (rad h) (y / D h) into main sum + extra sum
    have hsplit_w : ∑ h ∈ Ay, wPrelim (rad h) (y / D h) =
        (∑ h ∈ Ay, if rad h ≤ 3 * (y / D h) then 1 / (delta (rad h) * ((y / D h : ℕ) : ℝ)) else 0) +
        (∑ h ∈ Ay, extraWeight (rad h) (y / D h)) := by
      rw [← Finset.sum_add_distrib]; rfl
    -- Bound extra sum directly (works for BOTH K = 1 and K ≥ 2!)
    have hextra_le : ∑ h ∈ Ay, extraWeight (rad h) (y / D h) ≤
        if K = 1 then (if p = 5 then 33 / 100 else 16 / 100) else extraBound p K := by
      -- Only M ∈ {10, 15, 22, 34, 46} can have nonzero extraWeight, and rad is injective on Ay!
      -- Even simpler: map Ay injectively to M = rad h and sum over M ∈ {10, 15, 22, 34, 46}!
      have hex_each : ∀ h ∈ Ay, extraWeight (rad h) (y / D h) ≤
          if p = 5 then
            (if rad h = 10 ∧ K = 1 then 25 / 100
             else if rad h = 10 ∧ K = 2 then 25 / 100
             else if rad h = 10 ∧ (K = 3 ∨ K = 6) then 18 / 100
             else if rad h = 15 ∧ (K = 1 ∨ K = 3) then 8 / 100
             else 0)
          else
            (if rad h = 2 * p ∧ (p = 11 ∨ p = 17 ∨ p = 23) ∧ (K = 1 ∨ K = 2) then 16 / 100 else 0) := by
        intro h hh
        obtain ⟨_, hp_rad, L, s, hLK, hs_sq, hs_pos, hs_cop, hrad_eq, hj_eq⟩ := hchar h hh
        have hL_pos : 0 < L := Nat.pos_of_dvd_of_pos hLK hK_pos
        have hKL_dvd : K / L ∣ jOf v L := by
          have hL_sq : Squarefree L := hK_sq.squarefree_of_dvd hLK
          have hKL_sq : Squarefree (K / L) := hK_sq.squarefree_of_dvd ⟨L, by rw [mul_comm, Nat.mul_div_cancel' hLK]⟩
          have hKL_pos : 0 < K / L := Nat.div_pos (Nat.le_of_dvd hK_pos hLK) hL_pos
          rw [← Nat.factorization_le_iff_dvd hKL_pos.ne' jOf_pos.ne']
          intro q
          rw [jOf_factorization hv_pos]
          by_cases hq : q ∈ (K / L).primeFactors
          · have hqp := Nat.prime_of_mem_primeFactors hq
            have hqKL : q ∣ K / L := Nat.dvd_of_mem_primeFactors hq
            have hqK : q ∣ K := dvd_trans hqKL ⟨L, by rw [mul_comm, Nat.mul_div_cancel' hLK]⟩
            have hqv : q ∈ v.primeFactors := hK_pf ▸ Nat.mem_primeFactors.mpr ⟨hqp, hqK, hK_pos.ne'⟩
            have hq_not_L : q ∉ L.primeFactors := fun hqL => by
              have hq2 : q * q ∣ K := by rw [← Nat.mul_div_cancel' hLK]; exact mul_dvd_mul (Nat.dvd_of_mem_primeFactors hqL) hqKL
              exact hqp.not_isUnit (hK_sq q hq2)
            rw [if_pos (Finset.mem_sdiff.mpr ⟨hqv, hq_not_L⟩)]
            have hkl_le1 : (K / L).factorization q ≤ 1 := by
              by_contra h2; exact hqp.not_isUnit (hKL_sq q (by simpa [pow_two] using (hqp.pow_dvd_iff_le_factorization hKL_pos.ne').mpr (by omega : 2 ≤ _)))
            have hv1 : 1 ≤ v.factorization q := (hqp.dvd_iff_one_le_factorization hv_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqv)
            omega
          · have hz : (K / L).factorization q = 0 := by
              by_cases hqp : q.Prime
              · exact Nat.factorization_eq_zero_of_not_dvd fun hd => hq (Nat.mem_primeFactors.mpr ⟨hqp, hd, hKL_pos.ne'⟩)
              · exact Nat.factorization_eq_zero_of_not_prime _ hqp
            omega
        have hKL_le_j : K / L ≤ y / D h := by rw [hj_eq]; exact Nat.le_of_dvd jOf_pos hKL_dvd
        have hj_dvd_KL : ∀ q : ℕ, q.Prime → q ∣ y / D h → q ∣ K / L := by
          intro q hqp hqj
          rw [hj_eq] at hqj
          have hpos : 0 < (jOf v L).factorization q := (hqp.dvd_iff_one_le_factorization jOf_pos.ne').mp hqj
          rw [jOf_factorization hv_pos] at hpos
          by_cases hmem : q ∈ v.primeFactors \ L.primeFactors
          · rcases Finset.mem_sdiff.mp hmem with ⟨hqv, hqL⟩
            have hqK : q ∣ K := Nat.dvd_of_mem_primeFactors (hK_pf.symm ▸ hqv)
            have hq_not_L : ¬ q ∣ L := fun hd => hqL (Nat.mem_primeFactors.mpr ⟨hqp, hd, hL_pos.ne'⟩)
            have hmulK : L * (K / L) = K := Nat.mul_div_cancel' hLK
            exact (hqp.dvd_mul.mp (hmulK.symm ▸ hqK)).resolve_left hq_not_L
          · rw [if_neg hmem] at hpos; omega
        have hdiv10 : ∀ q ≤ 10, q.Prime → 5 ≤ q → q ∣ 10 → q = 5 := by decide
        have hdiv15 : ∀ q ≤ 15, q.Prime → 5 ≤ q → q ∣ 15 → q = 5 := by decide
        have hdiv22 : ∀ q ≤ 22, q.Prime → 5 ≤ q → q ∣ 22 → q = 11 := by decide
        have hdiv34 : ∀ q ≤ 34, q.Prime → 5 ≤ q → q ∣ 34 → q = 17 := by decide
        have hdiv46 : ∀ q ≤ 46, q.Prime → 5 ≤ q → q ∣ 46 → q = 23 := by decide
        unfold extraWeight
        by_cases h10_1 : rad h = 10 ∧ y / D h = 1
        · rw [if_pos h10_1]
          have hp5' : p = 5 := hdiv10 p (Nat.le_of_dvd (by decide) (h10_1.1 ▸ hp_rad)) hp hp5 (h10_1.1 ▸ hp_rad)
          have hLs : L * s = 2 := by
            have h1 : 5 * (L * s) = 5 * 2 := by rw [hp5', h10_1.1] at hrad_eq; linarith
            exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) h1
          have hKL1 : K / L = 1 := by
            have : 0 < K / L := Nat.div_pos (Nat.le_of_dvd hK_pos hLK) hL_pos
            have hj1 := h10_1.2
            omega
          have hKeL : K = L := by have := Nat.mul_div_cancel' hLK; rw [hKL1, mul_one] at this; exact this.symm
          have hL12 : L = 1 ∨ L = 2 := by
            have hLd2 : L ∣ 2 := ⟨s, hLs.symm⟩
            have : L ≤ 2 := Nat.le_of_dvd (by decide) hLd2
            interval_cases L
            · exact Or.inl rfl
            · exact Or.inr rfl
          rw [if_pos hp5', h10_1.1]
          rcases hL12 with hL1 | hL2
          · rw [hKeL, hL1]; norm_num
          · rw [hKeL, hL2]; norm_num
        · rw [if_neg h10_1]
          by_cases h10_3 : rad h = 10 ∧ y / D h = 3
          · rw [if_pos h10_3]
            have hp5' : p = 5 := hdiv10 p (Nat.le_of_dvd (by decide) (h10_3.1 ▸ hp_rad)) hp hp5 (h10_3.1 ▸ hp_rad)
            have hLs : L * s = 2 := by
              have h1 : 5 * (L * s) = 5 * 2 := by rw [hp5', h10_3.1] at hrad_eq; linarith
              exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) h1
            have h3KL : 3 ∣ K / L := hj_dvd_KL 3 (by decide) (by rw [h10_3.2])
            have hKL_d3 : K / L ∣ 3 := by rw [← h10_3.2, hj_eq]; exact hKL_dvd
            have hKL3 : K / L = 3 := Nat.dvd_antisymm hKL_d3 h3KL
            have hK3L : K = 3 * L := by have := Nat.mul_div_cancel' hLK; rw [hKL3] at this; linarith
            have hL12 : L = 1 ∨ L = 2 := by
              have : L ≤ 2 := Nat.le_of_dvd (by decide) ⟨s, hLs.symm⟩
              interval_cases L
              · exact Or.inl rfl
              · exact Or.inr rfl
            rw [if_pos hp5', h10_3.1]
            rcases hL12 with hL1 | hL2
            · rw [hK3L, hL1]; norm_num
            · rw [hK3L, hL2]; norm_num
          · rw [if_neg h10_3]
            by_cases h15_1 : rad h = 15 ∧ y / D h = 1
            · rw [if_pos h15_1]
              have hp5' : p = 5 := hdiv15 p (Nat.le_of_dvd (by decide) (h15_1.1 ▸ hp_rad)) hp hp5 (h15_1.1 ▸ hp_rad)
              have hLs : L * s = 3 := by
                have h1 : 5 * (L * s) = 5 * 3 := by rw [hp5', h15_1.1] at hrad_eq; linarith
                exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) h1
              have hKL1 : K / L = 1 := by
                have : 0 < K / L := Nat.div_pos (Nat.le_of_dvd hK_pos hLK) hL_pos
                have hj1 := h15_1.2
                omega
              have hKeL : K = L := by have := Nat.mul_div_cancel' hLK; rw [hKL1, mul_one] at this; exact this.symm
              have hL13 : L = 1 ∨ L = 3 := by
                have : L ≤ 3 := Nat.le_of_dvd (by decide) ⟨s, hLs.symm⟩
                have hLd3 : L ∣ 3 := ⟨s, hLs.symm⟩
                interval_cases L
                · left; rfl
                · exact absurd hLd3 (by decide)
                · right; rfl
              rw [if_pos hp5', h15_1.1]
              rcases hL13 with hL1 | hL3
              · rw [hKeL, hL1]; norm_num
              · rw [hKeL, hL3]; norm_num
            · rw [if_neg h15_1]
              by_cases h2p : (rad h = 22 ∨ rad h = 34 ∨ rad h = 46) ∧ y / D h = 1
              · rw [if_pos h2p]
                have hp_val : (p = 11 ∧ rad h = 22) ∨ (p = 17 ∧ rad h = 34) ∨ (p = 23 ∧ rad h = 46) := by
                  rcases h2p.1 with h22 | h34 | h46
                  · exact Or.inl ⟨hdiv22 p (Nat.le_of_dvd (by decide) (h22 ▸ hp_rad)) hp hp5 (h22 ▸ hp_rad), h22⟩
                  · exact Or.inr (Or.inl ⟨hdiv34 p (Nat.le_of_dvd (by decide) (h34 ▸ hp_rad)) hp hp5 (h34 ▸ hp_rad), h34⟩)
                  · exact Or.inr (Or.inr ⟨hdiv46 p (Nat.le_of_dvd (by decide) (h46 ▸ hp_rad)) hp hp5 (h46 ▸ hp_rad), h46⟩)
                have hp_ne5 : p ≠ 5 := by rcases hp_val with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
                have hrad2p : rad h = 2 * p := by rcases hp_val with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
                have hLs : L * s = 2 := by
                  have h1 : p * (L * s) = p * 2 := by rw [hrad2p] at hrad_eq; linarith
                  exact Nat.eq_of_mul_eq_mul_left hp.pos h1
                have hKL1 : K / L = 1 := by
                  have : 0 < K / L := Nat.div_pos (Nat.le_of_dvd hK_pos hLK) hL_pos
                  have hj1 := h2p.2
                  omega
                have hKeL : K = L := by have := Nat.mul_div_cancel' hLK; rw [hKL1, mul_one] at this; exact this.symm
                have hL12 : L = 1 ∨ L = 2 := by
                  have : L ≤ 2 := Nat.le_of_dvd (by decide) ⟨s, hLs.symm⟩
                  interval_cases L
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                rw [if_neg hp_ne5, if_pos ⟨hrad2p, by rcases hp_val with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp, by rcases hL12 with h | h <;> simp [hKeL, h]⟩]
              · rw [if_neg h2p]; split_ifs <;> norm_num
      -- Sum the RHS of hex_each over Ay using injectivity of rad on Ay!
      let G : ℕ → ℝ := fun M =>
        if p = 5 then
          (if M = 10 ∧ K = 1 then 25 / 100
           else if M = 10 ∧ K = 2 then 25 / 100
           else if M = 10 ∧ (K = 3 ∨ K = 6) then 18 / 100
           else if M = 15 ∧ (K = 1 ∨ K = 3) then 8 / 100
           else 0)
        else
          (if M = 2 * p ∧ (p = 11 ∨ p = 17 ∨ p = 23) ∧ (K = 1 ∨ K = 2) then 16 / 100 else 0)
      have hG_nn : ∀ M, 0 ≤ G M := fun M => by dsimp [G]; split_ifs <;> norm_num
      have hG_supp : ∀ M, G M ≠ 0 → M ∈ ({10, 15, 2 * p} : Finset ℕ) := fun M hne => by
        dsimp [G] at hne
        split_ifs at hne with h1 h2 h3 h4 h5 h6
        · simp [h2.1]
        · simp [h3.1]
        · simp [h4.1]
        · simp [h5.1]
        · exact (hne rfl).elim
        · simp [h6.1]
        · exact (hne rfl).elim
      have hsum_G : ∑ h ∈ Ay, extraWeight (rad h) (y / D h) ≤ ∑ M ∈ ({10, 15, 2 * p} : Finset ℕ), G M := by
        calc ∑ h ∈ Ay, extraWeight (rad h) (y / D h)
          ≤ ∑ h ∈ Ay, G (rad h) := Finset.sum_le_sum hex_each
          _ = ∑ M ∈ Ay.image rad, G M := (Finset.sum_image hrad_inj).symm
          _ = ∑ M ∈ (Ay.image rad) ∩ ({10, 15, 2 * p} : Finset ℕ), G M := by
              symm; refine Finset.sum_subset Finset.inter_subset_left fun M hM hnot => ?_
              by_contra hne
              exact hnot (Finset.mem_inter.mpr ⟨hM, hG_supp M hne⟩)
          _ ≤ ∑ M ∈ ({10, 15, 2 * p} : Finset ℕ), G M :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun M _ _ => hG_nn M
      have hsum_3 : ∑ M ∈ ({10, 15, 2 * p} : Finset ℕ), G M ≤
          if K = 1 then (if p = 5 then 33 / 100 else 16 / 100) else extraBound p K := by
        by_cases hp5' : p = 5
        · subst hp5'
          have hset : ({10, 15, 2 * 5} : Finset ℕ) = {10, 15} := by decide
          rw [hset, Finset.sum_pair (by decide)]
          dsimp [G]; unfold extraBound
          by_cases hK1 : K = 1
          · rw [hK1]; norm_num
          · by_cases hK2 : K = 2
            · rw [hK2]; norm_num
            · by_cases hK3 : K = 3
              · rw [hK3]; norm_num
              · by_cases hK6 : K = 6
                · rw [hK6]; norm_num
                · simp [hK1, hK2, hK3, hK6]
        · have hne10 : 2 * p ≠ 10 := by omega
          have hne15 : 2 * p ≠ 15 := by omega
          rw [Finset.sum_insert (by simp [hne10.symm]), Finset.sum_pair hne15.symm]
          dsimp [G]; unfold extraBound
          simp only [if_neg hp5']
          have hG10 : (if (10 : ℕ) = 2 * p ∧ (p = 11 ∨ p = 17 ∨ p = 23) ∧ (K = 1 ∨ K = 2) then (16 / 100 : ℝ) else 0) = 0 := by
            rw [if_neg]; intro h; omega
          have hG15 : (if (15 : ℕ) = 2 * p ∧ (p = 11 ∨ p = 17 ∨ p = 23) ∧ (K = 1 ∨ K = 2) then (16 / 100 : ℝ) else 0) = 0 := by
            rw [if_neg]; intro h; omega
          rw [hG10, hG15, zero_add, zero_add]
          by_cases hK1 : K = 1
          · rw [hK1]; simp only [↓reduceIte]; split_ifs <;> norm_num
          · by_cases hK2 : K = 2
            · rw [hK2]; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; split_ifs <;> norm_num
            · rw [if_neg hK1, if_neg hK2, if_neg (by tauto)]
      exact hsum_G.trans hsum_3
    -- Now bound main sum!
    have hmain_le : ∑ h ∈ Ay, (if rad h ≤ 3 * (y / D h) then 1 / (delta (rad h) * ((y / D h : ℕ) : ℝ)) else 0) ≤
        (3 / ((p - 1 : ℕ) : ℝ)) *
          ∑ L ∈ K.divisors.erase K,
            (1 / (L.totient : ℝ)) * B_func (p * K) ((3 * (jOf v L : ℝ)) / ((p : ℝ) * (L : ℝ))) := by
      -- Map each contributing h ∈ Ay (with rad h ≤ 3 * (y / D h)) injectively to (L, s) with L ∈ K.divisors.erase K and s ≤ ⌊3*jOf v L / (p*L)⌋!
      let Ay_main := Ay.filter (fun h => rad h ≤ 3 * (y / D h))
      have hfilt : ∑ h ∈ Ay, (if rad h ≤ 3 * (y / D h) then 1 / (delta (rad h) * ((y / D h : ℕ) : ℝ)) else 0) =
          ∑ h ∈ Ay_main, 1 / (delta (rad h) * ((y / D h : ℕ) : ℝ)) :=
        (Finset.sum_filter _ _).symm
      rw [hfilt]
      let S_L : ℕ → Finset ℕ := fun L =>
        (Finset.Icc 1 (Nat.floor ((3 * (jOf v L : ℝ)) / ((p : ℝ) * (L : ℝ))))).filter
          (fun s => Squarefree s ∧ Nat.Coprime s (p * K))
      let Pairs := (K.divisors.erase K).sigma S_L
      -- Map each h ∈ Ay_main to its unique pair ⟨L, s⟩ ∈ Pairs
      have hpair_exists : ∀ h ∈ Ay_main, ∃ pr ∈ Pairs,
          rad h = p * pr.1 * pr.2 ∧ y / D h = jOf v pr.1 := by
        intro h hh
        have hhAy := (Finset.mem_filter.mp hh).1
        have h3j := (Finset.mem_filter.mp hh).2
        obtain ⟨_, _, L, s, hLK, hs_sq, hs_pos, hs_cop, hrad_eq, hj_eq⟩ := hchar h hhAy
        have hL_pos : 0 < L := Nat.pos_of_dvd_of_pos hLK hK_pos
        have hL_ne_K : L ≠ K := by
          intro hEq
          subst hEq
          have hj1 : jOf v K = 1 := by
            unfold jOf; rw [hK_pf, Finset.sdiff_self, Finset.prod_empty]
          rw [hj_eq, hj1, hrad_eq] at h3j
          have hKs : 1 ≤ K * s := Nat.mul_pos hK_pos hs_pos
          have h5 : 5 ≤ p * (K * s) := by nlinarith [hp5]
          have hrew : p * K * s = p * (K * s) := mul_assoc p K s
          omega
        have hs_le : s ≤ Nat.floor ((3 * (jOf v L : ℝ)) / ((p : ℝ) * (L : ℝ))) := by
          rw [Nat.le_floor_iff (by positivity)]
          rw [le_div_iff₀ (by positivity)]
          have : p * L * s ≤ 3 * jOf v L := by rw [← hrad_eq, ← hj_eq]; exact h3j
          have hR : (p : ℝ) * (L : ℝ) * (s : ℝ) ≤ 3 * (jOf v L : ℝ) := by exact_mod_cast this
          linarith
        refine ⟨⟨L, s⟩, Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨hL_ne_K, Nat.mem_divisors.mpr ⟨hLK, hK_pos.ne'⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs_pos, hs_le⟩, hs_sq, hs_cop⟩⟩, hrad_eq, hj_eq⟩
      -- Map Pairs → ℕ via pr ↦ p * pr.1 * pr.2; its image contains Ay_main.image rad!
      have hterm_eq : ∀ h ∈ Ay_main, ∃ pr ∈ Pairs, rad h = p * pr.1 * pr.2 ∧
          1 / (delta (rad h) * ((y / D h : ℕ) : ℝ)) =
          1 / (delta (p * pr.1 * pr.2) * (jOf v pr.1 : ℝ)) := fun h hh => by
        obtain ⟨pr, hpr, h1, h2⟩ := hpair_exists h hh
        exact ⟨pr, hpr, h1, by rw [h1, h2]⟩
      -- Prove map (pr ↦ p * pr.1 * pr.2) is injective on Pairs? Wait: even simpler, sum_le via Ay_main → Pairs injection!
      choose φ hφ_mem hφ_rad hφ_j using hpair_exists
      let g : ℕ → Σ _ : ℕ, ℕ := fun h => if hh : h ∈ Ay_main then φ h hh else ⟨0, 0⟩
      have hφ_inj : Set.InjOn g (Ay_main : Set ℕ) := by
        intro h1 hh1 h2 hh2 heq
        simp only [Finset.mem_coe] at hh1 hh2
        dsimp [g] at heq
        rw [dif_pos hh1, dif_pos hh2] at heq
        apply hrad_inj (Finset.mem_filter.mp hh1).1 (Finset.mem_filter.mp hh2).1
        rw [hφ_rad h1 hh1, hφ_rad h2 hh2, heq]
      have hle_pairs : ∑ h ∈ Ay_main, 1 / (delta (rad h) * ((y / D h : ℕ) : ℝ)) ≤
          ∑ pr ∈ Pairs, 1 / (delta (p * pr.1 * pr.2) * (jOf v pr.1 : ℝ)) := by
        have hsub : Ay_main.image g ⊆ Pairs := by
          intro pr hpr
          rcases Finset.mem_image.mp hpr with ⟨h, hh, rfl⟩
          dsimp [g]; rw [dif_pos hh]; exact hφ_mem h hh
        let fPr : (Σ _ : ℕ, ℕ) → ℝ := fun pr => 1 / (delta (p * pr.1 * pr.2) * (jOf v pr.1 : ℝ))
        calc ∑ h ∈ Ay_main, 1 / (delta (rad h) * ((y / D h : ℕ) : ℝ))
          = ∑ h ∈ Ay_main, fPr (g h) := by
              refine Finset.sum_congr rfl fun h hh => ?_
              dsimp [fPr, g]; rw [dif_pos hh, hφ_rad h hh, hφ_j h hh]
          _ = ∑ pr ∈ Ay_main.image g, fPr pr :=
              (Finset.sum_image (f := fPr) hφ_inj).symm
          _ ≤ ∑ pr ∈ Pairs, fPr pr :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun pr hpr _ => by
                have hLpos : 0 < pr.1 := Nat.pos_of_mem_divisors (Finset.mem_erase.mp (Finset.mem_sigma.mp hpr).1).2
                have hspos : 0 < pr.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hpr).2).1).1
                have hpos : 0 < p * pr.1 * pr.2 := Nat.mul_pos (Nat.mul_pos hp.pos hLpos) hspos
                dsimp [fPr]; exact div_nonneg zero_le_one (mul_nonneg (delta_pos hpos).le (Nat.cast_nonneg _))
      -- Rewrite ∑_{pr ∈ Pairs} = (3 / (p - 1)) * ∑_{L ∈ K.divisors.erase K} (1 / L.totient) * B_func (p*K) (3*jOf v L / (p*L))!
      have hpairs_eq : ∑ pr ∈ Pairs, 1 / (delta (p * pr.1 * pr.2) * (jOf v pr.1 : ℝ)) =
          (3 / ((p - 1 : ℕ) : ℝ)) *
            ∑ L ∈ K.divisors.erase K,
              (1 / (L.totient : ℝ)) * B_func (p * K) ((3 * (jOf v L : ℝ)) / ((p : ℝ) * (L : ℝ))) := by
        dsimp [Pairs]
        rw [Finset.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun L hL => ?_
        have hLK : L ∣ K := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hL).2
        have hLpos : 0 < L := Nat.pos_of_dvd_of_pos hLK hK_pos
        have hcop_pL : Nat.Coprime p L := (hp.coprime_iff_not_dvd.mpr fun h => hp_not_K (dvd_trans h hLK))
        set X : ℝ := (3 * (jOf v L : ℝ)) / ((p : ℝ) * (L : ℝ))
        by_cases hX1 : X < 1
        · have hfl : Nat.floor X = 0 := Nat.floor_eq_zero.mpr hX1
          have hemp : S_L L = ∅ := by
            dsimp [S_L]; rw [hfl, Finset.Icc_eq_empty (by decide), Finset.filter_empty]
          rw [hemp, Finset.sum_empty]; unfold B_func; rw [if_pos hX1]; ring
        · push Not at hX1
          unfold B_func; rw [if_neg (by linarith)]
          unfold F_func
          have hSL_eq : S_L L = (Finset.Icc 1 (Nat.floor X)).filter (fun s => Squarefree s ∧ Nat.Coprime s (p * K)) := rfl
          rw [hSL_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hs_cop_pK : Nat.Coprime s (p * K) := (Finset.mem_filter.mp hs).2.2
          have hs_cop_pL : Nat.Coprime (p * L) s := (hs_cop_pK.coprime_dvd_right (mul_dvd_mul_left p hLK)).symm
          rw [delta_mul hs_cop_pL, delta_mul hcop_pL]
          unfold delta
          rw [Nat.totient_prime hp]
          have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
          have hpm1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
          have hLtot : (0 : ℝ) < (L.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hLpos)
          have hspos : 0 < s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
          have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hspos
          have hstot : (0 : ℝ) < (s.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hspos)
          have hjR : (0 : ℝ) < (jOf v L : ℝ) := Nat.cast_pos.mpr jOf_pos
          dsimp [X]
          field_simp [hpR.ne', hpm1.ne', hLR.ne', hLtot.ne', hsR.ne', hstot.ne', hjR.ne']
      exact hle_pairs.trans_eq hpairs_eq
    -- Combine K = 1 (left branch) vs K ≥ 2 (right branch)!
    by_cases hK1 : K = 1
    · left
      have hdiv_emp : K.divisors.erase K = ∅ := by rw [hK1]; decide
      rw [hdiv_emp, Finset.sum_empty, mul_zero] at hmain_le
      rw [if_pos hK1] at hextra_le
      have hex_le : (if p = 5 then (33 / 100 : ℝ) else 16 / 100) ≤ 33 / 100 := by split_ifs <;> norm_num
      linarith
    · right
      refine ⟨v, hv_pos, hp_not_v, by omega, ?_⟩
      rw [if_neg hK1] at hextra_le
      linarith

end Stage3A


namespace Stage3B

/-! ### Shared definitions (matching Stage 3A) -/






/-! ### Part 4C: Analytic Log Bound, Multiplicative Ct23, and Rankin Inequality -/

lemma one_add_log_div3_le {X : ℝ} (hX : 1 ≤ X) :
    1 + (1 / 3 : ℝ) * Real.log X ≤ (9 / 8 : ℝ) * X ^ ((1 : ℝ) / 5) := by
  have hXpos : 0 < X := by linarith
  set u : ℝ := X ^ ((1 : ℝ) / 5)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hXpos _
  have hu5 : u ^ 5 = X := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    norm_num
  have hlogX : Real.log X = 5 * Real.log u := by
    rw [← hu5, Real.log_pow]; norm_num
  have hlog_c : Real.log (40 / 27 : ℝ) ≤ 2 / 5 := by
    have hexp := Real.sum_le_exp_of_nonneg (x := (2 / 5 : ℝ)) (by norm_num) 4
    have h40 : (40 / 27 : ℝ) ≤ ∑ i ∈ Finset.range 4, (2 / 5 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    calc Real.log (40 / 27 : ℝ)
      ≤ Real.log (Real.exp (2 / 5)) := Real.log_le_log (by norm_num) (h40.trans hexp)
      _ = 2 / 5 := Real.log_exp _
  have hlog_u := Real.log_le_sub_one_of_pos (div_pos hu_pos (by norm_num : (0 : ℝ) < 40 / 27))
  rw [Real.log_div hu_pos.ne' (by norm_num)] at hlog_u
  linarith

noncomputable def cFactor (q : ℕ) : ℝ :=
  if q = 2 then 2 / 5 else if q = 3 then 2 / 3 else 2

lemma cFactor_pos (q : ℕ) : 0 < cFactor q := by
  unfold cFactor; split_ifs <;> norm_num

lemma Ct23_mul_two_pow_eq {W : ℕ} (hW : 0 < W) :
    Ct23 (Nat.gcd W 6) * ((2 ^ (W.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ) =
      (5 / 2 : ℝ) * ∏ q ∈ W.primeFactors, cFactor q := by
  set S5 := W.primeFactors.filter (fun q => 5 ≤ q)
  have h2not : 2 ∉ S5 := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have h3not : 3 ∉ S5 := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have hpart : ∀ q ∈ W.primeFactors, q = 2 ∨ q = 3 ∨ q ∈ S5 := fun q hq => by
    have hqp := Nat.prime_of_mem_primeFactors hq
    by_cases h5 : 5 ≤ q
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hq, h5⟩))
    · have h2 := hqp.two_le
      interval_cases q
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hqp (by decide)
  have hprod_S5 : ∏ q ∈ S5, cFactor q = ((2 ^ S5.card : ℕ) : ℝ) := by
    have h1 : ∀ q ∈ S5, cFactor q = 2 := fun q hq => by
      have h5 := (Finset.mem_filter.mp hq).2
      unfold cFactor; rw [if_neg (by omega), if_neg (by omega)]
    rw [Finset.prod_congr rfl h1, Finset.prod_const]; simp
  have h2_iff : 2 ∈ W.primeFactors ↔ 2 ∣ W := by
    simp [Nat.mem_primeFactors, hW.ne', (by decide : Nat.Prime 2)]
  have h3_iff : 3 ∈ W.primeFactors ↔ 3 ∣ W := by
    simp [Nat.mem_primeFactors, hW.ne', (by decide : Nat.Prime 3)]
  have hg6 : Nat.gcd W 6 ∣ 6 := Nat.gcd_dvd_right W 6
  have hgpos : 0 < Nat.gcd W 6 := Nat.gcd_pos_of_pos_right W (by decide)
  have hgle : Nat.gcd W 6 ≤ 6 := Nat.le_of_dvd (by decide) hg6
  by_cases h2 : 2 ∈ W.primeFactors <;> by_cases h3 : 3 ∈ W.primeFactors
  · have hpf : W.primeFactors = insert 2 (insert 3 S5) := by
      ext q; simp only [Finset.mem_insert]
      exact ⟨hpart q, fun h => h.elim (· ▸ h2) (fun h => h.elim (· ▸ h3) (fun hs => (Finset.mem_filter.mp hs).1))⟩
    have hg : Nat.gcd W 6 = 6 := by
      have h6 : 6 ∣ W := by
        have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) (h2_iff.mp h2) (h3_iff.mp h3)
        simpa using this
      exact Nat.dvd_antisymm hg6 (Nat.dvd_gcd h6 (dvd_refl 6))
    rw [hg, hpf, Finset.prod_insert (by simp [h2not]), Finset.prod_insert h3not, hprod_S5]
    unfold Ct23 cFactor; norm_num; ring
  · have hpf : W.primeFactors = insert 2 S5 := by
      ext q; simp only [Finset.mem_insert]
      exact ⟨fun hq => (hpart q hq).elim Or.inl (fun h => h.elim (fun hq3 => (h3 (hq3 ▸ hq)).elim) Or.inr),
        fun h => h.elim (· ▸ h2) (fun hs => (Finset.mem_filter.mp hs).1)⟩
    have hg : Nat.gcd W 6 = 2 := by
      have hd2 : 2 ∣ Nat.gcd W 6 := Nat.dvd_gcd (h2_iff.mp h2) (by decide)
      have hnd3 : ¬ 3 ∣ Nat.gcd W 6 := fun h => h3 (h3_iff.mpr (dvd_trans h (Nat.gcd_dvd_left W 6)))
      interval_cases h : Nat.gcd W 6 <;> simp_all
    rw [hg, hpf, Finset.prod_insert h2not, hprod_S5]
    unfold Ct23 cFactor; norm_num; ring
  · have hpf : W.primeFactors = insert 3 S5 := by
      ext q; simp only [Finset.mem_insert]
      exact ⟨fun hq => (hpart q hq).elim (fun hq2 => (h2 (hq2 ▸ hq)).elim) id,
        fun h => h.elim (· ▸ h3) (fun hs => (Finset.mem_filter.mp hs).1)⟩
    have hg : Nat.gcd W 6 = 3 := by
      have hd3 : 3 ∣ Nat.gcd W 6 := Nat.dvd_gcd (h3_iff.mp h3) (by decide)
      have hnd2 : ¬ 2 ∣ Nat.gcd W 6 := fun h => h2 (h2_iff.mpr (dvd_trans h (Nat.gcd_dvd_left W 6)))
      interval_cases h : Nat.gcd W 6 <;> simp_all
    rw [hg, hpf, Finset.prod_insert h3not, hprod_S5]
    unfold Ct23 cFactor; norm_num; ring
  · have hpf : W.primeFactors = S5 := by
      ext q
      exact ⟨fun hq => (hpart q hq).elim (fun hq2 => (h2 (hq2 ▸ hq)).elim)
        (fun h => h.elim (fun hq3 => (h3 (hq3 ▸ hq)).elim) id),
        fun hs => (Finset.mem_filter.mp hs).1⟩
    have hg : Nat.gcd W 6 = 1 := by
      have hnd2 : ¬ 2 ∣ Nat.gcd W 6 := fun h => h2 (h2_iff.mpr (dvd_trans h (Nat.gcd_dvd_left W 6)))
      have hnd3 : ¬ 3 ∣ Nat.gcd W 6 := fun h => h3 (h3_iff.mpr (dvd_trans h (Nat.gcd_dvd_left W 6)))
      interval_cases h : Nat.gcd W 6 <;> simp_all
    rw [hg, hpf, hprod_S5]
    unfold Ct23; norm_num

lemma B_func_rankin_bound {W : ℕ} (hW : 0 < W) {X : ℝ} (hXpos : 0 < X)
    (hB2 : B_func W X ≤ 2)
    (hBp36 : 1 ≤ X → B_func W X ≤ (28 / 25 : ℝ) * delta W +
      (Ct23 (Nat.gcd W 6) * (28 / 25 : ℝ) * ((2 ^ (W.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ)) *
        (1 + (1 / 3 : ℝ) * Real.log X) / X) :
    B_func W X ≤ (28 / 25 : ℝ) * delta W +
      Real.sqrt (63 / 10) * (∏ q ∈ W.primeFactors, Real.sqrt (cFactor q)) * X ^ (-(2 / 5 : ℝ)) := by
  have hdW_nn : 0 ≤ delta W := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hrhs_err_nn : 0 ≤ Real.sqrt (63 / 10) * (∏ q ∈ W.primeFactors, Real.sqrt (cFactor q)) * X ^ (-(2 / 5 : ℝ)) := by
    refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun q _ => Real.sqrt_nonneg _))
      (Real.rpow_nonneg hXpos.le _)
  by_cases hX1 : X < 1
  · unfold B_func; rw [if_pos hX1]; linarith
  · push Not at hX1
    set diff := B_func W X - (28 / 25 : ℝ) * delta W
    by_cases hdiff0 : diff ≤ 0
    · dsimp [diff] at hdiff0; linarith
    · push Not at hdiff0
      have hd1 : diff ≤ 2 := by dsimp [diff]; linarith
      have hlog := one_add_log_div3_le hX1
      have hct := Ct23_mul_two_pow_eq hW
      have hp36 := hBp36 hX1
      have hX_pow : X ^ ((1 : ℝ) / 5) / X = X ^ (-(4 / 5 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hXpos]
        congr 1; norm_num
      have hd2 : diff ≤ (63 / 20 : ℝ) * (∏ q ∈ W.primeFactors, cFactor q) * X ^ (-(4 / 5 : ℝ)) := by
        have hct_nn : 0 ≤ Ct23 (Nat.gcd W 6) := by unfold Ct23; split_ifs <;> norm_num
        have h1 : (Ct23 (Nat.gcd W 6) * (28 / 25 : ℝ) * ((2 ^ (W.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ)) *
              (1 + (1 / 3 : ℝ) * Real.log X) / X ≤
            (Ct23 (Nat.gcd W 6) * (28 / 25 : ℝ) * ((2 ^ (W.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ)) *
              ((9 / 8 : ℝ) * X ^ ((1 : ℝ) / 5)) / X := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) hXpos.le
        have hrew : (Ct23 (Nat.gcd W 6) * (28 / 25 : ℝ) * ((2 ^ (W.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ)) *
              ((9 / 8 : ℝ) * X ^ ((1 : ℝ) / 5)) / X =
            (63 / 20 : ℝ) * (∏ q ∈ W.primeFactors, cFactor q) * X ^ (-(4 / 5 : ℝ)) := by
          have h2 : Ct23 (Nat.gcd W 6) * (28 / 25 : ℝ) * ((2 ^ (W.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ) =
              (28 / 25 : ℝ) * (Ct23 (Nat.gcd W 6) * ((2 ^ (W.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ)) := by ring
          rw [h2, hct, mul_div_assoc, mul_div_assoc, hX_pow]; ring
        dsimp [diff]; linarith
      have hsq_le : diff ^ 2 ≤
          (Real.sqrt (63 / 10) * (∏ q ∈ W.primeFactors, Real.sqrt (cFactor q)) * X ^ (-(2 / 5 : ℝ))) ^ 2 := by
        have hprod_le : diff * diff ≤ 2 * ((63 / 20 : ℝ) * (∏ q ∈ W.primeFactors, cFactor q) * X ^ (-(4 / 5 : ℝ))) :=
          mul_le_mul hd1 hd2 hdiff0.le (by norm_num)
        have hrhs_sq : (Real.sqrt (63 / 10) * (∏ q ∈ W.primeFactors, Real.sqrt (cFactor q)) * X ^ (-(2 / 5 : ℝ))) ^ 2 =
            (63 / 10 : ℝ) * (∏ q ∈ W.primeFactors, cFactor q) * X ^ (-(4 / 5 : ℝ)) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Finset.prod_pow]
          have hprod_sq : ∏ q ∈ W.primeFactors, Real.sqrt (cFactor q) ^ 2 = ∏ q ∈ W.primeFactors, cFactor q :=
            Finset.prod_congr rfl fun q _ => Real.sq_sqrt (cFactor_pos q).le
          have hX_sq : (X ^ (-(2 / 5 : ℝ))) ^ 2 = X ^ (-(4 / 5 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
          rw [hprod_sq, hX_sq]
        rw [hrhs_sq]; linarith [show diff ^ 2 = diff * diff by ring]
      have hle : diff ≤ Real.sqrt (63 / 10) * (∏ q ∈ W.primeFactors, Real.sqrt (cFactor q)) * X ^ (-(2 / 5 : ℝ)) := by
        nlinarith
      dsimp [diff] at hle; linarith

/-! ### Prime factor gOut(q) = q^(-2/5) + q^(2/5)/(q-1), monotonicity, and rational bounds -/

noncomputable def gOut (q : ℕ) : ℝ :=
  (q : ℝ) ^ (-(2 / 5 : ℝ)) + (q : ℝ) ^ ((2 / 5 : ℝ)) / ((q - 1 : ℕ) : ℝ)

lemma gOut_nonneg (q : ℕ) : 0 ≤ gOut q := by
  unfold gOut
  exact add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) (Nat.cast_nonneg _))

lemma gOut_antitone {q1 q2 : ℕ} (hq1 : 3 ≤ q1) (hle : q1 ≤ q2) : gOut q2 ≤ gOut q1 := by
  unfold gOut
  have h1pos : (0 : ℝ) < (q1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pos : (0 : ℝ) < (q2 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hleR : (q1 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast hle
  -- Term 1: q2^(-2/5) ≤ q1^(-2/5)
  have ht1 : (q2 : ℝ) ^ (-(2 / 5 : ℝ)) ≤ (q1 : ℝ) ^ (-(2 / 5 : ℝ)) := by
    rw [Real.rpow_neg h2pos.le, Real.rpow_neg h1pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1pos _) (Real.rpow_le_rpow h1pos.le hleR (by norm_num))
  -- Term 2: q2^(2/5)/(q2-1) ≤ q1^(2/5)/(q1-1) via 5th powers!
  have hpow5_step : ∀ m : ℕ, 3 ≤ m → (m + 1) ^ 2 * (m - 1) ^ 5 ≤ m ^ 2 * m ^ 5 := by
    intro m hm
    have hmR : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have h1 : ((m + 1 : ℤ) ^ 2 * ((m : ℤ) - 1) ^ 5) ≤ (m : ℤ) ^ 2 * (m : ℤ) ^ 5 := by
      have hdiff : (m : ℤ) ^ 2 * (m : ℤ) ^ 5 - (m + 1 : ℤ) ^ 2 * ((m : ℤ) - 1) ^ 5 =
          (m : ℤ) ^ 4 * (3 * (m : ℤ) ^ 2 - (m : ℤ) - 5) + (m : ℤ) ^ 2 * (5 * (m : ℤ) + 1) - 3 * (m : ℤ) + 1 := by ring
      have h1_nn : 0 ≤ (m : ℤ) ^ 4 * (3 * (m : ℤ) ^ 2 - (m : ℤ) - 5) :=
        mul_nonneg (by positivity) (by nlinarith)
      have hm3 : 0 ≤ (m : ℤ) ^ 3 := by positivity
      have h2_nn : 0 ≤ (m : ℤ) ^ 2 * (5 * (m : ℤ) + 1) - 3 * (m : ℤ) + 1 := by nlinarith
      linarith
    have hsub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
    zify [show 1 ≤ m by omega]; exact h1
  have hpow5_le : ∀ m, q1 ≤ m → (m : ℝ) ^ 2 * (((q1 - 1 : ℕ) : ℝ) ^ 5) ≤ (q1 : ℝ) ^ 2 * (((m - 1 : ℕ) : ℝ) ^ 5) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_refl _
    | succ m hm ih =>
      have hstep : ((m + 1 : ℕ) : ℝ) ^ 2 * (((m - 1 : ℕ) : ℝ) ^ 5) ≤ (m : ℝ) ^ 2 * ((m : ℝ) ^ 5) := by
        exact_mod_cast hpow5_step m (by omega)
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmul1 := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2)
      have hmul2 := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ (q1 : ℝ) ^ 2)
      have hcomb : ((m + 1 : ℕ) : ℝ) ^ 2 * ((m : ℝ) ^ 2 * ((q1 - 1 : ℕ) : ℝ) ^ 5) ≤
          (q1 : ℝ) ^ 2 * ((m : ℝ) ^ 2 * (m : ℝ) ^ 5) := by nlinarith
      have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      simp only [Nat.add_sub_cancel]
      nlinarith
  have ht2 : (q2 : ℝ) ^ ((2 / 5 : ℝ)) / ((q2 - 1 : ℕ) : ℝ) ≤ (q1 : ℝ) ^ ((2 / 5 : ℝ)) / ((q1 - 1 : ℕ) : ℝ) := by
    have ha_nn : 0 ≤ (q2 : ℝ) ^ ((2 / 5 : ℝ)) / ((q2 - 1 : ℕ) : ℝ) := by positivity
    have hb_nn : 0 ≤ (q1 : ℝ) ^ ((2 / 5 : ℝ)) / ((q1 - 1 : ℕ) : ℝ) := by positivity
    have hpow_le : ((q2 : ℝ) ^ ((2 / 5 : ℝ)) / ((q2 - 1 : ℕ) : ℝ)) ^ 5 ≤
        ((q1 : ℝ) ^ ((2 / 5 : ℝ)) / ((q1 - 1 : ℕ) : ℝ)) ^ 5 := by
      have hq2_5 : ((q2 : ℝ) ^ ((2 / 5 : ℝ))) ^ 5 = (q2 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]; norm_num
      have hq1_5 : ((q1 : ℝ) ^ ((2 / 5 : ℝ))) ^ 5 = (q1 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h1pos.le]; norm_num
      rw [div_pow, div_pow, hq2_5, hq1_5,
          div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega)) 5) (pow_pos (Nat.cast_pos.mpr (by omega)) 5)]
      exact hpow5_le q2 hle
    by_contra hlt
    push Not at hlt
    have : ((q1 : ℝ) ^ ((2 / 5 : ℝ)) / ((q1 - 1 : ℕ) : ℝ)) ^ 5 <
        ((q2 : ℝ) ^ ((2 / 5 : ℝ)) / ((q2 - 1 : ℕ) : ℝ)) ^ 5 :=
      pow_lt_pow_left₀ hlt hb_nn (by decide)
    linarith
  linarith

/-! ### Rational lookup table for rOut(q) and decide +kernel checker for all 40 large-n cases -/

def abTable : List (ℕ × ℕ × ℕ) :=
  [(2, 1319, 1320), (3, 1551, 1552), (5, 1903, 1904), (7, 2177, 2178),
   (11, 2609, 2610), (13, 2789, 2790), (17, 3105, 3106), (19, 3247, 3248),
   (23, 3505, 3506), (29, 3845, 3846), (31, 3949, 3950), (37, 4239, 4240),
   (41, 4416, 4417), (43, 4501, 4502), (47, 4664, 4665), (53, 4894, 4895)]

def checkAbTable : Bool :=
  abTable.all fun (q, a, b) =>
    a > 0 && q ≥ 2 && a ^ 5 ≤ q ^ 2 * 1000 ^ 5 && q ^ 2 * 1000 ^ 5 ≤ b ^ 5

theorem abTable_ok : checkAbTable = true := by decide +kernel

def lookupAB (q : ℕ) : ℕ × ℕ :=
  match abTable.find? (fun t => t.1 == q) with
  | some (_, a, b) => (a, b)
  | none => (1, 1)

def rOutRat (q : ℕ) : ℚ :=
  let (a, b) := lookupAB q
  (1000 : ℚ) / (a : ℚ) + (b : ℚ) / (1000 * ((q - 1 : ℕ) : ℚ))

def cRat (q : ℕ) : ℚ :=
  if q == 2 then 633 / 1000 else if q == 3 then 817 / 1000 else 1415 / 1000

def Q5ge5 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
def Q7ge5 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

def checkLargeOne (P : ℕ) (dE Crat : ℚ) (rest : List ℕ) (n l : ℕ) : Bool :=
  [(false, false), (true, false), (false, true), (true, true)].all fun (h2, h3) =>
    let ks := (if h2 then [2] else []) ++ (if h3 then [3] else [])
    let Kw := ks ++ rest.take (n - ks.length)
    let main : ℚ := ((3 : ℚ) / ((P - 1 : ℕ) : ℚ)) * (28 / 25 : ℚ) * dE *
      ((Kw.drop l).foldl (fun (acc : ℚ) (q : ℕ) => acc * ((q : ℚ) / ((q - 1 : ℕ) : ℚ))) (1 : ℚ))
    let err : ℚ := ((3 : ℚ) / ((P - 1 : ℕ) : ℚ)) * Crat *
      ((Kw.take l).foldl (fun (acc : ℚ) (q : ℕ) => acc * (cRat q * rOutRat q)) (1 : ℚ)) *
      ((Kw.drop l).foldl (fun (acc : ℚ) (q : ℕ) => acc * rOutRat q) (1 : ℚ))
    decide (main + err ≤ (98 / 100 : ℚ))

def checkAllLarge : Bool :=
  [(10, 6), (11, 8), (12, 10), (13, 13)].all (fun (n, l) => checkLargeOne 5 (4 / 5) (4355 / 1000) Q5ge5 n l) &&
  [(9, 4), (10, 6), (11, 7), (12, 9), (13, 11), (14, 14)].all (fun (n, l) => checkLargeOne 7 1 (3523 / 1000) Q7ge5 n l)

theorem all_large_ok : checkAllLarge = true := by decide +kernel

lemma gOut_le_rOutRat {q : ℕ} (hq : q ∈ abTable.map Prod.fst) : gOut q ≤ (rOutRat q : ℝ) := by
  have hall := abTable_ok
  unfold checkAbTable at hall
  rw [List.all_eq_true] at hall
  have hfind : ∃ a b, lookupAB q = (a, b) ∧ a > 0 ∧ q ≥ 2 ∧
      a ^ 5 ≤ q ^ 2 * 1000 ^ 5 ∧ q ^ 2 * 1000 ^ 5 ≤ b ^ 5 := by
    -- Direct case split on the 16 elements of abTable
    simp only [abTable, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (dsimp [lookupAB, abTable]; refine ⟨_, _, rfl, by decide, by decide, by decide, by decide⟩)
  rcases hfind with ⟨a, b, hlu, hapos, hq2, hlo, hhi⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have haposR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr hapos
  have hq5 : ((q : ℝ) ^ ((2 / 5 : ℝ))) ^ 5 = (q : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]; norm_num
  have hloR : ((a : ℝ) / 1000) ^ 5 ≤ ((q : ℝ) ^ ((2 / 5 : ℝ))) ^ 5 := by
    rw [div_pow, hq5, div_le_iff₀ (by norm_num)]
    exact_mod_cast hlo
  have hhiR : ((q : ℝ) ^ ((2 / 5 : ℝ))) ^ 5 ≤ ((b : ℝ) / 1000) ^ 5 := by
    rw [div_pow, hq5, le_div_iff₀ (by norm_num)]
    exact_mod_cast hhi
  have hq_ge : (a : ℝ) / 1000 ≤ (q : ℝ) ^ ((2 / 5 : ℝ)) := by
    by_contra h; push Not at h
    have := pow_lt_pow_left₀ h (Real.rpow_nonneg hqpos.le _) (by decide : 5 ≠ 0)
    linarith
  have hq_le : (q : ℝ) ^ ((2 / 5 : ℝ)) ≤ (b : ℝ) / 1000 := by
    by_contra h; push Not at h
    have := pow_lt_pow_left₀ h (by positivity) (by decide : 5 ≠ 0)
    linarith
  have ht1 : (q : ℝ) ^ (-(2 / 5 : ℝ)) ≤ 1000 / (a : ℝ) := by
    rw [Real.rpow_neg hqpos.le, show (1000 : ℝ) / (a : ℝ) = ((a : ℝ) / 1000)⁻¹ by field_simp [haposR.ne']]
    exact inv_anti₀ (by positivity) hq_ge
  have ht2 : (q : ℝ) ^ ((2 / 5 : ℝ)) / ((q - 1 : ℕ) : ℝ) ≤ (b : ℝ) / (1000 * ((q - 1 : ℕ) : ℝ)) := by
    rw [show (b : ℝ) / (1000 * ((q - 1 : ℕ) : ℝ)) = ((b : ℝ) / 1000) / ((q - 1 : ℕ) : ℝ) by ring]
    exact div_le_div_of_nonneg_right hq_le (Nat.cast_nonneg _)
  have hr : (rOutRat q : ℝ) = 1000 / (a : ℝ) + (b : ℝ) / (1000 * ((q - 1 : ℕ) : ℝ)) := by
    unfold rOutRat; rw [hlu]; push_cast; rfl
  unfold gOut; linarith

lemma sqrt_cFactor_le_cRat (q : ℕ) : Real.sqrt (cFactor q) ≤ (cRat q : ℝ) := by
  unfold cFactor cRat
  by_cases h2 : q = 2
  · subst h2; rw [if_pos rfl, if_pos (by decide)]; rw [Real.sqrt_le_iff]; constructor <;> norm_num
  · by_cases h3 : q = 3
    · subst h3; rw [if_neg (by decide), if_pos rfl, if_neg (by decide), if_pos (by decide)]
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    · rw [if_neg h2, if_neg h3, if_neg (by simp [h2]), if_neg (by simp [h3])]
      rw [Real.sqrt_le_iff]; constructor <;> norm_num

lemma sqrt_cFactor_mul_gOut_le_one {q : ℕ} (hq : 11 ≤ q) :
    Real.sqrt (cFactor q) * gOut q ≤ 1 := by
  have h1 : Real.sqrt (cFactor q) ≤ (1415 / 1000 : ℝ) := by
    have := sqrt_cFactor_le_cRat q
    unfold cRat at this
    rw [if_neg (by simp; omega), if_neg (by simp; omega)] at this
    simpa using this
  have h2 : gOut q ≤ (rOutRat 11 : ℝ) :=
    (gOut_antitone (by decide : 3 ≤ 11) hq).trans (gOut_le_rOutRat (by decide))
  have h3 : (1415 / 1000 : ℝ) * (rOutRat 11 : ℝ) ≤ 1 := by
    unfold rOutRat lookupAB abTable; norm_num
  calc Real.sqrt (cFactor q) * gOut q
    ≤ (1415 / 1000 : ℝ) * (rOutRat 11 : ℝ) := mul_le_mul h1 h2 (gOut_nonneg q) (by norm_num)
    _ ≤ 1 := h3

lemma C5_bound : Real.sqrt (63 / 10) * Real.sqrt (cFactor 5) * ((5 : ℝ) / 3) ^ ((2 / 5 : ℝ)) ≤ (4355 / 1000 : ℝ) := by
  have hc5 : cFactor 5 = 2 := by unfold cFactor; norm_num
  rw [hc5]
  have hnn : 0 ≤ Real.sqrt (63 / 10) * Real.sqrt 2 * ((5 : ℝ) / 3) ^ ((2 / 5 : ℝ)) := by positivity
  have hpow : (Real.sqrt (63 / 10) * Real.sqrt 2 * ((5 : ℝ) / 3) ^ ((2 / 5 : ℝ))) ^ 10 ≤ ((4355 / 1000 : ℝ)) ^ 10 := by
    rw [mul_pow, mul_pow]
    have h1 : (Real.sqrt (63 / 10)) ^ 10 = (63 / 10 : ℝ) ^ 5 := by
      rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    have h2 : (Real.sqrt 2) ^ 10 = (2 : ℝ) ^ 5 := by
      rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    have h3 : (((5 : ℝ) / 3) ^ ((2 / 5 : ℝ))) ^ 10 = ((5 : ℝ) / 3) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h1, h2, h3]; norm_num
  by_contra hlt; push Not at hlt
  have := pow_lt_pow_left₀ hlt (by norm_num) (by decide : 10 ≠ 0)
  linarith

lemma C7_bound : Real.sqrt (63 / 10) * ((7 : ℝ) / 3) ^ ((2 / 5 : ℝ)) ≤ (3523 / 1000 : ℝ) := by
  have hpow : (Real.sqrt (63 / 10) * ((7 : ℝ) / 3) ^ ((2 / 5 : ℝ))) ^ 10 ≤ ((3523 / 1000 : ℝ)) ^ 10 := by
    rw [mul_pow]
    have h1 : (Real.sqrt (63 / 10)) ^ 10 = (63 / 10 : ℝ) ^ 5 := by
      rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    have h3 : (((7 : ℝ) / 3) ^ ((2 / 5 : ℝ))) ^ 10 = ((7 : ℝ) / 3) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h1, h3]; norm_num
  by_contra hlt; push Not at hlt
  have := pow_lt_pow_left₀ hlt (by norm_num) (by decide : 10 ≠ 0)
  linarith

/-! ### Complete recipient_large_n theorem -/

lemma foldl_mul_eq_prod {α : Type*} [CommMonoid α] (l : List ℕ) (f : ℕ → α) (init : α) :
    l.foldl (fun acc q => acc * f q) init = init * (l.map f).prod := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]
    rw [mul_assoc]

lemma list_prod_le_prod_of_pointwise {l1 l2 : List ℕ} {f g : ℕ → ℝ}
    (hlen : l1.length = l2.length)
    (hf_nn : ∀ q ∈ l1, 0 ≤ f q)
    (hpt : ∀ i (h1 : i < l1.length) (h2 : i < l2.length), f l1[i] ≤ g l2[i]) :
    (l1.map f).prod ≤ (l2.map g).prod := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases l2 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.map_cons, List.prod_cons]
      have h0 : f x ≤ g y := hpt 0 (by simp) (by simp)
      have htail : (xs.map f).prod ≤ (ys.map g).prod :=
        ih hlen (fun q hq => hf_nn q (by simp [hq])) fun i hi1 hi2 =>
          hpt (i + 1) (by simp [hi1]) (by simp [hi2])
      have hx_nn : 0 ≤ f x := hf_nn x (by simp)
      have hxs_nn : 0 ≤ (xs.map f).prod := List.prod_nonneg (by intro r hr; rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩; exact hf_nn q (by simp [hq]))
      exact mul_le_mul h0 htail hxs_nn (hx_nn.trans h0)

def consecutivePrimes (l : List ℕ) : Bool :=
  match l with
  | [] => true
  | [_] => true
  | a :: b :: rest =>
      ((List.range b).all fun x => x ≤ a || !decide (Nat.Prime x)) && consecutivePrimes (b :: rest)

theorem Q5ge5_consec : consecutivePrimes Q5ge5 = true := by decide +kernel
theorem Q7ge5_consec : consecutivePrimes Q7ge5 = true := by decide +kernel

lemma consecutivePrimes_step {l : List ℕ} (hcon : consecutivePrimes l = true) :
    ∀ i (h1 : i + 1 < l.length) (x : ℕ), x.Prime → l[i] < x → l[i + 1] ≤ x := by
  induction l with
  | nil => intro i h1; simp at h1
  | cons a rest ih =>
    cases rest with
    | nil => intro i h1; simp at h1
    | cons b tail =>
      simp only [consecutivePrimes, Bool.and_eq_true] at hcon
      intro i h1 x hx hlt
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt ⊢
        by_contra hltb
        push Not at hltb
        have hall := List.all_eq_true.mp hcon.1 x (List.mem_range.mpr hltb)
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hall
        rcases hall with hle | hnp
        · omega
        · exact hnp hx
      | succ j =>
        exact ih hcon.2 j (by simp at h1 ⊢; omega) x hx hlt

lemma sorted_primes_ge_rest {rest R : List ℕ} (hcon : consecutivePrimes rest = true)
    (hR_sort : R.Pairwise (· < ·)) (hR_prime : ∀ q ∈ R, q.Prime)
    (h0 : ∀ h1 : 0 < rest.length, ∀ h2 : 0 < R.length, rest[0] ≤ R[0]) :
    ∀ i (h1 : i < rest.length) (h2 : i < R.length), rest[i] ≤ R[i] := by
  intro i
  induction i with
  | zero => intro h1 h2; exact h0 h1 h2
  | succ i ih =>
    intro h1 h2
    have hi_le : rest[i] ≤ R[i] := ih (by omega) (by omega)
    have hR_lt : R[i] < R[i + 1] := List.pairwise_iff_getElem.mp hR_sort i (i + 1) (by omega) h2 (by omega)
    have hprime : R[i + 1].Prime := hR_prime _ (List.getElem_mem h2)
    exact consecutivePrimes_step hcon i h1 R[i + 1] hprime (lt_of_le_of_lt hi_le hR_lt)

lemma prod_add_powerset {S : Finset ℕ} (a b : ℕ → ℝ) :
    ∑ T ∈ S.powerset, (∏ q ∈ T, a q) * (∏ q ∈ S \ T, b q) = ∏ q ∈ S, (a q + b q) :=
  (Finset.prod_add a b S).symm

lemma sum_rankin_le {P E v : ℕ} (hP : P = 5 ∨ P = 7)
    (hE_eq : E = if P = 5 then 5 else 1) (_hv : 0 < v)
    (hcop_Ev : Nat.Coprime E v)
    (hB2 : ∀ W X, B_func W X ≤ 2)
    (hBp36 : ∀ W, 0 < W → ∀ X, 1 ≤ X → B_func W X ≤ (28 / 25 : ℝ) * delta W +
      (Ct23 (Nat.gcd W 6) * (28 / 25 : ℝ) * ((2 ^ (W.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ)) *
        (1 + (1 / 3 : ℝ) * Real.log X) / X)
    (hB_anti : ∀ W1 W2, W1 ∣ W2 → ∀ X, B_func W2 X ≤ B_func W1 X)
    (hKL_dvd : ∀ L, L ∣ rad v → rad v / L ∣ jOf v L)
    (hrad_sq : Squarefree (rad v))
    (_hrad_pf : (rad v).primeFactors = v.primeFactors)
    (hrad_self : ∀ n, 0 < n → Squarefree n → rad n = n)
    (htot_prod : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → (∏ q ∈ S, q).totient = ∏ q ∈ S, (q - 1))
    (hdelta_mul : ∀ a b, Nat.Coprime a b → delta (a * b) = delta a * delta b)
    (J : Finset ℕ) (hJ : J ⊆ (rad v).primeFactors) :
    let K := rad v
    let C_P : ℝ := Real.sqrt (63 / 10) * (∏ q ∈ E.primeFactors, Real.sqrt (cFactor q)) * ((P : ℝ) / 3) ^ ((2 / 5 : ℝ))
    (3 / ((P - 1 : ℕ) : ℝ)) *
      (∑ L ∈ K.divisors.erase K, (1 / (L.totient : ℝ)) * B_func (E * K) ((3 * (jOf v L : ℝ)) / ((P : ℝ) * (L : ℝ)))) ≤
    (3 / ((P - 1 : ℕ) : ℝ)) * (28 / 25 : ℝ) * delta E * (∏ q ∈ K.primeFactors \ J, (q : ℝ) / ((q - 1 : ℕ) : ℝ)) +
    (3 / ((P - 1 : ℕ) : ℝ)) * C_P * (∏ q ∈ J, Real.sqrt (cFactor q) * gOut q) * (∏ q ∈ K.primeFactors \ J, gOut q) := by
  intro K C_P
  have hPpos : 0 < P := by rcases hP with rfl | rfl <;> decide
  have hEpos : 0 < E := by rw [hE_eq]; split_ifs <;> decide
  have hKpos : 0 < K := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  let Jprod := ∏ q ∈ J, q
  have hJ_primes : ∀ q ∈ J, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (hJ hq)
  have hJpos : 0 < Jprod := Finset.prod_pos fun q hq => (hJ_primes q hq).pos
  have hJ_dvd_K : Jprod ∣ K := by
    have h1 : Jprod ∣ rad K := Finset.prod_dvd_prod_of_subset J K.primeFactors id hJ
    rwa [hrad_self K hKpos hrad_sq] at h1
  let W := E * Jprod
  have hWpos : 0 < W := Nat.mul_pos hEpos hJpos
  have hW_dvd : W ∣ E * K := mul_dvd_mul_left E hJ_dvd_K
  have hcop_EK : Nat.Coprime E K := by
    unfold K rad
    exact Nat.Coprime.prod_right fun q hq => hcop_Ev.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hq)
  have hcop_EJ : Nat.Coprime E Jprod := hcop_EK.coprime_dvd_right hJ_dvd_K
  have hJ_pf : Jprod.primeFactors = J := by
    ext q; simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq, hdvd, _⟩
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd
      have heq := (Nat.prime_dvd_prime_iff_eq hq (hJ_primes r hr)).mp hqr
      rwa [heq]
    · intro hqJ; exact ⟨hJ_primes q hqJ, Finset.dvd_prod_of_mem id hqJ, hJpos.ne'⟩
  have hW_pf : W.primeFactors = E.primeFactors ∪ J := by
    rw [Nat.primeFactors_mul hEpos.ne' hJpos.ne', hJ_pf]
  have hdisj_EJ : Disjoint E.primeFactors J := by
    rw [Finset.disjoint_left]; intro q hqE hqJ
    have hqp := Nat.prime_of_mem_primeFactors hqE
    have h1 : q ∣ Nat.gcd E Jprod := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqE) (Finset.dvd_prod_of_mem id hqJ)
    rw [hcop_EJ.gcd_eq_one] at h1; exact hqp.not_dvd_one h1
  have hB_nn : ∀ L, 0 ≤ (1 / (L.totient : ℝ)) * B_func (E * K) ((3 * (jOf v L : ℝ)) / ((P : ℝ) * (L : ℝ))) := by
    intro L
    refine mul_nonneg (by positivity) ?_
    unfold B_func; split_ifs
    · exact le_refl 0
    · refine mul_nonneg (by positivity) ?_
      unfold F_func
      exact Finset.sum_nonneg fun s hs => by
        unfold delta
        exact div_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  -- Extend sum from K.divisors.erase K to K.divisors and apply B_func_rankin_bound!
  have hsum_step : ∑ L ∈ K.divisors.erase K, (1 / (L.totient : ℝ)) * B_func (E * K) ((3 * (jOf v L : ℝ)) / ((P : ℝ) * (L : ℝ))) ≤
      (28 / 25 : ℝ) * delta W * (∑ L ∈ K.divisors, (1 : ℝ) / (L.totient : ℝ)) +
      C_P * (∏ q ∈ J, Real.sqrt (cFactor q)) *
        (∑ L ∈ K.divisors, (1 / (L.totient : ℝ)) * (((L : ℝ) ^ 2 / (K : ℝ)) ^ ((2 / 5 : ℝ)))) := by
    have h1 : ∑ L ∈ K.divisors.erase K, (1 / (L.totient : ℝ)) * B_func (E * K) ((3 * (jOf v L : ℝ)) / ((P : ℝ) * (L : ℝ))) ≤
        ∑ L ∈ K.divisors, (1 / (L.totient : ℝ)) * B_func (E * K) ((3 * (jOf v L : ℝ)) / ((P : ℝ) * (L : ℝ))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun L _ _ => hB_nn L
    have h2 : ∑ L ∈ K.divisors, (1 / (L.totient : ℝ)) * B_func (E * K) ((3 * (jOf v L : ℝ)) / ((P : ℝ) * (L : ℝ))) ≤
        ∑ L ∈ K.divisors,
          ((28 / 25 : ℝ) * delta W * ((1 : ℝ) / (L.totient : ℝ)) +
           C_P * (∏ q ∈ J, Real.sqrt (cFactor q)) * ((1 / (L.totient : ℝ)) * (((L : ℝ) ^ 2 / (K : ℝ)) ^ ((2 / 5 : ℝ))))) := by
      refine Finset.sum_le_sum fun L hL => ?_
      have hLK : L ∣ K := Nat.dvd_of_mem_divisors hL
      have hLpos : 0 < L := Nat.pos_of_mem_divisors hL
      have hjpos : 0 < jOf v L := Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos _
      set X : ℝ := (3 * (jOf v L : ℝ)) / ((P : ℝ) * (L : ℝ))
      have hXpos : 0 < X := by dsimp [X]; positivity
      have hB_le : B_func (E * K) X ≤ (28 / 25 : ℝ) * delta W +
          Real.sqrt (63 / 10) * (∏ q ∈ W.primeFactors, Real.sqrt (cFactor q)) * X ^ (-(2 / 5 : ℝ)) :=
        (hB_anti W (E * K) hW_dvd X).trans (B_func_rankin_bound hWpos hXpos (hB2 W X) (hBp36 W hWpos X))
      have hX_ge : (3 * (K : ℝ)) / ((P : ℝ) * (L : ℝ) ^ 2) ≤ X := by
        have hKL_le : K / L ≤ jOf v L := Nat.le_of_dvd hjpos (hKL_dvd L hLK)
        have hKL_R : (K : ℝ) / (L : ℝ) ≤ (jOf v L : ℝ) := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hLpos)]
          have : K = (K / L) * L := (Nat.div_mul_cancel hLK).symm
          have h1 : (K : ℝ) = ((K / L : ℕ) : ℝ) * (L : ℝ) := by exact_mod_cast this
          have h2 : ((K / L : ℕ) : ℝ) ≤ (jOf v L : ℝ) := by exact_mod_cast hKL_le
          nlinarith [show (0 : ℝ) < (L : ℝ) from Nat.cast_pos.mpr hLpos]
        dsimp [X]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : 3 * (K : ℝ) ≤ 3 * (jOf v L : ℝ) * (L : ℝ) := by
          have := (div_le_iff₀ (Nat.cast_pos.mpr hLpos)).mp hKL_R; linarith
        nlinarith [show (0 : ℝ) < (P : ℝ) * (L : ℝ) by positivity]
      have hX_pow : X ^ (-(2 / 5 : ℝ)) ≤ ((P : ℝ) / 3) ^ ((2 / 5 : ℝ)) * (((L : ℝ) ^ 2 / (K : ℝ)) ^ ((2 / 5 : ℝ))) := by
        have h1 : X ^ (-(2 / 5 : ℝ)) ≤ ((3 * (K : ℝ)) / ((P : ℝ) * (L : ℝ) ^ 2)) ^ (-(2 / 5 : ℝ)) := by
          rw [Real.rpow_neg hXpos.le, Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_le_rpow (by positivity) hX_ge (by norm_num))
        have h2 : ((3 * (K : ℝ)) / ((P : ℝ) * (L : ℝ) ^ 2)) ^ (-(2 / 5 : ℝ)) =
            (((P : ℝ) / 3) * ((L : ℝ) ^ 2 / (K : ℝ))) ^ ((2 / 5 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
          congr 1; field_simp [(Nat.cast_pos.mpr hPpos).ne', (Nat.cast_pos.mpr hKpos).ne', (Nat.cast_pos.mpr hLpos).ne']
        rw [h2, Real.mul_rpow (by positivity) (by positivity)] at h1
        exact h1
      have hW_prod : ∏ q ∈ W.primeFactors, Real.sqrt (cFactor q) =
          (∏ q ∈ E.primeFactors, Real.sqrt (cFactor q)) * (∏ q ∈ J, Real.sqrt (cFactor q)) := by
        rw [hW_pf, Finset.prod_union hdisj_EJ]
      have hterm : B_func (E * K) X ≤ (28 / 25 : ℝ) * delta W +
          C_P * (∏ q ∈ J, Real.sqrt (cFactor q)) * (((L : ℝ) ^ 2 / (K : ℝ)) ^ ((2 / 5 : ℝ))) := by
        have hnn : 0 ≤ Real.sqrt (63 / 10) * (∏ q ∈ W.primeFactors, Real.sqrt (cFactor q)) :=
          mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
        have hmul := mul_le_mul_of_nonneg_left hX_pow hnn
        rw [hW_prod] at hmul hB_le
        dsimp [C_P]
        linarith
      have hmulL := mul_le_mul_of_nonneg_left hterm (by positivity : (0 : ℝ) ≤ 1 / (L.totient : ℝ))
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
    exact h1.trans h2
  -- Evaluate the two divisor sums via powerset bijection!
  have hbij_div : ∀ F : ℕ → ℝ, ∑ L ∈ K.divisors, F L = ∑ S ∈ K.primeFactors.powerset, F (∏ q ∈ S, q) := by
    intro F
    refine Finset.sum_bij (fun L _ => L.primeFactors) ?_ ?_ ?_ ?_
    · intro L hL; rw [Finset.mem_powerset]; intro q hq
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hq, dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_divisors hL), hKpos.ne'⟩
    · intro L1 hL1 L2 hL2 heq
      rw [← hrad_self L1 (Nat.pos_of_mem_divisors hL1) (hrad_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hL1)),
          ← hrad_self L2 (Nat.pos_of_mem_divisors hL2) (hrad_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hL2))]
      unfold rad; rw [heq]
    · intro S hS; rw [Finset.mem_powerset] at hS
      refine ⟨∏ q ∈ S, q, ?_, ?_⟩
      · rw [Nat.mem_divisors]; refine ⟨?_, hKpos.ne'⟩
        have h1 : ∏ q ∈ S, q ∣ rad K := Finset.prod_dvd_prod_of_subset S K.primeFactors id hS
        rwa [hrad_self K hKpos hrad_sq] at h1
      · ext q; simp only [Nat.mem_primeFactors]
        have hpos : 0 < ∏ r ∈ S, r := Finset.prod_pos fun r hr => (Nat.prime_of_mem_primeFactors (hS hr)).pos
        constructor
        · rintro ⟨hq, hdvd, _⟩
          obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd
          have heq := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (hS hr))).mp hqr
          rwa [heq]
        · intro hqS; exact ⟨Nat.prime_of_mem_primeFactors (hS hqS), Finset.dvd_prod_of_mem id hqS, hpos.ne'⟩
    · intro L hL
      congr 1
      exact (hrad_self L (Nat.pos_of_mem_divisors hL) (hrad_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hL))).symm
  -- Sum 1: delta W * ∑ 1/L.totient = delta E * ∏_{q ∈ K.pf \ J} q/(q-1)
  have hsum1 : delta W * (∑ L ∈ K.divisors, (1 : ℝ) / (L.totient : ℝ)) =
      delta E * ∏ q ∈ K.primeFactors \ J, (q : ℝ) / ((q - 1 : ℕ) : ℝ) := by
    rw [hbij_div]
    have hS_eq : ∑ S ∈ K.primeFactors.powerset, (1 : ℝ) / ((∏ q ∈ S, q).totient : ℝ) =
        ∏ q ∈ K.primeFactors, (q : ℝ) / ((q - 1 : ℕ) : ℝ) := by
      have h1 : ∀ S ∈ K.primeFactors.powerset, (1 : ℝ) / ((∏ q ∈ S, q).totient : ℝ) =
          ∏ q ∈ S, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := fun S hS => by
        rw [htot_prod S (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hq)),
            Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
        simp only [one_div]
      rw [Finset.sum_congr rfl h1, ← Finset.prod_one_add]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqm1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by have := hqp.two_le; omega : 1 ≤ q)]; simp
      have hpos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hqp.two_le; omega)
      rw [hqm1] at hpos ⊢; field_simp [hpos.ne']; ring
    rw [hS_eq, hdelta_mul E Jprod hcop_EJ]
    have hdJ : delta Jprod = ∏ q ∈ J, ((q - 1 : ℕ) : ℝ) / (q : ℝ) := by
      unfold delta
      rw [htot_prod J hJ_primes]
      dsimp [Jprod]; push_cast; rw [Finset.prod_div_distrib]
    rw [hdJ, ← Finset.prod_sdiff hJ]
    have hcancel : (∏ q ∈ J, ((q - 1 : ℕ) : ℝ) / (q : ℝ)) * (∏ q ∈ J, (q : ℝ) / ((q - 1 : ℕ) : ℝ)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun q hq => ?_
      have hqp := hJ_primes q hq
      have h1 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hqp.pos).ne'
      have h2 : ((q - 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by have := hqp.two_le; omega)).ne'
      field_simp [h1, h2]
    calc delta E * (∏ q ∈ J, ((q - 1 : ℕ) : ℝ) / (q : ℝ)) *
          ((∏ q ∈ K.primeFactors \ J, (q : ℝ) / ((q - 1 : ℕ) : ℝ)) * ∏ q ∈ J, (q : ℝ) / ((q - 1 : ℕ) : ℝ))
      = delta E * (∏ q ∈ K.primeFactors \ J, (q : ℝ) / ((q - 1 : ℕ) : ℝ)) *
          ((∏ q ∈ J, ((q - 1 : ℕ) : ℝ) / (q : ℝ)) * ∏ q ∈ J, (q : ℝ) / ((q - 1 : ℕ) : ℝ)) := by ring
      _ = delta E * ∏ q ∈ K.primeFactors \ J, (q : ℝ) / ((q - 1 : ℕ) : ℝ) := by rw [hcancel, mul_one]
  -- Sum 2: ∑ (1/L.totient) * (L^2 / K)^(2/5) = ∏_{q ∈ K.pf} gOut q!
  have hsum2 : ∑ L ∈ K.divisors, (1 / (L.totient : ℝ)) * (((L : ℝ) ^ 2 / (K : ℝ)) ^ ((2 / 5 : ℝ))) =
      ∏ q ∈ K.primeFactors, gOut q := by
    rw [hbij_div]
    have hterm_eq : ∀ S ∈ K.primeFactors.powerset,
        (1 / ((∏ q ∈ S, q).totient : ℝ)) * ((((∏ q ∈ S, q : ℕ) : ℝ) ^ 2 / (K : ℝ)) ^ ((2 / 5 : ℝ))) =
          (∏ q ∈ S, (q : ℝ) ^ ((2 / 5 : ℝ)) / ((q - 1 : ℕ) : ℝ)) *
          (∏ q ∈ K.primeFactors \ S, (q : ℝ) ^ (-(2 / 5 : ℝ))) := by
      intro S hS
      have hSsub : S ⊆ K.primeFactors := Finset.mem_powerset.mp hS
      have hSp : ∀ q ∈ S, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (hSsub hq)
      have hKprod : (K : ℝ) = (∏ q ∈ K.primeFactors \ S, (q : ℝ)) * (∏ q ∈ S, (q : ℝ)) := by
        have h1 : K = ∏ q ∈ K.primeFactors, q := (hrad_self K hKpos hrad_sq).symm
        conv_lhs => rw [h1, ← Finset.prod_sdiff hSsub]
        push_cast; rfl
      have hSpos : (0 : ℝ) < ∏ q ∈ S, (q : ℝ) := Finset.prod_pos fun q hq => Nat.cast_pos.mpr (hSp q hq).pos
      have hDpos : (0 : ℝ) < ∏ q ∈ K.primeFactors \ S, (q : ℝ) :=
        Finset.prod_pos fun q hq => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos
      have hfrac : (((∏ q ∈ S, q : ℕ) : ℝ) ^ 2 / (K : ℝ)) =
          (∏ q ∈ S, (q : ℝ)) * (∏ q ∈ K.primeFactors \ S, (q : ℝ))⁻¹ := by
        rw [hKprod, Nat.cast_prod]; field_simp [hSpos.ne', hDpos.ne']
      have hprod_rpow : ∀ (T : Finset ℕ) (r : ℝ), (∏ q ∈ T, (q : ℝ)) ^ r = ∏ q ∈ T, (q : ℝ) ^ r := by
        intro T r
        induction T using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
              Real.mul_rpow (Nat.cast_nonneg a) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _), ih]
      rw [hfrac, Real.mul_rpow hSpos.le (inv_nonneg.mpr hDpos.le), Real.inv_rpow hDpos.le,
          ← Real.rpow_neg hDpos.le, hprod_rpow S _, hprod_rpow (K.primeFactors \ S) _,
          htot_prod S hSp, Nat.cast_prod]
      have hdiv_prod : (1 / ∏ q ∈ S, ((q - 1 : ℕ) : ℝ)) * (∏ q ∈ S, (q : ℝ) ^ ((2 / 5 : ℝ))) =
          ∏ q ∈ S, (q : ℝ) ^ ((2 / 5 : ℝ)) / ((q - 1 : ℕ) : ℝ) := by
        rw [one_div_mul_eq_div, Finset.prod_div_distrib]
      rw [← mul_assoc, hdiv_prod]
    rw [Finset.sum_congr rfl hterm_eq, prod_add_powerset]
    refine Finset.prod_congr rfl fun q _ => by unfold gOut; ring
  rw [mul_assoc (28 / 25 : ℝ), hsum1, hsum2, ← Finset.prod_sdiff hJ] at hsum_step
  have hstep_rew : (28 / 25 : ℝ) * (delta E * ∏ q ∈ K.primeFactors \ J, (q : ℝ) / ((q - 1 : ℕ) : ℝ)) +
      C_P * (∏ q ∈ J, Real.sqrt (cFactor q)) * ((∏ q ∈ K.primeFactors \ J, gOut q) * ∏ q ∈ J, gOut q) =
      (28 / 25 : ℝ) * delta E * (∏ q ∈ K.primeFactors \ J, (q : ℝ) / ((q - 1 : ℕ) : ℝ)) +
      C_P * (∏ q ∈ J, Real.sqrt (cFactor q) * gOut q) * (∏ q ∈ K.primeFactors \ J, gOut q) := by
    rw [Finset.prod_mul_distrib]; ring
  rw [hstep_rew] at hsum_step
  have hPfac_nn : (0 : ℝ) ≤ 3 / ((P - 1 : ℕ) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_step hPfac_nn
  linarith

lemma list_split_23 (xs : List ℕ) (hxs : xs.Pairwise (· < ·)) (hall : ∀ q ∈ xs, q = 2 ∨ q = 3 ∨ 5 ≤ q) :
    xs = (if 2 ∈ xs then [2] else []) ++ (if 3 ∈ xs then [3] else []) ++ xs.filter (fun q => decide (5 ≤ q)) := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rw [List.pairwise_cons] at hxs
    have ha := hall a (by simp)
    rcases ha with rfl | rfl | ha5
    · have h2not : 2 ∉ tl := fun h => by have := hxs.1 2 h; omega
      have h3iff : (3 ∈ (2 :: tl)) ↔ (3 ∈ tl) := by simp
      simp only [List.mem_cons, true_or, ↓reduceIte, h3iff, List.filter_cons,
        show decide (5 ≤ 2) = false by decide, Bool.false_eq_true]
      have hrec := ih hxs.2 (fun q hq => hall q (by simp [hq]))
      rw [if_neg h2not] at hrec; simpa using hrec
    · have h2not : 2 ∉ (3 :: tl) := by
        intro h
        rcases List.mem_cons.mp h with h | h
        · omega
        · have := hxs.1 2 h; omega
      have h3not : 3 ∉ tl := fun h => by have := hxs.1 3 h; omega
      simp only [h2not, ↓reduceIte, List.mem_cons, true_or, List.filter_cons,
        show decide (5 ≤ 3) = false by decide, Bool.false_eq_true]
      have hrec := ih hxs.2 (fun q hq => hall q (by simp [hq]))
      have h2not_tl : 2 ∉ tl := fun h => h2not (by simp [h])
      rw [if_neg h2not_tl, if_neg h3not] at hrec; simpa using hrec
    · have h2not : 2 ∉ (a :: tl) := by
        intro h
        rcases List.mem_cons.mp h with h | h
        · omega
        · have := hxs.1 2 h; omega
      have h3not : 3 ∉ (a :: tl) := by
        intro h
        rcases List.mem_cons.mp h with h | h
        · omega
        · have := hxs.1 3 h; omega
      have hfilt_all : (a :: tl).filter (fun q => decide (5 ≤ q)) = a :: tl := by
        rw [List.filter_eq_self]
        intro q hq; simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ha5
        · have := hxs.1 q hq; omega
      rw [if_neg h2not, if_neg h3not, hfilt_all]; simp

lemma recipient_large_n_rat_check {P m lM : ℕ} (hP : P = 5 ∨ P = 7) (h2 h3 : Bool)
    (hmem_nl : (m, lM) ∈ (if P = 5 then [(10, 6), (11, 8), (12, 10), (13, 13)]
      else [(9, 4), (10, 6), (11, 7), (12, 9), (13, 11), (14, 14)])) :
    let ks := (if h2 then [2] else []) ++ (if h3 then [3] else [])
    let rest := if P = 5 then Q5ge5 else Q7ge5
    let Kw := ks ++ rest.take (m - ks.length)
    (3 / ((P - 1 : ℕ) : ℝ)) * (28 / 25 : ℝ) * (if P = 5 then (4 / 5 : ℝ) else 1) *
      ((Kw.drop lM).map (fun (q : ℕ) => (q : ℝ) / ((q - 1 : ℕ) : ℝ))).prod +
    (3 / ((P - 1 : ℕ) : ℝ)) * (if P = 5 then (4355 / 1000 : ℝ) else 3523 / 1000) *
      ((Kw.take lM).map (fun (q : ℕ) => (cRat q : ℝ) * (rOutRat q : ℝ))).prod *
      ((Kw.drop lM).map (fun (q : ℕ) => (rOutRat q : ℝ))).prod ≤ 98 / 100 := by
  intro ks rest Kw
  have hall := all_large_ok
  unfold checkAllLarge at hall
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hall
  have hone : checkLargeOne P (if P = 5 then (4 / 5 : ℚ) else 1) (if P = 5 then (4355 / 1000 : ℚ) else 3523 / 1000) rest m lM = true := by
    rcases hP with rfl | rfl
    · simpa [rest] using hall.1 (m, lM) (by simpa using hmem_nl)
    · simpa [rest] using hall.2 (m, lM) (by simpa using hmem_nl)
  unfold checkLargeOne at hone
  rw [List.all_eq_true] at hone
  have hpair_mem : (h2, h3) ∈ [(false, false), (true, false), (false, true), (true, true)] := by
    cases h2 <;> cases h3 <;> decide
  have hq_le := of_decide_eq_true (hone (h2, h3) hpair_mem)
  rw [foldl_mul_eq_prod, foldl_mul_eq_prod, foldl_mul_eq_prod, one_mul, one_mul, one_mul] at hq_le
  have hqR : (((3 / ((P - 1 : ℕ) : ℚ)) * (28 / 25) * (if P = 5 then (4 / 5 : ℚ) else 1) *
        ((Kw.drop lM).map (fun (q : ℕ) => (q : ℚ) / ((q - 1 : ℕ) : ℚ))).prod +
      (3 / ((P - 1 : ℕ) : ℚ)) * (if P = 5 then (4355 / 1000 : ℚ) else 3523 / 1000) *
        ((Kw.take lM).map (fun (q : ℕ) => cRat q * rOutRat q)).prod *
        ((Kw.drop lM).map rOutRat).prod : ℚ) : ℝ) ≤ ((98 / 100 : ℚ) : ℝ) := by
    exact_mod_cast hq_le
  have hcast_dE : ((if P = 5 then (4 / 5 : ℚ) else 1 : ℚ) : ℝ) = if P = 5 then (4 / 5 : ℝ) else 1 := by
    split_ifs <;> norm_num
  have hcast_C : ((if P = 5 then (4355 / 1000 : ℚ) else 3523 / 1000 : ℚ) : ℝ) =
      if P = 5 then (4355 / 1000 : ℝ) else 3523 / 1000 := by
    split_ifs <;> norm_num
  push_cast [List.map_map, Function.comp_def] at hqR
  rw [hcast_dE, hcast_C] at hqR
  simpa [List.map_map, Function.comp_def] using hqR

theorem recipient_large_n {P E v : ℕ} (hP : P = 5 ∨ P = 7)
    (hE_eq : E = if P = 5 then 5 else 1) (hv : 0 < v) (hcop_Ev : Nat.Coprime E v)
    (hlarge : (if P = 5 then 10 else 9) ≤ (rad v).primeFactors.card)
    (hB2 : ∀ W X, B_func W X ≤ 2)
    (hBp36 : ∀ W, 0 < W → ∀ X, 1 ≤ X → B_func W X ≤ (28 / 25 : ℝ) * delta W +
      (Ct23 (Nat.gcd W 6) * (28 / 25 : ℝ) * ((2 ^ (W.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ)) *
        (1 + (1 / 3 : ℝ) * Real.log X) / X)
    (hB_anti : ∀ W1 W2, W1 ∣ W2 → ∀ X, B_func W2 X ≤ B_func W1 X)
    (hKL_dvd : ∀ L, L ∣ rad v → rad v / L ∣ jOf v L)
    (hrad_sq : Squarefree (rad v))
    (hrad_pf : (rad v).primeFactors = v.primeFactors)
    (hrad_self : ∀ n, 0 < n → Squarefree n → rad n = n)
    (htot_prod : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → (∏ q ∈ S, q).totient = ∏ q ∈ S, (q - 1))
    (hdelta_mul : ∀ a b, Nat.Coprime a b → delta (a * b) = delta a * delta b) :
    let K := rad v
    (3 / ((P - 1 : ℕ) : ℝ)) *
      (∑ L ∈ K.divisors.erase K, (1 / (L.totient : ℝ)) * B_func (E * K) ((3 * (jOf v L : ℝ)) / ((P : ℝ) * (L : ℝ)))) ≤
    98 / 100 := by
  intro K
  set n := K.primeFactors.card
  let LK := K.primeFactors.sort (· ≤ ·)
  have hLK_len : LK.length = n := Finset.length_sort _
  have hLK_mem : ∀ q, q ∈ LK ↔ q ∈ K.primeFactors := fun q => Finset.mem_sort _
  have hLK_nodup : LK.Nodup := Finset.sort_nodup _ _
  have hLK_sort : LK.Pairwise (· < ·) := by
    have h1 := Finset.pairwise_sort K.primeFactors (· ≤ ·)
    have h2 := List.nodup_iff_pairwise_ne.mp hLK_nodup
    rw [List.pairwise_iff_getElem] at h1 h2 ⊢
    intro i j hi hj hij; exact lt_of_le_of_ne (h1 i j hi hj hij) (h2 i j hi hj hij)
  -- Choose (cap_n, l_use, dE_rat, C_rat, rest) depending on P and n!
  let capN := if P = 5 then 13 else 14
  let m := min n capN
  let l :=
    if P = 5 then
      if n = 10 then 6 else if n = 11 then 8 else if n = 12 then 10 else n
    else
      if n = 9 then 4 else if n = 10 then 6 else if n = 11 then 7 else if n = 12 then 9 else if n = 13 then 11 else n
  let J := (LK.take l).toFinset
  have hJ_sub : J ⊆ K.primeFactors := by
    intro q hq; exact (hLK_mem q).mp (List.mem_of_mem_take (List.mem_toFinset.mp hq))
  have hrank := sum_rankin_le hP hE_eq hv hcop_Ev hB2 hBp36 hB_anti hKL_dvd hrad_sq hrad_pf
    hrad_self htot_prod hdelta_mul J hJ_sub
  -- Decompose LK = ks_K ++ R_K where ks_K = (LK ∩ {2, 3}), R_K = (LK ≥ 5)
  let h2 : Bool := decide (2 ∈ K.primeFactors)
  let h3 : Bool := decide (3 ∈ K.primeFactors)
  let ks := (if h2 then [2] else []) ++ (if h3 then [3] else [])
  let rest := if P = 5 then Q5ge5 else Q7ge5
  let Kw := ks ++ rest.take (m - ks.length)
  let R_K := LK.filter (fun q => decide (5 ≤ q))
  have hLK_eq_ks : LK = ks ++ R_K := by
    -- Every element of LK is prime, so < 5 implies 2 or 3, and LK is strictly sorted!
    have hlt5 : ∀ q ∈ LK, q < 5 → q = 2 ∨ q = 3 := fun q hq h5 => by
      have hqp := Nat.prime_of_mem_primeFactors ((hLK_mem q).mp hq)
      have := hqp.two_le
      interval_cases q
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hqp (by decide)
    have h1 := list_split_23 LK hLK_sort fun q hq => by
      by_cases h5 : 5 ≤ q
      · exact Or.inr (Or.inr h5)
      · exact (hlt5 q hq (by omega)).imp id Or.inl
    simp only [ks, h2, h3, decide_eq_true_eq, List.append_assoc, R_K] at h1 ⊢
    simpa [hLK_mem] using h1
  -- Key pointwise bound: Kw.length = m, and for every i < m, Kw[i] ≤ LK[i] (with equality on ks!)
  have hget_eq : ∀ {l1 l2 : List ℕ} (heq : l1 = l2) (i : ℕ) (h1 : i < l1.length) (h2 : i < l2.length), l1[i] = l2[i] := by
    rintro l1 _ rfl i h1 h2; rfl
  have hRK_sort : R_K.Pairwise (· < ·) := hLK_sort.filter _
  have hRK_prime : ∀ q ∈ R_K, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors ((hLK_mem q).mp (List.mem_of_mem_filter hq))
  have hcon : consecutivePrimes rest = true := by
    dsimp [rest]; rcases hP with rfl | rfl
    · simp [Q5ge5_consec]
    · simp [Q7ge5_consec]
  have hRK_ge : ∀ i (h1 : i < rest.length) (h2 : i < R_K.length), rest[i] ≤ R_K[i] := by
    refine sorted_primes_ge_rest hcon hRK_sort hRK_prime ?_
    intro h1 h2
    have hmem : R_K[0] ∈ R_K := List.getElem_mem h2
    have h5 : 5 ≤ R_K[0] := by simpa using (List.mem_filter.mp hmem).2
    have hp0 : R_K[0].Prime := hRK_prime _ hmem
    dsimp [rest]
    rcases hP with rfl | rfl
    · simp only [↓reduceIte, Q5ge5, List.getElem_cons_zero]
      have hne5 : R_K[0] ≠ 5 := by
        intro heq
        have h5v : 5 ∣ v := by
          have h5mem : 5 ∈ v.primeFactors := by
            rw [← hrad_pf]
            exact (hLK_mem 5).mp (heq ▸ List.mem_of_mem_filter hmem)
          exact Nat.dvd_of_mem_primeFactors h5mem
        have hE5 : E = 5 := by simp [hE_eq]
        rw [hE5] at hcop_Ev
        have : 5 ∣ Nat.gcd 5 v := Nat.dvd_gcd (dvd_refl 5) h5v
        rw [hcop_Ev.gcd_eq_one] at this; omega
      by_contra hlt; have : R_K[0] = 6 := by omega
      rw [this] at hp0; exact absurd hp0 (by decide)
    · simp only [show (7 : ℕ) ≠ 5 by decide, ↓reduceIte, Q7ge5, List.getElem_cons_zero]
      exact h5
  have hks_le2 : ks.length ≤ 2 := by dsimp [ks]; cases h2 <;> cases h3 <;> decide
  have hm_ge : (if P = 5 then 10 else 9) ≤ m := by
    dsimp [m, capN]; rcases hP with rfl | rfl
    · simp only [↓reduceIte] at hlarge ⊢; omega
    · simp only [show (7 : ℕ) ≠ 5 by decide, ↓reduceIte] at hlarge ⊢; omega
  have hrest_len : capN ≤ rest.length := by
    dsimp [capN, rest]; rcases hP with rfl | rfl <;> decide
  have hKw_len : Kw.length = m := by
    have hml : m - ks.length ≤ rest.length := by
      dsimp [m, capN, rest] at hrest_len ⊢; rcases hP with rfl | rfl <;> simp only [↓reduceIte, show (7 : ℕ) ≠ 5 by decide] at hrest_len ⊢ <;> omega
    dsimp [Kw]
    rw [List.length_append, List.length_take, Nat.min_eq_left hml]
    have hmk : ks.length ≤ m := by
      rcases hP with rfl | rfl <;> simp only [↓reduceIte, show (7 : ℕ) ≠ 5 by decide] at hm_ge <;> omega
    omega
  have hKw_le_LK : ∀ i (h1 : i < m) (h2 : i < LK.length), Kw[i] ≤ LK[i] := by
    intro i h1 h2
    have hiKw : i < Kw.length := by rwa [hKw_len]
    by_cases hiks : i < ks.length
    · have hL1 : Kw[i] = ks[i] := by
        dsimp [Kw]; exact List.getElem_append_left hiks
      have hL2 : LK[i] = ks[i] := by
        rw [hget_eq hLK_eq_ks i h2 (by rw [← hLK_eq_ks]; exact h2)]
        exact List.getElem_append_left hiks
      rw [hL1, hL2]
    · push Not at hiks
      have hlen_sum : LK.length = ks.length + R_K.length := by
        have hlen := congrArg List.length hLK_eq_ks
        rwa [List.length_append] at hlen
      have hL1 : Kw[i] = rest[i - ks.length]'(by
          have : m ≤ rest.length := by dsimp [m]; omega
          omega) := by
        have : Kw[i] = (rest.take (m - ks.length))[i - ks.length]'(by
            have : m ≤ rest.length := by dsimp [m]; omega
            rw [List.length_take]; omega) := by
          dsimp [Kw]; exact List.getElem_append_right hiks
        rw [this, List.getElem_take]
      have hL2 : LK[i] = R_K[i - ks.length]'(by omega) := by
        rw [hget_eq hLK_eq_ks i h2 (by rw [← hLK_eq_ks]; exact h2)]
        exact List.getElem_append_right hiks
      rw [hL1, hL2]
      have hm_rest : m ≤ rest.length := by dsimp [m]; omega
      exact hRK_ge (i - ks.length) (by omega) _
  -- Check that every element of Kw is in abTable!
  have hKw_ab : ∀ q ∈ Kw, q ∈ abTable.map Prod.fst := by
    intro q hq
    dsimp [Kw] at hq
    rcases List.mem_append.mp hq with hqks | hqr
    · have : q = 2 ∨ q = 3 := by
        dsimp [ks] at hqks; cases h2 <;> cases h3 <;> simp at hqks <;> tauto
      rcases this with rfl | rfl <;> decide
    · have hqr' : q ∈ rest := List.mem_of_mem_take hqr
      dsimp [rest] at hqr'
      rcases hP with rfl | rfl
      · have hdec : ∀ x ∈ Q5ge5, x ∈ abTable.map Prod.fst := by decide
        exact hdec q (by simpa using hqr')
      · have hdec : ∀ x ∈ Q7ge5, x ∈ abTable.map Prod.fst := by decide
        exact hdec q (by simpa using hqr')
  -- Check that for i ≥ ks.length, Kw[i] ≥ 5 (so gOut_antitone applies!)
  have hKw_ge5 : ∀ i (hi : i < Kw.length), ks.length ≤ i → 5 ≤ Kw[i] := by
    intro i hi hiks
    have hm_rest : m ≤ rest.length := by dsimp [m]; omega
    have hL1 : Kw[i] = rest[i - ks.length]'(by omega) := by
      have : Kw[i] = (rest.take (m - ks.length))[i - ks.length]'(by rw [List.length_take]; omega) := by
        dsimp [Kw]; exact List.getElem_append_right hiks
      rw [this, List.getElem_take]
    rw [hL1]
    have hmem : rest[i - ks.length]'(by omega) ∈ rest := List.getElem_mem _
    rcases hP with rfl | rfl
    · have hdec : ∀ x ∈ Q5ge5, 5 ≤ x := by decide
      have hmem' : rest[i - ks.length]'(by omega) ∈ Q5ge5 := by dsimp [rest] at hmem; exact hmem
      exact hdec _ hmem'
    · have hdec : ∀ x ∈ Q7ge5, 5 ≤ x := by decide
      have hmem' : rest[i - ks.length]'(by omega) ∈ Q7ge5 := by dsimp [rest] at hmem; exact hmem
      exact hdec _ hmem'
  -- Check that for i < m, gOut LK[i] ≤ rOutRat Kw[i], and for i < m, LK[i]/(LK[i]-1) ≤ Kw[i]/(Kw[i]-1),
  -- and cFactor LK[i] ≤ cRat Kw[i]^2!
  have hpt_gOut : ∀ i (h1 : i < m) (h2 : i < LK.length), gOut LK[i] ≤ (rOutRat (Kw[i]'(by omega)) : ℝ) := by
    intro i h1 h2
    have hle := hKw_le_LK i h1 h2
    have hab := hKw_ab _ (List.getElem_mem (by omega : i < Kw.length))
    by_cases hiks : i < ks.length
    · have heq : LK[i] = Kw[i]'(by omega) := by
        have hL1 : Kw[i]'(by omega) = ks[i] := by dsimp [Kw]; exact List.getElem_append_left hiks
        have hL2 : LK[i] = ks[i] := by
          rw [hget_eq hLK_eq_ks i h2 (by rw [← hLK_eq_ks]; exact h2)]
          exact List.getElem_append_left hiks
        rw [hL1, hL2]
      rw [heq]; exact gOut_le_rOutRat hab
    · have h5 := hKw_ge5 i (by omega) (by omega)
      exact (gOut_antitone (by omega) hle).trans (gOut_le_rOutRat hab)
  have hpt_cRat : ∀ i (h1 : i < m) (h2 : i < LK.length),
      Real.sqrt (cFactor LK[i]) ≤ (cRat (Kw[i]'(by omega)) : ℝ) := by
    intro i h1 h2
    by_cases hiks : i < ks.length
    · have heq : LK[i] = Kw[i]'(by omega) := by
        have hL1 : Kw[i]'(by omega) = ks[i] := by dsimp [Kw]; exact List.getElem_append_left hiks
        have hL2 : LK[i] = ks[i] := by
          rw [hget_eq hLK_eq_ks i h2 (by rw [← hLK_eq_ks]; exact h2)]
          exact List.getElem_append_left hiks
        rw [hL1, hL2]
      rw [heq]; exact sqrt_cFactor_le_cRat _
    · have h5 := hKw_ge5 i (by omega) (by omega)
      have hle := hKw_le_LK i h1 h2
      have hLK5 : 5 ≤ LK[i] := h5.trans hle
      have h1' := sqrt_cFactor_le_cRat LK[i]
      unfold cRat at h1' ⊢
      rw [if_neg (by simp; omega), if_neg (by simp; omega)] at h1'
      rw [if_neg (by simp; omega), if_neg (by simp; omega)]
      exact h1'
  have hpt_ratio : ∀ i (h1 : i < m) (h2 : i < LK.length),
      (LK[i] : ℝ) / ((LK[i] - 1 : ℕ) : ℝ) ≤ ((Kw[i]'(by omega) : ℝ) / (((Kw[i]'(by omega) - 1 : ℕ) : ℝ))) := by
    intro i h1 h2
    have hle := hKw_le_LK i h1 h2
    have hKw2 : 2 ≤ Kw[i]'(by omega) := by
      have hab := hKw_ab _ (List.getElem_mem (by omega : i < Kw.length))
      have hdec : ∀ q ∈ abTable.map Prod.fst, 2 ≤ q := by decide
      exact hdec _ hab
    have hLK2 : 2 ≤ LK[i] := hKw2.trans hle
    have h1R : (Kw[i]'(by omega) : ℝ) ≤ (LK[i] : ℝ) := by exact_mod_cast hle
    have hs1 : ((LK[i] - 1 : ℕ) : ℝ) = (LK[i] : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ LK[i])]; simp
    have hs2 : (((Kw[i]'(by omega) - 1 : ℕ) : ℝ)) = (Kw[i]'(by omega) : ℝ) - 1 := by
      rw [Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hKw2)]; simp
    have hLK2R : (2 : ℝ) ≤ (LK[i] : ℝ) := by exact_mod_cast hLK2
    have hKw2R : (2 : ℝ) ≤ (Kw[i]'(by omega) : ℝ) := by exact_mod_cast hKw2
    rw [hs1, hs2, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  -- Convert Finset products over J and K.pf \ J into List products over LK.take l and LK.drop l!
  have hJ_prod_eq : ∀ f : ℕ → ℝ, ∏ q ∈ J, f q = ((LK.take l).map f).prod := by
    intro f
    have hnd : (LK.take l).Nodup := hLK_nodup.sublist (List.take_sublist l LK)
    rw [List.prod_toFinset _ hnd]
  have hdiff_eq : K.primeFactors \ J = (LK.drop l).toFinset := by
    ext q
    simp only [Finset.mem_sdiff, List.mem_toFinset, ← hLK_mem, J]
    have htake_drop : LK = LK.take l ++ LK.drop l := (List.take_append_drop l LK).symm
    have hdisj_td : ∀ x, x ∈ LK.take l → x ∈ LK.drop l → False := by
      intro x hx1 hx2
      have hnd := hLK_nodup
      rw [htake_drop, List.nodup_append] at hnd
      exact hnd.2.2 x hx1 x hx2 rfl
    constructor
    · rintro ⟨hq, hnot⟩
      rw [htake_drop, List.mem_append] at hq
      exact hq.resolve_left hnot
    · intro hq
      exact ⟨by rw [htake_drop, List.mem_append]; exact Or.inr hq, fun ht => hdisj_td q ht hq⟩
  have hD_prod_eq : ∀ f : ℕ → ℝ, ∏ q ∈ K.primeFactors \ J, f q = ((LK.drop l).map f).prod := by
    intro f
    have hnd : (LK.drop l).Nodup := hLK_nodup.sublist (List.drop_sublist l LK)
    rw [hdiff_eq, List.prod_toFinset _ hnd]
  -- Extract the exact rational inequality from all_large_ok for (P, m, min l m)
  set lM := min l m
  have hmem_nl : (m, lM) ∈ (if P = 5 then [(10, 6), (11, 8), (12, 10), (13, 13)]
      else [(9, 4), (10, 6), (11, 7), (12, 9), (13, 11), (14, 14)]) := by
    dsimp [m, lM, l, capN]
    rcases hP with rfl | rfl
    · simp only [↓reduceIte] at hlarge ⊢
      by_cases h10 : n = 10
      · rw [h10]; simp
      · by_cases h11 : n = 11
        · rw [h11]; simp
        · by_cases h12 : n = 12
          · rw [h12]; simp
          · have : 13 ≤ n := by omega
            simp [h10, h11, h12, Nat.min_eq_right this]
    · simp only [show (7 : ℕ) ≠ 5 by decide, ↓reduceIte] at hlarge ⊢
      by_cases h9 : n = 9
      · rw [h9]; simp
      · by_cases h10 : n = 10
        · rw [h10]; simp
        · by_cases h11 : n = 11
          · rw [h11]; simp
          · by_cases h12 : n = 12
            · rw [h12]; simp
            · by_cases h13 : n = 13
              · rw [h13]; simp
              · have : 14 ≤ n := by omega
                simp [h9, h10, h11, h12, h13, Nat.min_eq_right this]
  have hrat_check := recipient_large_n_rat_check hP h2 h3 hmem_nl
  -- Finally bound main and err of hrank by the LHS of hrat_check!
  have hdE_eq : delta E = if P = 5 then (4 / 5 : ℝ) else 1 := by
    rw [hE_eq]; rcases hP with rfl | rfl
    · unfold delta
      simp only [↓reduceIte]
      rw [show Nat.totient 5 = 4 by decide]
      norm_num
    · unfold delta; simp
  have hCP_le : Real.sqrt (63 / 10) * (∏ q ∈ E.primeFactors, Real.sqrt (cFactor q)) * ((P : ℝ) / 3) ^ ((2 / 5 : ℝ)) ≤
      if P = 5 then (4355 / 1000 : ℝ) else 3523 / 1000 := by
    rw [hE_eq]; rcases hP with rfl | rfl
    · simp only [↓reduceIte, Nat.Prime.primeFactors (by decide : Nat.Prime 5), Finset.prod_singleton]
      exact C5_bound
    · simp only [show (7 : ℕ) ≠ 5 by decide, ↓reduceIte, Nat.primeFactors_one, Finset.prod_empty, mul_one]
      exact C7_bound
  dsimp only at hrank
  rw [hJ_prod_eq, hD_prod_eq, hD_prod_eq] at hrank
  -- Case 1: n ≤ capN (so m = n, lM = l, LK.length = Kw.length = n!)
  -- Case 2: capN < n (so m = capN, l = n, lM = capN, LK.drop l = [], Kw.drop lM = [], and LK.take n = LK = LK.take capN ++ LK.drop capN!)
  have hl_le_of : n ≤ capN → l ≤ n := fun hncap => by
    dsimp [l]
    rcases hP with rfl | rfl
    · simp only [↓reduceIte]
      by_cases h10 : n = 10; · rw [h10]; decide
      by_cases h11 : n = 11; · rw [h11]; decide
      by_cases h12 : n = 12; · rw [h12]; decide
      simp [h10, h11, h12]
    · simp only [show (7 : ℕ) ≠ 5 by decide, ↓reduceIte]
      by_cases h9 : n = 9; · rw [h9]; decide
      by_cases h10 : n = 10; · rw [h10]; decide
      by_cases h11 : n = 11; · rw [h11]; decide
      by_cases h12 : n = 12; · rw [h12]; decide
      by_cases h13 : n = 13; · rw [h13]; decide
      simp [h9, h10, h11, h12, h13]
  have hl_eq_of : ¬ n ≤ capN → l = n := fun hncap => by
    dsimp [l, capN] at hncap ⊢
    rcases hP with rfl | rfl
    · simp only [↓reduceIte] at hncap ⊢
      simp [show n ≠ 10 by omega, show n ≠ 11 by omega, show n ≠ 12 by omega]
    · simp only [show (7 : ℕ) ≠ 5 by decide, ↓reduceIte] at hncap ⊢
      simp [show n ≠ 9 by omega, show n ≠ 10 by omega, show n ≠ 11 by omega, show n ≠ 12 by omega, show n ≠ 13 by omega]
  have hmain_le : ((LK.drop l).map (fun (q : ℕ) => (q : ℝ) / ((q - 1 : ℕ) : ℝ))).prod ≤
      ((Kw.drop lM).map (fun (q : ℕ) => (q : ℝ) / ((q - 1 : ℕ) : ℝ))).prod := by
    by_cases hncap : n ≤ capN
    · have hm_eq : m = n := Nat.min_eq_left hncap
      have hl_le : l ≤ n := hl_le_of hncap
      have hlM_eq : lM = l := by dsimp [lM]; omega
      rw [hlM_eq]
      refine list_prod_le_prod_of_pointwise (by simp [hLK_len, hKw_len, hm_eq]) (fun _ _ => by positivity) ?_
      intro i hi1 hi2
      simp only [List.getElem_drop]
      exact hpt_ratio (l + i) (by simp at hi1; omega) (by simp at hi1; omega)
    · have hl_eq : l = n := hl_eq_of hncap
      have hm_eq : m = capN := Nat.min_eq_right (by omega)
      have hlM_eq : lM = m := by dsimp [lM]; omega
      rw [List.drop_eq_nil_of_le (by rw [hLK_len]; omega), List.drop_eq_nil_of_le (by rw [hKw_len]; omega)]
  have herr_le : ((LK.take l).map (fun (q : ℕ) => Real.sqrt (cFactor q) * gOut q)).prod *
        ((LK.drop l).map gOut).prod ≤
      ((Kw.take lM).map (fun (q : ℕ) => (cRat q : ℝ) * (rOutRat q : ℝ))).prod *
        ((Kw.drop lM).map (fun (q : ℕ) => (rOutRat q : ℝ))).prod := by
    by_cases hncap : n ≤ capN
    · have hm_eq : m = n := Nat.min_eq_left hncap
      have hl_le : l ≤ n := hl_le_of hncap
      have hlM_eq : lM = l := by dsimp [lM]; omega
      rw [hlM_eq]
      have h1 : ((LK.take l).map (fun (q : ℕ) => Real.sqrt (cFactor q) * gOut q)).prod ≤
          ((Kw.take l).map (fun (q : ℕ) => (cRat q : ℝ) * (rOutRat q : ℝ))).prod := by
        refine list_prod_le_prod_of_pointwise (by simp [hLK_len, hKw_len, hm_eq])
          (fun q _ => mul_nonneg (Real.sqrt_nonneg _) (gOut_nonneg q)) ?_
        intro i hi1 hi2
        simp only [List.getElem_take]
        have hc := hpt_cRat i (by simp at hi1; omega) (by simp at hi1; omega)
        have hg := hpt_gOut i (by simp at hi1; omega) (by simp at hi1; omega)
        exact mul_le_mul hc hg (gOut_nonneg _) ((Real.sqrt_nonneg _).trans hc)
      have h2 : ((LK.drop l).map gOut).prod ≤ ((Kw.drop l).map (fun (q : ℕ) => (rOutRat q : ℝ))).prod := by
        refine list_prod_le_prod_of_pointwise (by simp [hLK_len, hKw_len, hm_eq])
          (fun q _ => gOut_nonneg q) ?_
        intro i hi1 hi2
        simp only [List.getElem_drop]
        exact hpt_gOut (l + i) (by simp at hi1; omega) (by simp at hi1; omega)
      have hnn1 : 0 ≤ ((LK.take l).map (fun (q : ℕ) => Real.sqrt (cFactor q) * gOut q)).prod :=
        List.prod_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨q, _, rfl⟩; exact mul_nonneg (Real.sqrt_nonneg _) (gOut_nonneg q)
      have hnn2 : 0 ≤ ((LK.drop l).map gOut).prod :=
        List.prod_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨q, _, rfl⟩; exact gOut_nonneg q
      exact mul_le_mul h1 h2 hnn2 (hnn1.trans h1)
    · have hl_eq : l = n := hl_eq_of hncap
      have hm_eq : m = capN := Nat.min_eq_right (by omega)
      have hlM_eq : lM = m := by dsimp [lM]; omega
      rw [List.drop_eq_nil_of_le (by rw [hLK_len]; omega), List.drop_eq_nil_of_le (by rw [hKw_len]; omega),
          List.take_of_length_le (by rw [hLK_len]; omega), List.take_of_length_le (by rw [hKw_len]; omega)]
      simp only [List.map_nil, List.prod_nil, mul_one]
      have hsplit_LK : LK = LK.take m ++ LK.drop m := (List.take_append_drop m LK).symm
      conv_lhs => rw [hsplit_LK]
      rw [List.map_append, List.prod_append]
      -- Bound LK.take m against Kw, and bound LK.drop m ≤ 1 (every element ≥ 11!)
      have h1 : ((LK.take m).map (fun (q : ℕ) => Real.sqrt (cFactor q) * gOut q)).prod ≤
          (Kw.map (fun (q : ℕ) => (cRat q : ℝ) * (rOutRat q : ℝ))).prod := by
        refine list_prod_le_prod_of_pointwise (by simp [hLK_len, hKw_len]; omega)
          (fun q _ => mul_nonneg (Real.sqrt_nonneg _) (gOut_nonneg q)) ?_
        intro i hi1 hi2
        simp only [List.getElem_take]
        have hc := hpt_cRat i (by simp at hi1; omega) (by simp at hi1; omega)
        have hg := hpt_gOut i (by simp at hi1; omega) (by simp at hi1; omega)
        exact mul_le_mul hc hg (gOut_nonneg _) ((Real.sqrt_nonneg _).trans hc)
      have h2 : ((LK.drop m).map (fun (q : ℕ) => Real.sqrt (cFactor q) * gOut q)).prod ≤ 1 := by
        have hle1 : ∀ q ∈ LK.drop m, Real.sqrt (cFactor q) * gOut q ≤ 1 := by
          intro q hq
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
          rw [List.getElem_drop]
          have hm13 : 13 ≤ m := by
            have hcap13 : 13 ≤ capN := by dsimp [capN]; split_ifs <;> decide
            omega
          have hlt : LK[m - 1]'(by omega) < LK[m + j]'(by simp at hj; omega) :=
            List.pairwise_iff_getElem.mp hLK_sort (m - 1) (m + j) (by omega) (by simp at hj; omega) (by omega)
          have hKw_last : 11 ≤ Kw[m - 1]'(by omega) := by
            have hidx : 2 ≤ m - 1 - ks.length := by omega
            have hm_rest : m ≤ rest.length := by dsimp [m]; omega
            have hL1 : Kw[m - 1]'(by omega) = rest[m - 1 - ks.length]'(by omega) := by
              have : Kw[m - 1]'(by omega) = (rest.take (m - ks.length))[m - 1 - ks.length]'(by rw [List.length_take]; omega) := by
                dsimp [Kw]; exact List.getElem_append_right (by omega)
              rw [this, List.getElem_take]
            rw [hL1]
            have hge11 : ∀ i (hi : i < rest.length), 2 ≤ i → 11 ≤ rest[i] := by
              intro i hi h2
              have h5 : ∀ k (hk : k < Q5ge5.length), 2 ≤ k → 11 ≤ Q5ge5[k] := by decide
              have h7 : ∀ k (hk : k < Q7ge5.length), 2 ≤ k → 11 ≤ Q7ge5[k] := by decide
              dsimp [rest] at hi ⊢
              split_ifs at hi ⊢
              · exact h5 i hi h2
              · exact h7 i hi h2
            exact hge11 _ (by omega) hidx
          have hge11 : 11 ≤ LK[m + j]'(by simp at hj; omega) := by
            have := hKw_le_LK (m - 1) (by omega) (by omega)
            omega
          exact sqrt_cFactor_mul_gOut_le_one hge11
        have hnn : ∀ q ∈ LK.drop m, 0 ≤ Real.sqrt (cFactor q) * gOut q := fun q _ =>
          mul_nonneg (Real.sqrt_nonneg _) (gOut_nonneg q)
        generalize LK.drop m = tail at hle1 hnn
        induction tail with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.prod_cons]
          have hx1 := hle1 x (by simp)
          have hx0 := hnn x (by simp)
          have hxs1 := ih (fun q hq => hle1 q (by simp [hq])) (fun q hq => hnn q (by simp [hq]))
          have hxs0 : 0 ≤ (xs.map (fun (q : ℕ) => Real.sqrt (cFactor q) * gOut q)).prod :=
            List.prod_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩; exact hnn q (by simp [hq])
          nlinarith
      have hnn1 : 0 ≤ ((LK.take m).map (fun (q : ℕ) => Real.sqrt (cFactor q) * gOut q)).prod :=
        List.prod_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨q, _, rfl⟩; exact mul_nonneg (Real.sqrt_nonneg _) (gOut_nonneg q)
      have hnn2 : 0 ≤ ((LK.drop m).map (fun (q : ℕ) => Real.sqrt (cFactor q) * gOut q)).prod :=
        List.prod_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨q, _, rfl⟩; exact mul_nonneg (Real.sqrt_nonneg _) (gOut_nonneg q)
      have hnnKw : 0 ≤ (Kw.map (fun (q : ℕ) => (cRat q : ℝ) * (rOutRat q : ℝ))).prod := hnn1.trans h1
      calc ((LK.take m).map (fun (q : ℕ) => Real.sqrt (cFactor q) * gOut q)).prod *
            ((LK.drop m).map (fun (q : ℕ) => Real.sqrt (cFactor q) * gOut q)).prod
        ≤ (Kw.map (fun (q : ℕ) => (cRat q : ℝ) * (rOutRat q : ℝ))).prod * 1 := mul_le_mul h1 h2 hnn2 hnnKw
        _ = (Kw.map (fun (q : ℕ) => (cRat q : ℝ) * (rOutRat q : ℝ))).prod := mul_one _
  have hmain_nn : 0 ≤ (3 / ((P - 1 : ℕ) : ℝ)) * (28 / 25 : ℝ) * (if P = 5 then (4 / 5 : ℝ) else 1) := by
    split_ifs <;> positivity
  have herr_nn : 0 ≤ ((LK.take l).map (fun (q : ℕ) => Real.sqrt (cFactor q) * gOut q)).prod * ((LK.drop l).map gOut).prod := by
    refine mul_nonneg ?_ ?_
    · exact List.prod_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨q, _, rfl⟩; exact mul_nonneg (Real.sqrt_nonneg _) (gOut_nonneg q)
    · exact List.prod_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨q, _, rfl⟩; exact gOut_nonneg q
  have hterm1 : (3 / ((P - 1 : ℕ) : ℝ)) * (28 / 25 : ℝ) * delta E *
        ((LK.drop l).map (fun (q : ℕ) => (q : ℝ) / ((q - 1 : ℕ) : ℝ))).prod ≤
      (3 / ((P - 1 : ℕ) : ℝ)) * (28 / 25 : ℝ) * (if P = 5 then (4 / 5 : ℝ) else 1) *
        ((Kw.drop lM).map (fun (q : ℕ) => (q : ℝ) / ((q - 1 : ℕ) : ℝ))).prod := by
    rw [hdE_eq]
    exact mul_le_mul_of_nonneg_left hmain_le hmain_nn
  have hterm2 : (3 / ((P - 1 : ℕ) : ℝ)) *
        (Real.sqrt (63 / 10) * (∏ q ∈ E.primeFactors, Real.sqrt (cFactor q)) * ((P : ℝ) / 3) ^ ((2 / 5 : ℝ))) *
        ((LK.take l).map (fun (q : ℕ) => Real.sqrt (cFactor q) * gOut q)).prod * ((LK.drop l).map gOut).prod ≤
      (3 / ((P - 1 : ℕ) : ℝ)) * (if P = 5 then (4355 / 1000 : ℝ) else 3523 / 1000) *
        ((Kw.take lM).map (fun (q : ℕ) => (cRat q : ℝ) * (rOutRat q : ℝ))).prod *
        ((Kw.drop lM).map (fun (q : ℕ) => (rOutRat q : ℝ))).prod := by
    have hPnn : (0 : ℝ) ≤ 3 / ((P - 1 : ℕ) : ℝ) := by positivity
    have hCnn : (0 : ℝ) ≤ if P = 5 then (4355 / 1000 : ℝ) else 3523 / 1000 := by split_ifs <;> norm_num
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hCP_le hPnn) herr_le herr_nn (mul_nonneg hPnn hCnn)
    have hmul4 : ∀ a b c d : ℝ, a * b * c * d = (a * b) * (c * d) := fun _ _ _ _ => by ring
    rw [hmul4, hmul4]
    exact h1
  exact hrank.trans ((add_le_add hterm1 hterm2).trans hrat_check)

end Stage3B


namespace Stage3C

/-! ### Shared definitions -/

def U : ℕ := 1000000






/-! ### BTree and recipient kernel definitions -/

inductive BTree (α : Type)
  | leaf (v : α)
  | node (l r : BTree α)

def BTree.left {α : Type} : BTree α → BTree α
  | .leaf v => .leaf v
  | .node l _ => l

def BTree.get {α : Type} : ℕ → ℕ → BTree α → α
  | _, _, .leaf v => v
  | 0, _, .node l _ => l.get 0 0
  | d + 1, i, .node l r =>
      let half := 2 ^ d
      if i < half then l.get d i else r.get d (i - half)

inductive HasDepth {α : Type} : ℕ → BTree α → Prop
  | leaf (v : α) : HasDepth 0 (.leaf v)
  | node {d : ℕ} {l r : BTree α} : HasDepth d l → HasDepth d r → HasDepth (d + 1) (.node l r)

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

def sqfreeWeightGo (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, rem, phiAcc =>
      if rem > 1 then ceilDiv (s * U) (phiAcc * (rem - 1)) else ceilDiv (s * U) phiAcc
  | f + 1, d, rem, phiAcc =>
      if d * d > rem then
        let ph := if rem > 1 then phiAcc * (rem - 1) else phiAcc
        ceilDiv (s * U) ph
      else if rem % d == 0 then
        let rem' := rem / d
        if rem' % d == 0 then 0
        else sqfreeWeightGo s f (d + 1) rem' (phiAcc * (d - 1))
      else sqfreeWeightGo s f (d + 1) rem phiAcc

def sqfreeWeight (s : ℕ) : ℕ :=
  if s == 0 then 0 else sqfreeWeightGo s 33 2 s 1

def buildWTree (N : ℕ) : ℕ → ℕ → BTree ℕ
  | 0, lo => .leaf (if 1 ≤ lo && lo ≤ N then sqfreeWeight lo else 0)
  | d + 1, lo => .node (buildWTree N d lo) (buildWTree N d (lo + 2 ^ d))

def coprimeToList (s : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => s % q != 0 && coprimeToList s qs

def buildPrefix (EJ : List ℕ) : ℕ → ℕ → ℕ → BTree ℕ → ℕ × BTree ℕ
  | _, lo, acc, .leaf w =>
      let acc' := if w > 0 && coprimeToList lo EJ then acc + w else acc
      (acc', .leaf acc')
  | 0, _, acc, .node _ _ => (acc, .leaf acc)
  | d + 1, lo, acc, .node l r =>
      let (accL, tl) := buildPrefix EJ d lo acc l
      let (accR, tr) := buildPrefix EJ d (lo + 2 ^ d) accL r
      (accR, .node tl tr)

def buildSuf (N : ℕ) : ℕ → ℕ → ℕ → BTree ℕ → ℕ × BTree ℕ
  | _, lo, curMax, .leaf v =>
      let m' := if 1 ≤ lo && lo ≤ N then max curMax (ceilDiv v lo) else curMax
      (m', .leaf m')
  | 0, _, curMax, .node _ _ => (curMax, .leaf curMax)
  | d + 1, lo, curMax, .node l r =>
      let (mR, tr) := buildSuf N d (lo + 2 ^ d) curMax r
      let (mL, tl) := buildSuf N d lo mR l
      (mL, .node tl tr)

def listProd (l : List ℕ) : ℕ := l.foldl (· * ·) 1
def listPhi (l : List ℕ) : ℕ := l.foldl (fun a q => a * (q - 1)) 1

def tailAtOne (M num3 : ℕ) (D : List ℕ) : ℕ :=
  let m := listProd D
  let ph := listPhi D
  let ell := (D.filter (· ≥ 5)).length
  let has2 := D.contains 2
  let has3 := D.contains 3
  let ct6 := if has2 && has3 then 4 else if has2 then 6 else if has3 then 10 else 15
  let main := ceilDiv (28 * ph * U) (25 * m)
  let err := ceilDiv (ct6 * 28 * (2 ^ ell) * num3 * U) (6 * 25 * 3 * M)
  main + err

def bestTailAt (M num3 : ℕ) (EJ : List ℕ) : ℕ :=
  let t0 := tailAtOne M num3 EJ
  let t7 := tailAtOne M num3 (EJ.filter (· ≤ 7))
  let t5 := tailAtOne M num3 (EJ.filter (· ≤ 5))
  min t0 (min t7 t5)

structure RecEnv where
  d : ℕ
  N : ℕ
  tN : ℕ
  t1k : ℕ
  t2900 : ℕ
  t8k : ℕ
  t22k : ℕ
  t160k : ℕ
  sup1 : ℕ
  fsTree : BTree ℕ
  sufTree : BTree ℕ

def buildEnv (d N : ℕ) (wt : BTree ℕ) (EJ : List ℕ) : RecEnv :=
  let numN := if N ≤ 140 then 8 else if N ≤ 400 then 9 else 10
  let tN := bestTailAt N numN EJ
  let t1k := bestTailAt 1000 10 EJ
  let t2900 := bestTailAt 2900 11 EJ
  let t8k := bestTailAt 8000 12 EJ
  let t22k := bestTailAt 22000 13 EJ
  let t160k := bestTailAt 160000 15 EJ
  let fsTree := (buildPrefix EJ d 0 0 wt).2
  let sufTree := (buildSuf N d 0 tN fsTree).2
  { d := d, N := N, tN := tN, t1k := t1k, t2900 := t2900, t8k := t8k, t22k := t22k,
    t160k := t160k, sup1 := sufTree.get d 1, fsTree := fsTree, sufTree := sufTree }

def evalBound (env : RecEnv) (a b : ℕ) (exact : Bool) : ℕ :=
  if a ≥ 160000 * b then env.t160k
  else if a ≥ 22000 * b then env.t22k
  else if a ≥ 8000 * b then env.t8k
  else if a ≥ 2900 * b then env.t2900
  else if a ≥ 1000 * b then env.t1k
  else if a ≥ env.N * b then env.tN
  else
    let i := a / b
    let z := if a == 0 then 0 else ceilDiv (env.fsTree.get env.d i * b) a
    if exact then z else max z (env.sufTree.get env.d (i + 1))

def extraU (P K : ℕ) : ℕ :=
  if P == 5 then
    if K == 2 then 25 * U / 100
    else if K == 3 then 26 * U / 100
    else if K == 6 then 18 * U / 100
    else 0
  else if K == 2 then 16 * U / 100 else 0

def sumSubsetsJ (env : RecEnv) (num denBase : ℕ) : List ℕ → ℕ → ℕ → Bool → Bool → ℕ
  | [], Lp, Lphi, onlyProper, isProper =>
      if !onlyProper || isProper then ceilDiv (evalBound env num (denBase * Lp * Lp) false) Lphi else 0
  | q :: qs, Lp, Lphi, onlyProper, isProper =>
      sumSubsetsJ env num denBase qs Lp Lphi onlyProper true +
      sumSubsetsJ env num denBase qs (Lp * q) (Lphi * (q - 1)) onlyProper isProper

def sumSup1J (sup1 : ℕ) : List ℕ → ℕ → Bool → Bool → ℕ
  | [], Lphi, onlyProper, isProper =>
      if !onlyProper || isProper then ceilDiv sup1 Lphi else 0
  | q :: qs, Lphi, onlyProper, isProper =>
      sumSup1J sup1 qs Lphi onlyProper true +
      sumSup1J sup1 qs (Lphi * (q - 1)) onlyProper isProper

def sumSubsetsRef (P : ℕ) (env : RecEnv) :
    List (ℕ × ℕ × Bool) → ℕ → ℕ → ℕ → Bool → Bool → ℕ
  | [], Lp, Lphi, jLb, allEx, proper =>
      if proper then ceilDiv (evalBound env (3 * jLb) (P * Lp) allEx) Lphi else 0
  | (q, pw, ex) :: rest, Lp, Lphi, jLb, allEx, proper =>
      sumSubsetsRef P env rest Lp Lphi (jLb * pw) (allEx && ex) true +
      sumSubsetsRef P env rest (Lp * q) (Lphi * (q - 1)) jLb allEx proper

def powChoicesGo (q cap : ℕ) : ℕ → ℕ → List (ℕ × Bool) → List (ℕ × Bool)
  | 0, pw, acc => ((pw, false) :: acc).reverse
  | f + 1, pw, acc =>
      if pw ≥ cap then ((pw, false) :: acc).reverse
      else powChoicesGo q cap f (pw * q) ((pw, true) :: acc)

def powChoices (q cap : ℕ) : List (ℕ × Bool) := powChoicesGo q cap 10 q []

def checkRefineRec (P cap ex : ℕ) (env : RecEnv) :
    List ℕ → List (ℕ × ℕ × Bool) → Bool
  | [], acc =>
      let y := sumSubsetsRef P env acc 1 1 1 true false
      ceilDiv (3 * y) (P - 1) + ex ≤ 98 * U / 100
  | q :: qs, acc =>
      (powChoices q cap).all fun (pw, isEx) =>
        checkRefineRec P cap ex env qs ((q, pw, isEx) :: acc)

def sumPhiQuot (pR : ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: qs => pR / (q - 1) + sumPhiQuot pR qs

def boundSingleR (P J Rrest sup1LJ : ℕ) (env : RecEnv) (jSub : List ℕ) (onlyProp : Bool) (r0 : ℕ) : ℕ :=
  let c1 := r0 + 4
  let c2 := 2 * r0
  let c3 := 4 * r0
  let c4 := 12 * r0
  let c5 := 40 * r0
  let b0 := ceilDiv (sumSubsetsJ env (3 * J * Rrest) (P * c1) jSub 1 1 onlyProp false) (r0 - 1)
  let b1 := ceilDiv (sumSubsetsJ env (3 * J * Rrest) (P * c2) jSub 1 1 onlyProp false) (c1 - 1)
  let b2 := ceilDiv (sumSubsetsJ env (3 * J * Rrest) (P * c3) jSub 1 1 onlyProp false) (c2 - 1)
  let b3 := ceilDiv (sumSubsetsJ env (3 * J * Rrest) (P * c4) jSub 1 1 onlyProp false) (c3 - 1)
  let b4 := ceilDiv (sumSubsetsJ env (3 * J * Rrest) (P * c5) jSub 1 1 onlyProp false) (c4 - 1)
  let b5 := ceilDiv sup1LJ (c5 - 1)
  max b0 (max b1 (max b2 (max b3 (max b4 b5))))

def checkOneJSub (P maxN : ℕ) (E qRest jSub : List ℕ) (wt : BTree ℕ) (d N cap : ℕ) : Bool :=
  let env := buildEnv d N wt (E ++ jSub)
  let J := listProd jSub
  let pJ := listPhi jSub
  let ns := (List.range maxN).map (· + 1)
  ns.all fun n =>
    if jSub.length > n then true
    else
      let kR := n - jSub.length
      let R := qRest.take kR
      let prodR := listProd R
      let K := J * prodR
      let ex := extraU P K
      if kR == 0 then
        let y := sumSubsetsJ env (3 * J) P jSub 1 1 true false
        let z := ceilDiv (3 * y) (P - 1) + ex
        if z ≤ 98 * U / 100 then true
        else checkRefineRec P cap ex env jSub []
      else
        let y0 := sumSubsetsJ env (3 * K) P jSub 1 1 false false
        let onlyProp := kR == 1
        let Rrest := listProd (R.take (kR - 1))
        let sup1LJ := sumSup1J env.sup1 jSub 1 onlyProp false
        let y1 := R.foldl (fun acc r0 => acc + boundSingleR P J Rrest sup1LJ env jSub onlyProp r0) 0
        let y2 :=
          if kR ≥ 2 then
            let pR := listPhi R
            let ge2Num := prodR - pR - sumPhiQuot pR R
            ceilDiv (env.sup1 * J * ge2Num) (pJ * pR)
          else 0
        ceilDiv (3 * (y0 + y1 + y2)) (P - 1) + ex ≤ 98 * U / 100

def pickCap (P : ℕ) (jSub : List ℕ) : ℕ :=
  if P == 7 then
    match jSub with
    | [2, 3, 5, 7] => 5
    | [2, 3, 5] => 4
    | [2, 3, 7] => 3
    | [2, 3] => 4
    | _ => 1
  else
    match jSub with
    | [2, 3, 7, 11, 13] => 8
    | [2, 3, 7, 11] => 8
    | [2, 3, 7, 13] => 8
    | [2, 3, 11, 13] => 12
    | [2, 3, 7] => 8
    | [2, 3, 11] => 40
    | [2, 3, 13] => 10
    | [3, 7, 11, 13] => 12
    | [2, 7, 11] => 12
    | [2, 7, 13] => 8
    | [2, 3] => 5
    | [3, 7, 11] => 12
    | [3, 7, 13] => 8
    | [2, 11, 13] => 3
    | [2, 7] => 8
    | [3, 11, 13] => 12
    | [3, 7] => 8
    | [3, 11] => 120
    | [2, 11] => 20
    | [7, 11, 13] => 16
    | [3, 13] => 30
    | [3] => 4
    | _ => 1

def pickParams (P : ℕ) (jSub : List ℕ) : ℕ × ℕ × ℕ :=
  if P == 7 then (8, 200, pickCap 7 jSub)
  else
    if jSub == [2, 3, 7] || jSub == [3, 11] then (10, 1000, pickCap 5 jSub)
    else if jSub == [2, 7] || jSub == [7, 11] then (9, 500, pickCap 5 jSub)
    else (8, 250, pickCap 5 jSub)

def checkJSubChunk (P maxN : ℕ) (wt8 wt9 wt10 : BTree ℕ) (E qRest : List ℕ) :
    List ℕ → List ℕ → Bool
  | [], jSubRev =>
      let jSub := jSubRev.reverse
      let (d, N, cap) := pickParams P jSub
      let wt := if d == 8 then wt8 else if d == 9 then wt9 else wt10
      checkOneJSub P maxN E qRest jSub wt d N cap
  | q :: qs, jSubRev =>
      checkJSubChunk P maxN wt8 wt9 wt10 E qRest qs jSubRev &&
      checkJSubChunk P maxN wt8 wt9 wt10 E qRest qs (q :: jSubRev)

def Q5 : List ℕ := [2, 3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
def Q7 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

def checkFiniteP7 : Bool :=
  let wt8 := buildWTree 200 8 0
  checkJSubChunk 7 8 wt8 wt8 wt8 [] (Q7.drop 4) (Q7.take 4) []

def checkFiniteP5Chunk (init : List ℕ) (needD10 : Bool) : Bool :=
  if needD10 then
    let wt10 := buildWTree 1000 10 0
    let wt9 := wt10.left
    let wt8 := wt9.left
    checkJSubChunk 5 9 wt8 wt9 wt10 [5] (Q5.drop 5) [7, 11, 13] init
  else
    let wt9 := buildWTree 500 9 0
    let wt8 := wt9.left
    checkJSubChunk 5 9 wt8 wt9 wt9 [5] (Q5.drop 5) [7, 11, 13] init

/-! ### Part 4D: Soundness Lemmas for ceilDiv, sqfreeWeight, BTree, tailBound, evalBound -/

lemma ceilDiv_ge {a b : ℕ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have h1 : a ≤ ceilDiv a b * b := by
    unfold ceilDiv
    have hdm := Nat.div_add_mod (a + b - 1) b
    rw [Nat.mul_comm b] at hdm
    have hlt := Nat.mod_lt (a + b - 1) hb
    omega
  have h1R : (a : ℝ) ≤ (ceilDiv a b : ℝ) * (b : ℝ) := by exact_mod_cast h1
  exact (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr h1R

lemma sqfreeWeightGo_sound {s : ℕ} (hs : 1 ≤ s) (hsq : Squarefree s) :
    ∀ f d rem phiAcc : ℕ, 2 ≤ d → rem ∣ s → 0 < rem →
      (∀ q : ℕ, q.Prime → q < d → ¬ q ∣ rem) →
      phiAcc * rem.totient = s.totient →
      rem < (d + f) * (d + f) →
      1 / delta s ≤ (sqfreeWeightGo s f d rem phiAcc : ℝ) / (U : ℝ) := by
  intro f
  induction f with
  | zero =>
    intro d rem phiAcc hd hrem_dvd hrem_pos hno_small hphi hlt
    simp only [sqfreeWeightGo, add_zero] at hlt ⊢
    have htot_eq : (if rem > 1 then phiAcc * (rem - 1) else phiAcc) = s.totient := by
      split_ifs with hr1
      · have hprime : rem.Prime := by
          rw [Nat.prime_def_lt']
          refine ⟨hr1, fun m hm2 hmlt hmdvd => ?_⟩
          have hmin := Nat.minFac_prime (by omega : m ≠ 1)
          have hmin_dvd : m.minFac ∣ rem := dvd_trans (Nat.minFac_dvd m) hmdvd
          have hmin_lt_d : m.minFac < d := by
            by_contra hge
            push Not at hge
            have hq_pos : 0 < rem / m.minFac := Nat.div_pos (Nat.le_of_dvd hrem_pos hmin_dvd) hmin.pos
            have hq_ge : d ≤ rem / m.minFac := by
              by_contra hqlt
              push Not at hqlt
              rcases eq_or_ne (rem / m.minFac) 1 with hq1 | hqne1
              · have hmul := Nat.mul_div_cancel' hmin_dvd
                rw [hq1, mul_one] at hmul
                have : m.minFac ≤ m := Nat.minFac_le (by omega)
                omega
              · have hmf2 := Nat.minFac_prime hqne1
                have hmf2_dvd : (rem / m.minFac).minFac ∣ rem :=
                  dvd_trans (Nat.minFac_dvd _) ⟨m.minFac, by rw [mul_comm]; exact (Nat.mul_div_cancel' hmin_dvd).symm⟩
                have hmf2_lt : (rem / m.minFac).minFac < d :=
                  lt_of_le_of_lt (Nat.minFac_le hq_pos) (by omega)
                exact hno_small _ hmf2 hmf2_lt hmf2_dvd
            have hmul := Nat.mul_div_cancel' hmin_dvd
            have : d * d ≤ rem := by rw [← hmul]; exact Nat.mul_le_mul hge hq_ge
            omega
          exact hno_small _ hmin hmin_lt_d hmin_dvd
        rw [← hphi, Nat.totient_prime hprime]
      · have hr_eq : rem = 1 := by omega
        rw [← hphi, hr_eq]; simp
    have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
    have htot_pos : 0 < s.totient := Nat.totient_pos.mpr hs
    have hceil : ((s * U : ℕ) : ℝ) / (s.totient : ℝ) ≤ (ceilDiv (s * U) s.totient : ℝ) := ceilDiv_ge htot_pos
    have hrew : (if rem > 1 then ceilDiv (s * U) (phiAcc * (rem - 1)) else ceilDiv (s * U) phiAcc) =
        ceilDiv (s * U) s.totient := by split_ifs at htot_eq ⊢ <;> rw [htot_eq]
    rw [hrew]; unfold delta
    rw [one_div_div, div_le_div_iff₀ (Nat.cast_pos.mpr htot_pos) hUpos]
    have h2 := (div_le_iff₀ (Nat.cast_pos.mpr htot_pos)).mp hceil
    push_cast at h2; linarith
  | succ f ih =>
    intro d rem phiAcc hd hrem_dvd hrem_pos hno_small hphi hlt
    simp only [sqfreeWeightGo]
    by_cases hdd : d * d > rem
    · rw [if_pos hdd]
      have htot_eq : (if rem > 1 then phiAcc * (rem - 1) else phiAcc) = s.totient := by
        split_ifs with hr1
        · have hprime : rem.Prime := by
            rw [Nat.prime_def_lt']
            refine ⟨hr1, fun m hm2 hmlt hmdvd => ?_⟩
            have hmin := Nat.minFac_prime (by omega : m ≠ 1)
            have hmin_dvd : m.minFac ∣ rem := dvd_trans (Nat.minFac_dvd m) hmdvd
            have hmin_lt_d : m.minFac < d := by
              by_contra hge
              push Not at hge
              have hq_pos : 0 < rem / m.minFac := Nat.div_pos (Nat.le_of_dvd hrem_pos hmin_dvd) hmin.pos
              have hq_ge : d ≤ rem / m.minFac := by
                by_contra hqlt
                push Not at hqlt
                rcases eq_or_ne (rem / m.minFac) 1 with hq1 | hqne1
                · have hmul := Nat.mul_div_cancel' hmin_dvd
                  rw [hq1, mul_one] at hmul
                  have : m.minFac ≤ m := Nat.minFac_le (by omega)
                  omega
                · have hmf2 := Nat.minFac_prime hqne1
                  have hmf2_dvd : (rem / m.minFac).minFac ∣ rem :=
                    dvd_trans (Nat.minFac_dvd _) ⟨m.minFac, by rw [mul_comm]; exact (Nat.mul_div_cancel' hmin_dvd).symm⟩
                  have hmf2_lt : (rem / m.minFac).minFac < d :=
                    lt_of_le_of_lt (Nat.minFac_le hq_pos) (by omega)
                  exact hno_small _ hmf2 hmf2_lt hmf2_dvd
              have hmul := Nat.mul_div_cancel' hmin_dvd
              have : d * d ≤ rem := by rw [← hmul]; exact Nat.mul_le_mul hge hq_ge
              omega
            exact hno_small _ hmin hmin_lt_d hmin_dvd
          rw [← hphi, Nat.totient_prime hprime]
        · have hr_eq : rem = 1 := by omega
          rw [← hphi, hr_eq]; simp
      rw [htot_eq]
      have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
      have htot_pos : 0 < s.totient := Nat.totient_pos.mpr hs
      have hceil := ceilDiv_ge (a := s * U) htot_pos
      unfold delta
      rw [one_div_div, div_le_div_iff₀ (Nat.cast_pos.mpr htot_pos) hUpos]
      have h2 := (div_le_iff₀ (Nat.cast_pos.mpr htot_pos)).mp hceil
      push_cast at h2; linarith
    · rw [if_neg hdd]
      by_cases hdvd : rem % d = 0
      · rw [if_pos (by simp [hdvd])]
        have hd_dvd_rem : d ∣ rem := Nat.dvd_of_mod_eq_zero hdvd
        have hd_prime : d.Prime := by
          have hmf := Nat.minFac_prime (by omega : d ≠ 1)
          have hmf_dvd : d.minFac ∣ rem := dvd_trans (Nat.minFac_dvd d) hd_dvd_rem
          have hmf_le : d.minFac ≤ d := Nat.minFac_le (by omega)
          have hmf_eq : d.minFac = d := by
            by_contra hne
            exact hno_small _ hmf (lt_of_le_of_ne hmf_le hne) hmf_dvd
          rwa [← hmf_eq]
        have hrem'_mul : d * (rem / d) = rem := Nat.mul_div_cancel' hd_dvd_rem
        have hnd2 : (rem / d) % d ≠ 0 := by
          intro h2
          have hd2 : d * d ∣ rem := by rw [← hrem'_mul]; exact mul_dvd_mul_left d (Nat.dvd_of_mod_eq_zero h2)
          exact hd_prime.not_isUnit (hsq d (dvd_trans hd2 hrem_dvd))
        rw [if_neg (by simp [hnd2])]
        have hrem'_pos : 0 < rem / d := by
          by_contra hc
          have h0 : rem / d = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hc)
          rw [h0, mul_zero] at hrem'_mul; omega
        have hrem'_dvd : rem / d ∣ s := dvd_trans ⟨d, by rw [mul_comm, hrem'_mul]⟩ hrem_dvd
        have hcop : Nat.Coprime d (rem / d) :=
          hd_prime.coprime_iff_not_dvd.mpr fun h => hnd2 (Nat.mod_eq_zero_of_dvd h)
        have hphi' : phiAcc * (d - 1) * (rem / d).totient = s.totient := by
          rw [mul_assoc, ← Nat.totient_prime hd_prime, ← Nat.totient_mul hcop, hrem'_mul, hphi]
        have hno' : ∀ q : ℕ, q.Prime → q < d + 1 → ¬ q ∣ rem / d := by
          intro q hqp hqlt hqdvd
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hqlt) with hlt' | rfl
          · exact hno_small q hqp hlt' (dvd_trans hqdvd ⟨d, by rw [mul_comm, hrem'_mul]⟩)
          · exact hnd2 (Nat.mod_eq_zero_of_dvd hqdvd)
        have hlt' : rem / d < (d + 1 + f) * (d + 1 + f) := by
          have hle1 : rem / d ≤ rem := Nat.div_le_self rem d
          have heq : d + 1 + f = d + (f + 1) := by omega
          rw [heq]; exact lt_of_le_of_lt hle1 hlt
        exact ih (d + 1) (rem / d) (phiAcc * (d - 1)) (by omega) hrem'_dvd hrem'_pos hno' hphi' hlt'
      · rw [if_neg (by simp [hdvd])]
        have hno' : ∀ q : ℕ, q.Prime → q < d + 1 → ¬ q ∣ rem := by
          intro q hqp hqlt hqdvd
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hqlt) with hlt' | rfl
          · exact hno_small q hqp hlt' hqdvd
          · exact hdvd (Nat.mod_eq_zero_of_dvd hqdvd)
        have hlt' : rem < (d + 1 + f) * (d + 1 + f) := by
          have heq : d + 1 + f = d + (f + 1) := by omega
          rw [heq]; exact hlt
        exact ih (d + 1) rem phiAcc (by omega) hrem_dvd hrem_pos hno' hphi hlt'

lemma sqfreeWeight_sound {s : ℕ} (hs1 : 1 ≤ s) (hs1200 : s ≤ 1200) (hsq : Squarefree s) :
    1 / delta s ≤ (sqfreeWeight s : ℝ) / (U : ℝ) := by
  unfold sqfreeWeight
  rw [if_neg (by simp; omega)]
  exact sqfreeWeightGo_sound hs1 hsq 33 2 s 1 (le_refl 2) (dvd_refl s) hs1
    (fun q hqp hq2 => by have := hqp.two_le; omega) (by simp) (by omega)

lemma sqfreeWeight_pos_of_sqfree {s : ℕ} (hs1 : 1 ≤ s) (hs1200 : s ≤ 1200) (hsq : Squarefree s) :
    0 < sqfreeWeight s := by
  have h := sqfreeWeight_sound hs1 hs1200 hsq
  have hd : 0 < 1 / delta s := by
    unfold delta; exact div_pos one_pos (div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hs1)) (Nat.cast_pos.mpr hs1))
  by_contra hc
  have h0 : sqfreeWeight s = 0 := by omega
  rw [h0] at h
  simp only [Nat.cast_zero, zero_div] at h
  linarith

lemma listProd_eq_prod (l : List ℕ) : listProd l = l.prod := by
  have hgen : ∀ a, l.foldl (· * ·) a = a * l.prod := by
    induction l with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp only [List.foldl_cons, List.prod_cons, ih]; ring
  unfold listProd; simpa using hgen 1

lemma listPhi_eq_prod (l : List ℕ) : listPhi l = (l.map (fun q => q - 1)).prod := by
  have hgen : ∀ a, l.foldl (fun acc q => acc * (q - 1)) a = a * (l.map (fun q => q - 1)).prod := by
    induction l with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]; ring
  unfold listPhi; simpa using hgen 1

lemma coprimeToList_iff_coprime_prod {s : ℕ} {EJ : List ℕ} (hP : ∀ q ∈ EJ, q.Prime) :
    coprimeToList s EJ = true ↔ Nat.Coprime s (listProd EJ) := by
  rw [listProd_eq_prod]
  induction EJ with
  | nil => simp [coprimeToList]
  | cons q qs ih =>
    simp only [coprimeToList, Bool.and_eq_true, bne_iff_ne, ne_eq, List.prod_cons, Nat.coprime_mul_iff_right]
    have hqp : q.Prime := hP q (by simp)
    rw [ih (fun r hr => hP r (by simp [hr]))]
    constructor
    · rintro ⟨hmod, hrest⟩
      refine ⟨(hqp.coprime_iff_not_dvd.mpr fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)).symm, hrest⟩
    · rintro ⟨hcq, hrest⟩
      refine ⟨fun hmod => (hqp.coprime_iff_not_dvd.mp hcq.symm) (Nat.dvd_of_mod_eq_zero hmod), hrest⟩

lemma buildWTree_left (M d lo : ℕ) : (buildWTree M (d + 1) lo).left = buildWTree M d lo := rfl

lemma buildWTree_hasDepth (M : ℕ) : ∀ d lo, HasDepth d (buildWTree M d lo)
  | 0, _ => .leaf _
  | d + 1, lo => .node (buildWTree_hasDepth M d lo) (buildWTree_hasDepth M d (lo + 2 ^ d))

lemma buildPrefix_hasDepth (EJ : List ℕ) :
    ∀ {d lo acc wt}, HasDepth d wt → HasDepth d (buildPrefix EJ d lo acc wt).2
  | 0, _, _, _, .leaf _ => .leaf _
  | _ + 1, _, _, _, .node hl hr => .node (buildPrefix_hasDepth EJ hl) (buildPrefix_hasDepth EJ hr)

lemma buildPrefix_sound (EJ : List ℕ) (hEJ_prime : ∀ q ∈ EJ, q.Prime) (M : ℕ) (hM1200 : M ≤ 1200) :
    ∀ d lo acc : ℕ,
      let res := buildPrefix EJ d lo acc (buildWTree M d lo)
      (res.1 : ℝ) / (U : ℝ) ≥ (acc : ℝ) / (U : ℝ) +
        ∑ s ∈ (Finset.Ico lo (lo + 2 ^ d)).filter (fun s => 1 ≤ s ∧ s ≤ M ∧ Squarefree s ∧ Nat.Coprime s (listProd EJ)),
          1 / delta s ∧
      ∀ i, i < 2 ^ d →
        ((BTree.get d i res.2 : ℕ) : ℝ) / (U : ℝ) ≥ (acc : ℝ) / (U : ℝ) +
          ∑ s ∈ (Finset.Icc lo (lo + i)).filter (fun s => 1 ≤ s ∧ s ≤ M ∧ Squarefree s ∧ Nat.Coprime s (listProd EJ)),
            1 / delta s := by
  intro d
  induction d with
  | zero =>
    intro lo acc
    simp only [buildPrefix, buildWTree, pow_zero]
    have hIco : Finset.Ico lo (lo + 1) = {lo} := by ext x; simp
    have hIcc : Finset.Icc lo (lo + 0) = {lo} := by ext x; simp
    have hsingle : ((if (if 1 ≤ lo && lo ≤ M then sqfreeWeight lo else 0) > 0 && coprimeToList lo EJ
          then acc + (if 1 ≤ lo && lo ≤ M then sqfreeWeight lo else 0) else acc : ℕ) : ℝ) / (U : ℝ) ≥
        (acc : ℝ) / (U : ℝ) +
          ∑ s ∈ ({lo} : Finset ℕ).filter (fun s => 1 ≤ s ∧ s ≤ M ∧ Squarefree s ∧ Nat.Coprime s (listProd EJ)),
            1 / delta s := by
      by_cases hcond : 1 ≤ lo ∧ lo ≤ M ∧ Squarefree lo ∧ Nat.Coprime lo (listProd EJ)
      · rcases hcond with ⟨h1, hM, hsq, hcop⟩
        have hwpos : 0 < sqfreeWeight lo := sqfreeWeight_pos_of_sqfree h1 (hM.trans hM1200) hsq
        have hct : coprimeToList lo EJ = true := (coprimeToList_iff_coprime_prod hEJ_prime).mpr hcop
        have hfilt : ({lo} : Finset ℕ).filter (fun s => 1 ≤ s ∧ s ≤ M ∧ Squarefree s ∧ Nat.Coprime s (listProd EJ)) = {lo} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨And.left, fun h => ⟨h, h ▸ ⟨h1, hM, hsq, hcop⟩⟩⟩
        have h1M : (1 ≤ lo && lo ≤ M) = true := by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, hM⟩
        rw [hfilt, Finset.sum_singleton, if_pos h1M,
            if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hwpos, hct⟩)]
        push_cast; rw [add_div]
        have hsw := sqfreeWeight_sound h1 (hM.trans hM1200) hsq
        linarith
      · have hfilt : ({lo} : Finset ℕ).filter (fun s => 1 ≤ s ∧ s ≤ M ∧ Squarefree s ∧ Nat.Coprime s (listProd EJ)) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, hc⟩; exact hcond hc
        rw [hfilt, Finset.sum_empty, add_zero]
        have hge : acc ≤ if (if 1 ≤ lo && lo ≤ M then sqfreeWeight lo else 0) > 0 && coprimeToList lo EJ
            then acc + (if 1 ≤ lo && lo ≤ M then sqfreeWeight lo else 0) else acc := by
          split_ifs <;> omega
        have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hge) hUpos.le
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hIco]; simpa using hsingle
    · have hi0 : i = 0 := by omega
      subst hi0; rw [hIcc]; simpa [BTree.get] using hsingle
  | succ d ih =>
    intro lo acc
    simp only [buildPrefix, buildWTree]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    set pL := buildPrefix EJ d lo acc (buildWTree M d lo)
    set pR := buildPrefix EJ d (lo + 2 ^ d) pL.1 (buildWTree M d (lo + 2 ^ d))
    have ihL := ih lo acc
    have ihR := ih (lo + 2 ^ d) pL.1
    refine ⟨?_, fun i hi => ?_⟩
    · have hIco_split : Finset.Ico lo (lo + 2 ^ (d + 1)) = Finset.Ico lo (lo + 2 ^ d) ∪ Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.Ico lo (lo + 2 ^ d)) (Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
      rw [hIco_split, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
      linarith [ihL.1, ihR.1]
    · simp only [BTree.get]
      by_cases hilt : i < 2 ^ d
      · rw [if_pos hilt]; exact ihL.2 i hilt
      · rw [if_neg hilt]
        have hIcc_split : Finset.Icc lo (lo + i) = Finset.Ico lo (lo + 2 ^ d) ∪ Finset.Icc (lo + 2 ^ d) (lo + 2 ^ d + (i - 2 ^ d)) := by
          ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.Ico lo (lo + 2 ^ d)) (Finset.Icc (lo + 2 ^ d) (lo + 2 ^ d + (i - 2 ^ d))) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
        rw [hIcc_split, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
        linarith [ihL.1, ihR.2 (i - 2 ^ d) (by omega)]

lemma buildSuf_sound (N : ℕ) :
    ∀ {d lo curMax : ℕ} {ft : BTree ℕ}, HasDepth d ft →
      let res := buildSuf N d lo curMax ft
      curMax ≤ res.1 ∧
      (∀ s, s < 2 ^ d → 1 ≤ lo + s → lo + s ≤ N → ceilDiv (ft.get d s) (lo + s) ≤ res.1) ∧
      (∀ i, i < 2 ^ d →
        curMax ≤ res.2.get d i ∧
        ∀ s, i ≤ s → s < 2 ^ d → 1 ≤ lo + s → lo + s ≤ N → ceilDiv (ft.get d s) (lo + s) ≤ res.2.get d i) := by
  intro d lo curMax ft hd
  induction hd generalizing lo curMax with
  | leaf v =>
    simp only [buildSuf, BTree.get, pow_zero]
    refine ⟨by split_ifs <;> omega, ?_, fun i hi => ?_⟩
    · intro s hs h1 hN
      have hs0 : s = 0 := by omega
      subst hs0; simp only [add_zero] at h1 hN ⊢
      rw [if_pos (by simp [h1, hN])]; exact le_max_right _ _
    · have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨by split_ifs <;> omega, fun s _ hs h1 hN => ?_⟩
      have hs0 : s = 0 := by omega
      subst hs0; simp only [add_zero] at h1 hN ⊢
      rw [if_pos (by simp [h1, hN])]; exact le_max_right _ _
  | @node d l r hl hr ihl ihr =>
    simp only [buildSuf]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    set pR := buildSuf N d (lo + 2 ^ d) curMax r
    set pL := buildSuf N d lo pR.1 l
    have hR := ihr (lo := lo + 2 ^ d) (curMax := curMax)
    have hL := ihl (lo := lo) (curMax := pR.1)
    refine ⟨hR.1.trans hL.1, ?_, fun i hi => ?_⟩
    · intro s hs h1 hN
      simp only [BTree.get]
      by_cases hslt : s < 2 ^ d
      · rw [if_pos hslt]; exact hL.2.1 s hslt h1 hN
      · rw [if_neg hslt]
        have heq : lo + 2 ^ d + (s - 2 ^ d) = lo + s := by omega
        have := hR.2.1 (s - 2 ^ d) (by omega) (by omega) (by omega)
        rw [heq] at this; exact this.trans hL.1
    · simp only [BTree.get]
      by_cases hilt : i < 2 ^ d
      · rw [if_pos hilt]
        refine ⟨hR.1.trans (hL.2.2 i hilt).1, fun s his hs h1 hN => ?_⟩
        by_cases hslt : s < 2 ^ d
        · rw [if_pos hslt]; exact (hL.2.2 i hilt).2 s his hslt h1 hN
        · rw [if_neg hslt]
          have heq : lo + 2 ^ d + (s - 2 ^ d) = lo + s := by omega
          have := hR.2.1 (s - 2 ^ d) (by omega) (by omega) (by omega)
          rw [heq] at this; exact this.trans (hL.2.2 i hilt).1
      · rw [if_neg hilt]
        refine ⟨(hR.2.2 (i - 2 ^ d) (by omega)).1, fun s his hs h1 hN => ?_⟩
        have hsnlt : ¬ s < 2 ^ d := by omega
        rw [if_neg hsnlt]
        have heq : lo + 2 ^ d + (s - 2 ^ d) = lo + s := by omega
        have := (hR.2.2 (i - 2 ^ d) (by omega)).2 (s - 2 ^ d) (by omega) (by omega) (by omega) (by omega)
        rwa [heq] at this

/-! ### Tail and evalBound soundness -/

lemma one_add_log_div_anti {M X : ℝ} (hM : 1 ≤ M) (hMX : M ≤ X) :
    (1 + (1 / 3 : ℝ) * Real.log X) / X ≤ (1 + (1 / 3 : ℝ) * Real.log M) / M := by
  have hMpos : 0 < M := by linarith
  have hXpos : 0 < X := by linarith
  set t := X / M
  have ht1 : 1 ≤ t := (one_le_div hMpos).mpr hMX
  have htpos : 0 < t := by linarith
  have hXeq : X = M * t := by dsimp [t]; field_simp [hMpos.ne']
  have hlog_eq : Real.log X = Real.log M + Real.log t := by
    rw [hXeq, Real.log_mul hMpos.ne' htpos.ne']
  have hlog_t : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM
  rw [hlog_eq, hXeq, div_le_div_iff₀ (mul_pos hMpos htpos) hMpos]
  nlinarith

lemma exp_one_ge : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 7
  have hs : (2718 / 1000 : ℝ) ≤ ∑ i ∈ Finset.range 7, (1 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

lemma log_le_nat_of_pow {M k : ℕ} (hM : 0 < M) (h : M * 1000 ^ k ≤ 2718 ^ k) :
    Real.log (M : ℝ) ≤ (k : ℝ) := by
  have h1 : (M : ℝ) ≤ (2718 / 1000 : ℝ) ^ k := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast h
  have h2 : (2718 / 1000 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    calc (2718 / 1000 : ℝ) ^ k
      ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) exp_one_ge k
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul]; simp
  calc Real.log (M : ℝ)
    ≤ Real.log (Real.exp (k : ℝ)) := Real.log_le_log (Nat.cast_pos.mpr hM) (h1.trans h2)
    _ = (k : ℝ) := Real.log_exp _

lemma tailAtOne_sound {M num3 : ℕ} {D : List ℕ}
    (hM : 1 ≤ M) (hD_nd : D.Nodup) (hD_prime : ∀ q ∈ D, q.Prime)
    (hlog : 1 + (1 / 3 : ℝ) * Real.log (M : ℝ) ≤ (num3 : ℝ) / 3)
    (hBp36 : ∀ W, 0 < W → ∀ X, 1 ≤ X → B_func W X ≤ (28 / 25 : ℝ) * delta W +
      (Ct23 (Nat.gcd W 6) * (28 / 25 : ℝ) * ((2 ^ (W.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ)) *
        (1 + (1 / 3 : ℝ) * Real.log X) / X)
    (htot_prod : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → (∏ q ∈ S, q).totient = ∏ q ∈ S, (q - 1))
    {X : ℝ} (hXM : (M : ℝ) ≤ X) :
    B_func (listProd D) X ≤ (tailAtOne M num3 D : ℝ) / (U : ℝ) := by
  set m := listProd D
  have hm_eq : m = ∏ q ∈ D.toFinset, q := by
    dsimp [m]; rw [listProd_eq_prod, List.prod_toFinset (fun q => q) hD_nd, List.map_id']
  have hm_pos : 0 < m := by
    rw [hm_eq]; exact Finset.prod_pos fun q hq => (hD_prime q (List.mem_toFinset.mp hq)).pos
  have hm_pf : m.primeFactors = D.toFinset := by
    ext q; simp only [Nat.mem_primeFactors, List.mem_toFinset]
    constructor
    · rintro ⟨hq, hdvd, _⟩
      rw [hm_eq] at hdvd
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd
      have heq := (Nat.prime_dvd_prime_iff_eq hq (hD_prime r (List.mem_toFinset.mp hr))).mp hqr
      rw [heq]; exact List.mem_toFinset.mp hr
    · intro hqD
      exact ⟨hD_prime q hqD, by rw [hm_eq]; exact Finset.dvd_prod_of_mem id (List.mem_toFinset.mpr hqD), hm_pos.ne'⟩
  have hph_eq : listPhi D = m.totient := by
    rw [listPhi_eq_prod, hm_eq, htot_prod D.toFinset (fun q hq => hD_prime q (List.mem_toFinset.mp hq)),
        List.prod_toFinset (fun q => q - 1) hD_nd]
  have hell_eq : (D.filter (· ≥ 5)).length = (m.primeFactors.filter (fun q => 5 ≤ q)).card := by
    rw [hm_pf]
    have hnd_f : (D.filter (fun q => decide (q ≥ 5))).Nodup := hD_nd.filter _
    rw [← List.toFinset_card_of_nodup hnd_f]
    congr 1; ext q; simp [ge_iff_le]
  have hct_eq : Ct23 (Nat.gcd m 6) =
      ((if D.contains 2 && D.contains 3 then 4 else if D.contains 2 then 6 else if D.contains 3 then 10 else 15 : ℕ) : ℝ) / 6 := by
    have h2iff : 2 ∣ m ↔ D.contains 2 = true := by
      rw [List.contains_iff_mem, ← List.mem_toFinset, ← hm_pf, Nat.mem_primeFactors]
      exact ⟨fun h => ⟨by decide, h, hm_pos.ne'⟩, fun h => h.2.1⟩
    have h3iff : 3 ∣ m ↔ D.contains 3 = true := by
      rw [List.contains_iff_mem, ← List.mem_toFinset, ← hm_pf, Nat.mem_primeFactors]
      exact ⟨fun h => ⟨by decide, h, hm_pos.ne'⟩, fun h => h.2.1⟩
    have hg6 : Nat.gcd m 6 ∣ 6 := Nat.gcd_dvd_right m 6
    have hgpos : 0 < Nat.gcd m 6 := Nat.gcd_pos_of_pos_right m (by decide)
    have hgle : Nat.gcd m 6 ≤ 6 := Nat.le_of_dvd (by decide) hg6
    by_cases h2 : D.contains 2 = true <;> by_cases h3 : D.contains 3 = true
    · have hg : Nat.gcd m 6 = 6 := by
        have h6 : 6 ∣ m := by
          have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) (h2iff.mpr h2) (h3iff.mpr h3)
          simpa using this
        exact Nat.dvd_antisymm hg6 (Nat.dvd_gcd h6 (dvd_refl 6))
      rw [hg, h2, h3]; unfold Ct23; norm_num
    · have h3f : D.contains 3 = false := Bool.eq_false_iff.mpr h3
      have hg : Nat.gcd m 6 = 2 := by
        have hd2 : 2 ∣ Nat.gcd m 6 := Nat.dvd_gcd (h2iff.mpr h2) (by decide)
        have hnd3 : ¬ 3 ∣ Nat.gcd m 6 := fun h => h3 (h3iff.mp (dvd_trans h (Nat.gcd_dvd_left m 6)))
        interval_cases h : Nat.gcd m 6 <;> simp_all
      rw [hg, h2, h3f]; unfold Ct23; norm_num
    · have h2f : D.contains 2 = false := Bool.eq_false_iff.mpr h2
      have hg : Nat.gcd m 6 = 3 := by
        have hd3 : 3 ∣ Nat.gcd m 6 := Nat.dvd_gcd (h3iff.mpr h3) (by decide)
        have hnd2 : ¬ 2 ∣ Nat.gcd m 6 := fun h => h2 (h2iff.mp (dvd_trans h (Nat.gcd_dvd_left m 6)))
        interval_cases h : Nat.gcd m 6 <;> simp_all
      rw [hg, h2f, h3]; unfold Ct23; norm_num
    · have h2f : D.contains 2 = false := Bool.eq_false_iff.mpr h2
      have h3f : D.contains 3 = false := Bool.eq_false_iff.mpr h3
      have hg : Nat.gcd m 6 = 1 := by
        have hnd2 : ¬ 2 ∣ Nat.gcd m 6 := fun h => h2 (h2iff.mp (dvd_trans h (Nat.gcd_dvd_left m 6)))
        have hnd3 : ¬ 3 ∣ Nat.gcd m 6 := fun h => h3 (h3iff.mp (dvd_trans h (Nat.gcd_dvd_left m 6)))
        interval_cases h : Nat.gcd m 6 <;> simp_all
      rw [hg, h2f, h3f]; unfold Ct23; norm_num
  have hX1 : 1 ≤ X := (by exact_mod_cast hM : (1 : ℝ) ≤ (M : ℝ)).trans hXM
  have hp36 := hBp36 m hm_pos X hX1
  have hanti := one_add_log_div_anti (by exact_mod_cast hM) hXM
  have hlog_div : (1 + (1 / 3 : ℝ) * Real.log X) / X ≤ (num3 : ℝ) / (3 * (M : ℝ)) := by
    calc (1 + (1 / 3 : ℝ) * Real.log X) / X
      ≤ (1 + (1 / 3 : ℝ) * Real.log (M : ℝ)) / (M : ℝ) := hanti
      _ ≤ ((num3 : ℝ) / 3) / (M : ℝ) := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg M)
      _ = (num3 : ℝ) / (3 * (M : ℝ)) := by ring
  unfold tailAtOne
  set ct6 := if D.contains 2 && D.contains 3 then 4 else if D.contains 2 then 6 else if D.contains 3 then 10 else 15
  set ell := (D.filter (· ≥ 5)).length
  have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
  have hmain_le : (28 / 25 : ℝ) * delta m ≤ (ceilDiv (28 * listPhi D * U) (25 * m) : ℝ) / (U : ℝ) := by
    have hceil := ceilDiv_ge (a := 28 * listPhi D * U) (b := 25 * m) (by positivity)
    rw [hph_eq] at hceil ⊢; unfold delta
    have hMposR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have h25m : (0 : ℝ) < 25 * (m : ℝ) := by positivity
    have h1 : (28 * (m.totient : ℝ) * (U : ℝ)) / (25 * (m : ℝ)) ≤ (ceilDiv (28 * m.totient * U) (25 * m) : ℝ) := by
      push_cast at hceil; exact hceil
    have h2 : 28 * (m.totient : ℝ) * (U : ℝ) ≤ (ceilDiv (28 * m.totient * U) (25 * m) : ℝ) * (25 * (m : ℝ)) :=
      (div_le_iff₀ h25m).mp h1
    have hrew : (28 / 25 : ℝ) * ((m.totient : ℝ) / (m : ℝ)) = (28 * (m.totient : ℝ)) / (25 * (m : ℝ)) := by ring
    rw [hrew, div_le_div_iff₀ h25m hUpos]
    linarith
  have herr_le : (Ct23 (Nat.gcd m 6) * (28 / 25 : ℝ) * ((2 ^ (m.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ)) *
        (1 + (1 / 3 : ℝ) * Real.log X) / X ≤
      (ceilDiv (ct6 * 28 * (2 ^ ell) * num3 * U) (6 * 25 * 3 * M) : ℝ) / (U : ℝ) := by
    have hceil := ceilDiv_ge (a := ct6 * 28 * (2 ^ ell) * num3 * U) (b := 6 * 25 * 3 * M) (by positivity)
    have h1 : (Ct23 (Nat.gcd m 6) * (28 / 25 : ℝ) * ((2 ^ (m.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ)) *
          ((1 + (1 / 3 : ℝ) * Real.log X) / X) ≤
        (((ct6 : ℝ) / 6) * (28 / 25 : ℝ) * ((2 ^ ell : ℕ) : ℝ)) * ((num3 : ℝ) / (3 * (M : ℝ))) := by
      rw [hct_eq, ← hell_eq]
      exact mul_le_mul_of_nonneg_left hlog_div (by positivity)
    have hrew1 : (Ct23 (Nat.gcd m 6) * (28 / 25 : ℝ) * ((2 ^ (m.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ)) *
        (1 + (1 / 3 : ℝ) * Real.log X) / X =
        (Ct23 (Nat.gcd m 6) * (28 / 25 : ℝ) * ((2 ^ (m.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ)) *
        ((1 + (1 / 3 : ℝ) * Real.log X) / X) := by ring
    have hrew2 : (((ct6 : ℝ) / 6) * (28 / 25 : ℝ) * ((2 ^ ell : ℕ) : ℝ)) * ((num3 : ℝ) / (3 * (M : ℝ))) =
        (((ct6 * 28 * (2 ^ ell) * num3 * U : ℕ) : ℝ) / ((6 * 25 * 3 * M : ℕ) : ℝ)) / (U : ℝ) := by
      push_cast; field_simp [hUpos.ne', (Nat.cast_pos.mpr hM).ne']; ring
    have h2 : (((ct6 * 28 * (2 ^ ell) * num3 * U : ℕ) : ℝ) / ((6 * 25 * 3 * M : ℕ) : ℝ)) / (U : ℝ) ≤
        (ceilDiv (ct6 * 28 * (2 ^ ell) * num3 * U) (6 * 25 * 3 * M) : ℝ) / (U : ℝ) :=
      div_le_div_of_nonneg_right hceil hUpos.le
    linarith
  push_cast; rw [add_div]; linarith

lemma min_div_of_nonneg' {a b c : ℝ} (hc : 0 ≤ c) : min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc)]

lemma max_div_of_nonneg' {a b c : ℝ} (hc : 0 ≤ c) : max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

lemma bestTailAt_sound {M num3 : ℕ} {EJ : List ℕ}
    (hM : 1 ≤ M) (hEJ_nd : EJ.Nodup) (hEJ_prime : ∀ q ∈ EJ, q.Prime)
    (hlog : 1 + (1 / 3 : ℝ) * Real.log (M : ℝ) ≤ (num3 : ℝ) / 3)
    (hBp36 : ∀ W, 0 < W → ∀ X, 1 ≤ X → B_func W X ≤ (28 / 25 : ℝ) * delta W +
      (Ct23 (Nat.gcd W 6) * (28 / 25 : ℝ) * ((2 ^ (W.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ)) *
        (1 + (1 / 3 : ℝ) * Real.log X) / X)
    (hB_anti : ∀ W1 W2, W1 ∣ W2 → ∀ X, B_func W2 X ≤ B_func W1 X)
    (htot_prod : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → (∏ q ∈ S, q).totient = ∏ q ∈ S, (q - 1))
    {X : ℝ} (hXM : (M : ℝ) ≤ X) :
    B_func (listProd EJ) X ≤ (bestTailAt M num3 EJ : ℝ) / (U : ℝ) := by
  have hdvd_filt : ∀ (p : ℕ → Bool), listProd (EJ.filter p) ∣ listProd EJ := by
    intro p
    rw [listProd_eq_prod, listProd_eq_prod]
    exact (List.filter_sublist).prod_dvd_prod
  unfold bestTailAt
  have h0 := tailAtOne_sound hM hEJ_nd hEJ_prime hlog hBp36 htot_prod hXM
  have h7 : B_func (listProd EJ) X ≤ (tailAtOne M num3 (EJ.filter (· ≤ 7)) : ℝ) / (U : ℝ) :=
    (hB_anti _ _ (hdvd_filt _) X).trans
      (tailAtOne_sound hM (hEJ_nd.filter _) (fun q hq => hEJ_prime q (List.mem_of_mem_filter hq)) hlog hBp36 htot_prod hXM)
  have h5 : B_func (listProd EJ) X ≤ (tailAtOne M num3 (EJ.filter (· ≤ 5)) : ℝ) / (U : ℝ) :=
    (hB_anti _ _ (hdvd_filt _) X).trans
      (tailAtOne_sound hM (hEJ_nd.filter _) (fun q hq => hEJ_prime q (List.mem_of_mem_filter hq)) hlog hBp36 htot_prod hXM)
  have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
  rw [Nat.cast_min, Nat.cast_min, min_div_of_nonneg' hUpos.le, min_div_of_nonneg' hUpos.le]
  exact le_min h0 (le_min h7 h5)

/-! ### Part 4E: evalBound, sumSubsetsJ, boundSingleR, checkRefineRec, and recipient_small_n -/

lemma evalBound_sound {d N M : ℕ} {EJ : List ℕ}
    (hdN : N < 2 ^ d) (hNM : N ≤ M) (hM1200 : M ≤ 1200) (hN1 : 1 ≤ N)
    (hEJ_nd : EJ.Nodup) (hEJ_prime : ∀ q ∈ EJ, q.Prime)
    (hN_log : 1 + (1 / 3 : ℝ) * Real.log (N : ℝ) ≤ ((if N ≤ 140 then 8 else if N ≤ 400 then 9 else 10 : ℕ) : ℝ) / 3)
    (hBp36 : ∀ W, 0 < W → ∀ X, 1 ≤ X → B_func W X ≤ (28 / 25 : ℝ) * delta W +
      (Ct23 (Nat.gcd W 6) * (28 / 25 : ℝ) * ((2 ^ (W.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ)) *
        (1 + (1 / 3 : ℝ) * Real.log X) / X)
    (hB_anti : ∀ W1 W2, W1 ∣ W2 → ∀ X, B_func W2 X ≤ B_func W1 X)
    (htot_prod : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → (∏ q ∈ S, q).totient = ∏ q ∈ S, (q - 1)) :
    let env := buildEnv d N (buildWTree M d 0) EJ
    (∀ X : ℝ, B_func (listProd EJ) X ≤ (env.sup1 : ℝ) / (U : ℝ)) ∧
    (∀ a b : ℕ, 0 < b →
      B_func (listProd EJ) ((a : ℝ) / (b : ℝ)) ≤ (evalBound env a b true : ℝ) / (U : ℝ) ∧
      ∀ X : ℝ, (a : ℝ) / (b : ℝ) ≤ X → B_func (listProd EJ) X ≤ (evalBound env a b false : ℝ) / (U : ℝ)) := by
  intro env
  have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
  -- Threshold log bounds: 1000 < e^7, 2900 < e^8, 8000 < e^9, 22000 < e^10, 160000 < e^12
  have hlog1k : 1 + (1 / 3 : ℝ) * Real.log (1000 : ℕ) ≤ (10 : ℝ) / 3 := by
    have h := log_le_nat_of_pow (M := 1000) (k := 7) (by decide) (by decide)
    norm_num at h ⊢; linarith
  have hlog2900 : 1 + (1 / 3 : ℝ) * Real.log (2900 : ℕ) ≤ (11 : ℝ) / 3 := by
    have h := log_le_nat_of_pow (M := 2900) (k := 8) (by decide) (by decide)
    norm_num at h ⊢; linarith
  have hlog8k : 1 + (1 / 3 : ℝ) * Real.log (8000 : ℕ) ≤ (12 : ℝ) / 3 := by
    have h := log_le_nat_of_pow (M := 8000) (k := 9) (by decide) (by decide)
    norm_num at h ⊢; linarith
  have hlog22k : 1 + (1 / 3 : ℝ) * Real.log (22000 : ℕ) ≤ (13 : ℝ) / 3 := by
    have h := log_le_nat_of_pow (M := 22000) (k := 10) (by decide) (by decide)
    norm_num at h ⊢; linarith
  have hlog160k : 1 + (1 / 3 : ℝ) * Real.log (160000 : ℕ) ≤ (15 : ℝ) / 3 := by
    have h := log_le_nat_of_pow (M := 160000) (k := 12) (by decide) (by decide)
    norm_num at h ⊢; linarith
  have htN_ok : ∀ X : ℝ, (N : ℝ) ≤ X → B_func (listProd EJ) X ≤ (env.tN : ℝ) / (U : ℝ) := fun X hX =>
    bestTailAt_sound hN1 hEJ_nd hEJ_prime hN_log hBp36 hB_anti htot_prod hX
  have ht1k_ok : ∀ X : ℝ, (1000 : ℝ) ≤ X → B_func (listProd EJ) X ≤ (env.t1k : ℝ) / (U : ℝ) := fun X hX =>
    bestTailAt_sound (by decide) hEJ_nd hEJ_prime hlog1k hBp36 hB_anti htot_prod (by simpa using hX)
  have ht2900_ok : ∀ X : ℝ, (2900 : ℝ) ≤ X → B_func (listProd EJ) X ≤ (env.t2900 : ℝ) / (U : ℝ) := fun X hX =>
    bestTailAt_sound (by decide) hEJ_nd hEJ_prime hlog2900 hBp36 hB_anti htot_prod (by simpa using hX)
  have ht8k_ok : ∀ X : ℝ, (8000 : ℝ) ≤ X → B_func (listProd EJ) X ≤ (env.t8k : ℝ) / (U : ℝ) := fun X hX =>
    bestTailAt_sound (by decide) hEJ_nd hEJ_prime hlog8k hBp36 hB_anti htot_prod (by simpa using hX)
  have ht22k_ok : ∀ X : ℝ, (22000 : ℝ) ≤ X → B_func (listProd EJ) X ≤ (env.t22k : ℝ) / (U : ℝ) := fun X hX =>
    bestTailAt_sound (by decide) hEJ_nd hEJ_prime hlog22k hBp36 hB_anti htot_prod (by simpa using hX)
  have ht160k_ok : ∀ X : ℝ, (160000 : ℝ) ≤ X → B_func (listProd EJ) X ≤ (env.t160k : ℝ) / (U : ℝ) := fun X hX =>
    bestTailAt_sound (by decide) hEJ_nd hEJ_prime hlog160k hBp36 hB_anti htot_prod (by simpa using hX)
  have hfs_dep : HasDepth d env.fsTree := buildPrefix_hasDepth EJ (buildWTree_hasDepth M d 0)
  have hfs_ge : ∀ i, i ≤ N → F_func (listProd EJ) i ≤ ((BTree.get d i env.fsTree : ℕ) : ℝ) / (U : ℝ) := by
    intro i hi
    have hpre := (buildPrefix_sound EJ hEJ_prime M hM1200 d 0 0).2 i (by omega)
    simp only [zero_add, Nat.cast_zero, zero_div] at hpre
    have hfilt_eq : (Finset.Icc 1 i).filter (fun s => Squarefree s ∧ Nat.Coprime s (listProd EJ)) =
        (Finset.Icc 0 i).filter (fun s => 1 ≤ s ∧ s ≤ M ∧ Squarefree s ∧ Nat.Coprime s (listProd EJ)) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨h1, h2⟩, hsq, hcop⟩ => ⟨⟨by omega, h2⟩, h1, by omega, hsq, hcop⟩,
        fun ⟨⟨_, h2⟩, h1, _, hsq, hcop⟩ => ⟨⟨h1, h2⟩, hsq, hcop⟩⟩
    unfold F_func; rw [hfilt_eq]; exact hpre
  have hsuf := buildSuf_sound N hfs_dep (lo := 0) (curMax := env.tN)
  have hsuf_B : ∀ i, i ≤ N → ∀ X : ℝ, (i : ℝ) ≤ X →
      B_func (listProd EJ) X ≤ ((BTree.get d i env.sufTree : ℕ) : ℝ) / (U : ℝ) := by
    intro i hi X hXi
    by_cases hX1 : X < 1
    · unfold B_func; rw [if_pos hX1]; positivity
    · push Not at hX1
      by_cases hXN : (N : ℝ) ≤ X
      · have h1 := htN_ok X hXN
        have h2 : env.tN ≤ BTree.get d i env.sufTree := (hsuf.2.2 i (by omega)).1
        have h2R : (env.tN : ℝ) / (U : ℝ) ≤ ((BTree.get d i env.sufTree : ℕ) : ℝ) / (U : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast h2) hUpos.le
        exact h1.trans h2R
      · push Not at hXN
        set k := Nat.floor X
        have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hX1)
        have hk_le_N : k ≤ N := by
          have : (k : ℝ) ≤ X := Nat.floor_le (by linarith)
          have : (k : ℝ) < (N : ℝ) := this.trans_lt hXN
          have : k < N := by exact_mod_cast this
          omega
        have hi_le_k : i ≤ k := Nat.le_floor hXi
        have hFk : F_func (listProd EJ) k ≤ ((BTree.get d k env.fsTree : ℕ) : ℝ) / (U : ℝ) := hfs_ge k hk_le_N
        have hceil := ceilDiv_ge (a := BTree.get d k env.fsTree) (b := k) hk1
        have hsuf_k : ceilDiv (BTree.get d k env.fsTree) k ≤ BTree.get d i env.sufTree := by
          have := (hsuf.2.2 i (by omega)).2 k hi_le_k (by omega) (by omega) (by omega)
          change ceilDiv (BTree.get d k env.fsTree) k ≤ BTree.get d i (buildSuf N d 0 env.tN env.fsTree).2
          simpa only [zero_add] using this
        have hXge_k : (k : ℝ) ≤ X := Nat.floor_le (by linarith)
        have hFnn : 0 ≤ F_func (listProd EJ) k := by
          unfold F_func; exact Finset.sum_nonneg fun s hs => by
            unfold delta; exact div_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        unfold B_func; rw [if_neg (by linarith)]
        calc (1 / X) * F_func (listProd EJ) k
          ≤ (1 / (k : ℝ)) * F_func (listProd EJ) k :=
              mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (Nat.cast_pos.mpr hk1) hXge_k) hFnn
          _ ≤ (1 / (k : ℝ)) * (((BTree.get d k env.fsTree : ℕ) : ℝ) / (U : ℝ)) :=
              mul_le_mul_of_nonneg_left hFk (by positivity)
          _ = (((BTree.get d k env.fsTree : ℕ) : ℝ) / (k : ℝ)) / (U : ℝ) := by ring
          _ ≤ (ceilDiv (BTree.get d k env.fsTree) k : ℝ) / (U : ℝ) := div_le_div_of_nonneg_right hceil hUpos.le
          _ ≤ ((BTree.get d i env.sufTree : ℕ) : ℝ) / (U : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hsuf_k) hUpos.le
  refine ⟨fun X => ?_, fun a b hb => ?_⟩
  · by_cases hX1 : X < 1
    · unfold B_func; rw [if_pos hX1]; positivity
    · push Not at hX1; exact hsuf_B 1 hN1 X (by simpa using hX1)
  · have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    -- Helper: for X ≥ a / b, handle all 6 tail tiers plus the < N branch
    have hboth : ∀ (ex : Bool) (X : ℝ), (if ex then X = (a : ℝ) / (b : ℝ) else (a : ℝ) / (b : ℝ) ≤ X) →
        B_func (listProd EJ) X ≤ (evalBound env a b ex : ℝ) / (U : ℝ) := by
      intro ex X hXcond
      have hXge : (a : ℝ) / (b : ℝ) ≤ X := by cases ex <;> simp_all
      unfold evalBound
      have hN_env : env.N = N := rfl
      have hd_env : env.d = d := rfl
      rw [hN_env, hd_env]
      by_cases h160 : a ≥ 160000 * b
      · rw [if_pos h160]
        have : (160000 : ℝ) ≤ (a : ℝ) / (b : ℝ) := (le_div_iff₀ hbpos).mpr (by exact_mod_cast h160)
        exact ht160k_ok X (this.trans hXge)
      · rw [if_neg h160]
        by_cases h22 : a ≥ 22000 * b
        · rw [if_pos h22]
          have : (22000 : ℝ) ≤ (a : ℝ) / (b : ℝ) := (le_div_iff₀ hbpos).mpr (by exact_mod_cast h22)
          exact ht22k_ok X (this.trans hXge)
        · rw [if_neg h22]
          by_cases h8 : a ≥ 8000 * b
          · rw [if_pos h8]
            have : (8000 : ℝ) ≤ (a : ℝ) / (b : ℝ) := (le_div_iff₀ hbpos).mpr (by exact_mod_cast h8)
            exact ht8k_ok X (this.trans hXge)
          · rw [if_neg h8]
            by_cases h29 : a ≥ 2900 * b
            · rw [if_pos h29]
              have : (2900 : ℝ) ≤ (a : ℝ) / (b : ℝ) := (le_div_iff₀ hbpos).mpr (by exact_mod_cast h29)
              exact ht2900_ok X (this.trans hXge)
            · rw [if_neg h29]
              by_cases h1k : a ≥ 1000 * b
              · rw [if_pos h1k]
                have : (1000 : ℝ) ≤ (a : ℝ) / (b : ℝ) := (le_div_iff₀ hbpos).mpr (by exact_mod_cast h1k)
                exact ht1k_ok X (this.trans hXge)
              · rw [if_neg h1k]
                by_cases hN : a ≥ N * b
                · rw [if_pos hN]
                  have : (N : ℝ) ≤ (a : ℝ) / (b : ℝ) := (le_div_iff₀ hbpos).mpr (by exact_mod_cast hN)
                  exact htN_ok X (this.trans hXge)
                · rw [if_neg hN]
                  set i := a / b
                  have hilt : i < N := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
                  have hi_floor : i = Nat.floor ((a : ℝ) / (b : ℝ)) := by
                    symm
                    rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg a) hbpos.le)]
                    constructor
                    · rw [le_div_iff₀ hbpos]
                      exact_mod_cast Nat.div_mul_le_self a b
                    · rw [div_lt_iff₀ hbpos]
                      have h1 : a < (i + 1) * b := by
                        have hdm := Nat.div_add_mod a b
                        have hlt := Nat.mod_lt a hb
                        dsimp [i]; nlinarith
                      exact_mod_cast h1
                  have hz_bound : ∀ Y : ℝ, (a : ℝ) / (b : ℝ) ≤ Y → Nat.floor Y = i →
                      B_func (listProd EJ) Y ≤ ((if a == 0 then 0 else ceilDiv (BTree.get d i env.fsTree * b) a : ℕ) : ℝ) / (U : ℝ) := by
                    intro Y hYa hflY
                    by_cases ha0 : a = 0
                    · subst ha0
                      have hi0 : i = 0 := by simp [i]
                      have hYlt1 : Y < 1 := by
                        by_contra h1; push Not at h1
                        have : 1 ≤ Nat.floor Y := Nat.le_floor (by exact_mod_cast h1)
                        omega
                      unfold B_func; rw [if_pos hYlt1]; simp
                    · rw [if_neg (by simp [ha0])]
                      by_cases hY1 : Y < 1
                      · unfold B_func; rw [if_pos hY1]; positivity
                      · push Not at hY1
                        have hapos : 0 < a := by omega
                        have hFi : F_func (listProd EJ) i ≤ ((BTree.get d i env.fsTree : ℕ) : ℝ) / (U : ℝ) := hfs_ge i hilt.le
                        have hFnn : 0 ≤ F_func (listProd EJ) i := by
                          unfold F_func; exact Finset.sum_nonneg fun s _ => by
                            unfold delta; exact div_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                        have hceil := ceilDiv_ge (a := BTree.get d i env.fsTree * b) hapos
                        unfold B_func; rw [if_neg (by linarith), hflY]
                        have h1 : 1 / Y ≤ (b : ℝ) / (a : ℝ) := by
                          rw [one_div, show (b : ℝ) / (a : ℝ) = ((a : ℝ) / (b : ℝ))⁻¹ by field_simp [hbpos.ne', (Nat.cast_pos.mpr hapos).ne']]
                          exact inv_anti₀ (div_pos (Nat.cast_pos.mpr hapos) hbpos) hYa
                        calc (1 / Y) * F_func (listProd EJ) i
                          ≤ ((b : ℝ) / (a : ℝ)) * F_func (listProd EJ) i := mul_le_mul_of_nonneg_right h1 hFnn
                          _ ≤ ((b : ℝ) / (a : ℝ)) * (((BTree.get d i env.fsTree : ℕ) : ℝ) / (U : ℝ)) := mul_le_mul_of_nonneg_left hFi (by positivity)
                          _ = (((BTree.get d i env.fsTree * b : ℕ) : ℝ) / (a : ℝ)) / (U : ℝ) := by push_cast; ring
                          _ ≤ (ceilDiv (BTree.get d i env.fsTree * b) a : ℝ) / (U : ℝ) := div_le_div_of_nonneg_right hceil hUpos.le
                  cases ex
                  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_max, max_div_of_nonneg' hUpos.le]
                    by_cases hfl : Nat.floor X = i
                    · exact (hz_bound X hXge hfl).trans (le_max_left _ _)
                    · have hfl_ge : i + 1 ≤ Nat.floor X := by
                        have h1 : i ≤ Nat.floor X := by rw [hi_floor]; exact Nat.floor_mono hXge
                        omega
                      have hXge_ip1 : ((i + 1 : ℕ) : ℝ) ≤ X := by
                        have h1 : ((i + 1 : ℕ) : ℝ) ≤ (Nat.floor X : ℝ) := by exact_mod_cast hfl_ge
                        exact h1.trans (Nat.floor_le (by linarith [show (0 : ℝ) ≤ (a : ℝ) / (b : ℝ) by positivity]))
                      exact (hsuf_B (i + 1) (by omega) X hXge_ip1).trans (le_max_right _ _)
                  · simp only [↓reduceIte] at hXcond ⊢
                    exact hz_bound X hXge (by rw [hXcond, hi_floor])
    exact ⟨hboth true ((a : ℝ) / (b : ℝ)) (by simp), fun X hX => hboth false X (by simp [hX])⟩

/-! ### Subset sum and interval-max soundness lemmas -/

lemma sumSubsetsJ_sound (env : RecEnv) (num denBase : ℕ)
    (_hden : 0 < denBase) (g : ℕ → ℝ)
    (hg : ∀ L, 0 < L → g L ≤ (evalBound env num (denBase * L * L) false : ℝ) / (U : ℝ)) :
    ∀ (qs : List ℕ) (Lp Lphi : ℕ) (onlyProp isProp : Bool),
      qs.Nodup → (∀ q ∈ qs, q.Prime) → 0 < Lp → 0 < Lphi →
      (∀ q ∈ qs, Nat.Coprime q Lp) →
      (∑ S ∈ qs.toFinset.powerset.filter (fun S => !onlyProp || isProp || S ≠ qs.toFinset),
        g (Lp * ∏ q ∈ S, q) / ((Lphi * (∏ q ∈ S, q).totient : ℕ) : ℝ)) ≤
      (sumSubsetsJ env num denBase qs Lp Lphi onlyProp isProp : ℝ) / (U : ℝ) := by
  intro qs
  induction qs with
  | nil =>
    intro Lp Lphi onlyProp isProp _ _ hLp hLphi _
    simp only [sumSubsetsJ]
    by_cases hcond : (!onlyProp || isProp) = true
    · rw [if_pos hcond]
      have hfilt : ([] : List ℕ).toFinset.powerset.filter (fun S => !onlyProp || isProp || decide (S ≠ ([] : List ℕ).toFinset)) = {∅} := by
        ext S; simp [hcond]
      rw [hfilt, Finset.sum_singleton, Finset.prod_empty, mul_one, Nat.totient_one, mul_one]
      have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
      have hceil := ceilDiv_ge (a := evalBound env num (denBase * Lp * Lp) false) hLphi
      calc g Lp / (Lphi : ℝ)
        ≤ ((evalBound env num (denBase * Lp * Lp) false : ℝ) / (U : ℝ)) / (Lphi : ℝ) :=
            div_le_div_of_nonneg_right (hg Lp hLp) (Nat.cast_nonneg Lphi)
        _ = ((evalBound env num (denBase * Lp * Lp) false : ℝ) / (Lphi : ℝ)) / (U : ℝ) := by ring
        _ ≤ (ceilDiv (evalBound env num (denBase * Lp * Lp) false) Lphi : ℝ) / (U : ℝ) :=
            div_le_div_of_nonneg_right hceil hUpos.le
    · rw [if_neg hcond]
      have hfilt : ([] : List ℕ).toFinset.powerset.filter (fun S => !onlyProp || isProp || decide (S ≠ ([] : List ℕ).toFinset)) = ∅ := by
        ext S; simp [hcond]; intro h; simp [h]
      rw [hfilt, Finset.sum_empty]; simp
  | cons q qs ih =>
    intro Lp Lphi onlyProp isProp hnd hpr hLp hLphi hcop
    rw [List.nodup_cons] at hnd
    have hqp : q.Prime := hpr q (by simp)
    have hqnot : q ∉ qs.toFinset := by simpa using hnd.1
    simp only [List.toFinset_cons, sumSubsetsJ]
    -- Partition (insert q qs.toFinset).powerset into (S not containing q) ∪ (insert q S)
    let T0 := qs.toFinset.powerset.filter (fun S => !onlyProp || true || S ≠ qs.toFinset)
    let T1 := qs.toFinset.powerset.filter (fun S => !onlyProp || isProp || S ≠ qs.toFinset)
    let Tall := (insert q qs.toFinset).powerset.filter (fun S => !onlyProp || isProp || S ≠ insert q qs.toFinset)
    have hpart : Tall = T0 ∪ T1.image (insert q) := by
      ext S
      simp only [Tall, T0, T1, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
        Bool.or_true, Bool.true_or, and_true]
      constructor
      · rintro ⟨hSsub, hScond⟩
        by_cases hqS : q ∈ S
        · right
          refine ⟨S.erase q, ⟨?_, ?_⟩, Finset.insert_erase hqS⟩
          · intro x hx; have := hSsub (Finset.mem_of_mem_erase hx); rw [Finset.mem_insert] at this
            exact this.resolve_left (Finset.ne_of_mem_erase hx)
          · simp only [Bool.or_eq_true, decide_eq_true_eq] at hScond ⊢
            rcases hScond with h1 | hne
            · exact Or.inl h1
            · right; intro heq; apply hne; rw [← heq, Finset.insert_erase hqS]
        · left
          intro x hx; have := hSsub hx; rw [Finset.mem_insert] at this
          exact this.resolve_left fun h => hqS (h ▸ hx)
      · rintro (hS0 | ⟨S', ⟨hS'sub, hS'cond⟩, rfl⟩)
        · refine ⟨hS0.trans (Finset.subset_insert q _), ?_⟩
          have hne : S ≠ insert q qs.toFinset := fun heq => hqnot (hS0 (heq ▸ Finset.mem_insert_self q _))
          simp [hne]
        · refine ⟨Finset.insert_subset_insert q hS'sub, ?_⟩
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hS'cond ⊢
          rcases hS'cond with h1 | hne
          · exact Or.inl h1
          · right; intro heq; apply hne
            have hqnot' : q ∉ S' := fun h => hqnot (hS'sub h)
            have := congrArg (fun X => X.erase q) heq
            simpa [Finset.erase_insert hqnot', Finset.erase_insert hqnot] using this
    have hdisj : Disjoint T0 (T1.image (insert q)) := by
      rw [Finset.disjoint_left]
      intro S h0 h1
      rcases Finset.mem_image.mp h1 with ⟨S', _, rfl⟩
      exact hqnot ((Finset.mem_powerset.mp (Finset.mem_filter.mp h0).1) (Finset.mem_insert_self q S'))
    have hinj : Set.InjOn (insert q) (T1 : Set (Finset ℕ)) := by
      intro S1 h1 S2 h2 heq
      have hq1 : q ∉ S1 := fun h => hqnot ((Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1) h)
      have hq2 : q ∉ S2 := fun h => hqnot ((Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1) h)
      have := congrArg (fun X => X.erase q) heq
      simpa [Finset.erase_insert hq1, Finset.erase_insert hq2] using this
    rw [show (insert q qs.toFinset).powerset.filter (fun S => !onlyProp || isProp || S ≠ insert q qs.toFinset) = Tall from rfl,
        hpart, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hT0 := ih Lp Lphi onlyProp true hnd.2 (fun r hr => hpr r (by simp [hr])) hLp hLphi (fun r hr => hcop r (by simp [hr]))
    have hcop_q_prod : ∀ S ∈ T1, Nat.Coprime q (∏ r ∈ S, r) := by
      intro S hS
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hrqs : r ∈ qs := List.mem_toFinset.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hr)
      have hrp : r.Prime := hpr r (by simp [hrqs])
      have hne : q ≠ r := fun h => hnd.1 (h ▸ hrqs)
      exact (hqp.coprime_iff_not_dvd).mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hqp hrp).mp hd)
    have hT1_rew : ∑ S ∈ T1, g (Lp * ∏ r ∈ insert q S, r) / ((Lphi * (∏ r ∈ insert q S, r).totient : ℕ) : ℝ) =
        ∑ S ∈ T1, g ((Lp * q) * ∏ r ∈ S, r) / (((Lphi * (q - 1)) * (∏ r ∈ S, r).totient : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hqS : q ∉ S := fun h => hqnot ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) h)
      rw [Finset.prod_insert hqS, Nat.totient_mul (hcop_q_prod S hS), Nat.totient_prime hqp]
      congr 1 <;> [congr 1; congr 1] <;> ring
    rw [hT1_rew]
    have hT1 := ih (Lp * q) (Lphi * (q - 1)) onlyProp isProp hnd.2 (fun r hr => hpr r (by simp [hr]))
      (Nat.mul_pos hLp hqp.pos) (Nat.mul_pos hLphi (by have := hqp.two_le; omega))
      (fun r hr => (hcop r (by simp [hr])).mul_right ((hpr r (by simp [hr])).coprime_iff_not_dvd.mpr fun hd =>
        hnd.1 (((Nat.prime_dvd_prime_iff_eq (hpr r (by simp [hr])) hqp).mp hd) ▸ hr)))
    exact (add_le_add hT0 hT1).trans_eq (by push_cast; rw [add_div])

lemma sumSup1J_sound (sup1 : ℕ) :
    ∀ (qs : List ℕ) (Lphi : ℕ) (onlyProp isProp : Bool),
      qs.Nodup → (∀ q ∈ qs, q.Prime) → 0 < Lphi →
      (∑ S ∈ qs.toFinset.powerset.filter (fun S => !onlyProp || isProp || S ≠ qs.toFinset),
        ((sup1 : ℝ) / (U : ℝ)) / ((Lphi * (∏ q ∈ S, q).totient : ℕ) : ℝ)) ≤
      (sumSup1J sup1 qs Lphi onlyProp isProp : ℝ) / (U : ℝ) := by
  intro qs
  induction qs with
  | nil =>
    intro Lphi onlyProp isProp _ _ hLphi
    simp only [sumSup1J]
    by_cases hcond : (!onlyProp || isProp) = true
    · rw [if_pos hcond]
      have hfilt : ([] : List ℕ).toFinset.powerset.filter (fun S => !onlyProp || isProp || decide (S ≠ ([] : List ℕ).toFinset)) = {∅} := by
        ext S; simp [hcond]
      rw [hfilt, Finset.sum_singleton, Finset.prod_empty, Nat.totient_one, mul_one]
      have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
      have hceil := ceilDiv_ge (a := sup1) hLphi
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right hceil hUpos.le
    · rw [if_neg hcond]
      have hfilt : ([] : List ℕ).toFinset.powerset.filter (fun S => !onlyProp || isProp || decide (S ≠ ([] : List ℕ).toFinset)) = ∅ := by
        ext S; simp [hcond]; intro h; simp [h]
      rw [hfilt, Finset.sum_empty]; simp
  | cons q qs ih =>
    intro Lphi onlyProp isProp hnd hpr hLphi
    rw [List.nodup_cons] at hnd
    have hqp : q.Prime := hpr q (by simp)
    have hqnot : q ∉ qs.toFinset := by simpa using hnd.1
    simp only [List.toFinset_cons, sumSup1J]
    let T0 := qs.toFinset.powerset.filter (fun S => !onlyProp || true || S ≠ qs.toFinset)
    let T1 := qs.toFinset.powerset.filter (fun S => !onlyProp || isProp || S ≠ qs.toFinset)
    let Tall := (insert q qs.toFinset).powerset.filter (fun S => !onlyProp || isProp || S ≠ insert q qs.toFinset)
    have hpart : Tall = T0 ∪ T1.image (insert q) := by
      ext S
      simp only [Tall, T0, T1, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
        Bool.or_true, Bool.true_or, and_true]
      constructor
      · rintro ⟨hSsub, hScond⟩
        by_cases hqS : q ∈ S
        · right
          refine ⟨S.erase q, ⟨?_, ?_⟩, Finset.insert_erase hqS⟩
          · intro x hx; have := hSsub (Finset.mem_of_mem_erase hx); rw [Finset.mem_insert] at this
            exact this.resolve_left (Finset.ne_of_mem_erase hx)
          · simp only [Bool.or_eq_true, decide_eq_true_eq] at hScond ⊢
            rcases hScond with h1 | hne
            · exact Or.inl h1
            · right; intro heq; apply hne; rw [← heq, Finset.insert_erase hqS]
        · left; intro x hx; have := hSsub hx; rw [Finset.mem_insert] at this
          exact this.resolve_left fun h => hqS (h ▸ hx)
      · rintro (hS0 | ⟨S', ⟨hS'sub, hS'cond⟩, rfl⟩)
        · refine ⟨hS0.trans (Finset.subset_insert q _), ?_⟩
          have hne : S ≠ insert q qs.toFinset := fun heq => hqnot (hS0 (heq ▸ Finset.mem_insert_self q _))
          simp [hne]
        · refine ⟨Finset.insert_subset_insert q hS'sub, ?_⟩
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hS'cond ⊢
          rcases hS'cond with h1 | hne
          · exact Or.inl h1
          · right; intro heq; apply hne
            have hqnot' : q ∉ S' := fun h => hqnot (hS'sub h)
            have := congrArg (fun X => X.erase q) heq
            simpa [Finset.erase_insert hqnot', Finset.erase_insert hqnot] using this
    have hdisj : Disjoint T0 (T1.image (insert q)) := by
      rw [Finset.disjoint_left]; intro S h0 h1
      rcases Finset.mem_image.mp h1 with ⟨S', _, rfl⟩
      exact hqnot ((Finset.mem_powerset.mp (Finset.mem_filter.mp h0).1) (Finset.mem_insert_self q S'))
    have hinj : Set.InjOn (insert q) (T1 : Set (Finset ℕ)) := by
      intro S1 h1 S2 h2 heq
      have hq1 : q ∉ S1 := fun h => hqnot ((Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1) h)
      have hq2 : q ∉ S2 := fun h => hqnot ((Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1) h)
      have := congrArg (fun X => X.erase q) heq
      simpa [Finset.erase_insert hq1, Finset.erase_insert hq2] using this
    rw [show (insert q qs.toFinset).powerset.filter (fun S => !onlyProp || isProp || S ≠ insert q qs.toFinset) = Tall from rfl,
        hpart, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hT0 := ih Lphi onlyProp true hnd.2 (fun r hr => hpr r (by simp [hr])) hLphi
    have hcop_q_prod : ∀ S ∈ T1, Nat.Coprime q (∏ r ∈ S, r) := fun S hS =>
      Nat.Coprime.prod_right fun r hr => by
        have hrqs : r ∈ qs := List.mem_toFinset.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hr)
        have hrp : r.Prime := hpr r (by simp [hrqs])
        exact (hqp.coprime_iff_not_dvd).mpr fun hd => hnd.1 (((Nat.prime_dvd_prime_iff_eq hqp hrp).mp hd) ▸ hrqs)
    have hT1_rew : ∑ S ∈ T1, ((sup1 : ℝ) / (U : ℝ)) / ((Lphi * (∏ r ∈ insert q S, r).totient : ℕ) : ℝ) =
        ∑ S ∈ T1, ((sup1 : ℝ) / (U : ℝ)) / (((Lphi * (q - 1)) * (∏ r ∈ S, r).totient : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hqS : q ∉ S := fun h => hqnot ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) h)
      rw [Finset.prod_insert hqS, Nat.totient_mul (hcop_q_prod S hS), Nat.totient_prime hqp]
      congr 1; congr 1; ring
    rw [hT1_rew]
    have hT1 := ih (Lphi * (q - 1)) onlyProp isProp hnd.2 (fun r hr => hpr r (by simp [hr]))
      (Nat.mul_pos hLphi (by have := hqp.two_le; omega))
    exact (add_le_add hT0 hT1).trans_eq (by push_cast; rw [add_div])

lemma boundSingleR_sound {P J Rrest : ℕ} {env : RecEnv} {jSub : List ℕ} {onlyProp : Bool} {r0 r : ℕ}
    (hP : 0 < P) (hr0 : 2 ≤ r0) (hr : r0 ≤ r)
    (hJ_nd : jSub.Nodup) (hJ_pr : ∀ q ∈ jSub, q.Prime)
    (W : ℕ) (hsup1 : ∀ X : ℝ, B_func W X ≤ (env.sup1 : ℝ) / (U : ℝ))
    (hev : ∀ a b : ℕ, 0 < b → ∀ X : ℝ, (a : ℝ) / (b : ℝ) ≤ X → B_func W X ≤ (evalBound env a b false : ℝ) / (U : ℝ))
    (jVal : Finset ℕ → ℕ)
    (hjVal : ∀ S ∈ jSub.toFinset.powerset.filter (fun S => !onlyProp || false || S ≠ jSub.toFinset),
      (3 * (J : ℝ) * (Rrest : ℝ)) / ((P : ℝ) * (r : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ) ^ 2) ≤
        (3 * (jVal S : ℝ)) / ((P : ℝ) * (r : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) :
    (1 / ((r - 1 : ℕ) : ℝ)) *
      (∑ S ∈ jSub.toFinset.powerset.filter (fun S => !onlyProp || false || S ≠ jSub.toFinset),
        B_func W ((3 * (jVal S : ℝ)) / ((P : ℝ) * (r : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) / (((∏ q ∈ S, q).totient : ℕ) : ℝ)) ≤
    (boundSingleR P J Rrest (sumSup1J env.sup1 jSub 1 onlyProp false) env jSub onlyProp r0 : ℝ) / (U : ℝ) := by
  have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
  -- Helper: if lo ≤ r ≤ hi (with 2 ≤ lo), then LHS ≤ ceilDiv (sumSubsetsJ ... (P * hi) ...) (lo - 1) / U
  have hinterval : ∀ lo hi : ℕ, 2 ≤ lo → lo ≤ r → r ≤ hi →
      (1 / ((r - 1 : ℕ) : ℝ)) *
        (∑ S ∈ jSub.toFinset.powerset.filter (fun S => !onlyProp || false || S ≠ jSub.toFinset),
          B_func W ((3 * (jVal S : ℝ)) / ((P : ℝ) * (r : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) / (((∏ q ∈ S, q).totient : ℕ) : ℝ)) ≤
      (ceilDiv (sumSubsetsJ env (3 * J * Rrest) (P * hi) jSub 1 1 onlyProp false) (lo - 1) : ℝ) / (U : ℝ) := by
    intro lo hi hlo2 hlor hrhi
    have hhi_pos : 0 < hi := by omega
    have hlo_m1 : 0 < lo - 1 := by omega
    have hr_m1_ge : ((lo - 1 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : lo - 1 ≤ r - 1)
    have hsum_le : ∑ S ∈ jSub.toFinset.powerset.filter (fun S => !onlyProp || false || S ≠ jSub.toFinset),
          B_func W ((3 * (jVal S : ℝ)) / ((P : ℝ) * (r : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) / (((∏ q ∈ S, q).totient : ℕ) : ℝ) ≤
        (sumSubsetsJ env (3 * J * Rrest) (P * hi) jSub 1 1 onlyProp false : ℝ) / (U : ℝ) := by
      -- Apply sumSubsetsJ_sound with g L = evalBound env (3 * J * Rrest) (P * hi * L * L) false / U!
      have hss := sumSubsetsJ_sound env (3 * J * Rrest) (P * hi) (Nat.mul_pos hP hhi_pos)
        (fun L => (evalBound env (3 * J * Rrest) (P * hi * L * L) false : ℝ) / (U : ℝ))
        (fun _ _ => le_refl _) jSub 1 1 onlyProp false hJ_nd hJ_pr zero_lt_one zero_lt_one (fun _ _ => Nat.coprime_one_right _)
      refine (Finset.sum_le_sum fun S hS => ?_).trans (by simpa using hss)
      have hSpos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq =>
        (hJ_pr q (List.mem_toFinset.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hq))).pos
      have hX_ge : ((3 * J * Rrest : ℕ) : ℝ) / ((P * hi * (∏ q ∈ S, q) * (∏ q ∈ S, q) : ℕ) : ℝ) ≤
          (3 * (jVal S : ℝ)) / ((P : ℝ) * (r : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ)) := by
        have h1 := hjVal S hS
        have h2 : ((3 * J * Rrest : ℕ) : ℝ) / ((P * hi * (∏ q ∈ S, q) * (∏ q ∈ S, q) : ℕ) : ℝ) ≤
            (3 * (J : ℝ) * (Rrest : ℝ)) / ((P : ℝ) * (r : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ) ^ 2) := by
          have hnum : ((3 * J * Rrest : ℕ) : ℝ) = 3 * (J : ℝ) * (Rrest : ℝ) := by push_cast; ring
          have hden : ((P * hi * (∏ q ∈ S, q) * (∏ q ∈ S, q) : ℕ) : ℝ) =
              (P : ℝ) * (hi : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ) ^ 2 := by
            simp only [Nat.cast_mul]; ring
          have hPposR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
          have hrposR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
          have hSposR : (0 : ℝ) < ((∏ q ∈ S, q : ℕ) : ℝ) := Nat.cast_pos.mpr hSpos
          rw [hnum, hden]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hrhi) (Nat.cast_nonneg P)) (by positivity))
        exact h2.trans h1
      have hB := hev (3 * J * Rrest) (P * hi * (∏ q ∈ S, q) * (∏ q ∈ S, q))
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hP hhi_pos) hSpos) hSpos) _ hX_ge
      exact div_le_div_of_nonneg_right hB (Nat.cast_nonneg _)
    have hB_nn : ∀ X : ℝ, 0 ≤ B_func W X := fun X => by
      unfold B_func; split_ifs with hX
      · exact le_refl 0
      · push Not at hX
        have hXp : 0 < X := by linarith
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => by
          unfold delta; exact div_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hsum_nn : 0 ≤ ∑ S ∈ jSub.toFinset.powerset.filter (fun S => !onlyProp || false || S ≠ jSub.toFinset),
        B_func W ((3 * (jVal S : ℝ)) / ((P : ℝ) * (r : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) / (((∏ q ∈ S, q).totient : ℕ) : ℝ) :=
      Finset.sum_nonneg fun S _ => div_nonneg (hB_nn _) (Nat.cast_nonneg _)
    have hceil := ceilDiv_ge (a := sumSubsetsJ env (3 * J * Rrest) (P * hi) jSub 1 1 onlyProp false) hlo_m1
    calc (1 / ((r - 1 : ℕ) : ℝ)) * _
      ≤ (1 / ((lo - 1 : ℕ) : ℝ)) * _ :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (Nat.cast_pos.mpr hlo_m1) hr_m1_ge) hsum_nn
      _ ≤ (1 / ((lo - 1 : ℕ) : ℝ)) * ((sumSubsetsJ env (3 * J * Rrest) (P * hi) jSub 1 1 onlyProp false : ℝ) / (U : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((sumSubsetsJ env (3 * J * Rrest) (P * hi) jSub 1 1 onlyProp false : ℝ) / ((lo - 1 : ℕ) : ℝ)) / (U : ℝ) := by ring
      _ ≤ (ceilDiv (sumSubsetsJ env (3 * J * Rrest) (P * hi) jSub 1 1 onlyProp false) (lo - 1) : ℝ) / (U : ℝ) :=
          div_le_div_of_nonneg_right hceil hUpos.le
  unfold boundSingleR
  simp only [Nat.cast_max, max_div_of_nonneg' hUpos.le]
  by_cases h1 : r ≤ r0 + 4
  · exact (hinterval r0 (r0 + 4) hr0 hr h1).trans (le_max_left _ _)
  · by_cases h2 : r ≤ 2 * r0
    · exact (hinterval (r0 + 4) (2 * r0) (by omega) (by omega) h2).trans ((le_max_left _ _).trans (le_max_right _ _))
    · by_cases h3 : r ≤ 4 * r0
      · exact (hinterval (2 * r0) (4 * r0) (by omega) (by omega) h3).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      · by_cases h4 : r ≤ 12 * r0
        · exact (hinterval (4 * r0) (12 * r0) (by omega) (by omega) h4).trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
        · by_cases h5 : r ≤ 40 * r0
          · exact (hinterval (12 * r0) (40 * r0) (by omega) (by omega) h5).trans (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
          · -- r > 40 * r0: use sup1!
            have hc5_m1 : 0 < 40 * r0 - 1 := by omega
            have hr_ge : ((40 * r0 - 1 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 40 * r0 - 1 ≤ r - 1)
            have hsum_sup : ∑ S ∈ jSub.toFinset.powerset.filter (fun S => !onlyProp || false || S ≠ jSub.toFinset),
                  B_func W ((3 * (jVal S : ℝ)) / ((P : ℝ) * (r : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) / (((∏ q ∈ S, q).totient : ℕ) : ℝ) ≤
                (sumSup1J env.sup1 jSub 1 onlyProp false : ℝ) / (U : ℝ) := by
              have hs1 := sumSup1J_sound env.sup1 jSub 1 onlyProp false hJ_nd hJ_pr zero_lt_one
              refine (Finset.sum_le_sum fun S _ => div_le_div_of_nonneg_right (hsup1 _) (Nat.cast_nonneg _)).trans ?_
              simpa using hs1
            have hB_nn : ∀ X : ℝ, 0 ≤ B_func W X := fun X => by
              unfold B_func; split_ifs with hX
              · exact le_refl 0
              · push Not at hX
                have hXp : 0 < X := by linarith
                exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => by
                  unfold delta; exact div_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
            set Ssum := ∑ S ∈ jSub.toFinset.powerset.filter (fun S => !onlyProp || false || S ≠ jSub.toFinset),
                B_func W ((3 * (jVal S : ℝ)) / ((P : ℝ) * (r : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) / (((∏ q ∈ S, q).totient : ℕ) : ℝ)
            have hsum_nn : 0 ≤ Ssum :=
              Finset.sum_nonneg fun S _ => div_nonneg (hB_nn _) (Nat.cast_nonneg _)
            have hceil := ceilDiv_ge (a := sumSup1J env.sup1 jSub 1 onlyProp false) hc5_m1
            have hb5 : (1 / ((r - 1 : ℕ) : ℝ)) * Ssum ≤ (ceilDiv (sumSup1J env.sup1 jSub 1 onlyProp false) (40 * r0 - 1) : ℝ) / (U : ℝ) := by
              calc (1 / ((r - 1 : ℕ) : ℝ)) * Ssum
                ≤ (1 / ((40 * r0 - 1 : ℕ) : ℝ)) * Ssum :=
                    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (Nat.cast_pos.mpr hc5_m1) hr_ge) hsum_nn
                _ ≤ (1 / ((40 * r0 - 1 : ℕ) : ℝ)) * ((sumSup1J env.sup1 jSub 1 onlyProp false : ℝ) / (U : ℝ)) :=
                    mul_le_mul_of_nonneg_left hsum_sup (by positivity)
                _ = ((sumSup1J env.sup1 jSub 1 onlyProp false : ℝ) / ((40 * r0 - 1 : ℕ) : ℝ)) / (U : ℝ) := by ring
                _ ≤ (ceilDiv (sumSup1J env.sup1 jSub 1 onlyProp false) (40 * r0 - 1) : ℝ) / (U : ℝ) :=
                    div_le_div_of_nonneg_right hceil hUpos.le
            exact hb5.trans (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))

/-! ### Part 4F: Refinement Soundness, Part-3 (|L_R| >= 2) Soundness, and recipient_small_n -/

lemma powChoicesGo_covers {q cap : ℕ} (hq : 2 ≤ q) :
    ∀ (fuel k : ℕ) (acc : List (ℕ × Bool)) (e : ℕ), 1 ≤ k → k ≤ e →
      ∃ pr ∈ powChoicesGo q cap fuel (q ^ k) acc,
        (pr.2 = true ∧ q ^ e = pr.1) ∨ (pr.2 = false ∧ pr.1 ≤ q ^ e) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc e _ hke
    simp only [powChoicesGo]
    refine ⟨(q ^ k, false), by simp, Or.inr ⟨rfl, Nat.pow_le_pow_right (by omega) hke⟩⟩
  | succ f ih =>
    intro k acc e hk hke
    simp only [powChoicesGo]
    by_cases hcap : q ^ k ≥ cap
    · rw [if_pos hcap]
      refine ⟨(q ^ k, false), by simp, Or.inr ⟨rfl, Nat.pow_le_pow_right (by omega) hke⟩⟩
    · rw [if_neg hcap]
      rcases eq_or_lt_of_le hke with rfl | hlt
      · -- (q^k, true) is added to acc, and powChoicesGo preserves acc elements!
        have hmem_acc : ∀ fl pw (a : List (ℕ × Bool)) x, x ∈ a → x ∈ powChoicesGo q cap fl pw a := by
          intro fl
          induction fl with
          | zero => intro pw a x hx; simp [powChoicesGo, hx]
          | succ fl ih2 =>
            intro pw a x hx; simp only [powChoicesGo]
            split_ifs
            · simp [hx]
            · exact ih2 _ _ x (by simp [hx])
        exact ⟨(q ^ k, true), hmem_acc f (q ^ k * q) ((q ^ k, true) :: acc) (q ^ k, true) (by simp), Or.inl ⟨rfl, rfl⟩⟩
      · have hpow_succ : q ^ k * q = q ^ (k + 1) := (pow_succ q k).symm
        rw [hpow_succ]
        exact ih (k + 1) ((q ^ k, true) :: acc) e (by omega) hlt

lemma powChoices_covers {q cap e : ℕ} (hq : 2 ≤ q) (he : 1 ≤ e) :
    ∃ pr ∈ powChoices q cap, (pr.2 = true ∧ q ^ e = pr.1) ∨ (pr.2 = false ∧ pr.1 ≤ q ^ e) := by
  unfold powChoices
  simpa [pow_one] using powChoicesGo_covers (cap := cap) hq 10 1 [] e (le_refl 1) he

lemma sumSubsetsRef_sound {P : ℕ} (hP : 0 < P) (env : RecEnv) (W v : ℕ)
    (hev : ∀ a b : ℕ, 0 < b →
      B_func W ((a : ℝ) / (b : ℝ)) ≤ (evalBound env a b true : ℝ) / (U : ℝ) ∧
      ∀ X : ℝ, (a : ℝ) / (b : ℝ) ≤ X → B_func W X ≤ (evalBound env a b false : ℝ) / (U : ℝ)) :
    ∀ (ps : List (ℕ × ℕ × Bool)) (Lp Lphi jLb jAct : ℕ) (allEx isProp : Bool),
      (ps.map Prod.fst).Nodup →
      (∀ t ∈ ps, t.1.Prime ∧ ((t.2.2 = true ∧ v.factorization t.1 ≥ 1 ∧ t.1 ^ v.factorization t.1 = t.2.1) ∨
        (t.2.2 = false ∧ t.2.1 ≤ t.1 ^ v.factorization t.1))) →
      0 < Lp → 0 < Lphi → (∀ t ∈ ps, Nat.Coprime t.1 Lp) →
      (allEx = true → jAct = jLb) → jLb ≤ jAct →
      (∑ S ∈ (ps.map Prod.fst).toFinset.powerset.filter (fun S => isProp || S ≠ (ps.map Prod.fst).toFinset),
        B_func W ((3 * ((jAct * ∏ q ∈ (ps.map Prod.fst).toFinset \ S, q ^ v.factorization q : ℕ) : ℝ)) /
          ((P : ℝ) * ((Lp * ∏ q ∈ S, q : ℕ) : ℝ))) / ((Lphi * (∏ q ∈ S, q).totient : ℕ) : ℝ)) ≤
      (sumSubsetsRef P env ps Lp Lphi jLb allEx isProp : ℝ) / (U : ℝ) := by
  intro ps
  induction ps with
  | nil =>
    intro Lp Lphi jLb jAct allEx isProp _ _ hLp hLphi _ hex hjle
    simp only [List.map_nil, List.toFinset_nil, Finset.powerset_empty, sumSubsetsRef]
    cases isProp
    · have hfilt : ({∅} : Finset (Finset ℕ)).filter (fun S => false || S ≠ ∅) = ∅ := by ext S; simp
      rw [hfilt, Finset.sum_empty]; simp
    · have hfilt : ({∅} : Finset (Finset ℕ)).filter (fun S => true || S ≠ ∅) = {∅} := by ext S; simp
      rw [hfilt, Finset.sum_singleton]
      simp only [Finset.sdiff_self, Finset.prod_empty, mul_one, Nat.totient_one, ↓reduceIte]
      have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
      have hB : B_func W ((3 * (jAct : ℝ)) / ((P : ℝ) * (Lp : ℝ))) ≤ (evalBound env (3 * jLb) (P * Lp) allEx : ℝ) / (U : ℝ) := by
        cases allEx
        · refine (hev (3 * jLb) (P * Lp) (Nat.mul_pos hP hLp)).2 _ ?_
          push_cast; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 3 hjle) (by positivity)
        · rw [hex rfl]; simpa [Nat.cast_mul] using (hev (3 * jLb) (P * Lp) (Nat.mul_pos hP hLp)).1
      have hceil := ceilDiv_ge (a := evalBound env (3 * jLb) (P * Lp) allEx) hLphi
      calc B_func W ((3 * (jAct : ℝ)) / ((P : ℝ) * (Lp : ℝ))) / (Lphi : ℝ)
        ≤ ((evalBound env (3 * jLb) (P * Lp) allEx : ℝ) / (U : ℝ)) / (Lphi : ℝ) :=
            div_le_div_of_nonneg_right hB (Nat.cast_nonneg _)
        _ = ((evalBound env (3 * jLb) (P * Lp) allEx : ℝ) / (Lphi : ℝ)) / (U : ℝ) := by ring
        _ ≤ (ceilDiv (evalBound env (3 * jLb) (P * Lp) allEx) Lphi : ℝ) / (U : ℝ) :=
            div_le_div_of_nonneg_right hceil hUpos.le
  | cons t rest ih =>
    rcases t with ⟨q, pw, ex⟩
    intro Lp Lphi jLb jAct allEx isProp hnd hmem hLp hLphi hcop hex hjle
    simp only [List.map_cons, List.toFinset_cons, sumSubsetsRef] at hnd ⊢
    rw [List.nodup_cons] at hnd
    have hq_info := hmem (q, pw, ex) (by simp)
    have hqp : q.Prime := hq_info.1
    have hqnot : q ∉ (rest.map Prod.fst).toFinset := by simpa using hnd.1
    let Rset := (rest.map Prod.fst).toFinset
    let T0 := Rset.powerset.filter (fun S => true || S ≠ Rset)
    let T1 := Rset.powerset.filter (fun S => isProp || S ≠ Rset)
    let Tall := (insert q Rset).powerset.filter (fun S => isProp || S ≠ insert q Rset)
    have hpart : Tall = T0 ∪ T1.image (insert q) := by
      ext S; simp only [Tall, T0, T1, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
        Bool.true_or, and_true]
      constructor
      · rintro ⟨hSsub, hScond⟩
        by_cases hqS : q ∈ S
        · right
          refine ⟨S.erase q, ⟨?_, ?_⟩, Finset.insert_erase hqS⟩
          · intro x hx; have := hSsub (Finset.mem_of_mem_erase hx); rw [Finset.mem_insert] at this
            exact this.resolve_left (Finset.ne_of_mem_erase hx)
          · simp only [Bool.or_eq_true, decide_eq_true_eq] at hScond ⊢
            rcases hScond with h1 | hne
            · exact Or.inl h1
            · right; intro heq; apply hne; rw [← heq, Finset.insert_erase hqS]
        · left; intro x hx; have := hSsub hx; rw [Finset.mem_insert] at this
          exact this.resolve_left fun h => hqS (h ▸ hx)
      · rintro (hS0 | ⟨S', ⟨hS'sub, hS'cond⟩, rfl⟩)
        · refine ⟨hS0.trans (Finset.subset_insert q _), ?_⟩
          have hne : S ≠ insert q Rset := fun heq => hqnot (hS0 (heq ▸ Finset.mem_insert_self q _))
          simp [hne]
        · refine ⟨Finset.insert_subset_insert q hS'sub, ?_⟩
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hS'cond ⊢
          rcases hS'cond with h1 | hne
          · exact Or.inl h1
          · right; intro heq; apply hne
            have hqnot' : q ∉ S' := fun h => hqnot (hS'sub h)
            have h1 := congrArg (fun X => X.erase q) heq
            rw [Finset.erase_insert hqnot', Finset.erase_insert hqnot] at h1
            exact h1
    have hdisj : Disjoint T0 (T1.image (insert q)) := by
      rw [Finset.disjoint_left]; intro S h0 h1
      rcases Finset.mem_image.mp h1 with ⟨S', _, rfl⟩
      exact hqnot ((Finset.mem_powerset.mp (Finset.mem_filter.mp h0).1) (Finset.mem_insert_self q S'))
    have hinj : Set.InjOn (insert q) (T1 : Set (Finset ℕ)) := by
      intro S1 h1 S2 h2 heq
      have hq1 : q ∉ S1 := fun h => hqnot ((Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1) h)
      have hq2 : q ∉ S2 := fun h => hqnot ((Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1) h)
      have := congrArg (fun X => X.erase q) heq
      simpa [Finset.erase_insert hq1, Finset.erase_insert hq2] using this
    change ∑ S ∈ Tall, _ ≤ _
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hpw_le : pw ≤ q ^ v.factorization q := by
      rcases hq_info.2 with ⟨_, _, h⟩ | ⟨_, h⟩
      · rw [h]
      · exact h
    -- T0 terms: q ∉ S, so (insert q Rset) \ S = insert q (Rset \ S)
    have hT0_rew : ∑ S ∈ T0, B_func W ((3 * ((jAct * ∏ r ∈ insert q Rset \ S, r ^ v.factorization r : ℕ) : ℝ)) /
          ((P : ℝ) * ((Lp * ∏ r ∈ S, r : ℕ) : ℝ))) / ((Lphi * (∏ r ∈ S, r).totient : ℕ) : ℝ) =
        ∑ S ∈ T0, B_func W ((3 * (((jAct * q ^ v.factorization q) * ∏ r ∈ Rset \ S, r ^ v.factorization r : ℕ) : ℝ)) /
          ((P : ℝ) * ((Lp * ∏ r ∈ S, r : ℕ) : ℝ))) / ((Lphi * (∏ r ∈ S, r).totient : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hqS : q ∉ S := fun h => hqnot ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) h)
      have hsdiff : insert q Rset \ S = insert q (Rset \ S) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
        · rintro ⟨rfl | hx, hxn⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hxn⟩
        · rintro (rfl | ⟨hx, hxn⟩)
          · exact ⟨Or.inl rfl, hqS⟩
          · exact ⟨Or.inr hx, hxn⟩
      have hqnot_d : q ∉ Rset \ S := fun h => hqnot (Finset.mem_sdiff.mp h).1
      rw [hsdiff, Finset.prod_insert hqnot_d]
      congr 2; congr 1; congr 1; ring
    -- T1 terms: q ∈ insert q S, so (insert q Rset) \ (insert q S) = Rset \ S
    have hcop_q_prod : ∀ S ∈ T1, Nat.Coprime q (∏ r ∈ S, r) := fun S hS =>
      Nat.Coprime.prod_right fun r hr => by
        have hrR : r ∈ rest.map Prod.fst := List.mem_toFinset.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hr)
        rcases List.mem_map.mp hrR with ⟨u, hu, rfl⟩
        have hup : u.1.Prime := (hmem u (by simp [hu])).1
        have hne : q ≠ u.1 := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨u, hu, rfl⟩)
        exact (hqp.coprime_iff_not_dvd).mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hqp hup).mp hd)
    have hT1_rew : ∑ S ∈ T1, B_func W ((3 * ((jAct * ∏ r ∈ insert q Rset \ insert q S, r ^ v.factorization r : ℕ) : ℝ)) /
          ((P : ℝ) * ((Lp * ∏ r ∈ insert q S, r : ℕ) : ℝ))) / ((Lphi * (∏ r ∈ insert q S, r).totient : ℕ) : ℝ) =
        ∑ S ∈ T1, B_func W ((3 * ((jAct * ∏ r ∈ Rset \ S, r ^ v.factorization r : ℕ) : ℝ)) /
          ((P : ℝ) * (((Lp * q) * ∏ r ∈ S, r : ℕ) : ℝ))) / (((Lphi * (q - 1)) * (∏ r ∈ S, r).totient : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hqS : q ∉ S := fun h => hqnot ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) h)
      have hsdiff : insert q Rset \ insert q S = Rset \ S := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
        · rintro ⟨rfl | hx, hxn⟩
          · exact (hxn (Or.inl rfl)).elim
          · exact ⟨hx, fun h => hxn (Or.inr h)⟩
        · rintro ⟨hx, hxn⟩; exact ⟨Or.inr hx, fun h => h.elim (fun hxq => hqnot (hxq ▸ hx)) hxn⟩
      rw [hsdiff, Finset.prod_insert hqS, Nat.totient_mul (hcop_q_prod S hS), Nat.totient_prime hqp]
      congr 1
      · congr 1; congr 1; congr 1; ring
      · congr 1; ring
    rw [hT0_rew, hT1_rew]
    have hT0 := ih Lp Lphi (jLb * pw) (jAct * q ^ v.factorization q) (allEx && ex) true hnd.2
      (fun u hu => hmem u (by simp [hu])) hLp hLphi (fun u hu => hcop u (by simp [hu]))
      (fun h => by
        rw [Bool.and_eq_true] at h
        rw [hex h.1]
        rcases hq_info.2 with ⟨_, _, hqeq⟩ | ⟨hf, _⟩
        · rw [hqeq]
        · dsimp only at hf; rw [hf] at h; exact absurd h.2 (by decide))
      (Nat.mul_le_mul hjle hpw_le)
    have hT1 := ih (Lp * q) (Lphi * (q - 1)) jLb jAct allEx isProp hnd.2
      (fun u hu => hmem u (by simp [hu])) (Nat.mul_pos hLp hqp.pos)
      (Nat.mul_pos hLphi (by have := hqp.two_le; omega))
      (fun u hu => (hcop u (by simp [hu])).mul_right ((hmem u (by simp [hu])).1.coprime_iff_not_dvd.mpr fun hd =>
        hnd.1 (((Nat.prime_dvd_prime_iff_eq (hmem u (by simp [hu])).1 hqp).mp hd) ▸ List.mem_map.mpr ⟨u, hu, rfl⟩)))
      hex hjle
    exact (add_le_add hT0 hT1).trans_eq (by push_cast; rw [add_div])

lemma checkRefineRec_sound {P cap ex : ℕ} (hP : 2 ≤ P) (env : RecEnv) (W v : ℕ)
    (hev : ∀ a b : ℕ, 0 < b →
      B_func W ((a : ℝ) / (b : ℝ)) ≤ (evalBound env a b true : ℝ) / (U : ℝ) ∧
      ∀ X : ℝ, (a : ℝ) / (b : ℝ) ≤ X → B_func W X ≤ (evalBound env a b false : ℝ) / (U : ℝ)) :
    ∀ (qs : List ℕ) (acc : List (ℕ × ℕ × Bool)),
      (qs ++ acc.map Prod.fst).Nodup →
      (∀ q ∈ qs, q.Prime ∧ 1 ≤ v.factorization q) →
      (∀ t ∈ acc, t.1.Prime ∧ ((t.2.2 = true ∧ 1 ≤ v.factorization t.1 ∧ t.1 ^ v.factorization t.1 = t.2.1) ∨
        (t.2.2 = false ∧ t.2.1 ≤ t.1 ^ v.factorization t.1))) →
      checkRefineRec P cap ex env qs acc = true →
      let S_all := (qs ++ acc.map Prod.fst).toFinset
      (3 / ((P - 1 : ℕ) : ℝ)) *
        (∑ S ∈ S_all.powerset.erase S_all,
          B_func W ((3 * ((∏ q ∈ S_all \ S, q ^ v.factorization q : ℕ) : ℝ)) /
            ((P : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) / (((∏ q ∈ S, q).totient : ℕ) : ℝ)) +
        (ex : ℝ) / (U : ℝ) ≤ 98 / 100 := by
  intro qs
  induction qs with
  | nil =>
    intro acc hnd _ hacc hchk
    simp only [List.nil_append, checkRefineRec, decide_eq_true_eq] at hnd hchk ⊢
    have hss := sumSubsetsRef_sound (by omega : 0 < P) env W v hev acc 1 1 1 1 true false hnd hacc
      zero_lt_one zero_lt_one (fun _ _ => Nat.coprime_one_right _) (fun _ => rfl) (le_refl 1)
    have hfilt_eq : (acc.map Prod.fst).toFinset.powerset.filter (fun S => false || S ≠ (acc.map Prod.fst).toFinset) =
        (acc.map Prod.fst).toFinset.powerset.erase (acc.map Prod.fst).toFinset := by
      ext S; simp [and_comm]
    rw [hfilt_eq] at hss
    simp only [one_mul] at hss
    have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
    have hPm1 : 0 < P - 1 := by omega
    have hceil := ceilDiv_ge (a := 3 * sumSubsetsRef P env acc 1 1 1 true false) hPm1
    have hchkR : ((ceilDiv (3 * sumSubsetsRef P env acc 1 1 1 true false) (P - 1) : ℝ) + (ex : ℝ)) / (U : ℝ) ≤ 98 / 100 := by
      have h1 : ceilDiv (3 * sumSubsetsRef P env acc 1 1 1 true false) (P - 1) + ex ≤ 980000 := by
        simpa [U] using hchk
      have h2 : (ceilDiv (3 * sumSubsetsRef P env acc 1 1 1 true false) (P - 1) : ℝ) + (ex : ℝ) ≤ 980000 := by exact_mod_cast h1
      rw [div_le_iff₀ hUpos]; unfold U at *; norm_num at *; linarith
    have hmul : (3 / ((P - 1 : ℕ) : ℝ)) * ((sumSubsetsRef P env acc 1 1 1 true false : ℝ) / (U : ℝ)) ≤
        (ceilDiv (3 * sumSubsetsRef P env acc 1 1 1 true false) (P - 1) : ℝ) / (U : ℝ) := by
      have hrew : (3 / ((P - 1 : ℕ) : ℝ)) * ((sumSubsetsRef P env acc 1 1 1 true false : ℝ) / (U : ℝ)) =
          (((3 * sumSubsetsRef P env acc 1 1 1 true false : ℕ) : ℝ) / ((P - 1 : ℕ) : ℝ)) / (U : ℝ) := by
        push_cast; ring
      rw [hrew]; exact div_le_div_of_nonneg_right hceil hUpos.le
    have hmul2 := mul_le_mul_of_nonneg_left hss (by positivity : (0 : ℝ) ≤ 3 / ((P - 1 : ℕ) : ℝ))
    rw [add_div] at hchkR
    linarith
  | cons q qs ih =>
    intro acc hnd hqs hacc hchk
    simp only [checkRefineRec, List.all_eq_true] at hchk
    have hq_info := hqs q (by simp)
    obtain ⟨⟨pw, isEx⟩, hmem_pw, hcov⟩ := powChoices_covers (cap := cap) hq_info.1.two_le hq_info.2
    have hchk' := hchk (pw, isEx) hmem_pw
    have hnd' : (qs ++ ((q, pw, isEx) :: acc).map Prod.fst).Nodup := by
      simp only [List.map_cons]
      have hperm : (qs ++ q :: acc.map Prod.fst).Perm (q :: qs ++ acc.map Prod.fst) :=
        List.perm_middle
      exact hperm.nodup_iff.mpr (by simpa using hnd)
    have hacc' : ∀ t ∈ (q, pw, isEx) :: acc, t.1.Prime ∧
        ((t.2.2 = true ∧ 1 ≤ v.factorization t.1 ∧ t.1 ^ v.factorization t.1 = t.2.1) ∨
         (t.2.2 = false ∧ t.2.1 ≤ t.1 ^ v.factorization t.1)) := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · refine ⟨hq_info.1, ?_⟩
        rcases hcov with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, hq_info.2, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      · exact hacc t ht'
    have hres := ih ((q, pw, isEx) :: acc) hnd' (fun r hr => hqs r (by simp [hr])) hacc' hchk'
    have hset_eq : (qs ++ ((q, pw, isEx) :: acc).map Prod.fst).toFinset =
        ((q :: qs) ++ acc.map Prod.fst).toFinset := by
      ext x; simp
    simpa [hset_eq] using hres

lemma list_map_sum_eq_fin (l : List ℕ) (f : ℕ → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  rw [← Fin.sum_univ_getElem (l := l.map f)]
  let e : Fin (l.map f).length ≃ Fin l.length := finCongr (List.length_map _)
  rw [← Equiv.sum_comp e (fun i : Fin l.length => f l[i])]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [List.getElem_map, e, finCongr_apply, Fin.getElem_fin, Fin.val_cast]

lemma sumPhiQuot_eq {R : List ℕ} (hR : ∀ q ∈ R, 2 ≤ q) :
    (sumPhiQuot (listPhi R) R : ℝ) = (listPhi R : ℝ) * ∑ i : Fin R.length, (1 : ℝ) / (((R[i] - 1 : ℕ) : ℝ)) := by
  have hdvd_each : ∀ (l : List ℕ) (m : ℕ), (∀ q ∈ l, 2 ≤ q ∧ (q - 1) ∣ m) →
      (sumPhiQuot m l : ℝ) = (m : ℝ) * (l.map (fun q => (1 : ℝ) / ((q - 1 : ℕ) : ℝ))).sum := by
    intro l
    induction l with
    | nil => intro m _; simp [sumPhiQuot]
    | cons x xs ih =>
      intro m hm
      simp only [sumPhiQuot, List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
      have hx := hm x (by simp)
      have hpos : (0 : ℝ) < ((x - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv : ((m / (x - 1) : ℕ) : ℝ) = (m : ℝ) * (1 / ((x - 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_div hx.2 hpos.ne']; ring
      rw [hdiv, ih m (fun q hq => hm q (by simp [hq]))]
  have h1 := hdvd_each R (listPhi R) fun q hq => ⟨hR q hq, by
    rw [listPhi_eq_prod]; exact List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩)⟩
  rw [h1, list_map_sum_eq_fin]

lemma listProd_eq_finset_prod {l : List ℕ} (hnd : l.Nodup) :
    listProd l = ∏ q ∈ l.toFinset, q := by
  rw [listProd_eq_prod, List.prod_toFinset (fun q => q) hnd, List.map_id']

lemma listPhi_eq_finset_prod {l : List ℕ} (hnd : l.Nodup) :
    listPhi l = ∏ q ∈ l.toFinset, (q - 1) := by
  rw [listPhi_eq_prod, List.prod_toFinset (fun q => q - 1) hnd]

lemma sum_ge2_monotone {R0 RK : List ℕ} (hlen : R0.length = RK.length)
    (hR0_nd : R0.Nodup) (hRK_nd : RK.Nodup)
    (hR0_2 : ∀ q ∈ R0, 2 ≤ q) (_hRK_2 : ∀ q ∈ RK, 2 ≤ q)
    (hle : ∀ i (h1 : i < R0.length) (h2 : i < RK.length), R0[i] ≤ RK[i]) :
    (∑ S ∈ RK.toFinset.powerset.filter (fun S => 2 ≤ S.card), (1 : ℝ) / ((∏ q ∈ S, (q - 1) : ℕ) : ℝ)) ≤
    (((listProd R0 - listPhi R0 - sumPhiQuot (listPhi R0) R0 : ℕ) : ℝ) / (listPhi R0 : ℝ)) := by
  have heval : ∀ (L : List ℕ), L.Nodup → (∀ q ∈ L, 2 ≤ q) →
      (∑ S ∈ L.toFinset.powerset.filter (fun S => 2 ≤ S.card), (1 : ℝ) / ((∏ q ∈ S, (q - 1) : ℕ) : ℝ)) =
      (listProd L : ℝ) / (listPhi L : ℝ) - 1 - ∑ i : Fin L.length, (1 : ℝ) / ((L[i] - 1 : ℕ) : ℝ) := by
    intro L hL_nd hL2
    have hall : ∑ S ∈ L.toFinset.powerset, (1 : ℝ) / ((∏ q ∈ S, (q - 1) : ℕ) : ℝ) = (listProd L : ℝ) / (listPhi L : ℝ) := by
      have hterm : ∀ S ∈ L.toFinset.powerset, (1 : ℝ) / ((∏ q ∈ S, (q - 1) : ℕ) : ℝ) =
          ∏ q ∈ S, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := fun S _ => by
        rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]; simp only [one_div]
      rw [Finset.sum_congr rfl hterm, ← Finset.prod_one_add, listProd_eq_finset_prod hL_nd,
          listPhi_eq_finset_prod hL_nd, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq2 := hL2 q (List.mem_toFinset.mp hq)
      have hqm1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp
      have hpos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hqm1] at hpos ⊢; field_simp [hpos.ne']; ring
    have hsplit : ∑ S ∈ L.toFinset.powerset, (1 : ℝ) / ((∏ q ∈ S, (q - 1) : ℕ) : ℝ) =
        (∑ S ∈ L.toFinset.powerset.filter (fun S => 2 ≤ S.card), (1 : ℝ) / ((∏ q ∈ S, (q - 1) : ℕ) : ℝ)) +
        (∑ S ∈ L.toFinset.powerset.filter (fun S => ¬ 2 ≤ S.card), (1 : ℝ) / ((∏ q ∈ S, (q - 1) : ℕ) : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hlt2 : L.toFinset.powerset.filter (fun S => ¬ 2 ≤ S.card) =
        insert ∅ (L.toFinset.image (fun q => ({q} : Finset ℕ))) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨hS, hcard⟩
        have hc : S.card = 0 ∨ S.card = 1 := by omega
        rcases hc with h0 | h1
        · exact Or.inl (Finset.card_eq_zero.mp h0)
        · rcases Finset.card_eq_one.mp h1 with ⟨q, rfl⟩
          exact Or.inr ⟨q, hS (Finset.mem_singleton_self q), rfl⟩
      · rintro (rfl | ⟨q, hq, rfl⟩)
        · simp
        · exact ⟨Finset.singleton_subset_iff.mpr hq, by simp⟩
    have hsum_lt2 : ∑ S ∈ L.toFinset.powerset.filter (fun S => ¬ 2 ≤ S.card), (1 : ℝ) / ((∏ q ∈ S, (q - 1) : ℕ) : ℝ) =
        1 + ∑ i : Fin L.length, (1 : ℝ) / ((L[i] - 1 : ℕ) : ℝ) := by
      rw [hlt2, Finset.sum_insert (by simp)]
      simp only [Finset.prod_empty, Nat.cast_one, div_one]
      congr 1
      rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
      simp only [Finset.prod_singleton]
      rw [List.sum_toFinset (fun q => (1 : ℝ) / ((q - 1 : ℕ) : ℝ)) hL_nd, list_map_sum_eq_fin]
    linarith
  have hmono : (∑ S ∈ RK.toFinset.powerset.filter (fun S => 2 ≤ S.card), (1 : ℝ) / ((∏ q ∈ S, (q - 1) : ℕ) : ℝ)) ≤
      (∑ S ∈ R0.toFinset.powerset.filter (fun S => 2 ≤ S.card), (1 : ℝ) / ((∏ q ∈ S, (q - 1) : ℕ) : ℝ)) := by
    have hbij_L : ∀ (L : List ℕ), L.Nodup →
        (∑ S ∈ L.toFinset.powerset.filter (fun S => 2 ≤ S.card), (1 : ℝ) / ((∏ q ∈ S, (q - 1) : ℕ) : ℝ)) =
        ∑ I ∈ (Finset.univ : Finset (Fin L.length)).powerset.filter (fun I => 2 ≤ I.card),
          (1 : ℝ) / ((∏ i ∈ I, (L[i] - 1) : ℕ) : ℝ) := by
      intro L hnd
      have hinj_get : Function.Injective (fun i : Fin L.length => L[i]) :=
        List.nodup_iff_injective_getElem.mp hnd
      symm
      refine Finset.sum_bij (fun I _ => I.image (fun i => L[i])) ?_ ?_ ?_ ?_
      · intro I hI
        simp only [Finset.mem_filter, Finset.mem_powerset] at hI ⊢
        refine ⟨fun x hx => ?_, by rw [Finset.card_image_of_injective _ hinj_get]; exact hI.2⟩
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact List.mem_toFinset.mpr (List.getElem_mem i.isLt)
      · intro I1 _ I2 _ heq
        exact Finset.image_injective hinj_get heq
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        let I : Finset (Fin L.length) := Finset.univ.filter (fun i => L[i] ∈ S)
        have hIm : I.image (fun i => L[i]) = S := by
          ext x; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hx
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hS.1 hx))
            exact ⟨⟨idx, hidx⟩, hx, rfl⟩
        refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩, hIm⟩
        rw [← Finset.card_image_of_injective I hinj_get, hIm]; exact hS.2
      · intro I _
        rw [Finset.prod_image (fun a _ b _ h => hinj_get h)]
    rw [hbij_L RK hRK_nd, hbij_L R0 hR0_nd]
    -- Reindex Fin RK.length ↔ Fin R0.length via hlen!
    let e : Fin R0.length ≃ Fin RK.length := finCongr hlen
    have he_sum : ∑ I ∈ (Finset.univ : Finset (Fin RK.length)).powerset.filter (fun I => 2 ≤ I.card),
          (1 : ℝ) / ((∏ i ∈ I, (RK[i] - 1) : ℕ) : ℝ) =
        ∑ I ∈ (Finset.univ : Finset (Fin R0.length)).powerset.filter (fun I => 2 ≤ I.card),
          (1 : ℝ) / ((∏ i ∈ I, (RK[e i] - 1) : ℕ) : ℝ) := by
      symm
      refine Finset.sum_bij (fun I _ => I.map e.toEmbedding) ?_ ?_ ?_ ?_
      · intro I hI; simp only [Finset.mem_filter, Finset.mem_powerset] at hI ⊢
        exact ⟨Finset.subset_univ _, by simpa using hI.2⟩
      · intro I1 _ I2 _ heq; exact Finset.map_injective e.toEmbedding heq
      · intro J hJ; simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
        refine ⟨J.map e.symm.toEmbedding, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simpa using hJ.2⟩, ?_⟩
        ext x; simp
      · intro I _; rw [Finset.prod_map]; rfl
    rw [he_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    have hprod_le : ∏ i ∈ I, (R0[i] - 1) ≤ ∏ i ∈ I, (RK[e i] - 1) :=
      Finset.prod_le_prod' fun i _ => by
        have := hle i.val i.isLt (e i).isLt
        exact Nat.sub_le_sub_right this 1
    have hpos : 0 < ∏ i ∈ I, (R0[i] - 1) :=
      Finset.prod_pos fun i _ => by
        have := hR0_2 _ (List.getElem_mem i.isLt)
        simp only [Fin.getElem_fin]; omega
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hpos) (by exact_mod_cast hprod_le)
  -- Step 2: Show the RHS at R0 equals the Nat subtraction formula (no underflow because ∑_{card ≥ 2} ≥ 0!)
  have hR0_eval := heval R0 hR0_nd hR0_2
  have hphi_pos : 0 < listPhi R0 := by
    rw [listPhi_eq_prod]; exact List.prod_pos fun x hx => by
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; have := hR0_2 q hq; omega
  have hphiR : (0 : ℝ) < (listPhi R0 : ℝ) := Nat.cast_pos.mpr hphi_pos
  have hnn : 0 ≤ (listProd R0 : ℝ) / (listPhi R0 : ℝ) - 1 - ∑ i : Fin R0.length, (1 : ℝ) / ((R0[i] - 1 : ℕ) : ℝ) := by
    rw [← hR0_eval]; exact Finset.sum_nonneg fun _ _ => by positivity
  have hsq_eq := sumPhiQuot_eq hR0_2
  have hnat_ge : listPhi R0 + sumPhiQuot (listPhi R0) R0 ≤ listProd R0 := by
    have hR : (listPhi R0 : ℝ) + (sumPhiQuot (listPhi R0) R0 : ℝ) ≤ (listProd R0 : ℝ) := by
      rw [hsq_eq]
      have h1 := mul_nonneg hphiR.le hnn
      have h2 : (listPhi R0 : ℝ) * ((listProd R0 : ℝ) / (listPhi R0 : ℝ) - 1 - ∑ i : Fin R0.length, (1 : ℝ) / ((R0[i] - 1 : ℕ) : ℝ)) =
          (listProd R0 : ℝ) - (listPhi R0 : ℝ) - (listPhi R0 : ℝ) * ∑ i : Fin R0.length, (1 : ℝ) / ((R0[i] - 1 : ℕ) : ℝ) := by
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ hphiR.ne', mul_one]
      linarith
    exact_mod_cast hR
  have hcast_sub : ((listProd R0 - listPhi R0 - sumPhiQuot (listPhi R0) R0 : ℕ) : ℝ) / (listPhi R0 : ℝ) =
      (listProd R0 : ℝ) / (listPhi R0 : ℝ) - 1 - ∑ i : Fin R0.length, (1 : ℝ) / ((R0[i] - 1 : ℕ) : ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub hnat_ge, Nat.cast_add, hsq_eq, sub_div, add_div,
        div_self hphiR.ne', mul_div_cancel_left₀ _ hphiR.ne']
    ring
  linarith

lemma remove_one_prod_ge {R0 RK : List ℕ} (hlen : R0.length = RK.length)
    (hR0_sort : R0.Pairwise (· < ·)) (hRK_nd : RK.Nodup)
    (hle : ∀ i (h1 : i < R0.length) (h2 : i < RK.length), R0[i] ≤ RK[i])
    (i : Fin RK.length) :
    listProd (R0.take (RK.length - 1)) ≤ ∏ q ∈ RK.toFinset.erase RK[i], q := by
  set m := RK.length - 1
  have hm_le_R0 : m ≤ R0.length := by omega
  let φ : Fin m → Fin RK.length := fun t =>
    if h : t.val < i.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    dsimp [φ] at hab
    split_ifs at hab with ha hb <;> simp only [Fin.mk.injEq] at hab <;> exact Fin.ext (by omega)
  have hφ_img : (Finset.univ : Finset (Fin m)).image φ = Finset.univ.erase i := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨t, rfl⟩
      dsimp [φ]
      split_ifs with ht
      · intro heq; have := congrArg Fin.val heq; simp at this; omega
      · intro heq; have := congrArg Fin.val heq; simp at this; omega
    · intro hne
      have hne' : j.val ≠ i.val := fun h => hne (Fin.ext h)
      by_cases hlt : j.val < i.val
      · refine ⟨⟨j.val, by omega⟩, ?_⟩
        simp only [φ, hlt, ↓reduceDIte]
      · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
        simp only [φ, show ¬ j.val - 1 < i.val by omega, ↓reduceDIte]
        exact Fin.ext (by dsimp only; omega)
  have hLHS : listProd (R0.take m) = ∏ t : Fin m, R0[t.val]'(by have := t.isLt; omega) := by
    rw [listProd_eq_prod, ← Fin.prod_univ_getElem]
    have hlen_t : (R0.take m).length = m := by rw [List.length_take]; exact Nat.min_eq_left hm_le_R0
    refine Finset.prod_bij (fun (a : Fin (R0.take m).length) _ => ⟨a.val, by have := a.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a b _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro t _; exact ⟨⟨t.val, by have := t.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro a _; exact List.getElem_take
  have hRHS : ∏ q ∈ RK.toFinset.erase RK[i], q = ∏ t : Fin m, RK[(φ t).val]'(φ t).isLt := by
    have hinj_get : Function.Injective (fun j : Fin RK.length => RK[j]) :=
      List.nodup_iff_injective_getElem.mp hRK_nd
    have hset : RK.toFinset.erase RK[i] = (Finset.univ.erase i).image (fun j : Fin RK.length => RK[j]) := by
      ext q; simp only [Finset.mem_erase, List.mem_toFinset, Finset.mem_image, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hne, hq⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        exact ⟨⟨j, hj⟩, fun heq => hne (by have : j = i.val := congrArg Fin.val heq; simp [this]), rfl⟩
      · rintro ⟨j, hne, rfl⟩
        exact ⟨fun h => hne (hinj_get h), List.getElem_mem j.isLt⟩
    rw [hset, Finset.prod_image (fun a _ b _ h => hinj_get h), ← hφ_img,
        Finset.prod_image (fun a _ b _ h => hφ_inj h)]
    simp only [Fin.getElem_fin]
  rw [hLHS, hRHS]
  refine Finset.prod_le_prod' fun t _ => ?_
  have ht_lt : t.val < m := t.isLt
  have hφt_lt : (φ t).val < RK.length := (φ t).isLt
  have hle_idx : t.val ≤ (φ t).val := by dsimp [φ]; split_ifs <;> dsimp only <;> omega
  have hR0_le : R0[t.val]'(by omega) ≤ R0[(φ t).val]'(by omega) := by
    rcases eq_or_lt_of_le hle_idx with heq | hlt
    · simp [heq]
    · exact le_of_lt (List.pairwise_iff_getElem.mp hR0_sort t.val (φ t).val (by omega) (by omega) hlt)
  exact hR0_le.trans (hle (φ t).val (by omega) hφt_lt)

lemma checkOneJSub_kR0_bound {P cap : ℕ} {E jSub : List ℕ} {env : RecEnv} {K v : ℕ}
    (hPpos : 0 < P) (hP2 : 2 ≤ P) (hPm1 : 0 < P - 1) (hKpos : 0 < K) (hKsq : Squarefree K)
    (hjSub_nd : jSub.Nodup) (hjSub_pr : ∀ q ∈ jSub, q.Prime) (hv : 0 < v)
    (hrad_pf : ∀ n, (rad n).primeFactors = n.primeFactors)
    (hrad_self : ∀ n, 0 < n → Squarefree n → rad n = n)
    (hK_def : K = rad v) (hKpf_J : K.primeFactors = jSub.toFinset) (hKeqJ : K = listProd jSub)
    (hKL_le_j : ∀ S : Finset ℕ, S ⊆ K.primeFactors → (∏ q ∈ K.primeFactors \ S, q) ≤ jOf v (∏ q ∈ S, q))
    (hev_W : ∀ a b : ℕ, 0 < b →
      B_func (listProd E * K) ((a : ℝ) / (b : ℝ)) ≤ (evalBound env a b true : ℝ) / (U : ℝ) ∧
      ∀ X : ℝ, (a : ℝ) / (b : ℝ) ≤ X → B_func (listProd E * K) X ≤ (evalBound env a b false : ℝ) / (U : ℝ))
    (hextra_le : extraBound P K ≤ (extraU P (listProd jSub * listProd ([] : List ℕ)) : ℝ) / (U : ℝ))
    (hchk_kR0 : (if ceilDiv (3 * sumSubsetsJ env (3 * listProd jSub) P jSub 1 1 true false) (P - 1) +
        extraU P (listProd jSub * listProd ([] : List ℕ)) ≤ 98 * U / 100
      then true
      else checkRefineRec P cap (extraU P (listProd jSub * listProd ([] : List ℕ))) env jSub []) = true) :
    (3 / ((P - 1 : ℕ) : ℝ)) *
      (∑ S ∈ K.primeFactors.powerset.erase K.primeFactors,
        B_func (listProd E * K) ((3 * (jOf v (∏ q ∈ S, q) : ℝ)) / ((P : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) /
          (((∏ q ∈ S, q).totient : ℕ) : ℝ)) +
      extraBound P K ≤ 98 / 100 := by
  have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
  set J := listProd jSub
  set y := sumSubsetsJ env (3 * J) P jSub 1 1 true false
  set ex := extraU P (J * listProd ([] : List ℕ))
  by_cases hz : ceilDiv (3 * y) (P - 1) + ex ≤ 98 * U / 100
  · have hss := sumSubsetsJ_sound env (3 * J) P hPpos
      (fun L => (evalBound env (3 * J) (P * L * L) false : ℝ) / (U : ℝ))
      (fun _ _ => le_refl _) jSub 1 1 true false hjSub_nd hjSub_pr zero_lt_one zero_lt_one
      (fun _ _ => Nat.coprime_one_right _)
    have hfilt_eq : jSub.toFinset.powerset.filter (fun S => !true || false || S ≠ jSub.toFinset) =
        jSub.toFinset.powerset.erase jSub.toFinset := by ext S; simp [and_comm]
    rw [hfilt_eq] at hss
    simp only [one_mul] at hss
    have hsum_le : ∑ S ∈ K.primeFactors.powerset.erase K.primeFactors,
          B_func (listProd E * K) ((3 * (jOf v (∏ q ∈ S, q) : ℝ)) / ((P : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) /
            (((∏ q ∈ S, q).totient : ℕ) : ℝ) ≤ (y : ℝ) / (U : ℝ) := by
      rw [hKpf_J]
      refine (Finset.sum_le_sum fun S hS => ?_).trans hss
      have hSsub : S ⊆ K.primeFactors := hKpf_J.symm ▸ Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
      have hSpos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (hSsub hq)).pos
      have hj_ge : ((3 * J : ℕ) : ℝ) / ((P * (∏ q ∈ S, q) * (∏ q ∈ S, q) : ℕ) : ℝ) ≤
          (3 * (jOf v (∏ q ∈ S, q) : ℝ)) / ((P : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ)) := by
        have h1 := hKL_le_j S hSsub
        have h2 : (∏ q ∈ K.primeFactors \ S, q) * (∏ q ∈ S, q) = J := by
          rw [Finset.prod_sdiff hSsub]; exact (hrad_self K hKpos hKsq).trans hKeqJ
        have h3 : (J : ℝ) ≤ (jOf v (∏ q ∈ S, q) : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ) := by
          have : J ≤ jOf v (∏ q ∈ S, q) * (∏ q ∈ S, q) := by rw [← h2]; exact Nat.mul_le_mul_right _ h1
          exact_mod_cast this
        have hnum : ((3 * J : ℕ) : ℝ) = 3 * (J : ℝ) := by push_cast; ring
        have hden : ((P * (∏ q ∈ S, q) * (∏ q ∈ S, q) : ℕ) : ℝ) =
            (P : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ) := by simp only [Nat.cast_mul]
        have hSposR : (0 : ℝ) < ((∏ q ∈ S, q : ℕ) : ℝ) := Nat.cast_pos.mpr hSpos
        have hPposR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hPpos
        rw [hnum, hden, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hPposR hSposR]
      have hB := (hev_W (3 * J) (P * (∏ q ∈ S, q) * (∏ q ∈ S, q)) (Nat.mul_pos (Nat.mul_pos hPpos hSpos) hSpos)).2 _ hj_ge
      exact div_le_div_of_nonneg_right hB (Nat.cast_nonneg _)
    have hceil := ceilDiv_ge (a := 3 * y) hPm1
    have hzR : ((ceilDiv (3 * y) (P - 1) : ℝ) + (ex : ℝ)) / (U : ℝ) ≤ 98 / 100 := by
      have h1 : ceilDiv (3 * y) (P - 1) + ex ≤ 980000 := by simpa [U] using hz
      have h2 : (ceilDiv (3 * y) (P - 1) : ℝ) + (ex : ℝ) ≤ 980000 := by exact_mod_cast h1
      rw [div_le_iff₀ hUpos]; unfold U at *; norm_num at *; linarith
    have hmul : (3 / ((P - 1 : ℕ) : ℝ)) * ((y : ℝ) / (U : ℝ)) ≤ (ceilDiv (3 * y) (P - 1) : ℝ) / (U : ℝ) := by
      have hrew : (3 / ((P - 1 : ℕ) : ℝ)) * ((y : ℝ) / (U : ℝ)) = (((3 * y : ℕ) : ℝ) / ((P - 1 : ℕ) : ℝ)) / (U : ℝ) := by push_cast; ring
      rw [hrew]; exact div_le_div_of_nonneg_right hceil hUpos.le
    have hmul2 := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 3 / ((P - 1 : ℕ) : ℝ))
    rw [add_div] at hzR
    linarith
  · rw [if_neg hz] at hchk_kR0
    have hqs_ok : ∀ q ∈ jSub, q.Prime ∧ 1 ≤ v.factorization q := fun q hq => by
      have hqp := hjSub_pr q hq
      have hqK : q ∈ K.primeFactors := hKpf_J.symm ▸ List.mem_toFinset.mpr hq
      have hqv : q ∈ v.primeFactors := by rwa [hK_def, hrad_pf v] at hqK
      exact ⟨hqp, (hqp.dvd_iff_one_le_factorization hv.ne').mp (Nat.dvd_of_mem_primeFactors hqv)⟩
    have href := checkRefineRec_sound hP2 env (listProd E * K) v hev_W jSub []
      (by simpa using hjSub_nd) hqs_ok (fun _ h => by simp at h) hchk_kR0
    simp only [List.map_nil, List.append_nil] at href
    have hrew_sum : ∑ S ∈ K.primeFactors.powerset.erase K.primeFactors,
          B_func (listProd E * K) ((3 * (jOf v (∏ q ∈ S, q) : ℝ)) / ((P : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) /
            (((∏ q ∈ S, q).totient : ℕ) : ℝ) =
        ∑ S ∈ jSub.toFinset.powerset.erase jSub.toFinset,
          B_func (listProd E * K) ((3 * ((∏ q ∈ jSub.toFinset \ S, q ^ v.factorization q : ℕ) : ℝ)) /
            ((P : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) / (((∏ q ∈ S, q).totient : ℕ) : ℝ) := by
      rw [hKpf_J]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSsub : S ⊆ jSub.toFinset := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
      have hSp : ∀ q ∈ S, q.Prime := fun q hq => hjSub_pr q (List.mem_toFinset.mp (hSsub hq))
      have hSpos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hSp q hq).pos
      have hSpf : (∏ q ∈ S, q).primeFactors = S := by
        ext q; simp only [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hq, hdvd, _⟩
          obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd
          have heq := (Nat.prime_dvd_prime_iff_eq hq (hSp r hr)).mp hqr
          rwa [heq]
        · intro hqS; exact ⟨hSp q hqS, Finset.dvd_prod_of_mem id hqS, hSpos.ne'⟩
      have hj_eq : jOf v (∏ q ∈ S, q) = ∏ q ∈ jSub.toFinset \ S, q ^ v.factorization q := by
        unfold jOf; rw [← hrad_pf v, ← hK_def, hKpf_J, hSpf]
      rw [hj_eq]
    rw [hrew_sum]; linarith

lemma checkOneJSub_P0_bound {P : ℕ} {E jSub RK R0 : List ℕ} {env : RecEnv} {K v : ℕ}
    (hPpos : 0 < P) (hKpos : 0 < K) (hKsq : Squarefree K)
    (hjSub_nd : jSub.Nodup) (hjSub_pr : ∀ q ∈ jSub, q.Prime)
    (hdisj_JR : Disjoint jSub.toFinset RK.toFinset)
    (hK_split : K.primeFactors = jSub.toFinset ∪ RK.toFinset)
    (hK_eq_prod : K = listProd jSub * listProd RK)
    (hR0_prod_le : listProd R0 ≤ listProd RK) (hkR_pos : 0 < RK.length)
    (hrad_self : ∀ n, 0 < n → Squarefree n → rad n = n)
    (hKL_le_j : ∀ S : Finset ℕ, S ⊆ K.primeFactors → (∏ q ∈ K.primeFactors \ S, q) ≤ jOf v (∏ q ∈ S, q))
    (hev_W : ∀ a b : ℕ, 0 < b →
      B_func (listProd E * K) ((a : ℝ) / (b : ℝ)) ≤ (evalBound env a b true : ℝ) / (U : ℝ) ∧
      ∀ X : ℝ, (a : ℝ) / (b : ℝ) ≤ X → B_func (listProd E * K) X ≤ (evalBound env a b false : ℝ) / (U : ℝ)) :
    ∑ S ∈ (K.primeFactors.powerset.erase K.primeFactors).filter (fun S => (S ∩ RK.toFinset).card = 0),
      B_func (listProd E * K) ((3 * (jOf v (∏ q ∈ S, q) : ℝ)) / ((P : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) /
        (((∏ q ∈ S, q).totient : ℕ) : ℝ) ≤
    (sumSubsetsJ env (3 * (listProd jSub * listProd R0)) P jSub 1 1 false false : ℝ) / (U : ℝ) := by
  set J := listProd jSub
  have hP0_eq : (K.primeFactors.powerset.erase K.primeFactors).filter (fun S => (S ∩ RK.toFinset).card = 0) =
      jSub.toFinset.powerset := by
    ext S; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨_, hSsub⟩, hcard0⟩ q hq
      have hqK := hSsub hq; rw [hK_split, Finset.mem_union] at hqK
      rcases hqK with hqJ | hqR
      · exact hqJ
      · have hemp := Finset.card_eq_zero.mp hcard0
        have : q ∈ S ∩ RK.toFinset := Finset.mem_inter.mpr ⟨hq, hqR⟩
        rw [hemp] at this; exact (Finset.notMem_empty q this).elim
    · intro hSJ
      have hSsub : S ⊆ K.primeFactors := hSJ.trans (by rw [hK_split]; exact Finset.subset_union_left)
      have hinter : S ∩ RK.toFinset = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hSJ hdisj_JR)
      have hne : S ≠ K.primeFactors := by
        intro heq
        have hmem : RK[0] ∈ RK.toFinset := List.mem_toFinset.mpr (List.getElem_mem hkR_pos)
        have h1 : RK[0] ∈ S := by rw [heq, hK_split]; exact Finset.mem_union_right _ hmem
        have h2 : RK[0] ∈ S ∩ RK.toFinset := Finset.mem_inter.mpr ⟨h1, hmem⟩
        rw [hinter] at h2; exact Finset.notMem_empty _ h2
      exact ⟨⟨hne, hSsub⟩, by rw [hinter]; rfl⟩
  have hss := sumSubsetsJ_sound env (3 * (J * listProd R0)) P hPpos
    (fun L => (evalBound env (3 * (J * listProd R0)) (P * L * L) false : ℝ) / (U : ℝ))
    (fun _ _ => le_refl _) jSub 1 1 false false hjSub_nd hjSub_pr zero_lt_one zero_lt_one
    (fun _ _ => Nat.coprime_one_right _)
  have hfilt_t : jSub.toFinset.powerset.filter (fun S => !false || false || S ≠ jSub.toFinset) = jSub.toFinset.powerset := by
    ext S; simp
  rw [hfilt_t] at hss
  simp only [one_mul] at hss
  rw [hP0_eq]
  refine (Finset.sum_le_sum fun S hS => ?_).trans hss
  have hSsubJ : S ⊆ jSub.toFinset := Finset.mem_powerset.mp hS
  have hSsubK : S ⊆ K.primeFactors := hSsubJ.trans (by rw [hK_split]; exact Finset.subset_union_left)
  have hSpos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hjSub_pr q (List.mem_toFinset.mp (hSsubJ hq))).pos
  have hj_ge : ((3 * (J * listProd R0) : ℕ) : ℝ) / ((P * (∏ q ∈ S, q) * (∏ q ∈ S, q) : ℕ) : ℝ) ≤
      (3 * (jOf v (∏ q ∈ S, q) : ℝ)) / ((P : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ)) := by
    have h1 := hKL_le_j S hSsubK
    have h2 : (∏ q ∈ K.primeFactors \ S, q) * (∏ q ∈ S, q) = K := by
      rw [Finset.prod_sdiff hSsubK]; exact hrad_self K hKpos hKsq
    have h3 : J * listProd R0 ≤ jOf v (∏ q ∈ S, q) * (∏ q ∈ S, q) := by
      calc J * listProd R0 ≤ J * listProd RK := Nat.mul_le_mul_left J hR0_prod_le
        _ = K := hK_eq_prod.symm
        _ = (∏ q ∈ K.primeFactors \ S, q) * (∏ q ∈ S, q) := h2.symm
        _ ≤ jOf v (∏ q ∈ S, q) * (∏ q ∈ S, q) := Nat.mul_le_mul_right _ h1
    have h3R : (J : ℝ) * (listProd R0 : ℝ) ≤ (jOf v (∏ q ∈ S, q) : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ) := by exact_mod_cast h3
    have hnum : ((3 * (J * listProd R0) : ℕ) : ℝ) = 3 * ((J : ℝ) * (listProd R0 : ℝ)) := by push_cast; ring
    have hden : ((P * (∏ q ∈ S, q) * (∏ q ∈ S, q) : ℕ) : ℝ) =
        (P : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ) := by simp only [Nat.cast_mul]
    have hSposR : (0 : ℝ) < ((∏ q ∈ S, q : ℕ) : ℝ) := Nat.cast_pos.mpr hSpos
    have hPposR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hPpos
    rw [hnum, hden, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hPposR hSposR]
  have hB := (hev_W (3 * (J * listProd R0)) (P * (∏ q ∈ S, q) * (∏ q ∈ S, q))
    (Nat.mul_pos (Nat.mul_pos hPpos hSpos) hSpos)).2 _ hj_ge
  exact div_le_div_of_nonneg_right hB (Nat.cast_nonneg _)

lemma checkOneJSub_P1_bound {P : ℕ} {E jSub RK R0 : List ℕ} {env : RecEnv} {K v : ℕ}
    (hPpos : 0 < P) (hKpos : 0 < K) (hKsq : Squarefree K)
    (hjSub_nd : jSub.Nodup) (hjSub_pr : ∀ q ∈ jSub, q.Prime)
    (hRK_nd : RK.Nodup) (hRK_pr : ∀ q ∈ RK, q.Prime)
    (hdisj_JR : Disjoint jSub.toFinset RK.toFinset)
    (hK_split : K.primeFactors = jSub.toFinset ∪ RK.toFinset)
    (hK_eq_prod : K = listProd jSub * listProd RK)
    (hRK_prod : listProd RK = ∏ q ∈ RK.toFinset, q)
    (hR0_len : R0.length = RK.length) (hR0_sort : R0.Pairwise (· < ·))
    (hR0_ge : ∀ i (h1 : i < R0.length) (h2 : i < RK.length), R0[i] ≤ RK[i])
    (hR0_ge11 : ∀ q ∈ R0, 11 ≤ q)
    (hrad_self : ∀ n, 0 < n → Squarefree n → rad n = n)
    (hKL_le_j : ∀ S : Finset ℕ, S ⊆ K.primeFactors → (∏ q ∈ K.primeFactors \ S, q) ≤ jOf v (∏ q ∈ S, q))
    (hsup1_W : ∀ X : ℝ, B_func (listProd E * K) X ≤ (env.sup1 : ℝ) / (U : ℝ))
    (hev_W : ∀ a b : ℕ, 0 < b →
      B_func (listProd E * K) ((a : ℝ) / (b : ℝ)) ≤ (evalBound env a b true : ℝ) / (U : ℝ) ∧
      ∀ X : ℝ, (a : ℝ) / (b : ℝ) ≤ X → B_func (listProd E * K) X ≤ (evalBound env a b false : ℝ) / (U : ℝ)) :
    let onlyProp : Bool := (RK.length == 1)
    let Rrest := listProd (R0.take (RK.length - 1))
    let sup1LJ := sumSup1J env.sup1 jSub 1 onlyProp false
    ∑ S ∈ (K.primeFactors.powerset.erase K.primeFactors).filter (fun S => (S ∩ RK.toFinset).card = 1),
      B_func (listProd E * K) ((3 * (jOf v (∏ q ∈ S, q) : ℝ)) / ((P : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) /
        (((∏ q ∈ S, q).totient : ℕ) : ℝ) ≤
    ((R0.foldl (fun acc r0 => acc + boundSingleR P (listProd jSub) Rrest sup1LJ env jSub onlyProp r0) 0 : ℕ) : ℝ) / (U : ℝ) := by
  intro onlyProp Rrest sup1LJ
  set J := listProd jSub
  let fTerm : Finset ℕ → ℝ := fun S =>
    B_func (listProd E * K) ((3 * (jOf v (∏ q ∈ S, q) : ℝ)) / ((P : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) /
      (((∏ q ∈ S, q).totient : ℕ) : ℝ)
  let P1 := (K.primeFactors.powerset.erase K.primeFactors).filter (fun S => (S ∩ RK.toFinset).card = 1)
  let Jfilt := jSub.toFinset.powerset.filter (fun S => !onlyProp || false || S ≠ jSub.toFinset)
  have hP1_sum : ∑ S ∈ P1, fTerm S =
      ∑ i : Fin RK.length, (1 / ((RK[i] - 1 : ℕ) : ℝ)) *
        ∑ SJ ∈ Jfilt,
          B_func (listProd E * K) ((3 * (jOf v (RK[i] * ∏ q ∈ SJ, q) : ℝ)) /
            ((P : ℝ) * (RK[i] : ℝ) * ((∏ q ∈ SJ, q : ℕ) : ℝ))) / (((∏ q ∈ SJ, q).totient : ℕ) : ℝ) := by
    have hinj_RK : Function.Injective (fun i : Fin RK.length => RK[i]) :=
      List.nodup_iff_injective_getElem.mp hRK_nd
    have hbij : ∑ S ∈ P1, fTerm S =
        ∑ pr ∈ (Finset.univ : Finset (Fin RK.length)) ×ˢ Jfilt, fTerm (insert RK[pr.1] pr.2) := by
      symm
      refine Finset.sum_bij (fun pr _ => insert RK[pr.1] pr.2) ?_ ?_ ?_ ?_
      · intro ⟨i, SJ⟩ hpr
        rcases Finset.mem_product.mp hpr with ⟨_, hSJ⟩
        rcases Finset.mem_filter.mp hSJ with ⟨hSJp, hSJc⟩
        have hSJsub : SJ ⊆ jSub.toFinset := Finset.mem_powerset.mp hSJp
        have hRmem : RK[i] ∈ RK.toFinset := List.mem_toFinset.mpr (List.getElem_mem i.isLt)
        have hinter : insert RK[i] SJ ∩ RK.toFinset = {RK[i]} := by
          ext q; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hqSJ, hqR⟩
            · rfl
            · exact (Finset.disjoint_left.mp hdisj_JR (hSJsub hqSJ) hqR).elim
          · rintro rfl; exact ⟨Or.inl rfl, hRmem⟩
        have hsubK : insert RK[i] SJ ⊆ K.primeFactors := by
          intro q hq; rw [hK_split, Finset.mem_union]
          rcases Finset.mem_insert.mp hq with rfl | hqSJ
          · exact Or.inr hRmem
          · exact Or.inl (hSJsub hqSJ)
        have hneK : insert RK[i] SJ ≠ K.primeFactors := by
          intro heq
          by_cases h1 : RK.length = 1
          · have hneJ : SJ ≠ jSub.toFinset := by simp [onlyProp, h1] at hSJc; exact hSJc
            apply hneJ
            ext q; constructor
            · intro hq; exact hSJsub hq
            · intro hq
              have hqIn : q ∈ insert RK[i] SJ := by rw [heq, hK_split]; exact Finset.mem_union_left _ hq
              rcases Finset.mem_insert.mp hqIn with rfl | hqS
              · exact (Finset.disjoint_left.mp hdisj_JR hq hRmem).elim
              · exact hqS
          · have hi_lt : i.val < RK.length := i.isLt
            have hcard2 : 2 ≤ RK.toFinset.card := by rw [List.toFinset_card_of_nodup hRK_nd]; omega
            have hcard_eq : (insert RK[i] SJ ∩ RK.toFinset).card = RK.toFinset.card := by
              rw [heq, hK_split, Finset.inter_eq_right.mpr Finset.subset_union_right]
            rw [hinter, Finset.card_singleton] at hcard_eq; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hneK, Finset.mem_powerset.mpr hsubK⟩, by rw [hinter]; simp⟩
      · intro ⟨i1, SJ1⟩ h1 ⟨i2, SJ2⟩ h2 heq
        have hSJ1 : SJ1 ⊆ jSub.toFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).1
        have hSJ2 : SJ2 ⊆ jSub.toFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).1
        have hR1 : RK[i1] ∈ RK.toFinset := List.mem_toFinset.mpr (List.getElem_mem i1.isLt)
        have h1in : RK[i1] ∈ insert RK[i2] SJ2 := heq ▸ Finset.mem_insert_self _ _
        have hi_eq : i1 = i2 := by
          rcases Finset.mem_insert.mp h1in with h | h
          · exact hinj_RK h
          · exact (Finset.disjoint_left.mp hdisj_JR (hSJ2 h) hR1).elim
        subst hi_eq
        have hnot1 : RK[i1] ∉ SJ1 := fun h => Finset.disjoint_left.mp hdisj_JR (hSJ1 h) hR1
        have hnot2 : RK[i1] ∉ SJ2 := fun h => Finset.disjoint_left.mp hdisj_JR (hSJ2 h) hR1
        simp only [Fin.getElem_fin] at hnot1 hnot2
        have hSJ_eq : SJ1 = SJ2 := by
          have := congrArg (fun X => X.erase RK[i1.val]) heq
          simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
        exact Prod.ext rfl hSJ_eq
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSall, hcard1⟩
        rcases Finset.mem_erase.mp hSall with ⟨hneK, hSpow⟩
        have hSsub : S ⊆ K.primeFactors := Finset.mem_powerset.mp hSpow
        obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard1
        have hr_in : r ∈ S ∩ RK.toFinset := hr_eq ▸ Finset.mem_singleton_self r
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_inter.mp hr_in).2)
        let i : Fin RK.length := ⟨idx, hidx⟩
        let SJ := S.erase RK[i]
        have hSJsub : SJ ⊆ jSub.toFinset := by
          intro q hq
          have hqS := Finset.mem_of_mem_erase hq
          have hqne := Finset.ne_of_mem_erase hq
          have hqK := hSsub hqS; rw [hK_split, Finset.mem_union] at hqK
          rcases hqK with hqJ | hqR
          · exact hqJ
          · have hqIn : q ∈ S ∩ RK.toFinset := Finset.mem_inter.mpr ⟨hqS, hqR⟩
            rw [hr_eq, Finset.mem_singleton] at hqIn; exact (hqne hqIn).elim
        have hSJc : (!onlyProp || false || SJ ≠ jSub.toFinset) = true := by
          by_cases h1 : RK.length = 1
          · simp only [onlyProp, h1, beq_self_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq]
            intro hSJeq; apply hneK
            have hRK_sing : RK.toFinset = {RK[i]} := by
              have hcard : RK.toFinset.card = 1 := by rw [List.toFinset_card_of_nodup hRK_nd]; exact h1
              obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
              have hm : RK[i] ∈ ({x} : Finset ℕ) := hx ▸ List.mem_toFinset.mpr (List.getElem_mem i.isLt)
              rw [Finset.mem_singleton] at hm; rw [hx, hm]
            rw [← Finset.insert_erase (Finset.mem_inter.mp hr_in).1, hK_split, hRK_sing, ← hSJeq]
            ext x; simp [SJ, i]
          · simp [onlyProp, h1]
        exact ⟨(i, SJ), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSJsub, hSJc⟩⟩,
          Finset.insert_erase (Finset.mem_inter.mp hr_in).1⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun SJ hSJ => ?_
    have hSJsub : SJ ⊆ jSub.toFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hSJ).1
    have hRmem : RK[i] ∈ RK.toFinset := List.mem_toFinset.mpr (List.getElem_mem i.isLt)
    have hnot : RK[i] ∉ SJ := fun h => Finset.disjoint_left.mp hdisj_JR (hSJsub h) hRmem
    have hRp : RK[i].Prime := hRK_pr _ (List.getElem_mem i.isLt)
    have hcop : Nat.Coprime RK[i] (∏ q ∈ SJ, q) := Nat.Coprime.prod_right fun q hq =>
      (hRp.coprime_iff_not_dvd).mpr fun hd =>
        hnot (((Nat.prime_dvd_prime_iff_eq hRp (hjSub_pr q (List.mem_toFinset.mp (hSJsub hq)))).mp hd) ▸ hq)
    simp only [Fin.getElem_fin] at hnot hRp hcop
    dsimp [fTerm]
    rw [Finset.prod_insert hnot, Nat.totient_mul hcop, Nat.totient_prime hRp]
    push_cast; ring
  change ∑ S ∈ P1, fTerm S ≤ _
  rw [hP1_sum]
  have hfold_eq : ((R0.foldl (fun acc r0 => acc + boundSingleR P J Rrest sup1LJ env jSub onlyProp r0) 0 : ℕ) : ℝ) =
      ∑ i : Fin RK.length, (boundSingleR P J Rrest sup1LJ env jSub onlyProp (R0[i.val]'(by have := i.isLt; omega)) : ℝ) := by
    have hfold_gen : ∀ (l : List ℕ) (acc : ℕ), l.foldl (fun a r0 => a + boundSingleR P J Rrest sup1LJ env jSub onlyProp r0) acc =
        acc + (l.map (fun r0 => boundSingleR P J Rrest sup1LJ env jSub onlyProp r0)).sum := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
    rw [hfold_gen, zero_add, Nat.cast_list_sum, List.map_map, ← Fin.sum_univ_getElem]
    let e : Fin (R0.map ((Nat.cast : ℕ → ℝ) ∘ fun r0 => boundSingleR P J Rrest sup1LJ env jSub onlyProp r0)).length ≃ Fin RK.length :=
      finCongr ((List.length_map _).trans hR0_len)
    rw [← Equiv.sum_comp e (fun i : Fin RK.length => (boundSingleR P J Rrest sup1LJ env jSub onlyProp (R0[i.val]'(by have := i.isLt; omega)) : ℝ))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [List.getElem_map, Function.comp_apply, e, finCongr_apply, Fin.val_cast]
  rw [hfold_eq, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi_lt : i.val < RK.length := i.isLt
  have hr0_ge2 : 2 ≤ R0[i.val]'(by omega) := by
    have := hR0_ge11 _ (List.getElem_mem (l := R0) (n := i.val) (by omega)); omega
  have hri_ge : R0[i.val]'(by omega) ≤ RK[i] := hR0_ge i.val (by omega) i.isLt
  have hRrest_le : Rrest ≤ ∏ q ∈ RK.toFinset.erase RK[i], q := remove_one_prod_ge hR0_len hR0_sort hRK_nd hR0_ge i
  refine boundSingleR_sound hPpos hr0_ge2 hri_ge hjSub_nd hjSub_pr (listProd E * K) hsup1_W
    (fun a b hb X hX => (hev_W a b hb).2 X hX) (fun SJ => jOf v (RK[i] * ∏ q ∈ SJ, q)) ?_
  intro SJ hSJ
  have hSJsub : SJ ⊆ jSub.toFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hSJ).1
  have hRmem : RK[i] ∈ RK.toFinset := List.mem_toFinset.mpr (List.getElem_mem i.isLt)
  have hnot : RK[i] ∉ SJ := fun h => Finset.disjoint_left.mp hdisj_JR (hSJsub h) hRmem
  have hsubK : insert RK[i] SJ ⊆ K.primeFactors := by
    intro q hq; rw [hK_split, Finset.mem_union]
    rcases Finset.mem_insert.mp hq with rfl | hqSJ
    · exact Or.inr hRmem
    · exact Or.inl (hSJsub hqSJ)
  have h1 := hKL_le_j (insert RK[i] SJ) hsubK
  rw [Finset.prod_insert hnot] at h1
  have h2 : (∏ q ∈ K.primeFactors \ insert RK[i] SJ, q) * (∏ q ∈ SJ, q) * RK[i] = K := by
    have h1' : (∏ q ∈ K.primeFactors \ insert RK[i] SJ, q) * ∏ q ∈ insert RK[i] SJ, q = K := by
      rw [Finset.prod_sdiff hsubK]; exact hrad_self K hKpos hKsq
    rw [Finset.prod_insert hnot] at h1'
    linarith
  have hK_div_R : (∏ q ∈ K.primeFactors \ insert RK[i] SJ, q) * (∏ q ∈ SJ, q) = J * ∏ q ∈ RK.toFinset.erase RK[i], q := by
    have hRK_split : listProd RK = RK[i] * ∏ q ∈ RK.toFinset.erase RK[i], q := by
      rw [hRK_prod]; exact (Finset.mul_prod_erase _ id hRmem).symm
    have hmul : RK[i] * ((∏ q ∈ K.primeFactors \ insert RK[i] SJ, q) * (∏ q ∈ SJ, q)) =
        RK[i] * (J * ∏ q ∈ RK.toFinset.erase RK[i], q) := by
      have : RK[i] * (J * ∏ q ∈ RK.toFinset.erase RK[i], q) = K := by rw [hK_eq_prod, hRK_split]; ring
      linarith
    exact Nat.eq_of_mul_eq_mul_left (hRK_pr _ (List.getElem_mem i.isLt)).pos hmul
  have h3 : J * Rrest ≤ jOf v (RK[i] * ∏ q ∈ SJ, q) * (∏ q ∈ SJ, q) := by
    calc J * Rrest ≤ J * ∏ q ∈ RK.toFinset.erase RK[i], q := Nat.mul_le_mul_left J hRrest_le
      _ = (∏ q ∈ K.primeFactors \ insert RK[i] SJ, q) * (∏ q ∈ SJ, q) := hK_div_R.symm
      _ ≤ jOf v (RK[i] * ∏ q ∈ SJ, q) * (∏ q ∈ SJ, q) := Nat.mul_le_mul_right _ h1
  have h3R : (J : ℝ) * (Rrest : ℝ) ≤ (jOf v (RK[i] * ∏ q ∈ SJ, q) : ℝ) * ((∏ q ∈ SJ, q : ℕ) : ℝ) := by exact_mod_cast h3
  have hSJpos : (0 : ℝ) < ((∏ q ∈ SJ, q : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun q hq => (hjSub_pr q (List.mem_toFinset.mp (hSJsub hq))).pos)
  have hRpos : (0 : ℝ) < (RK[i] : ℝ) := Nat.cast_pos.mpr (hRK_pr _ (List.getElem_mem i.isLt)).pos
  have hPposR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hPpos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) < (P : ℝ) * (RK[i] : ℝ) * ((∏ q ∈ SJ, q : ℕ) : ℝ) by positivity]

lemma checkOneJSub_P2_bound {P : ℕ} {E jSub RK R0 : List ℕ} {env : RecEnv} {K v : ℕ}
    (hjSub_nd : jSub.Nodup) (hjSub_pr : ∀ q ∈ jSub, q.Prime)
    (hRK_nd : RK.Nodup) (hRK_pr : ∀ q ∈ RK, q.Prime)
    (hdisj_JR : Disjoint jSub.toFinset RK.toFinset)
    (hK_split : K.primeFactors = jSub.toFinset ∪ RK.toFinset)
    (hJ_eq : listProd jSub = ∏ q ∈ jSub.toFinset, q)
    (hR0_len : R0.length = RK.length) (hR0_nd : R0.Nodup)
    (hR0_ge : ∀ i (h1 : i < R0.length) (h2 : i < RK.length), R0[i] ≤ RK[i])
    (hR0_ge11 : ∀ q ∈ R0, 11 ≤ q)
    (htot_prod : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → (∏ q ∈ S, q).totient = ∏ q ∈ S, (q - 1))
    (hsup1_W : ∀ X : ℝ, B_func (listProd E * K) X ≤ (env.sup1 : ℝ) / (U : ℝ)) :
    ∑ S ∈ (K.primeFactors.powerset.erase K.primeFactors).filter (fun S => 2 ≤ (S ∩ RK.toFinset).card),
      B_func (listProd E * K) ((3 * (jOf v (∏ q ∈ S, q) : ℝ)) / ((P : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) /
        (((∏ q ∈ S, q).totient : ℕ) : ℝ) ≤
    ((if RK.length ≥ 2 then ceilDiv (env.sup1 * listProd jSub * (listProd R0 - listPhi R0 - sumPhiQuot (listPhi R0) R0)) (listPhi jSub * listPhi R0) else 0 : ℕ) : ℝ) / (U : ℝ) := by
  have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
  set J := listProd jSub
  let fTerm : Finset ℕ → ℝ := fun S =>
    B_func (listProd E * K) ((3 * (jOf v (∏ q ∈ S, q) : ℝ)) / ((P : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) /
      (((∏ q ∈ S, q).totient : ℕ) : ℝ)
  let P2 := (K.primeFactors.powerset.erase K.primeFactors).filter (fun S => 2 ≤ (S ∩ RK.toFinset).card)
  change ∑ S ∈ P2, fTerm S ≤ _
  by_cases hk2 : RK.length ≥ 2
  · rw [if_pos hk2]
    have hP2_le : ∑ S ∈ P2, fTerm S ≤
        ((env.sup1 : ℝ) / (U : ℝ)) * ((J : ℝ) / (listPhi jSub : ℝ)) *
          ∑ SR ∈ RK.toFinset.powerset.filter (fun SR => 2 ≤ SR.card), (1 : ℝ) / ((∏ q ∈ SR, (q - 1) : ℕ) : ℝ) := by
      let Rge2 := RK.toFinset.powerset.filter (fun SR => 2 ≤ SR.card)
      have hsub : P2 ⊆ (jSub.toFinset.powerset ×ˢ Rge2).image (fun pr => pr.1 ∪ pr.2) := by
        intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSall, hcard2⟩
        have hSsub : S ⊆ K.primeFactors := Finset.mem_powerset.mp (Finset.mem_erase.mp hSall).2
        rw [Finset.mem_image]
        refine ⟨(S ∩ jSub.toFinset, S ∩ RK.toFinset),
          Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hcard2⟩⟩, ?_⟩
        ext q; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hq; have hqK := hSsub hq; rw [hK_split, Finset.mem_union] at hqK
          exact hqK.imp (fun h => ⟨hq, h⟩) (fun h => ⟨hq, h⟩)
      have hinj_u : Set.InjOn (fun pr : Finset ℕ × Finset ℕ => pr.1 ∪ pr.2) ((jSub.toFinset.powerset ×ˢ Rge2 : Finset _) : Set _) := by
        intro ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 heq
        dsimp only at heq
        have hA1 : A1 ⊆ jSub.toFinset := Finset.mem_powerset.mp (Finset.mem_product.mp h1).1
        have hB1 : B1 ⊆ RK.toFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).1
        have hA2 : A2 ⊆ jSub.toFinset := Finset.mem_powerset.mp (Finset.mem_product.mp h2).1
        have hB2 : B2 ⊆ RK.toFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).1
        have hA : A1 = A2 := by
          have h1' : (A1 ∪ B1) ∩ jSub.toFinset = A1 := by
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA1,
                Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hB1 hdisj_JR.symm), Finset.union_empty]
          have h2' : (A2 ∪ B2) ∩ jSub.toFinset = A2 := by
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA2,
                Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hB2 hdisj_JR.symm), Finset.union_empty]
          rw [← h1', ← h2', heq]
        have hB : B1 = B2 := by
          have h1' : (A1 ∪ B1) ∩ RK.toFinset = B1 := by
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hB1,
                Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hA1 hdisj_JR), Finset.empty_union]
          have h2' : (A2 ∪ B2) ∩ RK.toFinset = B2 := by
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hB2,
                Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hA2 hdisj_JR), Finset.empty_union]
          rw [← h1', ← h2', heq]
        exact Prod.ext hA hB
      have hfTerm_le : ∀ S ∈ P2, fTerm S ≤ ((env.sup1 : ℝ) / (U : ℝ)) * (1 / (((∏ q ∈ S, q).totient : ℕ) : ℝ)) := fun S _ => by
        dsimp [fTerm]
        calc B_func (listProd E * K) ((3 * (jOf v (∏ q ∈ S, q) : ℝ)) / ((P : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) /
              (((∏ q ∈ S, q).totient : ℕ) : ℝ)
          ≤ ((env.sup1 : ℝ) / (U : ℝ)) / (((∏ q ∈ S, q).totient : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (hsup1_W _) (Nat.cast_nonneg _)
          _ = ((env.sup1 : ℝ) / (U : ℝ)) * (1 / (((∏ q ∈ S, q).totient : ℕ) : ℝ)) := by ring
      have hsumJ_eq : ∑ SJ ∈ jSub.toFinset.powerset, (1 : ℝ) / ((∏ q ∈ SJ, (q - 1) : ℕ) : ℝ) = (J : ℝ) / (listPhi jSub : ℝ) := by
        have hterm : ∀ SJ ∈ jSub.toFinset.powerset, (1 : ℝ) / ((∏ q ∈ SJ, (q - 1) : ℕ) : ℝ) =
            ∏ q ∈ SJ, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := fun SJ _ => by
          rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]; simp only [one_div]
        rw [Finset.sum_congr rfl hterm, ← Finset.prod_one_add, hJ_eq, listPhi_eq_finset_prod hjSub_nd,
            Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun q hq => ?_
        have hqp := hjSub_pr q (List.mem_toFinset.mp hq)
        have hqm1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by have := hqp.two_le; omega : 1 ≤ q)]; simp
        have hpos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hqp.two_le; omega)
        rw [hqm1] at hpos ⊢; field_simp [hpos.ne']; ring
      calc ∑ S ∈ P2, fTerm S
        ≤ ∑ S ∈ P2, ((env.sup1 : ℝ) / (U : ℝ)) * (1 / (((∏ q ∈ S, q).totient : ℕ) : ℝ)) := Finset.sum_le_sum hfTerm_le
        _ ≤ ∑ S ∈ (jSub.toFinset.powerset ×ˢ Rge2).image (fun pr => pr.1 ∪ pr.2),
              ((env.sup1 : ℝ) / (U : ℝ)) * (1 / (((∏ q ∈ S, q).totient : ℕ) : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ∑ pr ∈ jSub.toFinset.powerset ×ˢ Rge2,
              ((env.sup1 : ℝ) / (U : ℝ)) * (1 / (((∏ q ∈ pr.1 ∪ pr.2, q).totient : ℕ) : ℝ)) :=
            Finset.sum_image (f := fun S => ((env.sup1 : ℝ) / (U : ℝ)) * (1 / (((∏ q ∈ S, q).totient : ℕ) : ℝ))) hinj_u
        _ = ((env.sup1 : ℝ) / (U : ℝ)) *
              (∑ SJ ∈ jSub.toFinset.powerset, (1 : ℝ) / ((∏ q ∈ SJ, (q - 1) : ℕ) : ℝ)) *
              (∑ SR ∈ Rge2, (1 : ℝ) / ((∏ q ∈ SR, (q - 1) : ℕ) : ℝ)) := by
            rw [Finset.sum_product, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun SJ hSJ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun SR hSR => ?_
            have hSJsub : SJ ⊆ jSub.toFinset := Finset.mem_powerset.mp hSJ
            have hSRsub : SR ⊆ RK.toFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hSR).1
            have hdisj_S : Disjoint SJ SR := Disjoint.mono hSJsub hSRsub hdisj_JR
            have hpr_u : ∀ q ∈ SJ ∪ SR, q.Prime := fun q hq =>
              (Finset.mem_union.mp hq).elim (fun h => hjSub_pr q (List.mem_toFinset.mp (hSJsub h)))
                (fun h => hRK_pr q (List.mem_toFinset.mp (hSRsub h)))
            dsimp only
            rw [htot_prod (SJ ∪ SR) hpr_u, Finset.prod_union hdisj_S]; push_cast; ring
        _ = ((env.sup1 : ℝ) / (U : ℝ)) * ((J : ℝ) / (listPhi jSub : ℝ)) *
              (∑ SR ∈ Rge2, (1 : ℝ) / ((∏ q ∈ SR, (q - 1) : ℕ) : ℝ)) := by rw [hsumJ_eq]
    have hge2 := sum_ge2_monotone hR0_len hR0_nd hRK_nd
      (fun q hq => by have := hR0_ge11 q hq; omega)
      (fun q hq => (hRK_pr q hq).two_le) hR0_ge
    have hpJ_pos : 0 < listPhi jSub := by
      rw [listPhi_eq_prod]; exact List.prod_pos fun x hx => by
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; have := (hjSub_pr q hq).two_le; omega
    have hpR_pos : 0 < listPhi R0 := by
      rw [listPhi_eq_prod]; exact List.prod_pos fun x hx => by
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; have := hR0_ge11 q hq; omega
    have hceil := ceilDiv_ge (a := env.sup1 * J * (listProd R0 - listPhi R0 - sumPhiQuot (listPhi R0) R0))
      (Nat.mul_pos hpJ_pos hpR_pos)
    calc ∑ S ∈ P2, fTerm S
      ≤ ((env.sup1 : ℝ) / (U : ℝ)) * ((J : ℝ) / (listPhi jSub : ℝ)) *
          (((listProd R0 - listPhi R0 - sumPhiQuot (listPhi R0) R0 : ℕ) : ℝ) / (listPhi R0 : ℝ)) :=
          hP2_le.trans (mul_le_mul_of_nonneg_left hge2 (by positivity))
      _ = (((env.sup1 * J * (listProd R0 - listPhi R0 - sumPhiQuot (listPhi R0) R0 : ℕ) : ℕ) : ℝ) /
          ((listPhi jSub * listPhi R0 : ℕ) : ℝ)) / (U : ℝ) := by push_cast; ring
      _ ≤ (ceilDiv (env.sup1 * J * (listProd R0 - listPhi R0 - sumPhiQuot (listPhi R0) R0)) (listPhi jSub * listPhi R0) : ℝ) / (U : ℝ) :=
          div_le_div_of_nonneg_right hceil hUpos.le
  · have hP2_emp : P2 = ∅ := by
      ext S; simp only [P2, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, hcard2⟩
      have hle1 : (S ∩ RK.toFinset).card ≤ RK.toFinset.card := Finset.card_le_card Finset.inter_subset_right
      rw [List.toFinset_card_of_nodup hRK_nd] at hle1; omega
    rw [hP2_emp, Finset.sum_empty]; positivity

lemma checkOneJSub_sound {P maxN d N M cap : ℕ} {E qRest jSub : List ℕ}
    (hP : P = 5 ∨ P = 7) (hE_eq : E = if P = 5 then [5] else [])
    (hdN : N < 2 ^ d) (hNM : N ≤ M) (hM1200 : M ≤ 1200) (hN1 : 1 ≤ N)
    (hN_log : 1 + (1 / 3 : ℝ) * Real.log (N : ℝ) ≤ ((if N ≤ 140 then 8 else if N ≤ 400 then 9 else 10 : ℕ) : ℝ) / 3)
    (hqRest_sort : qRest.Pairwise (· < ·)) (hqRest_ge : ∀ q ∈ qRest, 11 ≤ q)
    (hjSub_nd : jSub.Nodup) (hjSub_pr : ∀ q ∈ jSub, q.Prime) (hjSub_disjE : ∀ q ∈ jSub, q ∉ E)
    (hchk : checkOneJSub P maxN E qRest jSub (buildWTree M d 0) d N cap = true)
    (hBp36 : ∀ W, 0 < W → ∀ X, 1 ≤ X → B_func W X ≤ (28 / 25 : ℝ) * delta W +
      (Ct23 (Nat.gcd W 6) * (28 / 25 : ℝ) * ((2 ^ (W.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ)) *
        (1 + (1 / 3 : ℝ) * Real.log X) / X)
    (hB_anti : ∀ W1 W2, W1 ∣ W2 → ∀ X, B_func W2 X ≤ B_func W1 X)
    (htot_prod : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → (∏ q ∈ S, q).totient = ∏ q ∈ S, (q - 1))
    (hrad_sq : ∀ n, Squarefree (rad n))
    (hrad_pf : ∀ n, (rad n).primeFactors = n.primeFactors)
    (hrad_self : ∀ n, 0 < n → Squarefree n → rad n = n)
    {v : ℕ} (hv : 0 < v) (_hcop_Ev : Nat.Coprime (listProd E) v)
    (hcard_le : (rad v).primeFactors.card ≤ maxN) (hcard_pos : 1 ≤ (rad v).primeFactors.card)
    (RK : List ℕ) (hRK_nd : RK.Nodup) (hRK_pr : ∀ q ∈ RK, q.Prime)
    (hdisj_JR : Disjoint jSub.toFinset RK.toFinset)
    (hK_split : (rad v).primeFactors = jSub.toFinset ∪ RK.toFinset)
    (hRK_len_le : RK.length ≤ qRest.length)
    (hRK_ge : ∀ i (h1 : i < qRest.length) (h2 : i < RK.length), qRest[i] ≤ RK[i]) :
    let K := rad v
    (3 / ((P - 1 : ℕ) : ℝ)) *
      (∑ L ∈ K.divisors.erase K,
        (1 / (L.totient : ℝ)) * B_func (listProd E * K) ((3 * (jOf v L : ℝ)) / ((P : ℝ) * (L : ℝ)))) +
      extraBound P K ≤ 98 / 100 := by
  intro K
  have hPpos : 0 < P := by rcases hP with rfl | rfl <;> decide
  have hP2 : 2 ≤ P := by rcases hP with rfl | rfl <;> decide
  have hPm1 : 0 < P - 1 := by omega
  have hUpos : (0 : ℝ) < (U : ℝ) := by norm_num [U]
  have hKpos : 0 < K := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  have hKsq : Squarefree K := hrad_sq v
  have hE_nd : E.Nodup := by rw [hE_eq]; rcases hP with rfl | rfl <;> decide
  have hE_pr : ∀ q ∈ E, q.Prime := by rw [hE_eq]; rcases hP with rfl | rfl <;> decide
  have hEJ_nd : (E ++ jSub).Nodup := List.nodup_append.mpr ⟨hE_nd, hjSub_nd, fun a ha b hb heq => hjSub_disjE b hb (heq ▸ ha)⟩
  have hEJ_pr : ∀ q ∈ E ++ jSub, q.Prime := fun q hq => (List.mem_append.mp hq).elim (hE_pr q) (hjSub_pr q)
  set env := buildEnv d N (buildWTree M d 0) (E ++ jSub)
  have hEv := evalBound_sound hdN hNM hM1200 hN1 hEJ_nd hEJ_pr hN_log hBp36 hB_anti htot_prod
  have hEJ_dvd : listProd (E ++ jSub) ∣ listProd E * K := by
    have h1 : listProd (E ++ jSub) = listProd E * listProd jSub := by
      rw [listProd_eq_prod, listProd_eq_prod, listProd_eq_prod, List.prod_append]
    rw [h1]
    refine mul_dvd_mul_left _ ?_
    have hJ_eq : listProd jSub = ∏ q ∈ jSub.toFinset, q := listProd_eq_finset_prod hjSub_nd
    rw [hJ_eq]
    have hsub : jSub.toFinset ⊆ K.primeFactors := by rw [hK_split]; exact Finset.subset_union_left
    have hdvd : ∏ q ∈ jSub.toFinset, q ∣ rad K := Finset.prod_dvd_prod_of_subset _ _ id hsub
    rwa [hrad_self K hKpos hKsq] at hdvd
  have hsup1_W : ∀ X : ℝ, B_func (listProd E * K) X ≤ (env.sup1 : ℝ) / (U : ℝ) := fun X =>
    (hB_anti _ _ hEJ_dvd X).trans (hEv.1 X)
  have hev_W : ∀ a b : ℕ, 0 < b →
      B_func (listProd E * K) ((a : ℝ) / (b : ℝ)) ≤ (evalBound env a b true : ℝ) / (U : ℝ) ∧
      ∀ X : ℝ, (a : ℝ) / (b : ℝ) ≤ X → B_func (listProd E * K) X ≤ (evalBound env a b false : ℝ) / (U : ℝ) := fun a b hb =>
    ⟨(hB_anti _ _ hEJ_dvd _).trans (hEv.2 a b hb).1, fun X hX => (hB_anti _ _ hEJ_dvd X).trans ((hEv.2 a b hb).2 X hX)⟩
  set n := K.primeFactors.card
  have hn_eq : n = jSub.length + RK.length := by
    dsimp [n]
    rw [hK_split, Finset.card_union_of_disjoint hdisj_JR,
        List.toFinset_card_of_nodup hjSub_nd, List.toFinset_card_of_nodup hRK_nd]
  have hn_mem : n ∈ (List.range maxN).map (· + 1) := by
    rw [List.mem_map]; refine ⟨n - 1, List.mem_range.mpr (by omega), by omega⟩
  unfold checkOneJSub at hchk
  rw [List.all_eq_true] at hchk
  have hchk_n := hchk n hn_mem
  have hjSub_le_n : ¬ jSub.length > n := by omega
  rw [if_neg hjSub_le_n] at hchk_n
  have hkR_eq : n - jSub.length = RK.length := by omega
  set J := listProd jSub
  set R0 := qRest.take RK.length
  have hR0_len : R0.length = RK.length := by dsimp [R0]; rw [List.length_take]; exact Nat.min_eq_left hRK_len_le
  have hR0_sort : R0.Pairwise (· < ·) := hqRest_sort.sublist (List.take_sublist _ _)
  have hR0_nd : R0.Nodup := hR0_sort.imp (fun h => ne_of_lt h)
  have hR0_ge : ∀ i (h1 : i < R0.length) (h2 : i < RK.length), R0[i] ≤ RK[i] := fun i h1 h2 => by
    dsimp [R0]; rw [List.getElem_take]; exact hRK_ge i (by omega) h2
  have hR0_ge11 : ∀ q ∈ R0, 11 ≤ q := fun q hq => hqRest_ge q (List.mem_of_mem_take hq)
  have hJ_eq : J = ∏ q ∈ jSub.toFinset, q := listProd_eq_finset_prod hjSub_nd
  have hRK_prod : listProd RK = ∏ q ∈ RK.toFinset, q := listProd_eq_finset_prod hRK_nd
  have hK_eq_prod : K = J * listProd RK := by
    have h1 : K = ∏ q ∈ K.primeFactors, q := (hrad_self K hKpos hKsq).symm
    rw [h1, hK_split, Finset.prod_union hdisj_JR, hJ_eq, hRK_prod]
  have hR0_prod_le : listProd R0 ≤ listProd RK := by
    have hpf : ∀ (l : List ℕ), listProd l = ∏ i : Fin l.length, l[i] := fun l => by
      rw [listProd_eq_prod, ← Fin.prod_univ_getElem]; simp only [Fin.getElem_fin]
    rw [hpf R0, hpf RK]
    let e : Fin R0.length ≃ Fin RK.length := finCongr hR0_len
    rw [← Equiv.prod_comp e (fun j : Fin RK.length => RK[j])]
    exact Finset.prod_le_prod' fun i _ => by simpa [e] using hR0_ge i.val i.isLt (by omega)
  have hextra_le : extraBound P K ≤ (extraU P (J * listProd R0) : ℝ) / (U : ℝ) := by
    by_cases hk0 : RK.length = 0
    · have hRK_nil : RK = [] := List.eq_nil_of_length_eq_zero hk0
      have hR0_nil : R0 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hKeq : K = J * listProd R0 := by rw [hK_eq_prod, hRK_nil, hR0_nil]
      rw [hKeq]
      unfold extraBound extraU
      rcases hP with rfl | rfl
      · simp only [↓reduceIte, beq_self_eq_true]
        by_cases h2 : J * listProd R0 = 2
        · rw [h2]; norm_num [U]
        · by_cases h3 : J * listProd R0 = 3
          · rw [h3]; norm_num [U]
          · by_cases h6 : J * listProd R0 = 6
            · rw [h6]; norm_num [U]
            · simp [h2, h3, h6]
      · simp only [show (7 : ℕ) ≠ 5 by decide, ↓reduceIte, beq_iff_eq]
        by_cases h2 : J * listProd R0 = 2
        · rw [h2]; norm_num [U]
        · simp [h2]
    · have hRK_pos : 0 < RK.length := by omega
      have h11 : 11 ≤ RK[0] := (hR0_ge11 _ (List.getElem_mem (by omega : 0 < R0.length))).trans (hR0_ge 0 (by omega) hRK_pos)
      have hJpos : 0 < J := by rw [hJ_eq]; exact Finset.prod_pos fun q hq => (hjSub_pr q (List.mem_toFinset.mp hq)).pos
      have hRK_prod_ge : 11 ≤ listProd RK := by
        rw [hRK_prod]
        have hmem : RK[0] ∈ RK.toFinset := List.mem_toFinset.mpr (List.getElem_mem hRK_pos)
        exact h11.trans (Nat.le_of_dvd (Finset.prod_pos fun q hq => (hRK_pr q (List.mem_toFinset.mp hq)).pos)
          (Finset.dvd_prod_of_mem id hmem))
      have hK11 : 11 ≤ K := by rw [hK_eq_prod]; nlinarith
      have hex0 : extraBound P K = 0 := by
        unfold extraBound
        by_cases hP5 : P = 5 <;> simp [hP5, show K ≠ 2 by omega, show K ≠ 3 by omega, show K ≠ 6 by omega]
      rw [hex0]; positivity
  have hKL_le_j : ∀ (S : Finset ℕ), S ⊆ K.primeFactors →
      (∏ q ∈ K.primeFactors \ S, q) ≤ jOf v (∏ q ∈ S, q) := by
    intro S hS
    have hSp : ∀ q ∈ S, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (hS hq)
    have hSpos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hSp q hq).pos
    have hSpf : (∏ q ∈ S, q).primeFactors = S := by
      ext q; simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hdvd, _⟩
        obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd
        have heq := (Nat.prime_dvd_prime_iff_eq hq (hSp r hr)).mp hqr
        rwa [heq]
      · intro hqS; exact ⟨hSp q hqS, Finset.dvd_prod_of_mem id hqS, hSpos.ne'⟩
    unfold jOf
    rw [← hrad_pf v, hSpf]
    refine Finset.prod_le_prod' fun q hq => ?_
    have hqK := (Finset.mem_sdiff.mp hq).1
    have hqp := Nat.prime_of_mem_primeFactors hqK
    have hqv : q ∈ v.primeFactors := by rwa [← hrad_pf v]
    have hfv : 1 ≤ v.factorization q := (hqp.dvd_iff_one_le_factorization hv.ne').mp (Nat.dvd_of_mem_primeFactors hqv)
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ v.factorization q := Nat.pow_le_pow_right hqp.pos hfv
  have hbij_div : ∑ L ∈ K.divisors.erase K,
        (1 / (L.totient : ℝ)) * B_func (listProd E * K) ((3 * (jOf v L : ℝ)) / ((P : ℝ) * (L : ℝ))) =
      ∑ S ∈ K.primeFactors.powerset.erase K.primeFactors,
        B_func (listProd E * K) ((3 * (jOf v (∏ q ∈ S, q) : ℝ)) / ((P : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) /
          (((∏ q ∈ S, q).totient : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun L _ => L.primeFactors) ?_ ?_ ?_ ?_
    · intro L hL
      rcases Finset.mem_erase.mp hL with ⟨hne, hdiv⟩
      rw [Finset.mem_erase, Finset.mem_powerset]
      refine ⟨?_, fun q hq => Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hq, dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_divisors hdiv), hKpos.ne'⟩⟩
      intro heq; apply hne
      rw [← hrad_self L (Nat.pos_of_mem_divisors hdiv) (hKsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hdiv)),
          ← hrad_self K hKpos hKsq]
      unfold rad; rw [heq]
    · intro L1 hL1 L2 hL2 heq
      have h1 := (Finset.mem_erase.mp hL1).2
      have h2 := (Finset.mem_erase.mp hL2).2
      rw [← hrad_self L1 (Nat.pos_of_mem_divisors h1) (hKsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors h1)),
          ← hrad_self L2 (Nat.pos_of_mem_divisors h2) (hKsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors h2))]
      unfold rad; rw [heq]
    · intro S hS
      rcases Finset.mem_erase.mp hS with ⟨hne, hpow⟩
      rw [Finset.mem_powerset] at hpow
      have hSp : ∀ q ∈ S, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (hpow hq)
      have hSpos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hSp q hq).pos
      have hSpf : (∏ q ∈ S, q).primeFactors = S := by
        ext q; simp only [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hq, hdvd, _⟩
          obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd
          have heq := (Nat.prime_dvd_prime_iff_eq hq (hSp r hr)).mp hqr
          rwa [heq]
        · intro hqS; exact ⟨hSp q hqS, Finset.dvd_prod_of_mem id hqS, hSpos.ne'⟩
      refine ⟨∏ q ∈ S, q, Finset.mem_erase.mpr ⟨fun heq => hne (by rw [← hSpf, heq]),
        Nat.mem_divisors.mpr ⟨by have h1 : ∏ q ∈ S, q ∣ rad K := Finset.prod_dvd_prod_of_subset S K.primeFactors id hpow; rwa [hrad_self K hKpos hKsq] at h1, hKpos.ne'⟩⟩, hSpf⟩
    · intro L hL
      have hdiv := (Finset.mem_erase.mp hL).2
      have hLeq : ∏ q ∈ L.primeFactors, q = L := hrad_self L (Nat.pos_of_mem_divisors hdiv) (hKsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hdiv))
      rw [hLeq]; ring
  rw [hbij_div]
  rw [hkR_eq] at hchk_n
  by_cases hk0 : RK.length = 0
  · have hRK_nil : RK = [] := List.eq_nil_of_length_eq_zero hk0
    have hR0_nil : R0 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hKpf_J : K.primeFactors = jSub.toFinset := by rw [hK_split, hRK_nil]; simp
    have hKeqJ : K = J := by rw [hK_eq_prod, hRK_nil]; simp [listProd]
    rw [hR0_nil] at hextra_le
    simp only [hk0, List.take_zero, beq_self_eq_true, ↓reduceIte] at hchk_n
    exact checkOneJSub_kR0_bound hPpos hP2 hPm1 hKpos hKsq hjSub_nd hjSub_pr hv hrad_pf hrad_self
      rfl hKpf_J hKeqJ hKL_le_j hev_W hextra_le hchk_n
  · have hkR_pos : 0 < RK.length := by omega
    simp only [beq_iff_eq, hk0, ↓reduceIte, decide_eq_true_eq] at hchk_n
    set y0 := sumSubsetsJ env (3 * (J * listProd R0)) P jSub 1 1 false false
    set onlyProp : Bool := (RK.length == 1)
    set Rrest := listProd (R0.take (RK.length - 1))
    set sup1LJ := sumSup1J env.sup1 jSub 1 onlyProp false
    set y1 := R0.foldl (fun acc r0 => acc + boundSingleR P J Rrest sup1LJ env jSub onlyProp r0) 0
    set y2 := if RK.length ≥ 2 then ceilDiv (env.sup1 * J * (listProd R0 - listPhi R0 - sumPhiQuot (listPhi R0) R0)) (listPhi jSub * listPhi R0) else 0
    set ex := extraU P (J * listProd R0)
    let fTerm : Finset ℕ → ℝ := fun S =>
      B_func (listProd E * K) ((3 * (jOf v (∏ q ∈ S, q) : ℝ)) / ((P : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ))) /
        (((∏ q ∈ S, q).totient : ℕ) : ℝ)
    let All := K.primeFactors.powerset.erase K.primeFactors
    let P0 := All.filter (fun S => (S ∩ RK.toFinset).card = 0)
    let P1 := All.filter (fun S => (S ∩ RK.toFinset).card = 1)
    let P2 := All.filter (fun S => 2 ≤ (S ∩ RK.toFinset).card)
    have hsum_split : ∑ S ∈ All, fTerm S = (∑ S ∈ P0, fTerm S) + (∑ S ∈ P1, fTerm S) + (∑ S ∈ P2, fTerm S) := by
      have hP01 : Disjoint P0 P1 := Finset.disjoint_left.mpr fun S h0 h1 => by
        have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
      have hP01_2 : Disjoint (P0 ∪ P1) P2 := Finset.disjoint_left.mpr fun S h01 h2 => by
        have h2c := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h01 with h0 | h1
        · have := (Finset.mem_filter.mp h0).2; omega
        · have := (Finset.mem_filter.mp h1).2; omega
      have hall_eq : All = (P0 ∪ P1) ∪ P2 := by
        ext S; simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hS; by_cases h0 : (S ∩ RK.toFinset).card = 0
          · exact Or.inl (Or.inl ⟨hS, h0⟩)
          · by_cases h1 : (S ∩ RK.toFinset).card = 1
            · exact Or.inl (Or.inr ⟨hS, h1⟩)
            · exact Or.inr ⟨hS, by omega⟩
        · rintro ((⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩) <;> exact hS
      conv_lhs => rw [hall_eq]
      rw [Finset.sum_union hP01_2, Finset.sum_union hP01]
    have hbound0 : ∑ S ∈ P0, fTerm S ≤ (y0 : ℝ) / (U : ℝ) :=
      checkOneJSub_P0_bound hPpos hKpos hKsq hjSub_nd hjSub_pr hdisj_JR hK_split hK_eq_prod
        hR0_prod_le hkR_pos hrad_self hKL_le_j hev_W
    have hbound1 : ∑ S ∈ P1, fTerm S ≤ (y1 : ℝ) / (U : ℝ) :=
      checkOneJSub_P1_bound hPpos hKpos hKsq hjSub_nd hjSub_pr hRK_nd hRK_pr hdisj_JR hK_split
        hK_eq_prod hRK_prod hR0_len hR0_sort hR0_ge hR0_ge11 hrad_self hKL_le_j hsup1_W hev_W
    have hbound2 : ∑ S ∈ P2, fTerm S ≤ (y2 : ℝ) / (U : ℝ) :=
      checkOneJSub_P2_bound hjSub_nd hjSub_pr hRK_nd hRK_pr hdisj_JR hK_split hJ_eq
        hR0_len hR0_nd hR0_ge hR0_ge11 htot_prod hsup1_W
    have hsum_all : ∑ S ∈ All, fTerm S ≤ ((y0 + y1 + y2 : ℕ) : ℝ) / (U : ℝ) := by
      rw [hsum_split]; push_cast; rw [add_div, add_div]; linarith
    have hceil := ceilDiv_ge (a := 3 * (y0 + y1 + y2)) hPm1
    have hchkR : ((ceilDiv (3 * (y0 + y1 + y2)) (P - 1) : ℝ) + (ex : ℝ)) / (U : ℝ) ≤ 98 / 100 := by
      have h1 : ceilDiv (3 * (y0 + y1 + y2)) (P - 1) + ex ≤ 980000 := by simpa [U] using hchk_n
      have h2 : (ceilDiv (3 * (y0 + y1 + y2)) (P - 1) : ℝ) + (ex : ℝ) ≤ 980000 := by exact_mod_cast h1
      rw [div_le_iff₀ hUpos]; unfold U at *; norm_num at *; linarith
    have hmul : (3 / ((P - 1 : ℕ) : ℝ)) * (((y0 + y1 + y2 : ℕ) : ℝ) / (U : ℝ)) ≤
        (ceilDiv (3 * (y0 + y1 + y2)) (P - 1) : ℝ) / (U : ℝ) := by
      have hrew : (3 / ((P - 1 : ℕ) : ℝ)) * (((y0 + y1 + y2 : ℕ) : ℝ) / (U : ℝ)) =
          (((3 * (y0 + y1 + y2) : ℕ) : ℝ) / ((P - 1 : ℕ) : ℝ)) / (U : ℝ) := by push_cast; ring
      rw [hrew]; exact div_le_div_of_nonneg_right hceil hUpos.le
    have hmul2 := mul_le_mul_of_nonneg_left hsum_all (by positivity : (0 : ℝ) ≤ 3 / ((P - 1 : ℕ) : ℝ))
    rw [add_div] at hchkR
    linarith

lemma checkJSubChunk_sound {P maxN : ℕ} {wt8 wt9 wt10 : BTree ℕ} {E qRest : List ℕ} :
    ∀ (qs jSubRev : List ℕ),
      checkJSubChunk P maxN wt8 wt9 wt10 E qRest qs jSubRev = true →
      ∀ (S : Finset ℕ),
        let jSub := jSubRev.reverse ++ qs.filter (fun q => decide (q ∈ S))
        let (d, N, cap) := pickParams P jSub
        let wt := if d == 8 then wt8 else if d == 9 then wt9 else wt10
        checkOneJSub P maxN E qRest jSub wt d N cap = true := by
  intro qs
  induction qs with
  | nil =>
    intro jSubRev hchk S
    simpa [checkJSubChunk] using hchk
  | cons q qs ih =>
    intro jSubRev hchk S
    simp only [checkJSubChunk, Bool.and_eq_true] at hchk
    by_cases hqS : q ∈ S
    · have hrec := ih (q :: jSubRev) hchk.2 S
      have hrew : (q :: jSubRev).reverse ++ qs.filter (fun r => decide (r ∈ S)) =
          jSubRev.reverse ++ (q :: qs).filter (fun r => decide (r ∈ S)) := by
        simp [hqS, List.append_assoc]
      dsimp only at hrec ⊢
      rwa [← hrew]
    · have hrec := ih jSubRev hchk.1 S
      have hrew : jSubRev.reverse ++ qs.filter (fun r => decide (r ∈ S)) =
          jSubRev.reverse ++ (q :: qs).filter (fun r => decide (r ∈ S)) := by
        simp [hqS]
      dsimp only at hrec ⊢
      rwa [← hrew]

def checkP5_01_a : Bool :=
  let wt10 := buildWTree 1000 10 0
  checkJSubChunk 5 9 wt10.left.left wt10.left wt10 [5] (Q5.drop 5) [11, 13] [3]

def checkP5_01_b : Bool :=
  let wt8 := buildWTree 250 8 0
  checkJSubChunk 5 9 wt8 wt8 wt8 [5] (Q5.drop 5) [11, 13] [7, 3]

def checkP5_11_a : Bool :=
  let wt10 := buildWTree 1000 10 0
  checkJSubChunk 5 9 wt10.left.left wt10.left wt10 [5] (Q5.drop 5) [11, 13] [7, 3, 2]

def checkP5_11_b : Bool :=
  let wt8 := buildWTree 250 8 0
  checkJSubChunk 5 9 wt8 wt8 wt8 [5] (Q5.drop 5) [11, 13] [3, 2]

theorem finite_P7_ok : checkFiniteP7 = true := by decide +kernel
theorem finite_P5_00 : checkFiniteP5Chunk [] false = true := by decide +kernel
theorem finite_P5_10 : checkFiniteP5Chunk [2] false = true := by decide +kernel
theorem finite_P5_01_a : checkP5_01_a = true := by decide +kernel
theorem finite_P5_01_b : checkP5_01_b = true := by decide +kernel
theorem finite_P5_11_a : checkP5_11_a = true := by decide +kernel
theorem finite_P5_11_b : checkP5_11_b = true := by decide +kernel

lemma checkFiniteP5Chunk_true_eq (init : List ℕ) :
    checkFiniteP5Chunk init true =
      checkJSubChunk 5 9 (buildWTree 1000 8 0) (buildWTree 1000 9 0) (buildWTree 1000 10 0) [5] (Q5.drop 5) [7, 11, 13] init := by
  unfold checkFiniteP5Chunk
  simp only [↓reduceIte, buildWTree_left]

lemma checkFiniteP5Chunk_false_eq (init : List ℕ) :
    checkFiniteP5Chunk init false =
      checkJSubChunk 5 9 (buildWTree 500 8 0) (buildWTree 500 9 0) (buildWTree 500 9 0) [5] (Q5.drop 5) [7, 11, 13] init := by
  unfold checkFiniteP5Chunk
  simp only [Bool.false_eq_true, ↓reduceIte, buildWTree_left]

lemma checkOneJSub_pick_true {jSub : List ℕ}
    (h : let (d, N, cap) := pickParams 5 jSub
         let wt := if d == 8 then buildWTree 1000 8 0 else if d == 9 then buildWTree 1000 9 0 else buildWTree 1000 10 0
         checkOneJSub 5 9 [5] (Q5.drop 5) jSub wt d N cap = true) :
    let (d, N, cap) := pickParams 5 jSub
    N ≤ 1000 ∧ checkOneJSub 5 9 [5] (Q5.drop 5) jSub (buildWTree 1000 d 0) d N cap = true := by
  by_cases h1 : (jSub == [2, 3, 7] || jSub == [3, 11]) = true
  · have hp : pickParams 5 jSub = (10, 1000, pickCap 5 jSub) := by unfold pickParams; simp [h1]
    rw [hp] at h ⊢; dsimp only at h ⊢
    rw [if_neg (by decide : ¬ (10 == 8) = true), if_neg (by decide : ¬ (10 == 9) = true)] at h
    exact ⟨by decide, h⟩
  · by_cases h2 : (jSub == [2, 7] || jSub == [7, 11]) = true
    · have hp : pickParams 5 jSub = (9, 500, pickCap 5 jSub) := by unfold pickParams; simp [h1, h2]
      rw [hp] at h ⊢; dsimp only at h ⊢
      rw [if_neg (by decide : ¬ (9 == 8) = true), if_pos (by decide : (9 == 9) = true)] at h
      exact ⟨by decide, h⟩
    · have hp : pickParams 5 jSub = (8, 250, pickCap 5 jSub) := by unfold pickParams; simp [h1, h2]
      rw [hp] at h ⊢; dsimp only at h ⊢
      rw [if_pos (by decide : (8 == 8) = true)] at h
      exact ⟨by decide, h⟩


lemma checkOneJSub_pick_250 {jSub : List ℕ}
    (hnot10 : (jSub == [2, 3, 7] || jSub == [3, 11]) = false)
    (hnot9 : (jSub == [2, 7] || jSub == [7, 11]) = false)
    (h : let (d, N, cap) := pickParams 5 jSub
         let wt := if d == 8 then buildWTree 250 8 0 else if d == 9 then buildWTree 250 8 0 else buildWTree 250 8 0
         checkOneJSub 5 9 [5] (Q5.drop 5) jSub wt d N cap = true) :
    let (d, N, cap) := pickParams 5 jSub
    N ≤ 250 ∧ checkOneJSub 5 9 [5] (Q5.drop 5) jSub (buildWTree 250 d 0) d N cap = true := by
  have hp : pickParams 5 jSub = (8, 250, pickCap 5 jSub) := by unfold pickParams; simp [hnot10, hnot9]
  rw [hp] at h ⊢; dsimp only at h ⊢
  rw [if_pos (by decide : (8 == 8) = true)] at h
  exact ⟨by decide, h⟩

lemma checkOneJSub_pick_false {jSub : List ℕ}
    (hnot10 : (jSub == [2, 3, 7] || jSub == [3, 11]) = false)
    (h : let (d, N, cap) := pickParams 5 jSub
         let wt := if d == 8 then buildWTree 500 8 0 else if d == 9 then buildWTree 500 9 0 else buildWTree 500 9 0
         checkOneJSub 5 9 [5] (Q5.drop 5) jSub wt d N cap = true) :
    let (d, N, cap) := pickParams 5 jSub
    N ≤ 500 ∧ checkOneJSub 5 9 [5] (Q5.drop 5) jSub (buildWTree 500 d 0) d N cap = true := by
  by_cases h2 : (jSub == [2, 7] || jSub == [7, 11]) = true
  · have hp : pickParams 5 jSub = (9, 500, pickCap 5 jSub) := by unfold pickParams; simp [hnot10, h2]
    rw [hp] at h ⊢; dsimp only at h ⊢
    rw [if_neg (by decide : ¬ (9 == 8) = true), if_pos (by decide : (9 == 9) = true)] at h
    exact ⟨by decide, h⟩
  · have hp : pickParams 5 jSub = (8, 250, pickCap 5 jSub) := by unfold pickParams; simp [hnot10, h2]
    rw [hp] at h ⊢; dsimp only at h ⊢
    rw [if_pos (by decide : (8 == 8) = true)] at h
    exact ⟨by decide, h⟩

def consecutivePrimes3C (l : List ℕ) : Bool :=
  match l with
  | [] => true
  | [_] => true
  | a :: b :: rest =>
      ((List.range b).all fun x => x ≤ a || !decide (Nat.Prime x)) && consecutivePrimes3C (b :: rest)

theorem Q5drop5_consec : consecutivePrimes3C (Q5.drop 5) = true := by decide +kernel
theorem Q7drop4_consec : consecutivePrimes3C (Q7.drop 4) = true := by decide +kernel

lemma consecutivePrimes3C_step {l : List ℕ} (hcon : consecutivePrimes3C l = true) :
    ∀ i (h1 : i + 1 < l.length) (x : ℕ), x.Prime → l[i] < x → l[i + 1] ≤ x := by
  induction l with
  | nil => intro i h1; simp at h1
  | cons a rest ih =>
    cases rest with
    | nil => intro i h1; simp at h1
    | cons b tail =>
      simp only [consecutivePrimes3C, Bool.and_eq_true] at hcon
      intro i h1 x hx hlt
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt ⊢
        by_contra hltb; push Not at hltb
        have hall := List.all_eq_true.mp hcon.1 x (List.mem_range.mpr hltb)
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hall
        rcases hall with hle | hnp
        · omega
        · exact hnp hx
      | succ j => exact ih hcon.2 j (by simp at h1 ⊢; omega) x hx hlt

lemma sorted_primes_ge_rest3C {rest R : List ℕ} (hcon : consecutivePrimes3C rest = true)
    (hR_sort : R.Pairwise (· < ·)) (hR_prime : ∀ q ∈ R, q.Prime)
    (h0 : ∀ h1 : 0 < rest.length, ∀ h2 : 0 < R.length, rest[0] ≤ R[0]) :
    ∀ i (h1 : i < rest.length) (h2 : i < R.length), rest[i] ≤ R[i] := by
  intro i
  induction i with
  | zero => intro h1 h2; exact h0 h1 h2
  | succ i ih =>
    intro h1 h2
    have hi_le : rest[i] ≤ R[i] := ih (by omega) (by omega)
    have hR_lt : R[i] < R[i + 1] := List.pairwise_iff_getElem.mp hR_sort i (i + 1) (by omega) h2 (by omega)
    exact consecutivePrimes3C_step hcon i h1 R[i + 1] (hR_prime _ (List.getElem_mem h2)) (lt_of_le_of_lt hi_le hR_lt)

theorem recipient_small_n {P E_nat v : ℕ} (hP : P = 5 ∨ P = 7)
    (hE_eq : E_nat = if P = 5 then 5 else 1) (hv : 0 < v) (hcop_Ev : Nat.Coprime E_nat v)
    (hcard_pos : 1 ≤ (rad v).primeFactors.card)
    (hcard_le : (rad v).primeFactors.card ≤ if P = 5 then 9 else 8)
    (hBp36 : ∀ W, 0 < W → ∀ X, 1 ≤ X → B_func W X ≤ (28 / 25 : ℝ) * delta W +
      (Ct23 (Nat.gcd W 6) * (28 / 25 : ℝ) * ((2 ^ (W.primeFactors.filter (fun q => 5 ≤ q)).card : ℕ) : ℝ)) *
        (1 + (1 / 3 : ℝ) * Real.log X) / X)
    (hB_anti : ∀ W1 W2, W1 ∣ W2 → ∀ X, B_func W2 X ≤ B_func W1 X)
    (htot_prod : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → (∏ q ∈ S, q).totient = ∏ q ∈ S, (q - 1))
    (hrad_sq : ∀ n, Squarefree (rad n))
    (hrad_pf : ∀ n, (rad n).primeFactors = n.primeFactors)
    (hrad_self : ∀ n, 0 < n → Squarefree n → rad n = n) :
    let K := rad v
    (3 / ((P - 1 : ℕ) : ℝ)) *
      (∑ L ∈ K.divisors.erase K,
        (1 / (L.totient : ℝ)) * B_func (E_nat * K) ((3 * (jOf v L : ℝ)) / ((P : ℝ) * (L : ℝ)))) +
      extraBound P K ≤ 98 / 100 := by
  intro K
  have hlog200 : 1 + (1 / 3 : ℝ) * Real.log (200 : ℕ) ≤ (9 : ℝ) / 3 := by
    have h := log_le_nat_of_pow (M := 200) (k := 6) (by decide) (by decide)
    norm_num at h ⊢; linarith
  have hlog250 : 1 + (1 / 3 : ℝ) * Real.log (250 : ℕ) ≤ (9 : ℝ) / 3 := by
    have h := log_le_nat_of_pow (M := 250) (k := 6) (by decide) (by decide)
    norm_num at h ⊢; linarith
  have hlog500 : 1 + (1 / 3 : ℝ) * Real.log (500 : ℕ) ≤ (10 : ℝ) / 3 := by
    have h := log_le_nat_of_pow (M := 500) (k := 7) (by decide) (by decide)
    norm_num at h ⊢; linarith
  have hlog1000 : 1 + (1 / 3 : ℝ) * Real.log (1000 : ℕ) ≤ (10 : ℝ) / 3 := by
    have h := log_le_nat_of_pow (M := 1000) (k := 7) (by decide) (by decide)
    norm_num at h ⊢; linarith
  rcases hP with rfl | rfl
  · -- Case P = 5: E = [5], listProd E = 5, maxN = 9, jBase = [2, 3, 7, 11, 13], qRest = Q5.drop 5
    have hE5 : E_nat = listProd [5] := by rw [hE_eq]; decide
    rw [hE5] at hcop_Ev ⊢
    simp only [↓reduceIte] at hcard_le
    let S := K.primeFactors
    let jSub := [2, 3, 7, 11, 13].filter (fun q => decide (q ∈ S))
    let RK := (S.filter (fun q => 17 ≤ q)).sort (· ≤ ·)
    have h5_not_S : 5 ∉ S := fun h5 => by
      have h5v : 5 ∣ v := Nat.dvd_of_mem_primeFactors (hrad_pf v ▸ h5)
      have : 5 ∣ Nat.gcd 5 v := Nat.dvd_gcd (dvd_refl 5) h5v
      have hcop5 : Nat.Coprime 5 v := by simpa [listProd] using hcop_Ev
      rw [hcop5.gcd_eq_one] at this; omega
    have hsplit_S : S = jSub.toFinset ∪ RK.toFinset := by
      ext q
      simp only [Finset.mem_union, List.mem_toFinset, jSub, List.mem_filter, decide_eq_true_eq,
        RK, Finset.mem_sort, Finset.mem_filter]
      constructor
      · intro hqS
        by_cases h17 : 17 ≤ q
        · exact Or.inr ⟨hqS, h17⟩
        · left
          have hqp := Nat.prime_of_mem_primeFactors hqS
          have hqne5 : q ≠ 5 := fun h => h5_not_S (h ▸ hqS)
          have hdec : ∀ x < 17, Nat.Prime x → x ≠ 5 → x ∈ ([2, 3, 7, 11, 13] : List ℕ) := by decide
          exact ⟨hdec q (by omega) hqp hqne5, hqS⟩
      · rintro (⟨_, hqS⟩ | ⟨hqS, _⟩) <;> exact hqS
    have hdisj_JR : Disjoint jSub.toFinset RK.toFinset := by
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [jSub, List.mem_toFinset, List.mem_filter] at h1
      simp only [RK, List.mem_toFinset, Finset.mem_sort, Finset.mem_filter] at h2
      have hdec : ∀ x ∈ ([2, 3, 7, 11, 13] : List ℕ), x < 17 := by decide
      have := hdec q h1.1; omega
    have hRK_nd : RK.Nodup := Finset.sort_nodup _ _
    have hRK_sort : RK.Pairwise (· < ·) := by
      have h1 := Finset.pairwise_sort (S.filter (fun q => 17 ≤ q)) (· ≤ ·)
      have h2 := List.nodup_iff_pairwise_ne.mp hRK_nd
      rw [List.pairwise_iff_getElem] at h1 h2 ⊢
      intro i j hi hj hij; exact lt_of_le_of_ne (h1 i j hi hj hij) (h2 i j hi hj hij)
    have hRK_pr : ∀ q ∈ RK, q.Prime := fun q hq =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ((Finset.mem_sort _).mp hq)).1
    have hRK_ge : ∀ i (h1 : i < (Q5.drop 5).length) (h2 : i < RK.length), (Q5.drop 5)[i] ≤ RK[i] := by
      refine sorted_primes_ge_rest3C Q5drop5_consec hRK_sort hRK_pr ?_
      intro _ h2
      have hmem : RK[0] ∈ RK := List.getElem_mem h2
      have h17 : 17 ≤ RK[0] := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hmem)).2
      simpa [Q5] using h17
    have hRK_len_le : RK.length ≤ (Q5.drop 5).length := by
      have h1 : RK.length ≤ S.card := by
        rw [← List.toFinset_card_of_nodup hRK_nd]
        exact Finset.card_le_card (by rw [hsplit_S]; exact Finset.subset_union_right)
      have hS_le : S.card ≤ 9 := hcard_le
      have h2 : (Q5.drop 5).length = 9 := by decide
      omega
    have hjSub_nd : jSub.Nodup := (by decide : ([2, 3, 7, 11, 13] : List ℕ).Nodup).filter _
    have hjSub_pr : ∀ q ∈ jSub, q.Prime := fun q hq => by
      have hdec : ∀ x ∈ ([2, 3, 7, 11, 13] : List ℕ), x.Prime := by decide
      exact hdec q (List.mem_of_mem_filter hq)
    have hjSub_disjE : ∀ q ∈ jSub, q ∉ ([5] : List ℕ) := fun q hq => by
      have hdec : ∀ x ∈ ([2, 3, 7, 11, 13] : List ℕ), x ∉ ([5] : List ℕ) := by decide
      exact hdec q (List.mem_of_mem_filter hq)
    -- Dispatch to the matching chunk of the 4 verified finite_P5 theorems based on (2 ∈ S, 3 ∈ S)!
    have hchk_any : ∃ M : ℕ, M ≤ 1200 ∧
        let (d, N, cap) := pickParams 5 jSub
        N ≤ M ∧ checkOneJSub 5 9 [5] (Q5.drop 5) jSub (buildWTree M d 0) d N cap = true := by
      by_cases h2S : 2 ∈ S <;> by_cases h3S : 3 ∈ S
      · by_cases h7S : 7 ∈ S
        · refine ⟨1000, by decide, ?_⟩
          have hj_eq : jSub = ([7, 3, 2] : List ℕ).reverse ++ [11, 13].filter (fun q => decide (q ∈ S)) := by
            simp [jSub, h2S, h3S, h7S]
          have hf := finite_P5_11_a
          unfold checkP5_11_a at hf; dsimp only at hf; simp only [buildWTree_left] at hf
          have hchk := checkJSubChunk_sound [11, 13] [7, 3, 2] hf S
          rw [← hj_eq] at hchk
          exact checkOneJSub_pick_true hchk
        · refine ⟨250, by decide, ?_⟩
          have hj_eq : jSub = ([3, 2] : List ℕ).reverse ++ [11, 13].filter (fun q => decide (q ∈ S)) := by
            simp [jSub, h2S, h3S, h7S]
          have hf := finite_P5_11_b; unfold checkP5_11_b at hf; dsimp only at hf
          have hchk := checkJSubChunk_sound [11, 13] [3, 2] hf S
          rw [← hj_eq] at hchk
          have h7not : 7 ∉ jSub := fun h => h7S (of_decide_eq_true (List.mem_filter.mp h).2)
          have h2in : 2 ∈ jSub := by simp [jSub, h2S]
          have hnot10 : (jSub == [2, 3, 7] || jSub == [3, 11]) = false := by
            have h1 : jSub ≠ [2, 3, 7] := fun h => h7not (by rw [h]; decide)
            have h2 : jSub ≠ [3, 11] := fun h => by rw [h] at h2in; simp at h2in
            simp [h1, h2]
          have hnot9 : (jSub == [2, 7] || jSub == [7, 11]) = false := by
            have h1 : jSub ≠ [2, 7] := fun h => h7not (by rw [h]; decide)
            have h2 : jSub ≠ [7, 11] := fun h => h7not (by rw [h]; decide)
            simp [h1, h2]
          exact checkOneJSub_pick_250 hnot10 hnot9 hchk
      · refine ⟨500, by decide, ?_⟩
        have hj_eq : jSub = ([2] : List ℕ).reverse ++ [7, 11, 13].filter (fun q => decide (q ∈ S)) := by
          simp [jSub, h2S, h3S]
        have hf := finite_P5_10; rw [checkFiniteP5Chunk_false_eq] at hf
        have hchk := checkJSubChunk_sound [7, 11, 13] [2] hf S
        rw [← hj_eq] at hchk
        have hnot10 : (jSub == [2, 3, 7] || jSub == [3, 11]) = false := by
          have h3not : 3 ∉ jSub := fun h => h3S (of_decide_eq_true (List.mem_filter.mp h).2)
          have hne1 : jSub ≠ [2, 3, 7] := fun h => h3not (by rw [h]; decide)
          have hne2 : jSub ≠ [3, 11] := fun h => h3not (by rw [h]; decide)
          simp [hne1, hne2]
        exact checkOneJSub_pick_false hnot10 hchk
      · by_cases h7S : 7 ∈ S
        · refine ⟨250, by decide, ?_⟩
          have hj_eq : jSub = ([7, 3] : List ℕ).reverse ++ [11, 13].filter (fun q => decide (q ∈ S)) := by
            simp [jSub, h2S, h3S, h7S]
          have hf := finite_P5_01_b; unfold checkP5_01_b at hf; dsimp only at hf
          have hchk := checkJSubChunk_sound [11, 13] [7, 3] hf S
          rw [← hj_eq] at hchk
          have h2not : 2 ∉ jSub := fun h => h2S (of_decide_eq_true (List.mem_filter.mp h).2)
          have h3in : 3 ∈ jSub := by simp [jSub, h3S]
          have h7in : 7 ∈ jSub := by simp [jSub, h7S]
          have hnot10 : (jSub == [2, 3, 7] || jSub == [3, 11]) = false := by
            have h1 : jSub ≠ [2, 3, 7] := fun h => h2not (by rw [h]; decide)
            have h2 : jSub ≠ [3, 11] := fun h => by rw [h] at h7in; simp at h7in
            simp [h1, h2]
          have hnot9 : (jSub == [2, 7] || jSub == [7, 11]) = false := by
            have h1 : jSub ≠ [2, 7] := fun h => by rw [h] at h3in; simp at h3in
            have h2 : jSub ≠ [7, 11] := fun h => by rw [h] at h3in; simp at h3in
            simp [h1, h2]
          exact checkOneJSub_pick_250 hnot10 hnot9 hchk
        · refine ⟨1000, by decide, ?_⟩
          have hj_eq : jSub = ([3] : List ℕ).reverse ++ [11, 13].filter (fun q => decide (q ∈ S)) := by
            simp [jSub, h2S, h3S, h7S]
          have hf := finite_P5_01_a
          unfold checkP5_01_a at hf; dsimp only at hf; simp only [buildWTree_left] at hf
          have hchk := checkJSubChunk_sound [11, 13] [3] hf S
          rw [← hj_eq] at hchk
          exact checkOneJSub_pick_true hchk
      · refine ⟨500, by decide, ?_⟩
        have hj_eq : jSub = ([] : List ℕ).reverse ++ [7, 11, 13].filter (fun q => decide (q ∈ S)) := by
          simp [jSub, h2S, h3S]
        have hf := finite_P5_00; rw [checkFiniteP5Chunk_false_eq] at hf
        have hchk := checkJSubChunk_sound [7, 11, 13] [] hf S
        rw [← hj_eq] at hchk
        have hnot10 : (jSub == [2, 3, 7] || jSub == [3, 11]) = false := by
          have h3not : 3 ∉ jSub := fun h => h3S (of_decide_eq_true (List.mem_filter.mp h).2)
          have hne1 : jSub ≠ [2, 3, 7] := fun h => h3not (by rw [h]; decide)
          have hne2 : jSub ≠ [3, 11] := fun h => h3not (by rw [h]; decide)
          simp [hne1, hne2]
        exact checkOneJSub_pick_false hnot10 hchk
    have hQ5_sort : (Q5.drop 5).Pairwise (· < ·) := by decide
    have hQ5_ge11 : ∀ q ∈ Q5.drop 5, 11 ≤ q := by decide
    rcases hchk_any with ⟨M, hM1200, hNM_chk⟩
    simp only [pickParams, show (5 == 7) = false by decide, Bool.false_eq_true, ↓reduceIte] at hNM_chk
    split_ifs at hNM_chk with hc1 hc2
    · dsimp only at hNM_chk
      exact checkOneJSub_sound (M := M) (Or.inl rfl) rfl (by decide) hNM_chk.1 hM1200 (by decide)
        (by simpa using hlog1000) hQ5_sort hQ5_ge11 hjSub_nd hjSub_pr hjSub_disjE hNM_chk.2
        hBp36 hB_anti htot_prod hrad_sq hrad_pf hrad_self hv hcop_Ev hcard_le hcard_pos RK hRK_nd hRK_pr hdisj_JR hsplit_S hRK_len_le hRK_ge
    · dsimp only at hNM_chk
      exact checkOneJSub_sound (M := M) (Or.inl rfl) rfl (by decide) hNM_chk.1 hM1200 (by decide)
        (by simpa using hlog500) hQ5_sort hQ5_ge11 hjSub_nd hjSub_pr hjSub_disjE hNM_chk.2
        hBp36 hB_anti htot_prod hrad_sq hrad_pf hrad_self hv hcop_Ev hcard_le hcard_pos RK hRK_nd hRK_pr hdisj_JR hsplit_S hRK_len_le hRK_ge
    · dsimp only at hNM_chk
      exact checkOneJSub_sound (M := M) (Or.inl rfl) rfl (by decide) hNM_chk.1 hM1200 (by decide)
        (by simpa using hlog250) hQ5_sort hQ5_ge11 hjSub_nd hjSub_pr hjSub_disjE hNM_chk.2
        hBp36 hB_anti htot_prod hrad_sq hrad_pf hrad_self hv hcop_Ev hcard_le hcard_pos RK hRK_nd hRK_pr hdisj_JR hsplit_S hRK_len_le hRK_ge
  · -- Case P = 7: E = [], listProd E = 1, maxN = 8, jBase = [2, 3, 5, 7], qRest = Q7.drop 4
    have hE1 : E_nat = listProd [] := by rw [hE_eq]; decide
    rw [hE1] at hcop_Ev ⊢
    simp only [show (7 : ℕ) ≠ 5 by decide, ↓reduceIte] at hcard_le
    let S := K.primeFactors
    let jSub := (Q7.take 4).filter (fun q => decide (q ∈ S))
    let RK := (S.filter (fun q => 11 ≤ q)).sort (· ≤ ·)
    have hsplit_S : S = jSub.toFinset ∪ RK.toFinset := by
      ext q
      simp only [Finset.mem_union, List.mem_toFinset, jSub, List.mem_filter, decide_eq_true_eq,
        RK, Finset.mem_sort, Finset.mem_filter]
      constructor
      · intro hqS
        by_cases h11 : 11 ≤ q
        · exact Or.inr ⟨hqS, h11⟩
        · left
          have hqp := Nat.prime_of_mem_primeFactors hqS
          have hdec : ∀ x < 11, Nat.Prime x → x ∈ Q7.take 4 := by decide
          exact ⟨hdec q (by omega) hqp, hqS⟩
      · rintro (⟨_, hqS⟩ | ⟨hqS, _⟩) <;> exact hqS
    have hdisj_JR : Disjoint jSub.toFinset RK.toFinset := by
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [jSub, List.mem_toFinset, List.mem_filter] at h1
      simp only [RK, List.mem_toFinset, Finset.mem_sort, Finset.mem_filter] at h2
      have hdec : ∀ x ∈ Q7.take 4, x < 11 := by decide
      have := hdec q h1.1; omega
    have hRK_nd : RK.Nodup := Finset.sort_nodup _ _
    have hRK_sort : RK.Pairwise (· < ·) := by
      have h1 := Finset.pairwise_sort (S.filter (fun q => 11 ≤ q)) (· ≤ ·)
      have h2 := List.nodup_iff_pairwise_ne.mp hRK_nd
      rw [List.pairwise_iff_getElem] at h1 h2 ⊢
      intro i j hi hj hij; exact lt_of_le_of_ne (h1 i j hi hj hij) (h2 i j hi hj hij)
    have hRK_pr : ∀ q ∈ RK, q.Prime := fun q hq =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ((Finset.mem_sort _).mp hq)).1
    have hRK_ge : ∀ i (h1 : i < (Q7.drop 4).length) (h2 : i < RK.length), (Q7.drop 4)[i] ≤ RK[i] := by
      refine sorted_primes_ge_rest3C Q7drop4_consec hRK_sort hRK_pr ?_
      intro _ h2
      have hmem : RK[0] ∈ RK := List.getElem_mem h2
      have h11 : 11 ≤ RK[0] := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hmem)).2
      simpa [Q7] using h11
    have hRK_len_le : RK.length ≤ (Q7.drop 4).length := by
      have h1 : RK.length ≤ S.card := by
        rw [← List.toFinset_card_of_nodup hRK_nd]
        exact Finset.card_le_card (by rw [hsplit_S]; exact Finset.subset_union_right)
      have hS_le : S.card ≤ 8 := hcard_le
      have h2 : (Q7.drop 4).length = 10 := by decide
      omega
    have hjSub_nd : jSub.Nodup := (by decide : (Q7.take 4).Nodup).filter _
    have hjSub_pr : ∀ q ∈ jSub, q.Prime := fun q hq => by
      have hdec : ∀ x ∈ Q7.take 4, x.Prime := by decide
      exact hdec q (List.mem_of_mem_filter hq)
    have hjSub_disjE : ∀ q ∈ jSub, q ∉ ([] : List ℕ) := fun _ _ => List.not_mem_nil
    have hchk := checkJSubChunk_sound (Q7.take 4) [] finite_P7_ok S
    simp only [List.reverse_nil, List.nil_append, pickParams, beq_self_eq_true, ↓reduceIte] at hchk
    exact checkOneJSub_sound (M := 200) (Or.inr rfl) (by decide) (by decide) (le_refl 200) (by decide) (by decide)
      (by simpa using hlog200) (by decide) (by decide) hjSub_nd hjSub_pr hjSub_disjE hchk
      hBp36 hB_anti htot_prod hrad_sq hrad_pf hrad_self hv hcop_Ev hcard_le hcard_pos RK hRK_nd hRK_pr hdisj_JR hsplit_S hRK_len_le hRK_ge

end Stage3C


/-! ### Final Glue and Main Theorem -/

lemma B_func_le_two (W : ℕ) (X : ℝ) : B_func W X ≤ 2 := by
  by_cases hX1 : X < 1
  · unfold B_func; rw [if_pos hX1]; norm_num
  · push Not at hX1
    refine (Stage3A.B_func_anti_W (one_dvd W) X).trans ?_
    by_cases hX7 : X < 7
    · set k := Nat.floor X
      have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hX1)
      have hk_le_X : (k : ℝ) ≤ X := Nat.floor_le (by linarith)
      have hk6 : k ≤ 6 := by
        have : (k : ℝ) < (7 : ℕ) := by push_cast; linarith
        have : k < 7 := by exact_mod_cast this
        omega
      have hF_nn : 0 ≤ F_func 1 k := by
        unfold F_func
        exact Finset.sum_nonneg fun s hs =>
          div_nonneg zero_le_one (Stage1.delta_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1).le
      have hB_le : B_func 1 X ≤ (1 / (k : ℝ)) * F_func 1 k := by
        unfold B_func; rw [if_neg (by linarith)]
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (Nat.cast_pos.mpr hk1) hk_le_X) hF_nn
      have hF_le : F_func 1 k ≤ 2 * (k : ℝ) := by
        have h1 : F_func 1 k ≤ ∑ s ∈ Finset.Icc 1 k, (if s = 4 then (0 : ℝ) else 1 / delta s) := by
          unfold F_func
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun s _ => ?_
          split_ifs with hsq h4 h4
          · exfalso; subst h4
            have := hsq.1 2 (by decide : 2 * 2 ∣ 4); exact (by decide : ¬ IsUnit (2 : ℕ)) this
          · exact le_refl _
          · exact le_refl _
          · exact div_nonneg zero_le_one (by unfold delta; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        refine h1.trans ?_
        have htot1 : Nat.totient 1 = 1 := by decide
        have htot2 : Nat.totient 2 = 1 := by decide
        have htot3 : Nat.totient 3 = 2 := by decide
        have htot5 : Nat.totient 5 = 4 := by decide
        have htot6 : Nat.totient 6 = 2 := by decide
        have hIcc1 : Finset.Icc 1 1 = {1} := by decide
        have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
        have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
        have hIcc4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
        have hIcc5 : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
        have hIcc6 : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
        interval_cases k
        · rw [hIcc1]; norm_num [delta, htot1]
        · rw [hIcc2]; norm_num [delta, htot1, htot2]
        · rw [hIcc3]; norm_num [delta, htot1, htot2, htot3]
        · rw [hIcc4]; norm_num [delta, htot1, htot2, htot3]
        · rw [hIcc5]; norm_num [delta, htot1, htot2, htot3, htot5]
        · rw [hIcc6]; norm_num [delta, htot1, htot2, htot3, htot5, htot6]
      have hdiv_le : (1 / (k : ℝ)) * F_func 1 k ≤ 2 := by
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        calc (1 / (k : ℝ)) * F_func 1 k
          ≤ (1 / (k : ℝ)) * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left hF_le (by positivity)
          _ = 2 := by field_simp [hkpos.ne']
      exact hB_le.trans hdiv_le
    · push Not at hX7
      have hp36 := Stage3A.B_func_period36_bound (W := 1) zero_lt_one (by linarith : 1 ≤ X)
      dsimp only at hp36
      have hd1 : delta 1 = 1 := by unfold delta; simp
      have hct1 : Ct23 (Nat.gcd 1 6) = 15 / 6 := by unfold Ct23; norm_num [show Nat.gcd 1 6 = 1 by decide]
      have hpf1 : ((1 : ℕ).primeFactors.filter (fun q => 5 ≤ q)).card = 0 := by simp
      rw [hd1, hct1, hpf1] at hp36
      have hanti := Stage3C.one_add_log_div_anti (M := (7 : ℝ)) (X := X) (by norm_num) hX7
      have hlog7 : Real.log (7 : ℝ) ≤ 2 := by
        have := Stage3C.log_le_nat_of_pow (M := 7) (k := 2) (by decide) (by decide)
        simpa using this
      have hfrac : (1 + (1 / 3 : ℝ) * Real.log X) / X ≤ 5 / 21 := by
        calc (1 + (1 / 3 : ℝ) * Real.log X) / X
          ≤ (1 + (1 / 3 : ℝ) * Real.log 7) / 7 := hanti
          _ ≤ (1 + (1 / 3 : ℝ) * 2) / 7 := by linarith
          _ = 5 / 21 := by norm_num
      have hmul : (15 / 6 * (28 / 25 : ℝ) * ((2 ^ 0 : ℕ) : ℝ)) * (1 + (1 / 3 : ℝ) * Real.log X) / X ≤
          (15 / 6 * (28 / 25 : ℝ) * 1) * (5 / 21) := by
        have hrew : (15 / 6 * (28 / 25 : ℝ) * ((2 ^ 0 : ℕ) : ℝ)) * (1 + (1 / 3 : ℝ) * Real.log X) / X =
            (15 / 6 * (28 / 25 : ℝ) * 1) * ((1 + (1 / 3 : ℝ) * Real.log X) / X) := by
          simp only [pow_zero, Nat.cast_one]; ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hfrac (by norm_num)
      linarith

lemma rad_div_dvd_jOf {v L : ℕ} (hv : 0 < v) (hL : L ∣ rad v) : rad v / L ∣ jOf v L := by
  set K := rad v
  have hKpos : 0 < K := Stage1.rad_pos v
  have hKsq : Squarefree K := Stage1.rad_squarefree v
  have hKpf : K.primeFactors = v.primeFactors := Stage1.rad_primeFactors
  have hLpos : 0 < L := Nat.pos_of_dvd_of_pos hL hKpos
  have hKLsq : Squarefree (K / L) := hKsq.squarefree_of_dvd ⟨L, by rw [mul_comm, Nat.mul_div_cancel' hL]⟩
  have hKLpos : 0 < K / L := Nat.div_pos (Nat.le_of_dvd hKpos hL) hLpos
  rw [← Nat.factorization_le_iff_dvd hKLpos.ne' Stage3A.jOf_pos.ne']
  intro q
  rw [Stage3A.jOf_factorization hv]
  by_cases hq : q ∈ (K / L).primeFactors
  · have hqp := Nat.prime_of_mem_primeFactors hq
    have hqKL : q ∣ K / L := Nat.dvd_of_mem_primeFactors hq
    have hqK : q ∣ K := dvd_trans hqKL ⟨L, by rw [mul_comm, Nat.mul_div_cancel' hL]⟩
    have hqv : q ∈ v.primeFactors := hKpf ▸ Nat.mem_primeFactors.mpr ⟨hqp, hqK, hKpos.ne'⟩
    have hq_not_L : q ∉ L.primeFactors := fun hqL => by
      have hq2 : q * q ∣ K := by rw [← Nat.mul_div_cancel' hL]; exact mul_dvd_mul (Nat.dvd_of_mem_primeFactors hqL) hqKL
      exact hqp.not_isUnit (hKsq q hq2)
    rw [if_pos (Finset.mem_sdiff.mpr ⟨hqv, hq_not_L⟩)]
    have hkl_le1 : (K / L).factorization q ≤ 1 := by
      by_contra h2
      exact hqp.not_isUnit (hKLsq q (by simpa [pow_two] using (hqp.pow_dvd_iff_le_factorization hKLpos.ne').mpr (by omega : 2 ≤ _)))
    have hv1 : 1 ≤ v.factorization q := (hqp.dvd_iff_one_le_factorization hv.ne').mp (Nat.dvd_of_mem_primeFactors hqv)
    omega
  · have hz : (K / L).factorization q = 0 := by
      by_cases hqp : q.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd fun hd => hq (Nat.mem_primeFactors.mpr ⟨hqp, hd, hKLpos.ne'⟩)
      · exact Nat.factorization_eq_zero_of_not_prime _ hqp
    omega

theorem H3_proof : OMA.R_oeis_a379441_c2_R1.H3 := by
  intro p hp hp5 A B f high legal cover
  refine Stage1.double_sum_reduction hp A B f high legal cover ?_ ?_
  · intro h hh
    exact Stage2.source_lower_bound hp hp5 (high h hh) (legal h hh) Stage2.all_rows_ok
  · intro y _
    rcases Stage3A.recipient_decomp hp hp5 A f high y with hle | ⟨v, hv, hp_not_v, hK2, hdecomp⟩
    · exact hle
    · set K := rad v
      have hK_pf_pos : 1 ≤ K.primeFactors.card := by
        rw [Finset.one_le_card, Nat.nonempty_primeFactors]; exact hK2
      have hsum98 : (3 / ((p - 1 : ℕ) : ℝ)) *
          (∑ L ∈ K.divisors.erase K,
            (1 / (L.totient : ℝ)) * B_func (p * K) ((3 * (jOf v L : ℝ)) / ((p : ℝ) * (L : ℝ)))) +
          extraBound p K ≤ 98 / 100 := by
        by_cases hp_eq5 : p = 5
        · subst hp_eq5
          have hcop5 : Nat.Coprime 5 v := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hp_not_v
          by_cases hn : 10 ≤ K.primeFactors.card
          · have hKgt6 : 6 < K := by
              have h2pow : 2 ^ K.primeFactors.card ≤ K := by
                calc 2 ^ K.primeFactors.card = ∏ _q ∈ K.primeFactors, 2 := by simp
                  _ ≤ ∏ q ∈ K.primeFactors, q := Finset.prod_le_prod' fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le
                  _ = K := by dsimp [K]; rw [Stage1.rad_primeFactors]; rfl
              have : 2 ^ 10 ≤ 2 ^ K.primeFactors.card := Nat.pow_le_pow_right (by decide) hn
              omega
            have hex0 : extraBound 5 K = 0 := by
              unfold extraBound; simp [show K ≠ 2 by omega, show K ≠ 3 by omega, show K ≠ 6 by omega]
            rw [hex0, add_zero]
            exact Stage3B.recipient_large_n (P := 5) (E := 5) (Or.inl rfl) rfl hv hcop5 (by simpa using hn)
              B_func_le_two (fun W hW X hX => Stage3A.B_func_period36_bound hW hX)
              (fun _ _ h X => Stage3A.B_func_anti_W h X) (fun L hL => rad_div_dvd_jOf hv hL)
              (Stage1.rad_squarefree v) Stage1.rad_primeFactors
              (fun _ hn hsq => Stage2.rad_eq_self_of_squarefree hn hsq)
              (fun S hS => Stage2.totient_prod_primes hS)
              (fun a b hcop => Stage3A.delta_mul hcop)
          · exact Stage3C.recipient_small_n (P := 5) (E_nat := 5) (Or.inl rfl) rfl hv hcop5
              hK_pf_pos (by simp; dsimp [K] at hn; omega)
              (fun W hW X hX => Stage3A.B_func_period36_bound hW hX)
              (fun _ _ h X => Stage3A.B_func_anti_W h X)
              (fun S hS => Stage2.totient_prod_primes hS)
              Stage1.rad_squarefree (fun _ => Stage1.rad_primeFactors)
              (fun _ hn hsq => Stage2.rad_eq_self_of_squarefree hn hsq)
        · have hp7 : 7 ≤ p := by
            by_contra hlt; push Not at hlt
            interval_cases p
            · exact hp_eq5 rfl
            · exact absurd hp (by decide)
          have hex_eq : extraBound p K = extraBound 7 K := by
            unfold extraBound; simp [hp_eq5, show (7 : ℕ) ≠ 5 by decide]
          have hred_sum : (3 / ((p - 1 : ℕ) : ℝ)) *
              (∑ L ∈ K.divisors.erase K,
                (1 / (L.totient : ℝ)) * B_func (p * K) ((3 * (jOf v L : ℝ)) / ((p : ℝ) * (L : ℝ)))) ≤
              (3 / ((7 - 1 : ℕ) : ℝ)) *
              (∑ L ∈ K.divisors.erase K,
                (1 / (L.totient : ℝ)) * B_func (1 * K) ((3 * (jOf v L : ℝ)) / ((7 : ℝ) * (L : ℝ)))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun L hL => ?_
            have hLpos : 0 < L := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hL).2
            have h1 := Stage3A.p_ge_seven_reduction (K := K) (j := jOf v L) (L := L) hp7 hLpos Stage3A.jOf_pos
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (L.totient : ℝ))
            have hrewL : (3 / ((p - 1 : ℕ) : ℝ)) * ((1 / (L.totient : ℝ)) * B_func (p * K) ((3 * (jOf v L : ℝ)) / ((p : ℝ) * (L : ℝ)))) =
                (1 / (L.totient : ℝ)) * ((3 / ((p - 1 : ℕ) : ℝ)) * B_func (p * K) ((3 * (jOf v L : ℝ)) / ((p : ℝ) * (L : ℝ)))) := by ring
            have hrewR : (3 / ((7 - 1 : ℕ) : ℝ)) * ((1 / (L.totient : ℝ)) * B_func (1 * K) ((3 * (jOf v L : ℝ)) / ((7 : ℝ) * (L : ℝ)))) =
                (1 / (L.totient : ℝ)) * ((3 / 6 : ℝ) * B_func K ((3 * (jOf v L : ℝ)) / (7 * (L : ℝ)))) := by
              simp only [one_mul, show ((7 - 1 : ℕ) : ℝ) = 6 by norm_num]; ring
            rw [hrewL, hrewR]; exact h2
          have hbound7 : (3 / ((7 - 1 : ℕ) : ℝ)) *
              (∑ L ∈ K.divisors.erase K,
                (1 / (L.totient : ℝ)) * B_func (1 * K) ((3 * (jOf v L : ℝ)) / ((7 : ℝ) * (L : ℝ)))) +
              extraBound 7 K ≤ 98 / 100 := by
            by_cases hn : 9 ≤ K.primeFactors.card
            · have hKgt6 : 6 < K := by
                have h2pow : 2 ^ K.primeFactors.card ≤ K := by
                  calc 2 ^ K.primeFactors.card = ∏ _q ∈ K.primeFactors, 2 := by simp
                    _ ≤ ∏ q ∈ K.primeFactors, q := Finset.prod_le_prod' fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le
                    _ = K := by dsimp [K]; rw [Stage1.rad_primeFactors]; rfl
                have : 2 ^ 9 ≤ 2 ^ K.primeFactors.card := Nat.pow_le_pow_right (by decide) hn
                omega
              have hex0 : extraBound 7 K = 0 := by
                unfold extraBound; simp [show (7 : ℕ) ≠ 5 by decide, show K ≠ 2 by omega]
              rw [hex0, add_zero]
              exact Stage3B.recipient_large_n (P := 7) (E := 1) (Or.inr rfl) (by decide) hv (Nat.coprime_one_left v)
                (by simpa using hn) B_func_le_two
                (fun W hW X hX => Stage3A.B_func_period36_bound hW hX)
                (fun _ _ h X => Stage3A.B_func_anti_W h X) (fun L hL => rad_div_dvd_jOf hv hL)
                (Stage1.rad_squarefree v) Stage1.rad_primeFactors
                (fun _ hn hsq => Stage2.rad_eq_self_of_squarefree hn hsq)
                (fun S hS => Stage2.totient_prod_primes hS)
                (fun a b hcop => Stage3A.delta_mul hcop)
            · exact Stage3C.recipient_small_n (P := 7) (E_nat := 1) (Or.inr rfl) (by decide) hv (Nat.coprime_one_left v)
                hK_pf_pos (by simp; dsimp [K] at hn; omega)
                (fun W hW X hX => Stage3A.B_func_period36_bound hW hX)
                (fun _ _ h X => Stage3A.B_func_anti_W h X)
                (fun S hS => Stage2.totient_prod_primes hS)
                Stage1.rad_squarefree (fun _ => Stage1.rad_primeFactors)
                (fun _ hn hsq => Stage2.rad_eq_self_of_squarefree hn hsq)
          linarith
      linarith

end H3Proof

theorem OMA.solution : OMA.R_oeis_a379441_c2_R1.H3 := H3Proof.H3_proof
