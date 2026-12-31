import OMAReductions.R_mo_332336_R2

-- Reduction mo-332336.R2.H2.R1 of the residual binary Padé problem
-- Credit: @Cube-Oakley
-- Source: https://mathoverflow.net/questions/332336
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396166

namespace OMA.R_mo_332336_R2_H2_R1

open Finset Polynomial OMA.S_mo_332336

/-- A natural boundary excludes periodicity of the tail starting at its period.
Conversely, any eventually periodic word has such a tail by taking a multiple. -/
def H1 : Prop := ∀ c : ℕ → Bool, HasNaturalBoundary c →
    ∀ t : ℕ, 0 < t → ∃ i : ℕ, c (t+i) ≠ c (2*t+i)

/-- Open binary word problem. For each proposed schedule s of period violations,
some finite length N forces a contiguous block with a nonsingular Hankel matrix
and a recurrence with simple nonzero characteristic roots. Only the first N
letters and the first N entries of s matter to the test at N. -/
def H2 : Prop :=
  ∀ (B K : ℕ) (s : ℕ → ℕ), ∃ N : ℕ, ∀ c : ℕ → Bool,
    (∀ t : ℕ, 0 < t → 2*t+s t < N → c (t+s t) ≠ c (2*t+s t)) →
    (∀ p d : ℕ, p+2*d ≤ N → B < d → (∀ j < d, c (p+j) = c (p+j+d)) →
      ∃ t, 0 < t ∧ t ≤ B ∧ ∀ j < d, c (p+j) = c (p+j+t)) →
    ∃ p d : ℕ, K < d ∧ p+2*d ≤ N ∧
      let f := fun k => coefficient c (p+k)
      ∃ a q : Fin d → ℂ, Function.Injective a ∧ (∀ i, a i ≠ 0) ∧
        (∀ i, a i ^ d = ∑ j, q j * a i ^ j.val) ∧
        (∀ k < d, f (k+d) = ∑ j, q j * f (k+j.val)) ∧
        ∀ b : Fin d → ℂ, (∀ k < d, ∑ j, f (k+j.val) * b j = 0) → b = 0

section

/-- Finite Prony reconstruction. Nonsingularity of the Hankel matrix rules out
missing modes. Interpolate the missing mode's indicator to get a kernel vector. -/
lemma reconstruct {d : ℕ} (f : ℕ → ℂ) (a q : Fin d → ℂ) (hi : Function.Injective a)
    (hroot : ∀ i, a i ^ d = ∑ j, q j * a i ^ j.val)
    (hrec : ∀ k < d, f (k+d) = ∑ j, q j * f (k+j.val))
    (hker : ∀ b : Fin d → ℂ, (∀ k < d, ∑ j, f (k+j.val) * b j = 0) → b = 0) :
    ∃ w : Fin d → ℂ, (∀ i, w i ≠ 0) ∧ ∀ k < 2*d, f k = ∑ i, w i * a i ^ k := by
  have hu : IsUnit (Matrix.vandermonde a) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact (Matrix.det_vandermonde_ne_zero_iff.mpr hi).isUnit
  obtain ⟨w,hw⟩ := (Matrix.vecMul_surjective_iff_isUnit.mpr hu) (fun i => f i.val)
  have e (k : ℕ) (hk : k < 2*d) : f k = ∑ i, w i * a i ^ k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases h : k < d
      · exact (congrFun hw ⟨k,h⟩).symm
      let t := k-d
      have et : k = t+d := by unfold t; omega
      rw [et, hrec t (by omega)]
      calc
        _ = ∑ j, ∑ i, q j * (w i * a i ^ (t + j.val)) := by
          refine sum_congr rfl fun j _ => ?_
          rw [ih _ (by omega) (by omega), Finset.mul_sum]
        _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [pow_add, hroot, Finset.mul_sum, Finset.mul_sum]
          exact sum_congr rfl fun j _ => by rw [pow_add]; ring
  refine ⟨w, ?_, e⟩
  intro i hz
  obtain ⟨b,hb⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hu)
    (fun j => if j = i then 1 else 0)
  have lin (j : Fin d) : (∑ l, a j ^ l.val * b l) = if j = i then 1 else 0 :=
    congrFun hb j
  have ez : b = 0 := by
    apply hker
    intro k hk
    calc
      _ = ∑ l, ∑ j, w j * a j ^ (k+l.val) * b l := by
        refine sum_congr rfl fun l _ => ?_
        rw [e _ (by omega), Finset.sum_mul]
      _ = ∑ j, w j * a j ^ k * (∑ l, a j ^ l.val * b l) := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact sum_congr rfl fun l _ => by rw [pow_add]; ring
      _ = 0 := by
        apply sum_eq_zero
        intro j _
        rw [lin]
        split
        · next he => simp [he, hz]
        · rw [mul_zero]
  have ha := lin i
  simp [ez] at ha

/-- At a root of Q only one summand survives. This accounts for both simplicity
and the precise degree after reducing the fraction. -/
lemma roots {d : ℕ} (a w : Fin d → ℂ) (hi : Function.Injective a)
    (ha : ∀ i, a i ≠ 0) (hw : ∀ i, w i ≠ 0) (p : ℕ) (A : ℂ[X]) :
    let D := fun i => 1 - C (a i) * X
    let L := fun i => ∏ j ∈ univ.erase i, D j
    let Q := ∏ i, D i
    let P := Q * A + X^p * ∑ i, C (w i) * L i
    IsCoprime P Q ∧ ∀ z : ℂ, Q.eval z = 0 → Q.derivative.eval z ≠ 0 := by
  classical
  intro D L Q P
  have pole (z : ℂ) (hz : Q.eval z = 0) : P.eval z ≠ 0 ∧ Q.derivative.eval z ≠ 0 := by
    have hz' : ∏ i, (D i).eval z = 0 := by rw [← eval_prod]; exact hz
    obtain ⟨i,_,hi0⟩ := prod_eq_zero_iff.mp hz'
    have hi1 : 1 - a i * z = 0 := by simpa [D] using hi0
    have zn : z ≠ 0 := by rintro rfl; simp at hi1
    have li : (L i).eval z ≠ 0 := by
      rw [show L i = ∏ j ∈ univ.erase i, D j from rfl, eval_prod]
      apply prod_ne_zero_iff.mpr
      intro j hj he
      have hj1 : 1 - a j * z = 0 := by simpa [D] using he
      exact (mem_erase.mp hj).1 (hi (mul_right_cancel₀ zn
        ((sub_eq_zero.mp hj1).symm.trans (sub_eq_zero.mp hi1))))
    constructor
    · change (Q*A + X^p * ∑ j, C (w j) * L j).eval z ≠ 0
      rw [eval_add, eval_mul, hz, zero_mul, zero_add, eval_mul, eval_pow, eval_X,
        eval_finsetSum, sum_eq_single i]
      · rw [eval_mul, eval_C]
        exact mul_ne_zero (pow_ne_zero _ zn) (mul_ne_zero (hw i) li)
      · intro j _ hji
        have lj : (L j).eval z = 0 := by
          rw [show L j = ∏ k ∈ univ.erase j, D k from rfl, eval_prod]
          exact prod_eq_zero (mem_erase.mpr ⟨hji.symm, mem_univ _⟩) hi0
        rw [eval_mul, lj, mul_zero]
      · simp
    · have eq : Q = D i * L i := (mul_prod_erase univ D (mem_univ i)).symm
      rw [eq, derivative_mul, eval_add, eval_mul, eval_mul, hi0, zero_mul, add_zero]
      have de : (D i).derivative.eval z = -a i := by simp [D]
      rw [de]
      exact mul_ne_zero (neg_ne_zero.mpr (ha i)) li
  refine ⟨?_, fun z h => (pole z h).2⟩
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  change P.eval z ≠ 0 ∨ Q.eval z ≠ 0
  by_cases hz : Q.eval z = 0
  · exact Or.inl (pole z hz).1
  · exact Or.inr hz

lemma degrees {d : ℕ} (a w : Fin d → ℂ) (hd : 0 < d) (ha : ∀ i, a i ≠ 0)
    (p : ℕ) (c : ℕ → Bool) :
    let A := ∑ k ∈ range p, monomial k (coefficient c k)
    let D := fun i => 1 - C (a i) * X
    let L := fun i => ∏ j ∈ univ.erase i, D j
    let Q := ∏ i, D i
    let P := Q * A + X^p * ∑ i, C (w i) * L i
    Q.natDegree = d ∧ Q.coeff 0 = 1 ∧ P.natDegree ≤ p+d-1 := by
  classical
  intro A D L Q P
  have hD (i) : (D i).natDegree = 1 := by
    have e : (C (a i) * X).natDegree = 1 := by
      rw [natDegree_C_mul_of_isUnit (ha i).isUnit, natDegree_X]
    exact (natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_one, e]; decide)).trans e
  have hQ : Q.natDegree = d := by
    unfold Q
    rw [natDegree_prod _ _ (fun i _ h => by simpa [h] using hD i)]
    simp [hD]
  have hR : (∑ i, C (w i) * L i).natDegree ≤ d - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
    apply (natDegree_prod_le _ _).trans
    simp [hD]
  refine ⟨hQ, ?_, (natDegree_add_le _ _).trans (max_le ?_ ?_)⟩
  · rw [coeff_zero_eq_eval_zero, show Q = ∏ i, D i from rfl, eval_prod]
    simp [D]
  · by_cases hp : p = 0
    · simp [A, hp]
    have hA : A.natDegree ≤ p-1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans (by simp at hi; omega)
    apply natDegree_mul_le.trans
    omega
  · apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    omega

/-- Multiplying each truncated geometric series by its own linear factor leaves
only the constant and an error of order 2d. -/
lemma agreement {d : ℕ} (a w : Fin d → ℂ) (p : ℕ) (c : ℕ → Bool)
    (hc : ∀ j < 2*d, coefficient c (p+j) = ∑ i, w i * a i^j) :
    let A := ∑ k ∈ range p, monomial k (coefficient c k)
    let D := fun i => 1 - C (a i) * X
    let L := fun i => ∏ j ∈ univ.erase i, D j
    let Q := ∏ i, D i
    let P := Q * A + X^p * ∑ i, C (w i) * L i
    ∀ k < p+2*d, P.coeff k = ∑ j ∈ range (k+1), Q.coeff j * coefficient c (k-j) := by
  classical
  intro A D L Q P
  let B := fun i => ∑ j ∈ range (2*d), (C (a i) * X)^j
  let F := A + X^p * ∑ i, C (w i) * B i
  have bf (i) (k : ℕ) (hk : k < 2*d) : (B i).coeff k = a i ^ k := by
    simp [B, finsetSum_coeff, mul_pow, ← map_pow, hk]
  have ff (k : ℕ) (hk : k < p + 2*d) : F.coeff k = coefficient c k := by
    unfold F
    rw [coeff_add, coeff_X_pow_mul']
    by_cases h : p ≤ k
    · rw [if_pos h]
      have hf : A.coeff k = 0 := by
        simp [A, finsetSum_coeff, coeff_monomial, not_lt.mpr h]
      rw [hf, zero_add, finsetSum_coeff]
      convert (hc (k-p) (by omega)).symm using 1
      · apply sum_congr rfl
        intro i _
        rw [coeff_C_mul, bf i _ (by omega)]
      · rw [Nat.add_sub_of_le h]
    · simp [A, finsetSum_coeff, coeff_monomial, h, lt_of_not_ge h]
  have div : X^(p+2*d) ∣ Q * F - P := by
    have eq : Q * F - P =
        X^p * ∑ i, (Q * (C (w i) * B i) - C (w i) * L i) := by
      rw [sum_sub_distrib, ← Finset.mul_sum]
      unfold F P
      ring
    rw [eq, pow_add]
    refine mul_dvd_mul_left _ (Finset.dvd_sum fun i _ => ?_)
    have qi : Q = D i * L i := (mul_prod_erase univ D (mem_univ i)).symm
    have di : D i * B i = 1 - (C (a i) * X)^(2*d) := mul_neg_geom_sum _ _
    refine ⟨-(C (w i) * L i * C (a i)^(2*d)), ?_⟩
    calc
      _ = C (w i) * L i * (D i * B i - 1) := by rw [qi]; ring
      _ = _ := by rw [di, mul_pow]; ring
  intro k hk
  have he := X_pow_dvd_iff.mp div k hk
  rw [coeff_sub, sub_eq_zero, OMA.R_mo_332336_R2.coeff_product_at] at he
  rw [← he]
  refine sum_congr rfl fun j _ => ?_
  rw [ff _ (by omega)]

/-- A full set of d exponentials on just 2d consecutive coefficients suffices.
No assumption on the coefficients outside the window is needed. -/
lemma block_modes (p d : ℕ) (c : ℕ → Bool) (a w : Fin d → ℂ)
    (hd : 0 < d) (hi : Function.Injective a) (ha : ∀ i, a i ≠ 0)
    (hw : ∀ i, w i ≠ 0) (hc : ∀ j < 2*d, coefficient c (p+j) = ∑ i, w i * a i^j) :
    ∃ P Q : ℂ[X], IsPadePair c (p+d-1) d P Q ∧ Q.natDegree = d ∧
      ∀ z : ℂ, Q.eval z = 0 → Q.derivative.eval z ≠ 0 := by
  let A := ∑ k ∈ range p, monomial k (coefficient c k)
  let D := fun i => 1 - C (a i) * X
  let L := fun i => ∏ j ∈ univ.erase i, D j
  let Q := ∏ i, D i
  let P := Q * A + X^p * ∑ i, C (w i) * L i
  obtain ⟨hQ,h0,hP⟩ := degrees a w hd ha p c
  obtain ⟨cop,simple⟩ := roots a w hi ha hw p A
  refine ⟨P,Q,⟨hP,hQ.le,h0,cop,?_⟩,hQ,simple⟩
  intro k hk
  exact agreement a w p c hc k (by omega)

end

theorem main : H1 → H2 → OMA.R_mo_332336_R2.H2 := by
  intro h1 h2 c hnb hp _f _ K
  obtain ⟨B,hs⟩ := hp
  choose! s hv using h1 c hnb
  obtain ⟨N,hN⟩ := h2 B K s
  obtain ⟨p,d,hk,_,a,q,hi,ha,hr,hf,hk'⟩ :=
    hN c (fun t ht _ => hv t ht) (fun p d _ => hs p d)
  obtain ⟨w,hw,he⟩ := reconstruct (fun k => coefficient c (p+k)) a q hi hr hf hk'
  obtain ⟨P,Q,hpair,hdeg,hpole⟩ := block_modes p d c a w (by omega) hi ha hw he
  exact ⟨p+d-1,d,P,Q,by omega,by omega,hpair,fun z _ hz => hpole z hz⟩

end OMA.R_mo_332336_R2_H2_R1
