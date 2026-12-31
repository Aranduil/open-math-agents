import OMAReductions.R_arxiv_2611_24563_R1

-- Reduction arxiv-2611.24563.R1.H2.R3 of step arxiv-2611.24563.R1.H2
-- Credit: @soyo-seoul
-- Background: Dong and Zhao, arXiv:2611.24563v2. The common triangle
-- and its proof are from our lowering reduction #404016.
-- A telescoping quadratic-form identity in central gamma coordinates.

namespace OMA.R_arxiv_2611_24563_R1_H2_R3

open Polynomial
open OMA.S_arxiv_2611_24563 (chernAtOne schurCoefficient)
open OMA.R_arxiv_2611_24563_R1 (schurCoefficient_zero_zero
  schurCoefficient_succ_zero_zero schurCoefficient_succ_zero_succ)

/-- Support of central gamma coordinates. In the first derivative
position p=0 the constant term may vanish, so start the tail test at 1. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    let m := k / 2
    let L := fun i : ℕ => (i : ℚ) * (k + 1 - (i : ℚ))
    let c := fun j : ℕ => (((k+1).choose j : ℚ) * (k + 1 - 2 * (j : ℚ))) / (k+1)
    let W := fun j p : ℕ => ∏ i ∈ Finset.range p, if i < m then max 0 ((L j - L i) / (L m - L i)) else 0
    ∀ U : ℕ → Polynomial ℚ,
    (∀ p, m < p → U p = 0) →
    (∀ j : ℕ, j ≤ m → ∀ d : ℕ, (schurCoefficient k j d : ℚ) =
      (∏ i ∈ Finset.range k, ((d : ℚ)+1-i)) *
        (C (c j) * ∑ p ∈ Finset.range (m+1), C (W j p) * U p).eval ((d : ℚ)+1-k)) →
    ∀ r : ℕ, r + 2 ≤ k →
      let A := fun p : ℕ => (U p).coeff r
      let B := fun p : ℕ => ((r : ℚ)+1) * (U p).coeff (r+1)
      0 < A 1 ∧ (∀ p, 0 ≤ A p) ∧
      (∀ p, 0 < p → A p = 0 → ∀ i, p ≤ i → A i = 0 ∧ B i = 0)

/-- A local quadratic test on three consecutive gamma coordinates.
The correction at p=0 comes from the first square in the telescoping identity. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    let m := k / 2
    let L := fun i : ℕ => (i : ℚ) * (k + 1 - (i : ℚ))
    let c := fun j : ℕ => (((k+1).choose j : ℚ) * (k + 1 - 2 * (j : ℚ))) / (k+1)
    let W := fun j p : ℕ => ∏ i ∈ Finset.range p, if i < m then max 0 ((L j - L i) / (L m - L i)) else 0
    ∀ U : ℕ → Polynomial ℚ,
    (∀ p, m < p → U p = 0) →
    (∀ j : ℕ, j ≤ m → ∀ d : ℕ, (schurCoefficient k j d : ℚ) =
      (∏ i ∈ Finset.range k, ((d : ℚ)+1-i)) *
        (C (c j) * ∑ p ∈ Finset.range (m+1), C (W j p) * U p).eval ((d : ℚ)+1-k)) →
    ∀ r : ℕ, r + 2 ≤ k →
      let A := fun p : ℕ => (U p).coeff r
      let B := fun p : ℕ => ((r : ℚ)+1) * (U p).coeff (r+1)
      let E := fun p : ℕ => ((r : ℚ)+1) * ((r : ℚ)+2) * (U p).coeff (r+2)
      ∀ p : ℕ, p ≤ m → ∀ x z : ℚ, A p*x + B p = A (p+1)*z →
        A p*x^2 + 2*B p*x + E p - 2*z*(A (p+1)*x + B (p+1)) +
          (A (p+2) - if p = 0 then A (p+1) else 0)*z^2 ≤ 0

lemma flow (m : ℕ) (A B E : ℕ → ℚ)
    (ha : ∀ p, 0 ≤ A p) (hpos : 0 < A 1) (hm : 1 ≤ m)
    (ht : ∀ p, 0 < p → A p = 0 → ∀ i, p ≤ i → A i = 0 ∧ B i = 0)
    (hq : ∀ p : ℕ, p ≤ m → ∀ x z : ℚ, A p*x + B p = A (p+1)*z →
        A p*x^2 + 2*B p*x + E p - 2*z*(A (p+1)*x + B (p+1)) +
          (A (p+2) - if p = 0 then A (p+1) else 0)*z^2 ≤ 0) :
    (∑ i ∈ Finset.range (m+1), A i) * (∑ i ∈ Finset.range (m+1), E i) ≤
      (∑ i ∈ Finset.range (m+1), B i)^2 := by
  let S := Finset.range (m+1)
  let a := ∑ i ∈ S, A i
  let b := ∑ i ∈ S, B i
  have h : 0 < a := Finset.sum_pos' (fun i _ => ha i)
    ⟨1, Finset.mem_range.mpr (by omega), hpos⟩
  let x := -b/a
  let T := fun p => ∑ i ∈ Finset.Ico p (m+1), (A i*x + B i)
  let u := fun p => -T p / A p
  have t0 : T 0 = 0 := by
    simp only [T, Nat.Ico_zero_eq_range, Finset.sum_add_distrib, ← Finset.sum_mul]
    change a * (-b/a) + b = 0
    field_simp
    ring
  have u0 : u 0 = 0 := by simp [u,t0]
  have ue : u (m+1) = 0 := by simp [u,T]
  have ht' (p : ℕ) : A p * u p = - T p := by
    by_cases hp : A p = 0
    · have hh : T p = 0 := by
        by_cases he : p = 0
        · rwa [he]
        apply Finset.sum_eq_zero
        intro i hi
        obtain ⟨ha',hb'⟩ := ht p (by omega) hp i (Finset.mem_Ico.mp hi).1
        simp [ha',hb']
      simp [hp,hh]
    · exact mul_div_cancel₀ _ hp
  let L := fun p => 2*u p*(A p*x+B p) + u p^2*(A p - A (p+1))
  have point (p : ℕ) (hp : p ∈ S) :
      A p*x^2 + 2*B p*x + E p ≤ L (p+1) - L p := by
    have hpm := Finset.mem_range.mp hp
    have step : T p = A p*x + B p + T (p+1) := by
      exact Finset.sum_eq_sum_Ico_succ_bot hpm _
    have plane : A p*(x+u p)+B p = A (p+1)*u (p+1) := by
      rw [mul_add, ht', ht',step]
      ring
    have e := hq p (by omega) _ _ plane
    have loss : 0 ≤ A (p+1)*(u (p+1)-u p)^2 -
        (if p = 0 then A (p+1) else 0)*u (p+1)^2 := by
      split
      · subst p; simp [u0]
      · simpa using mul_nonneg (ha (p+1)) (sq_nonneg (u (p+1)-u p))
    dsimp only [L]
    linarith only [e,loss]
  have full := Finset.sum_le_sum point
  rw [Finset.sum_range_sub L, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum] at full
  have le : a*x^2 + 2*b*x + (∑ i ∈ S, E i) ≤ 0 := by
    simpa [L,u0,ue] using full
  change a * (∑ i ∈ S, E i) ≤ b^2
  dsimp only [x] at le
  field_simp at le
  linarith only [le]

lemma local_scaling (a b c d e f w u v : ℚ)
    (ha : 0 ≤ f) (hd : 0 ≤ d) (hw : 0 < w) (hu : 0 ≤ u)
    (h1 : u ≤ 1) (hv : v ≤ u) (i : ℕ)
    (ht : ∀ x z : ℚ, a*x+b = d*z →
      a*x^2+2*b*x+c-2*z*(d*x+e)+(f - if i = 0 then d else 0)*z^2 ≤ 0)
    (x z : ℚ) (he : w*a*x + w*b = w*u*d*z) :
    w*a*x^2 + 2*(w*b)*x + w*c - 2*z*(w*u*d*x + w*u*e) +
      (w*u*v*f - if i = 0 then w*u*d else 0)*z^2 ≤ 0 := by
  have eq : a*x+b = d*(u*z) := by
    apply mul_left_cancel₀ hw.ne'
    linear_combination he
  have h := mul_nonpos_of_nonneg_of_nonpos hw.le (ht x (u*z) eq)
  have s := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hw.le hu)
    (sub_nonneg.mpr hv)) ha) (sq_nonneg z)
  have t := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hw.le hu)
    (sub_nonneg.mpr h1)) hd) (sq_nonneg z)
  split_ifs at * <;> linarith only [h,s,t]


/-- Invert a lower triangular array without a formula for its inverse. -/
lemma coordinates (m : ℕ) (T : ℕ → ℕ → ℚ) (P : ℕ → Polynomial ℚ)
    (ht : ∀ j ≤ m, ∀ i, j < i → T j i = 0)
    (hn : ∀ j ≤ m, T j j ≠ 0) :
    ∃ U : ℕ → Polynomial ℚ, ∀ j ≤ m,
      P j = ∑ i ∈ Finset.range (m+1), C (T j i) * U i := by
  induction m with
  | zero =>
    refine ⟨fun _ => C ((T 0 0)⁻¹) * P 0, ?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    simp [← mul_assoc, ← map_mul, hn 0 le_rfl]
  | succ m ih =>
    obtain ⟨V,hv⟩ := ih (fun j hj => ht j (by omega)) (fun j hj => hn j (by omega))
    let a := P (m+1) - ∑ i ∈ Finset.range (m+1), C (T (m+1) i) * V i
    let U := fun i => if i = m+1 then C ((T (m+1) (m+1))⁻¹) * a else V i
    refine ⟨U,?_⟩
    intro j hj
    have e : (∑ i ∈ Finset.range (m+1), C (T j i) * U i) =
        ∑ i ∈ Finset.range (m+1), C (T j i) * V i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [U, (Finset.mem_range.mp hi).ne]
    rw [Finset.sum_range_succ,e]
    rcases lt_or_eq_of_le hj with h|rfl
    · rw [ht j hj _ h, map_zero, zero_mul, add_zero, ← hv j (by omega)]
    · rw [show U (m+1) = _ from if_pos rfl, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ (hn _ le_rfl),map_one,one_mul]
      unfold a
      ring

lemma scale_properties (k : ℕ) :
    let m := k / 2
    let L := fun i : ℕ => (i : ℚ) * (k + 1 - (i : ℚ))
    let c := fun j : ℕ => (((k+1).choose j : ℚ) * (k + 1 - 2 * (j : ℚ))) / (k+1)
    let u := fun j i : ℕ => if i < m then max 0 ((L j - L i) / (L m - L i)) else 0
    (∀ j ≤ m, 0 < c j) ∧ (∀ j ≤ m, ∀ i < j, 0 < u j i) ∧
    (∀ j ≤ m, ∀ i, u j i ≤ 1) ∧ (∀ j ≤ m, ∀ i b, i ≤ b → u j b ≤ u j i) := by
  intro m L c u
  have inc (i b : ℕ) (hi : i < b) (hb : b ≤ m) : L i < L b := by
    have h : 0 < (k:ℚ)+1-b-i := by
      have : (b : ℚ)+i < (k : ℚ)+1 := by exact_mod_cast (show b+i < k+1 by omega)
      linarith
    have e : (i : ℚ) < b := by exact_mod_cast hi
    dsimp [L]
    nlinarith only [mul_pos (sub_pos.mpr e) h]
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    have h : 0 < ((k+1).choose j : ℚ) := by
      exact_mod_cast Nat.choose_pos (show j ≤ k+1 by omega)
    have e : 0 < (k:ℚ)+1-2*j := by
      exact sub_pos.mpr (by exact_mod_cast (show 2*j < k+1 by omega))
    dsimp [c]
    positivity
  · intro j hj i hi
    unfold u
    rw [if_pos (show i < m by omega)]
    exact lt_of_lt_of_le (div_pos (sub_pos.mpr (inc i j hi hj))
      (sub_pos.mpr (inc i m (by omega) le_rfl))) (le_max_right _ _)
  · intro j hj i
    unfold u
    split
    next hi =>
      apply max_le zero_le_one
      apply (div_le_iff₀ (sub_pos.mpr (inc i m hi le_rfl))).mpr
      have e : L j ≤ L m := hj.eq_or_lt.elim (fun h => by rw [h]) (fun h => (inc j m h le_rfl).le)
      linarith only [e]
    next => exact zero_le_one
  · intro j hj i b hib
    unfold u
    by_cases hb : b < m
    case neg => rw [if_neg hb]; split <;> simp
    rw [if_pos hb, if_pos (show i < m by omega)]
    apply max_le_max le_rfl
    apply (div_le_div_iff₀ (sub_pos.mpr (inc b m hb le_rfl))
      (sub_pos.mpr (inc i m (by omega) le_rfl))).mpr
    have e : L j ≤ L m := hj.eq_or_lt.elim (fun h => by rw [h]) (fun h => (inc j m h le_rfl).le)
    have f : L i ≤ L b := hib.eq_or_lt.elim (fun h => by rw [h]) (fun h => (inc i b h hb.le).le)
    nlinarith only [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr f)]
/- The operator on the zero column is diagonal on rising factorials. -/
lemma solve_zero (n m : ℕ) (B : Polynomial ℚ) (hb : B.natDegree ≤ m) :
    ∃ A : Polynomial ℚ, A.natDegree ≤ m ∧
      (X + C ((n : ℚ)+2)) * taylor 1 A - (X+1) * A = B := by
  induction m generalizing B with
  | zero =>
    rw [eq_C_of_natDegree_le_zero hb]
    refine ⟨C (B.coeff 0 / (n+1 : ℚ)), by simp, ?_⟩
    rw [taylor_C, ← sub_mul, show (X + C ((n : ℚ)+2) - (X+1)) = C ((n : ℚ)+1) by
      simp only [map_add, map_one, map_ofNat]; ring, ← map_mul, mul_div_cancel₀ _ (by positivity)]
  | succ m ih =>
    let L : ℕ → Polynomial ℚ := fun i => X + C ((n : ℚ)+2+i)
    let V := ∏ i ∈ Finset.range (m+1), L i
    have hm : V.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_add_C _)
    have hv : V.natDegree = m+1 := by
      rw [show V = _ from rfl, natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
      simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hc : V.coeff (m+1) = 1 := by rw [← hv, coeff_natDegree, hm.leadingCoeff]
    have he : (X + C ((n : ℚ)+2)) * taylor 1 V - (X+1) * V = C ((n : ℚ)+m+2)*V := by
      have ht : (X + C ((n : ℚ)+2)) * taylor 1 V =
          ∏ i ∈ Finset.range (m+2), L i := by
        rw [Finset.prod_range_succ', taylor_apply]
        unfold V
        rw [prod_comp]
        rw [mul_comm]
        congr 1
        · apply Finset.prod_congr rfl
          intro i _
          simp only [L, add_comp, X_comp, C_comp, Nat.cast_succ, map_add, map_one]
          ring
        · simp [L]
      rw [ht, Finset.prod_range_succ]
      change V * L (m+1) - _ = _
      simp only [L, Nat.cast_succ, map_add, map_one, map_ofNat]
      ring
    let b := B.coeff (m+1)
    have hr : (B - C b * V).natDegree ≤ m := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [coeff_sub, coeff_C_mul]
      by_cases e : i=m+1
      · subst i; simp [hc,b]
      · rw [coeff_eq_zero_of_natDegree_lt (show B.natDegree < i by omega),
          coeff_eq_zero_of_natDegree_lt (show V.natDegree < i by omega)]
        ring
    obtain ⟨U,hu,hU⟩ := ih _ hr
    let c := b / ((n : ℚ)+m+2)
    refine ⟨U + C c * V, natDegree_add_le _ _ |>.trans (max_le (by omega)
      ((natDegree_C_mul_le _ _).trans hv.le)), ?_⟩
    have hcv : C c * C ((n : ℚ)+m+2) = C b := by
      rw [← map_mul, div_mul_cancel₀ _ (by positivity)]
    have htv : taylor 1 (C c * V) = C c * taylor 1 V := by
      rw [taylor_apply,taylor_apply,mul_comp,C_comp]
    rw [map_add (taylor (1:ℚ)), htv]
    linear_combination hU + C c * he + V * hcv

lemma base_column :
    ∃ A : ℕ → Polynomial ℚ, A 0 = 1 ∧ (∀ k, (A k).natDegree ≤ k) ∧
      ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (A (n+1)) =
      (X + 1) * A (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (A n) := by
  have step (n : ℕ) (P : {P : Polynomial ℚ // P.natDegree ≤ n}) :
      ∃ Q : {Q : Polynomial ℚ // Q.natDegree ≤ n+1},
        (X + C ((n : ℚ)+2))* taylor 1 Q.val =
          (X+1)*Q.val + (X + C ((n : ℚ)+1))* taylor 1 P.val := by
    obtain ⟨Q,hQ,h⟩ := solve_zero n (n+1) ((X+C ((n : ℚ)+1))*taylor 1 P.val) (by
      apply (natDegree_mul_le).trans
      rw [natDegree_X_add_C,natDegree_taylor,add_comm]
      exact Nat.add_le_add_right P.property 1)
    exact ⟨⟨Q,hQ⟩, by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)⟩
  choose next hn using step
  let A : (n : ℕ) → {P : Polynomial ℚ // P.natDegree ≤ n} :=
    Nat.rec (motive := fun n => {P : Polynomial ℚ // P.natDegree ≤ n}) ⟨1,by simp⟩ next
  exact ⟨fun n => (A n).val,rfl,fun n => (A n).property,fun n => hn n (A n)⟩


lemma base_eval (A : ℕ → Polynomial ℚ) (h0 : A 0 = 1)
    (ha : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (A (n+1)) =
      (X + 1) * A (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (A n)) (n d : ℕ) :
    (schurCoefficient n 0 d : ℚ) =
      (∏ i ∈ Finset.range n, ((d : ℚ)+1-i)) * (A n).eval ((d : ℚ)+1-n) := by
  induction n generalizing d with
  | zero => simp [h0, schurCoefficient_zero_zero]
  | succ n ih =>
    induction d with
    | zero =>
      rw [schurCoefficient_succ_zero_zero,Int.cast_zero]
      cases n with
      | zero =>
        have b := congrArg (eval (-1 : ℚ)) (ha 0)
        norm_num [taylor_apply, eval_comp] at b
        simpa using b.symm
      | succ n =>
        have hz : (∏ i ∈ Finset.range (n+1+1), ((0:ℚ)+1-i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr (show 1 < n+1+1 by omega)) (by norm_num)
        rw [Nat.cast_zero,hz,zero_mul]
    | succ d hd =>
      rw [schurCoefficient_succ_zero_succ, Int.cast_add, Int.cast_mul, hd, ih,
        Finset.prod_range_succ, Finset.prod_range_succ']
      have he := congrArg (eval ((d : ℚ)-n)) (ha n)
      simp only [eval_mul, eval_add, eval_X, eval_C, eval_one, taylor_apply, eval_comp] at he
      push_cast
      simp only [show ∀ i : ℕ, (d:ℚ)+1+1-(i+1:ℚ) = d+1-i by intro i; ring,
        show (d:ℚ)+1-((n:ℚ)+1) = d-n by ring, sub_zero]
      rw [show (d:ℚ)+1-n = d-n+1 by ring]
      linear_combination -(∏ i ∈ Finset.range n, ((d : ℚ)+1-i)) * he

/- Removing one factor by differentiating in the common translation direction. -/
lemma elementary_insert {α : Type*} [DecidableEq α] (S : Finset α) (i : α)
    (hi : i ∉ S) (f : α → Polynomial ℤ) (n : ℕ) :
    (∑ I ∈ (insert i S).powersetCard (n+1), ∏ j ∈ I, f j) =
      (∑ I ∈ S.powersetCard (n+1), ∏ j ∈ I, f j) +
        f i * ∑ I ∈ S.powersetCard n, ∏ j ∈ I, f j := by
  have hn : ∀ I ∈ S.powersetCard n, i ∉ I :=
    fun _ h hx => hi ((Finset.mem_powersetCard.mp h).1 hx)
  have hd : Disjoint (S.powersetCard (n+1)) ((S.powersetCard n).image (insert i)) := by
    apply Finset.disjoint_left.mpr
    intro I h h'
    obtain ⟨J,_,rfl⟩ := Finset.mem_image.mp h'
    exact hi ((Finset.mem_powersetCard.mp h).1 (Finset.mem_insert_self _ _))
  have hinj : Set.InjOn (insert i) (↑(S.powersetCard n) : Set (Finset α)) := by
    intro I hI J hJ e
    have h := congrArg (fun s : Finset α => s.erase i) e
    simpa [hn I hI,hn J hJ] using h
  rw [Finset.powersetCard_succ_insert hi, Finset.sum_union hd, Finset.sum_image hinj, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl (fun I h => Finset.prod_insert (hn I h)))

lemma lower_aux {α : Type*} [DecidableEq α] (f : α → Polynomial ℤ) (D : Polynomial ℤ)
    (hf : ∀ i, f i + (1-X)*derivative (f i) = D) (S : Finset α) (n : ℕ) :
    let E := fun (s : Finset α) (k : ℕ) => ∑ I ∈ s.powersetCard k, ∏ j ∈ I, f j
    ((n : Polynomial ℤ)+1)*E S (n+1) + (1-X)*derivative (E S (n+1)) =
      ((S.card : Polynomial ℤ)-(n:Polynomial ℤ))*D*E S n := by
  let E := fun (s : Finset α) (k : ℕ) => ∑ I ∈ s.powersetCard k, ∏ j ∈ I, f j
  have ins (s : Finset α) (i : α) (h : i ∉ s) (k : ℕ) :
      E (insert i s) (k+1) = E s (k+1) + f i * E s k := elementary_insert s i h f k
  have e0 (s : Finset α) : E s 0 = 1 := by simp [E]
  change ((n : Polynomial ℤ)+1)*E S (n+1) + (1-X)*derivative (E S (n+1)) =
      ((S.card : Polynomial ℤ)-(n:Polynomial ℤ))*D*E S n
  induction S using Finset.induction_on generalizing n with
  | empty =>
    have h (k : ℕ) : E ∅ (k+1) = 0 := by
      unfold E
      rw [Finset.powersetCard_eq_empty.mpr (by simp),Finset.sum_empty]
    cases n <;> simp [h]
  | @insert i s h ih =>
    rw [ins s i h, Finset.card_insert_of_notMem h, Nat.cast_add, Nat.cast_one,
      map_add,derivative_mul]
    cases n with
    | zero =>
      rw [e0,e0,derivative_one]
      have hi := ih 0
      rw [e0] at hi
      linear_combination hi + hf i
    | succ n =>
      rw [ins s i h n]
      have h1 := ih (n+1)
      have h2 := ih n
      push_cast at h1 ⊢
      linear_combination h1 + f i * h2 + E s (n+1) * hf i

lemma lower_chern (n d : ℕ) :
    ((n : Polynomial ℤ)+1) * chernAtOne (n+1) d +
      (1-X)*derivative (chernAtOne (n+1) d) =
    C (((d:ℤ)+1-n)*d)*chernAtOne n d := by
  let f := fun i : Fin (d+1) => C (i.val : ℤ) + C ((d-i.val : ℕ) : ℤ)*X
  have hf (i : Fin (d+1)) : f i + (1-X)*derivative (f i) = C (d : ℤ) := by
    have hi : i.val ≤ d := Nat.le_of_lt_succ i.isLt
    simp only [f,map_add,derivative_C,derivative_mul,derivative_X,Nat.cast_sub hi,map_sub]
    ring
  have h := lower_aux f (C (d:ℤ)) hf Finset.univ n
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at h
  simp only [map_mul,map_sub,map_add,map_one,map_natCast]
  simpa only [f,chernAtOne,map_natCast] using h

lemma schur_lower (n j d : ℕ) :
    ((n:ℤ)+2-j)*schurCoefficient (n+1) j d + ((j:ℤ)+1)*schurCoefficient (n+1) (j+1) d =
      ((d:ℤ)+1-n)*d*schurCoefficient n j d := by
  have aux (k i : ℕ) : schurCoefficient k i d = ((1-X)*chernAtOne k d).coeff i := by
    cases i <;> simp [schurCoefficient,sub_mul]
  rw [aux,aux,aux]
  have h := lower_chern n d
  have he : ((n:Polynomial ℤ)+2)*((1-X)*chernAtOne (n+1) d) +
      (1-X)*derivative ((1-X)*chernAtOne (n+1) d) =
      C (((d:ℤ)+1-n)*d)*((1-X)*chernAtOne n d) := by
    rw [derivative_mul, map_sub, derivative_one, derivative_X]
    linear_combination (1-X)*h
  have eq := congrArg (fun P : Polynomial ℤ => P.coeff j) he
  have hdiff (P : Polynomial ℤ) (i : ℕ) : ((1-X)*derivative P).coeff i =
      P.coeff (i+1) * ((i:ℤ)+1) - P.coeff i * (i:ℤ) := by
    cases i <;> simp [sub_mul,coeff_derivative]
  simp only [coeff_add, hdiff,
    show ((n:Polynomial ℤ)+2) = C ((n:ℤ)+2) by simp, coeff_C_mul] at eq
  linarith


lemma triangle :
    ∃ P : ℕ → ℕ → Polynomial ℚ, P 0 0 = 1 ∧
    (∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
      (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n)) ∧
    (∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
      C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
        (X + C (n : ℚ)) * taylor 1 (P j n)) ∧
    (∀ j k : ℕ, 2*j ≤ k → (P j k).natDegree ≤ k) ∧
    (∀ j k : ℕ, 2*j ≤ k → ∀ d : ℕ, (schurCoefficient k j d : ℚ) =
      (∏ i ∈ Finset.range k, ((d : ℚ)+1-i)) * (P j k).eval ((d : ℚ)+1-k)) := by
  obtain ⟨A,h0,deg,ha⟩ := base_column
  let step := fun (j : ℕ) (B : ℕ → Polynomial ℚ) (k : ℕ) =>
    C (((j : ℚ)+1)⁻¹) * ((X + C ((k-1 : ℕ) : ℚ)) * taylor 1 (B (k-1)) -
      C ((k:ℚ)+1-j) * B k)
  let P : ℕ → ℕ → Polynomial ℚ := Nat.rec (motive := fun _ => ℕ → Polynomial ℚ) A step
  have eq (n j : ℕ) (_h : 2 * (j+1) ≤ n+1) :
      C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
        (X + C (n : ℚ)) * taylor 1 (P j n) := by
    change _ + _ * step j (P j) (n+1) = _
    simp only [step, Nat.add_sub_cancel]
    rw [← mul_assoc (C ((j:ℚ)+1)), ← map_mul, mul_inv_cancel₀ (by positivity),
      map_one, one_mul, Nat.cast_add, Nat.cast_one, show (n:ℚ)+1+1=n+2 by ring]
    ring
  refine ⟨P,h0,ha,eq,?_,?_⟩
  · intro j
    induction j with
    | zero => exact fun k _ => deg k
    | succ j ih =>
      intro k hk
      change (step j (P j) k).natDegree ≤ k
      apply (natDegree_C_mul_le _ _).trans
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · apply natDegree_mul_le.trans
        rw [natDegree_X_add_C,natDegree_taylor]
        have := ih (k-1) (by omega)
        omega
      · exact (natDegree_C_mul_le _ _).trans (ih k (by omega))
  · intro j
    induction j with
    | zero => exact fun k _ d => base_eval A h0 ha k d
    | succ j ih =>
      intro k hk d
      cases k with
      | zero => omega
      | succ n =>
        have h := congrArg (eval ((d:ℚ)+1-((n+1:ℕ):ℚ))) (eq n j hk)
        simp only [eval_add,eval_mul,eval_C,eval_X,taylor_apply,eval_comp] at h
        rw [show (d:ℚ)+1-((n+1:ℕ):ℚ)+1 = d+1-n by push_cast; ring,
          show (d:ℚ)+1-((n+1:ℕ):ℚ)+n = d by push_cast; ring] at h
        have e : ((n:ℚ)+2-j)*(schurCoefficient (n+1) j d:ℚ) +
            ((j:ℚ)+1)*(schurCoefficient (n+1) (j+1) d:ℚ) =
            ((d:ℚ)+1-n)*d*(schurCoefficient n j d:ℚ) := by
          exact_mod_cast schur_lower n j d
        rw [ih (n+1) (by omega) d, ih n (by omega) d] at e
        apply mul_left_cancel₀ (show (j:ℚ)+1 ≠ 0 by positivity)
        rw [Finset.prod_range_succ] at e ⊢
        linear_combination e - ((∏ i ∈ Finset.range n, ((d:ℚ)+1-i))*((d:ℚ)+1-n))*h

lemma same_row {k j : ℕ} {F G : Polynomial ℚ}
    (f : ∀ d : ℕ, (schurCoefficient k j d : ℚ) =
      (∏ i ∈ Finset.range k, ((d : ℚ)+1-i)) * F.eval ((d : ℚ)+1-k))
    (g : ∀ d : ℕ, (schurCoefficient k j d : ℚ) =
      (∏ i ∈ Finset.range k, ((d : ℚ)+1-i)) * G.eval ((d : ℚ)+1-k)) :
    F = G := by
  apply Polynomial.eq_of_infinite_eval_eq
  let φ : ℕ → ℚ := fun n => (n : ℚ) + 1
  have inj : Function.Injective φ := by
    intro x y h
    dsimp [φ] at h
    exact_mod_cast (add_right_cancel h : (x : ℚ) = y)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n, rfl⟩
  have hp : 0 < ∏ i ∈ Finset.range k, (((n+k : ℕ) : ℚ) + 1 - i) := by
    apply Finset.prod_pos
    intro i hi
    have h : (i : ℚ) < ((n+k : ℕ) : ℚ) := by
      exact_mod_cast (show i < n+k by have := Finset.mem_range.mp hi; omega)
    linarith
  have h := mul_left_cancel₀ hp.ne' ((f (n+k)).symm.trans (g (n+k)))
  rw [show ((n+k : ℕ) : ℚ) + 1 - k = φ n by dsimp [φ]; push_cast; ring] at h
  exact h


/-- The central coefficient inequality alone starts in degree four. -/
lemma low (k j : ℕ) (hk : k < 4) (hj : 1 ≤ j) (hj' : 2*j ≤ k)
    (F : Polynomial ℚ)
    (hf : ∀ d : ℕ, (schurCoefficient k j d : ℚ) =
      (∏ i ∈ Finset.range k, ((d : ℚ)+1-i)) * F.eval ((d : ℚ)+1-k))
    (r : ℕ) (hr : r + 2 ≤ k) :
    ((r+2 : ℕ) : ℚ) * F.coeff r * F.coeff (r+2) ≤
      ((r+1 : ℕ) : ℚ) * (F.coeff (r+1)) ^ 2 := by
  have h0 (d : ℕ) :
      2 * schurCoefficient 1 0 d = (d:ℤ)*(d+1) ∧
      24 * schurCoefficient 2 0 d = ((d:ℤ)+1)*d*(d-1)*(3*d+2) ∧
      48 * schurCoefficient 3 0 d = ((d:ℤ)+1)*d*(d-1)*(d-2)*d*(d+1) := by
    induction d with
    | zero => norm_num [schurCoefficient_succ_zero_zero]
    | succ d ih =>
      obtain ⟨a,b,c⟩ := ih
      rw [schurCoefficient_succ_zero_succ 0, schurCoefficient_succ_zero_succ 1,
        schurCoefficient_succ_zero_succ 2, schurCoefficient_zero_zero]
      push_cast
      exact ⟨by linear_combination a, by linear_combination b + 12*((d:ℤ)+1)*a,
        by linear_combination c + 2*((d:ℤ)+1)*b⟩
  have : j = 1 := by omega
  subst j
  rcases (show k = 2 ∨ k = 3 by omega) with h | h <;> subst k
  · let G : Polynomial ℚ := C (1/2) + (C (3/8) + C (1/8) * X) * X
    have e : F = G := by
      apply same_row hf
      intro d
      obtain ⟨a,b,_⟩ := h0 d
      have h : 8 * schurCoefficient 2 1 d =
          ((d:ℤ)+1)*d*(4+3*(d-1)+(d-1)^2) := by
        have q := schur_lower 1 0 d
        norm_num at q
        linear_combination 8*q + 4*(d:ℤ)^2*a - b
      have h' := congrArg (fun z : ℤ => (z : ℚ)) h
      norm_num [G,Finset.prod_range_succ]
      push_cast at h'
      linarith only [h']
    have : r = 0 := by omega
    subst r
    rw [e]
    norm_num [G,coeff_add,coeff_mul_X,coeff_C]
  · let G : Polynomial ℚ := C (2/3) + (C (3/4) + (C (7/24) + C (1/24) * X) * X) * X
    have e : F = G := by
      apply same_row hf
      intro d
      obtain ⟨_,b,c⟩ := h0 d
      have h : 24 * schurCoefficient 3 1 d =
          ((d:ℤ)+1)*d*(d-1)*(16+18*(d-2)+7*(d-2)^2+(d-2)^3) := by
        have q := schur_lower 2 0 d
        norm_num at q
        linear_combination 24*q + ((d:ℤ)-1)*d*b - 2*c
      have h' := congrArg (fun z : ℤ => (z : ℚ)) h
      norm_num [G,Finset.prod_range_succ]
      push_cast at h'
      linarith only [h']
    rw [e]
    have : r ≤ 1 := by omega
    interval_cases r <;> norm_num [G,coeff_add,coeff_mul_X,coeff_C]

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_arxiv_2611_24563_R1.H2 := by
  intro ht hs k j hj hj' F hf r hr
  by_cases hk : k < 4
  · exact low k j hk hj hj' F hf r hr
  obtain ⟨P,_,_,_,_,rep⟩ := triangle
  let m := k/2
  let S := Finset.range (m+1)
  let L := fun i : ℕ => (i : ℚ) * (k + 1 - (i : ℚ))
  let c := fun i : ℕ => (((k+1).choose i : ℚ) * (k + 1 - 2 * (i : ℚ))) / (k+1)
  let u := fun a i : ℕ => if i < m then max 0 ((L a - L i) / (L m - L i)) else 0
  let W := fun a p : ℕ => ∏ i ∈ Finset.range p, u a i
  obtain ⟨hc,hu,h1,hd⟩ := scale_properties k
  have tri (a : ℕ) (_ha : a ≤ m) (i : ℕ) (hi : a < i) : c a * W a i = 0 := by
    have h : u a a = 0 := by simp [u]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.mpr hi) h)
  have diag (a : ℕ) (ha : a ≤ m) : c a * W a a ≠ 0 :=
    (mul_pos (hc a ha) (Finset.prod_pos fun i hi => hu a ha i (Finset.mem_range.mp hi))).ne'
  obtain ⟨V,hV⟩ := coordinates m (fun a i => c a * W a i) (fun i => P i k) tri diag
  let U := fun i => if i ≤ m then V i else 0
  have hpad (p : ℕ) (hp : m < p) : U p = 0 := if_neg (by omega)
  have e (a : ℕ) (ha : a ≤ m) : P a k = C (c a) * ∑ i ∈ S, C (W a i) * U i := by
    rw [hV a ha, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have eq : U i = V i := if_pos (by have := Finset.mem_range.mp hi; omega)
    rw [map_mul, mul_assoc,eq]
  have hrep (a : ℕ) (ha : a ≤ m) (d : ℕ) : (schurCoefficient k a d : ℚ) =
      (∏ i ∈ Finset.range k, ((d : ℚ)+1-i)) *
        (C (c a) * ∑ p ∈ S, C (W a p) * U p).eval ((d : ℚ)+1-k) := by
    rw [← e a ha]
    exact rep a k (by omega) d
  have hjm : j ≤ m := by omega

  let A := fun p : ℕ => (U p).coeff r
  let B := fun p : ℕ => ((r : ℚ)+1) * (U p).coeff (r+1)
  let E := fun p : ℕ => ((r : ℚ)+1) * ((r : ℚ)+2) * (U p).coeff (r+2)
  obtain ⟨ha,hA,tail⟩ := ht k (by omega) U hpad hrep r hr
  have localQ := hs k (by omega) U hpad hrep r hr
  have un (i : ℕ) : 0 ≤ u j i := by unfold u; split <;> simp
  have wn (p : ℕ) : 0 ≤ W j p := Finset.prod_nonneg fun i _ => un i
  have wp (p : ℕ) (hp : p ≤ j) : 0 < W j p :=
    Finset.prod_pos fun i hi => hu j hjm i (lt_of_lt_of_le (Finset.mem_range.mp hi) hp)
  have wz (p : ℕ) (hp : j < p) : W j p = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hp) (show u j j = 0 by simp [u])
  have ws (p : ℕ) : W j (p+1) = W j p * u j p := Finset.prod_range_succ _ _
  have pos : (∑ i ∈ S, W j i * A i) * (∑ i ∈ S, W j i * E i) ≤
      (∑ i ∈ S, W j i * B i)^2 := by
    refine flow m (fun i => W j i * A i) (fun i => W j i * B i) (fun i => W j i * E i)
      (fun i => mul_nonneg (wn i) (hA i)) (mul_pos (wp 1 hj) ha) (by omega) ?_ ?_
    · intro p hp hz i hi
      by_cases hpj : p ≤ j
      · have h := (mul_eq_zero.mp hz).resolve_left (wp p hpj).ne'
        obtain ⟨h',h''⟩ := tail p hp h i hi
        exact ⟨mul_eq_zero_of_right _ h',mul_eq_zero_of_right _ h''⟩
      · simp [wz i (by omega)]
    · intro p hp x z he
      by_cases hpj : p ≤ j
      · rw [ws p] at he
        rw [ws (p+1),ws p]
        exact local_scaling (A p) (B p) (E p) (A (p+1)) (B (p+1)) (A (p+2))
          (W j p) (u j p) (u j (p+1)) (hA _) (hA _) (wp p hpj) (un p)
          (h1 j hjm p) (hd j hjm p _ (by omega)) p (localQ p hp) x z he
      · simp [wz p (by omega),wz (p+1) (by omega),wz (p+2) (by omega)]
  have coeff (i : ℕ) : F.coeff i = c j * ∑ p ∈ S, W j p * (U p).coeff i := by
    rw [same_row hf (hrep j hjm), coeff_C_mul, finsetSum_coeff]
    simp only [coeff_C_mul]
  have hB : (∑ i ∈ S, W j i * B i) =
      ((r : ℚ)+1) * ∑ i ∈ S, W j i * (U i).coeff (r+1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [B]
    ring
  have hE : (∑ i ∈ S, W j i * E i) =
      ((r : ℚ)+1) * ((r : ℚ)+2) * ∑ i ∈ S, W j i * (U i).coeff (r+2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [E]
    ring
  rw [hB,hE] at pos
  dsimp only [A] at pos
  rw [coeff r,coeff (r+1),coeff (r+2)]
  push_cast
  apply le_of_mul_le_mul_left _ (show 0 < (r : ℚ)+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_left pos (sq_nonneg (c j))]

end OMA.R_arxiv_2611_24563_R1_H2_R3
