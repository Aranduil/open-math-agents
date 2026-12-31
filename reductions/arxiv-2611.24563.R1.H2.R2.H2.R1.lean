import OMAReductions.R_arxiv_2611_24563_R1_H2_R2

-- Reduction arxiv-2611.24563.R1.H2.R2.H2.R1 of step arxiv-2611.24563.R1.H2.R2.H2
-- Credit: @soyo-seoul
-- Target reduction by @BeiningWu. Background: Dong and Zhao, arXiv:2611.24563v2.
-- The zero column uses the Stirling recurrence from the imported R1.
-- Here a lowering operator on the two Chern variables eliminates all other
-- Schur projections. Both new problems refer only to polynomial recurrences.

namespace OMA.R_arxiv_2611_24563_R1_H2_R2_H2_R1

open Polynomial
open OMA.S_arxiv_2611_24563 (chernAtOne schurCoefficient)
open OMA.R_arxiv_2611_24563_R1 (schurCoefficient_zero_zero
  schurCoefficient_succ_zero_zero schurCoefficient_succ_zero_succ)

/-- A one-column bound for the normalized unsigned Stirling polynomials.
This supplies the positive initial row for induction on the second part. -/
def H1 : Prop :=
  ∀ A : ℕ → Polynomial ℚ, A 0 = 1 →
    (∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (A (n+1)) =
      (X + 1) * A (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (A n)) →
    ∀ n : ℕ, 1 ≤ n → ∀ r : ℕ, r ≤ n+1 →
      ((n : ℚ) + 2) * (A (n+1)).coeff r <
        ((X + C (n : ℚ)) * taylor 1 (A n)).coeff r

/-- Cross-degree test. P j n has size n and second part j. For a positive
parent row, divide the upper child by the lifted parent coefficientwise.
Test the consecutive order-two Hankel forms of this quotient. -/
def H2 : Prop :=
  ∀ P : ℕ → ℕ → Polynomial ℚ, P 0 0 = 1 →
    (∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
      (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n)) →
    (∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
      C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
        (X + C (n : ℚ)) * taylor 1 (P j n)) →
    ∀ n j : ℕ, 1 ≤ j → 2 * (j+1) ≤ n+1 →
      (∀ i : ℕ, i ≤ n → 0 < (P j n).coeff i) →
      let q := fun i : ℕ =>
        (P (j+1) (n+1)).coeff i / ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff i
      ∀ r : ℕ, r+2 ≤ n+1 → ∀ a b : ℚ, a ≠ 0 ∨ b ≠ 0 →
        0 < q r * a^2 + 2 * q (r+1) * a * b + q (r+2) * b^2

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

lemma lift_pos (n : ℕ) (hn : 1 ≤ n) (P : Polynomial ℚ) (hd : P.natDegree ≤ n)
    (hp : ∀ i, i ≤ n → 0 < P.coeff i) (r : ℕ) (hr : r ≤ n+1) :
    0 < ((X+C (n:ℚ)) * taylor 1 P).coeff r := by
  have aux (i : ℕ) (hi : i ≤ n) : 0 < (taylor 1 P).coeff i := by
    rw [taylor_coeff, eval_eq_sum_range]
    simp only [hasseDeriv_coeff,one_pow,mul_one]
    have hnn (a : ℕ) : 0 ≤ P.coeff a := by
      by_cases h : a ≤ n
      · exact (hp a h).le
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    refine Finset.sum_pos' (fun b _ => mul_nonneg (by positivity) (hnn _))
      ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simpa using hp i hi
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  rw [add_mul,coeff_add,coeff_C_mul]
  cases r with
  | zero =>
    rw [coeff_X_mul_zero,zero_add]
    exact mul_pos hnq (aux 0 (by omega))
  | succ i =>
    rw [coeff_X_mul]
    refine add_pos_of_pos_of_nonneg (aux i (by omega)) (mul_nonneg hnq.le ?_)
    by_cases h : i+1 ≤ n
    · exact (aux _ h).le
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)]

lemma form_diag (n : ℕ) (hn : 3 ≤ n) (q : ℕ → ℚ)
    (h : ∀ r : ℕ, r+2 ≤ n+1 → ∀ a b : ℚ, a ≠ 0 ∨ b ≠ 0 →
        0 < q r * a^2 + 2 * q (r+1) * a * b + q (r+2) * b^2)
    (i : ℕ) (hi : i ≤ n+1) : 0 < q i := by
  by_cases e : i+2 ≤ n+1
  · simpa using h i e 1 0 (by simp)
  · have he := h (i-2) (by omega) 0 1 (by simp)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ i)] at he
    simpa using he

lemma form_minor (x y z : ℚ) (hz : 0 < z)
    (h : ∀ a b : ℚ, a ≠ 0 ∨ b ≠ 0 → 0 < x*a^2 + 2*y*a*b + z*b^2) :
    y^2 ≤ x*z := by
  have hh := h z (-y) (Or.inl hz.ne')
  apply le_of_mul_le_mul_left _ hz
  linarith

/- A positive log-convex share has a log-concave positive complement.
The weights c and d need not sum to one. -/
lemma complement (x y z a b c u v : ℚ)
    (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hz : 0 < z)
    (ha : 0 < a) (hc : 0 < c)
    (e0 : u*x+v*a = 1) (e1 : u*y+v*b = 1) (e2 : u*z+v*c = 1)
    (h : b^2 ≤ a*c) : x*z*b^2 ≤ y^2*(a*c) := by
  have hmean : 2*b ≤ a+c := by
    by_contra! hh
    have hl := pow_lt_pow_left₀ hh (by positivity : 0 ≤ a+c) (by decide : (2:ℕ) ≠ 0)
    nlinarith [sq_nonneg (a-c)]
  have he : x+z ≤ 2*y := by
    apply le_of_mul_le_mul_left _ hu
    linarith [mul_le_mul_of_nonneg_left hmean hv.le]
  have hm := pow_le_pow_left₀ (show 0 ≤ x+z by positivity) he 2
  have hl : x*z ≤ y^2 := by nlinarith [sq_nonneg (x-z)]
  exact mul_le_mul hl h (sq_nonneg _) (sq_nonneg _)


lemma clear_lifts (x y z a b c u v l m t : ℚ)
    (hu : 0 < u) (hv : 0 < v)
    (hl : 0 < l) (hm : 0 < m) (ht : 0 < t)
    (hx : 0 < x) (hz : 0 < z) (ha : 0 < a) (hc : 0 < c)
    (e0 : u*x+v*a = l) (e1 : u*y+v*b = m) (e2 : u*z+v*c = t)
    (h : (b/m)^2 ≤ a/l*(c/t)) : x*z*b^2 ≤ y^2*(a*c) := by
  have p := complement (x/l) (y/m) (z/t) (a/l) (b/m) (c/t) u v hu hv
    (div_pos hx hl) (div_pos hz ht) (div_pos ha hl) (div_pos hc ht)
    (by rw [← mul_div_assoc,← mul_div_assoc,← add_div,e0,div_self hl.ne'])
    (by rw [← mul_div_assoc,← mul_div_assoc,← add_div,e1,div_self hm.ne'])
    (by rw [← mul_div_assoc,← mul_div_assoc,← add_div,e2,div_self ht.ne']) h
  field_simp at p
  simpa only [mul_assoc] using p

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

theorem main : H1 → H2 → OMA.R_arxiv_2611_24563_R1_H2_R2.H2 := by
  intro seed forms
  obtain ⟨P,h0,ha,eq,deg,rep⟩ := triangle
  have coeffEq (n j : ℕ) (hk : 2 * (j+1) ≤ n+1) (i : ℕ) :
      ((n:ℚ)+2-j) * (P j (n+1)).coeff i + ((j:ℚ)+1) * (P (j+1) (n+1)).coeff i =
      ((X + C (n:ℚ)) * taylor 1 (P j n)).coeff i := by
    have h := congrArg (fun Q : Polynomial ℚ => Q.coeff i) (eq n j hk)
    simpa only [coeff_add,coeff_C_mul] using h
  have pos : ∀ j k : ℕ, 1 ≤ j → 2*j ≤ k → ∀ i, i ≤ k → 0 < (P j k).coeff i := by
    intro j
    induction j with
    | zero => intro k hj; omega
    | succ j ih =>
      intro k hj hk i hi
      cases k with
      | zero => omega
      | succ n =>
        by_cases e : j = 0
        · subst j
          have h := seed (P 0) h0 ha n (by omega) i hi
          have he := coeffEq n 0 hk i
          simp only [Nat.cast_zero, sub_zero, zero_add, one_mul] at he
          linarith
        · have hp := ih n (by omega) (by omega)
          have hl := lift_pos n (by omega) (P j n) (deg j n (by omega)) hp i hi
          have hq := form_diag n (by omega) _ (forms P h0 ha eq n j (by omega) hk hp) i hi
          exact (div_pos_iff_of_pos_right hl).mp hq
  intro k j hj hk F hf
  cases k with
  | zero => omega
  | succ n =>
    have hrep := rep j (n+1) (by omega)
    have he : F = P j (n+1) := same_row hf hrep
    subst F
    have hp := pos j n hj (by omega)
    have hl := lift_pos n (by omega) (P j n) (deg j n (by omega)) hp
    have hx := pos j (n+1) hj (by omega)
    have hg := pos (j+1) (n+1) (by omega) hk
    refine ⟨P (j+1) (n+1),rep (j+1) (n+1) hk,fun r hr => ⟨hg _ (by omega),?_⟩⟩
    have hu : (0:ℚ) < (n:ℚ)+2-j := sub_pos.mpr (by
      exact_mod_cast (show j < n+2 by omega))
    have hq := form_minor _ _ _ (div_pos (hg (r+2) hr) (hl (r+2) hr))
      (forms P h0 ha eq n j hj hk hp r hr)
    exact clear_lifts _ _ _ _ _ _ _ _ _ _ _ hu (by positivity : 0 < (j:ℚ)+1)
      (hl r (by omega)) (hl (r+1) (by omega)) (hl (r+2) hr)
      (hx r (by omega)) (hx (r+2) hr) (hg r (by omega)) (hg (r+2) hr)
      (coeffEq n j hk r) (coeffEq n j hk (r+1)) (coeffEq n j hk (r+2)) hq

end OMA.R_arxiv_2611_24563_R1_H2_R2_H2_R1

