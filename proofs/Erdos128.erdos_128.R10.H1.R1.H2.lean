import OMAReductions.R_Erdos128_erdos_128_R10_H1_R1

namespace OMA.P_Erdos128_erdos_128_R10_H1_R1_H2

open SimpleGraph BigOperators

private lemma no_six_neg_subspace
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcap : {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5)
    (T : (Fin 6 → ℝ) →ₗ[ℝ] (V → ℝ))
    (hneg : ∀ c : Fin 6 → ℝ, c ≠ 0 →
      dotProduct (T c) ((G.adjMatrix ℝ).mulVec (T c)) < 0) : False := by
  let hH := G.isHermitian_adjMatrix ℝ
  let eb := hH.eigenvectorBasis
  let S : Finset V := Finset.univ.filter (fun i => hH.eigenvalues i < 0)
  have hScard : S.card ≤ 5 := by
    have hEq : (S : Set V) = {i | hH.eigenvalues i < 0} := by
      ext i; simp [S]
    rw [← Set.ncard_coe_finset, hEq]
    exact hcap
  let toEuc : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ V := (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toLinearMap
  let P : (Fin 6 → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun c i => @inner ℝ _ _ (eb i.1) (toEuc (T c))
      map_add' := fun c1 c2 => by ext i; simp [inner_add_right]
      map_smul' := fun r c => by ext i; simp [inner_smul_right] }
  have hnotinj : ¬ Function.Injective P := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hle
    omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
  push Not at hnotinj
  obtain ⟨c, hcP, hc0⟩ := hnotinj
  let x : EuclideanSpace ℝ V := toEuc (T c)
  have hP0 : ∀ i ∈ S, @inner ℝ _ _ (eb i) x = 0 := by
    intro i hi
    have h := congrFun hcP ⟨i, hi⟩
    exact h
  have hx : ∑ i, @inner ℝ _ _ (eb i) x • eb i = x := eb.sum_repr' x
  have hTc : T c = ∑ i, @inner ℝ _ _ (eb i) x • (eb i).ofLp := by
    have h1 := congrArg (WithLp.linearEquiv 2 ℝ (V → ℝ)) hx.symm
    simpa [x, toEuc, map_sum, map_smul] using h1
  have hATc : (G.adjMatrix ℝ).mulVec (T c) =
      ∑ i, (@inner ℝ _ _ (eb i) x * hH.eigenvalues i) • (eb i).ofLp := by
    conv_lhs => rw [hTc]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis i, smul_smul]
  have hquad : dotProduct (T c) ((G.adjMatrix ℝ).mulVec (T c)) =
      ∑ i, hH.eigenvalues i * (@inner ℝ _ _ (eb i) x) ^ 2 := by
    conv_lhs => rw [hATc, hTc]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_sum]
    have hterm : ∀ j : V,
        dotProduct (@inner ℝ _ _ (eb i) x • (eb i).ofLp)
          ((@inner ℝ _ _ (eb j) x * hH.eigenvalues j) • (eb j).ofLp) =
        if i = j then hH.eigenvalues i * (@inner ℝ _ _ (eb i) x) ^ 2 else 0 := by
      intro j
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hdot : dotProduct (eb i).ofLp (eb j).ofLp = @inner ℝ _ _ (eb i) (eb j) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rw [hdot, orthonormal_iff_ite.mp eb.orthonormal i j]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
    simp_rw [hterm]
    simp
  have hge : 0 ≤ dotProduct (T c) ((G.adjMatrix ℝ).mulVec (T c)) := by
    rw [hquad]
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : i ∈ S
    · rw [hP0 i hi]; simp
    · have hnn : 0 ≤ hH.eigenvalues i := by
        by_contra hlt
        push Not at hlt
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      exact mul_nonneg hnn (sq_nonneg _)
  exact not_lt_of_ge hge (hneg c hc0)

private def aBit (a : Array ℕ) (i j : Fin 9) : Bool :=
  ((a[i.val]?).getD 0).testBit j.val

private def aInt (a : Array ℕ) (i j : Fin 9) : ℤ :=
  if aBit a i j then 1 else 0

private def bInt (B : Array (Array ℤ)) (i j : Fin 9) : ℤ :=
  ((B[i.val]?).getD #[]).getD j.val 0

private def v5Int (V5 : Array (Array ℤ)) (k : Fin 5) (i : Fin 9) : ℤ :=
  ((V5[k.val]?).getD #[]).getD i.val 0

private def ipInt (B : Array (Array ℤ)) (m1 m2 : ℕ) : ℤ :=
  ∑ i : Fin 9, ∑ j : Fin 9,
    (if m1.testBit i.val then (1 : ℤ) else 0) * bInt B i j *
    (if m2.testBit j.val then (1 : ℤ) else 0)

private def qInt (B : Array (Array ℤ)) (m : ℕ) : ℤ :=
  ipInt B m m

private def hasP2 (a : Array ℕ) (i j : Fin 9) : Bool :=
  (List.finRange 9).any fun x => x != i && x != j && aBit a i x && aBit a x j

private def hasP3 (a : Array ℕ) (i j : Fin 9) : Bool :=
  (List.finRange 9).any fun x =>
    (List.finRange 9).any fun y =>
      x != i && x != j && y != i && y != j && x != y &&
      aBit a i x && aBit a x y && aBit a y j

private def noC3Single (a : Array ℕ) (m : ℕ) : Bool :=
  (List.finRange 9).all fun i =>
    (List.finRange 9).all fun j =>
      !(m.testBit i.val && m.testBit j.val && aBit a i j)

private def noC5Single (a : Array ℕ) (m : ℕ) : Bool :=
  (List.finRange 9).all fun i =>
    (List.finRange 9).all fun j =>
      !(i != j && m.testBit i.val && m.testBit j.val && hasP3 a i j)

private def isValidMask (a : Array ℕ) (B : Array (Array ℤ)) (m : ℕ) : Bool :=
  noC3Single a m && noC5Single a m && decide (qInt B m ≤ 0)

private def canAdjMask (a : Array ℕ) (B : Array (Array ℤ)) (m1 m2 : ℕ) : Bool :=
  (List.finRange 9).all (fun i => !(m1.testBit i.val && m2.testBit i.val)) &&
  (List.finRange 9).all (fun i => (List.finRange 9).all fun j =>
    !(m1.testBit i.val && m2.testBit j.val && hasP2 a i j)) &&
  decide ((4 - ipInt B m1 m2) ^ 2 ≤ qInt B m1 * qInt B m2)

private def noNonAdjC5 (a : Array ℕ) (m1 m2 : ℕ) : Bool :=
  (List.finRange 9).all fun c =>
    !(m1.testBit c.val && m2.testBit c.val &&
      (List.finRange 9).any fun x =>
        (List.finRange 9).any fun y =>
          m1.testBit x.val && m2.testBit y.val && aBit a x y)

private def canNonAdjMask (a : Array ℕ) (B : Array (Array ℤ)) (m1 m2 : ℕ) : Bool :=
  noNonAdjC5 a m1 m2 &&
  decide ((ipInt B m1 m2) ^ 2 ≤ qInt B m1 * qInt B m2)

private def noCommonNbC5 (a : Array ℕ) (m1 m2 : ℕ) : Bool :=
  (List.finRange 9).all fun x =>
    (List.finRange 9).all fun y =>
      !(m1.testBit x.val && m2.testBit y.val && aBit a x y)

private def c5Adj (x y : Fin 5) : Bool :=
  decide (y = x + 1 ∨ x = y + 1)

private def vMask {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Fin 9 → V) (u : V) : ℕ :=
  ∑ i : Fin 9, if G.Adj (e i) u then 2 ^ i.val else 0

private lemma vMask_lt {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Fin 9 → V) (u : V) : vMask G e u < 512 := by
  have hle : vMask G e u ≤ ∑ i : Fin 9, 2 ^ i.val := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have hsum : (∑ i : Fin 9, 2 ^ i.val) = 511 := by decide
  omega

private lemma testBit_vMask {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Fin 9 → V) (u : V) (k : Fin 9) :
    (vMask G e u).testBit k.val = true ↔ G.Adj (e k) u := by
  have hrec : ∀ (n : ℕ) (f : ℕ → Bool) (j : ℕ),
      (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0).testBit j =
      (decide (j < n) && f j) := by
    intro n f
    induction n with
    | zero => intro j; simp
    | succ n ih =>
      intro j
      rw [Finset.sum_range_succ]
      by_cases hfn : f n = true
      · simp only [hfn, ↓reduceIte]
        have hlt : (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0) < 2 ^ n := by
          calc (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0)
              ≤ ∑ i ∈ Finset.range n, 2 ^ i := Finset.sum_le_sum fun i _ => by
                split_ifs
                · exact le_rfl
                · exact Nat.zero_le _
            _ < 2 ^ n := by
              clear ih hfn
              induction n with
              | zero => simp
              | succ m ihm =>
                rw [Finset.sum_range_succ, pow_succ]
                omega
        set a := ∑ i ∈ Finset.range n, if f i then 2 ^ i else 0
        rw [Nat.testBit_eq_decide_div_mod_eq]
        by_cases hjlt : j < n
        · have hdvd : 2 ^ j ∣ 2 ^ n := Nat.pow_dvd_pow 2 (le_of_lt hjlt)
          have hdiv : (a + 2 ^ n) / 2 ^ j = a / 2 ^ j + 2 ^ (n - j) := by
            rw [Nat.add_div_of_dvd_left hdvd, Nat.pow_div (le_of_lt hjlt) (by norm_num)]
          have heven : 2 ∣ 2 ^ (n - j) := by
            obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n - j - 1, by omega⟩
            rw [hm, pow_succ]
            exact dvd_mul_left 2 _
          have hmod : (a + 2 ^ n) / 2 ^ j % 2 = a / 2 ^ j % 2 := by
            rw [hdiv, Nat.add_mod, Nat.mod_eq_zero_of_dvd heven, add_zero, Nat.mod_mod]
          rw [hmod, ← Nat.testBit_eq_decide_div_mod_eq, ih j]
          simp [hjlt, show j < n + 1 by omega]
        · by_cases hjeq : j = n
          · subst hjeq
            have hdiv : (a + 2 ^ j) / 2 ^ j = 1 := by
              rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt]
            rw [hdiv]
            simp [hfn]
          · have hjgt : n + 1 ≤ j := by omega
            have hpow : 2 ^ (n + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hjgt
            have hsmall : a + 2 ^ n < 2 ^ j := by
              have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
              omega
            rw [Nat.div_eq_of_lt hsmall]
            simp [show ¬ j < n + 1 by omega]
      · simp only [hfn, Bool.false_eq_true, ↓reduceIte, add_zero, ih j]
        by_cases hj : j = n
        · subst hj; simp [hfn]
        · simp [show (j < n + 1) ↔ (j < n) by omega]
  have hconv : vMask G e u =
      ∑ i ∈ Finset.range 9, if (if h : i < 9 then decide (G.Adj (e ⟨i, h⟩) u) else false)
        then 2 ^ i else 0 := by
    unfold vMask
    have h0 : (∑ i : Fin 9, if G.Adj (e i) u then 2 ^ i.val else 0) =
        ∑ i : Fin 9, if h : i.val < 9 then if G.Adj (e ⟨i.val, h⟩) u then 2 ^ i.val else 0 else 0 :=
      Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [h0, Fin.sum_univ_eq_sum_range (fun i => if h : i < 9 then if G.Adj (e ⟨i, h⟩) u then 2 ^ i else 0 else 0)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i < 9 := Finset.mem_range.mp hi
    simp [hlt]
  rw [hconv, hrec 9 _ k.val]
  simp [k.isLt]

private lemma six_neg_from_orth
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Array ℕ) (V5 : Array (Array ℤ)) (d : Fin 5 → ℤ)
    (hcap : {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5)
    (e : Fin 9 → V) (he : ∀ i j : Fin 9, G.Adj (e i) (e j) ↔ aBit a i j = true)
    (_he_inj : Function.Injective e)
    (hd : ∀ k : Fin 5, d k < 0)
    (hV5 : ∀ k l : Fin 5,
      (∑ i : Fin 9, ∑ j : Fin 9, v5Int V5 k i * aInt a i j * v5Int V5 l j) =
      if k = l then d k else 0)
    (z : V → ℝ)
    (hz_orth : ∀ i : Fin 9, (G.adjMatrix ℝ).mulVec z (e i) = 0)
    (hz_neg : dotProduct z ((G.adjMatrix ℝ).mulVec z) < 0) : False := by
  let lift : Fin 5 → (V → ℝ) := fun k u =>
    ∑ i : Fin 9, if u = e i then (v5Int V5 k i : ℝ) else 0
  let T : (Fin 6 → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun c => (∑ k : Fin 5, c k.castSucc • lift k) + c 5 • z
      map_add' := fun c1 c2 => by
        ext u; simp [Finset.sum_add_distrib, add_mul]; ring
      map_smul' := fun r c => by
        ext u; simp [Finset.mul_sum, mul_add, mul_assoc] }
  have hlift_dot : ∀ k : Fin 5, ∀ y : V → ℝ,
      dotProduct (lift k) y = ∑ i : Fin 9, (v5Int V5 k i : ℝ) * y (e i) := by
    intro k y
    simp only [dotProduct, lift, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.sum_ite_eq']
  have hmul_lift : ∀ k : Fin 5, ∀ i : Fin 9,
      (G.adjMatrix ℝ).mulVec (lift k) (e i) =
      ∑ j : Fin 9, (aInt a i j : ℝ) * (v5Int V5 k j : ℝ) := by
    intro k i
    simp only [Matrix.mulVec, dotProduct, lift, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      SimpleGraph.adjMatrix_apply, aInt, he i j]
    split_ifs <;> simp
  have hll : ∀ k l : Fin 5,
      dotProduct (lift k) ((G.adjMatrix ℝ).mulVec (lift l)) = if k = l then (d k : ℝ) else 0 := by
    intro k l
    rw [hlift_dot]
    simp_rw [hmul_lift, Finset.mul_sum]
    have hcast : (∑ i : Fin 9, ∑ j : Fin 9,
        (v5Int V5 k i : ℝ) * ((aInt a i j : ℝ) * (v5Int V5 l j : ℝ))) =
        ((∑ i : Fin 9, ∑ j : Fin 9, v5Int V5 k i * aInt a i j * v5Int V5 l j : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hcast, hV5 k l]
    split_ifs <;> simp
  have hlz : ∀ k : Fin 5, dotProduct (lift k) ((G.adjMatrix ℝ).mulVec z) = 0 := by
    intro k
    rw [hlift_dot]
    simp [hz_orth]
  have hzl : ∀ k : Fin 5, dotProduct z ((G.adjMatrix ℝ).mulVec (lift k)) = 0 := by
    intro k
    have hcomm : dotProduct z ((G.adjMatrix ℝ).mulVec (lift k)) =
        dotProduct (lift k) ((G.adjMatrix ℝ).mulVec z) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      simp only [SimpleGraph.adjMatrix_apply]
      have hadj : (if G.Adj v u then (1 : ℝ) else 0) = if G.Adj u v then 1 else 0 := by
        simp [G.adj_comm]
      rw [hadj]
      ring
    rw [hcomm]
    exact hlz k
  apply no_six_neg_subspace G hcap T
  intro c hc0
  have hval : dotProduct (T c) ((G.adjMatrix ℝ).mulVec (T c)) =
      (∑ k : Fin 5, (d k : ℝ) * (c k.castSucc) ^ 2) +
      dotProduct z ((G.adjMatrix ℝ).mulVec z) * (c 5) ^ 2 := by
    change dotProduct ((∑ k : Fin 5, c k.castSucc • lift k) + c 5 • z)
      ((G.adjMatrix ℝ).mulVec ((∑ k : Fin 5, c k.castSucc • lift k) + c 5 • z)) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul]
    simp_rw [Matrix.mulVec_smul]
    rw [add_dotProduct, dotProduct_add, dotProduct_add]
    have h1 : dotProduct (∑ k : Fin 5, c k.castSucc • lift k)
        (∑ l : Fin 5, c l.castSucc • (G.adjMatrix ℝ).mulVec (lift l)) =
        ∑ k : Fin 5, (d k : ℝ) * (c k.castSucc) ^ 2 := by
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dotProduct_sum]
      simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, hll]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    have h2 : dotProduct (∑ k : Fin 5, c k.castSucc • lift k)
        (c 5 • (G.adjMatrix ℝ).mulVec z) = 0 := by
      rw [sum_dotProduct]
      apply Finset.sum_eq_zero
      intro k _
      rw [smul_dotProduct, dotProduct_smul, hlz]; simp
    have h3 : dotProduct (c 5 • z)
        (∑ l : Fin 5, c l.castSucc • (G.adjMatrix ℝ).mulVec (lift l)) = 0 := by
      rw [dotProduct_sum]
      apply Finset.sum_eq_zero
      intro l _
      rw [smul_dotProduct, dotProduct_smul, hzl]; simp
    have h4 : dotProduct (c 5 • z) (c 5 • (G.adjMatrix ℝ).mulVec z) =
        dotProduct z ((G.adjMatrix ℝ).mulVec z) * (c 5) ^ 2 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [h1, h2, h3, h4]
    ring
  rw [hval]
  have hex : ∃ idx : Fin 6, c idx ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc0 (funext hall)
  obtain ⟨idx, hidx⟩ := hex
  have hd_real : ∀ k : Fin 5, (d k : ℝ) < 0 := fun k => by exact_mod_cast hd k
  have hsum_le : ∑ k : Fin 5, (d k : ℝ) * (c k.castSucc) ^ 2 ≤ 0 :=
    Finset.sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hd_real k)) (sq_nonneg _)
  have h5_le : dotProduct z ((G.adjMatrix ℝ).mulVec z) * (c 5) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt hz_neg) (sq_nonneg _)
  have hsum_neg : ∀ k0 : Fin 5, c k0.castSucc ≠ 0 →
      ∑ k : Fin 5, (d k : ℝ) * (c k.castSucc) ^ 2 < 0 := by
    intro k0 hk0
    have hpos : 0 < ∑ k : Fin 5, (-(d k : ℝ)) * (c k.castSucc) ^ 2 := by
      have h1 : (-(d k0 : ℝ)) * (c k0.castSucc) ^ 2 ≤
          ∑ k : Fin 5, (-(d k : ℝ)) * (c k.castSucc) ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin 5 => (-(d k : ℝ)) * (c k.castSucc) ^ 2)
          (fun k _ => mul_nonneg (by linarith [hd_real k]) (sq_nonneg _)) (Finset.mem_univ k0)
      have h2 : 0 < (-(d k0 : ℝ)) * (c k0.castSucc) ^ 2 :=
        mul_pos (by linarith [hd_real k0]) (sq_pos_of_ne_zero hk0)
      linarith
    have hneg_eq : (∑ k : Fin 5, (d k : ℝ) * (c k.castSucc) ^ 2) =
        -(∑ k : Fin 5, (-(d k : ℝ)) * (c k.castSucc) ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    linarith
  fin_cases idx
  · have hlt := hsum_neg 0 hidx; linarith
  · have hlt := hsum_neg 1 hidx; linarith
  · have hlt := hsum_neg 2 hidx; linarith
  · have hlt := hsum_neg 3 hidx; linarith
  · have hlt := hsum_neg 4 hidx; linarith
  · have hlt : dotProduct z ((G.adjMatrix ℝ).mulVec z) * (c 5) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos hz_neg (sq_pos_of_ne_zero hidx)
    linarith

private lemma zVec_props
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Array ℕ) (B : Array (Array ℤ))
    (e : Fin 9 → V) (he : ∀ i j : Fin 9, G.Adj (e i) (e j) ↔ aBit a i j = true)
    (_he_inj : Function.Injective e)
    (_hB_sym : ∀ i j : Fin 9, bInt B i j = bInt B j i)
    (hAB : ∀ i j : Fin 9, (∑ k : Fin 9, aInt a i k * bInt B k j) = if i = j then 4 else 0)
    (u : V) (_hu : ∀ i : Fin 9, u ≠ e i) :
    let w : Fin 9 → ℝ := fun i => if G.Adj (e i) u then 1 else 0
    let z : V → ℝ := fun x =>
      (if x = u then (4 : ℝ) else 0) - ∑ j : Fin 9, if x = e j then (∑ k : Fin 9, (bInt B j k : ℝ) * w k) else 0
    (∀ i : Fin 9, (G.adjMatrix ℝ).mulVec z (e i) = 0) ∧
    (∀ v : V, (∀ i : Fin 9, v ≠ e i) →
      let wv : Fin 9 → ℝ := fun i => if G.Adj (e i) v then 1 else 0
      let zv : V → ℝ := fun x =>
        (if x = v then (4 : ℝ) else 0) - ∑ j : Fin 9, if x = e j then (∑ k : Fin 9, (bInt B j k : ℝ) * wv k) else 0
      dotProduct zv ((G.adjMatrix ℝ).mulVec z) =
        4 * ((if G.Adj v u then (4 : ℝ) else 0) - (ipInt B (vMask G e v) (vMask G e u) : ℝ))) := by
  intro w z
  have hze : ∀ i : Fin 9, (G.adjMatrix ℝ).mulVec z (e i) = 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, z, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsub : (∑ x : V, G.adjMatrix ℝ (e i) x *
        ∑ j : Fin 9, if x = e j then ∑ k : Fin 9, (bInt B j k : ℝ) * w k else 0) =
        ∑ k : Fin 9, ((∑ j : Fin 9, aInt a i j * bInt B j k : ℤ) : ℝ) * w k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ j : Fin 9,
          (∑ x : V, G.adjMatrix ℝ (e i) x *
            if x = e j then ∑ k : Fin 9, (bInt B j k : ℝ) * w k else 0) =
          (aInt a i j : ℝ) * ∑ k : Fin 9, (bInt B j k : ℝ) * w k := by
        intro j
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          SimpleGraph.adjMatrix_apply, aInt]
        split_ifs with h1 h2 h2
        · simp
        · exact absurd ((he i j).mp h1) h2
        · exact absurd ((he i j).mpr h2) h1
        · simp
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsub]
    simp_rw [hAB]
    simp only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, SimpleGraph.adjMatrix_apply, w]
    split_ifs <;> ring
  refine ⟨hze, ?_⟩
  intro v hv wv zv
  simp only [dotProduct, zv, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : (∑ x : V, (∑ j : Fin 9, if x = e j then ∑ k : Fin 9, (bInt B j k : ℝ) * wv k else 0) *
      (G.adjMatrix ℝ).mulVec z x) = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hze j, mul_zero]
  rw [h2, sub_zero]
  congr 1
  simp only [Matrix.mulVec, dotProduct, z, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    SimpleGraph.adjMatrix_apply]
  have h1 : (if G.Adj v u then (1 : ℝ) else 0) * 4 = if G.Adj v u then 4 else 0 := by
    split_ifs <;> ring
  rw [h1]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep : ∀ j : Fin 9,
      (∑ x : V, (if G.Adj v x then (1 : ℝ) else 0) *
        if x = e j then ∑ k : Fin 9, (bInt B j k : ℝ) * w k else 0) =
      (if G.Adj (e j) v then (1 : ℝ) else 0) * ∑ k : Fin 9, (bInt B j k : ℝ) * w k := by
    intro j
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.adj_comm]
  simp_rw [hstep, Finset.mul_sum]
  unfold ipInt
  push_cast
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hj : (vMask G e v).testBit j.val = true ↔ G.Adj (e j) v := testBit_vMask G e v j
  have hk : (vMask G e u).testBit k.val = true ↔ G.Adj (e k) u := testBit_vMask G e u k
  simp only [w]
  by_cases h1 : G.Adj (e j) v <;> by_cases h2 : G.Adj (e k) u
  · simp [h1, h2, hj.mpr h1, hk.mpr h2]
  · simp [h1, h2, hj.mpr h1, mt hk.mp h2]
  · simp [h1, h2, mt hj.mp h1, hk.mpr h2]
  · simp [h1, h2, mt hj.mp h1, mt hk.mp h2]

private lemma no_triangle {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (tri : G.CliqueFree 3) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) : False := by
  have hcl : G.IsNClique 3 {x, y, z} := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hxy
      · exact hxz
      · exact hxy.symm
      · exact absurd rfl hab
      · exact hyz
      · exact hxz.symm
      · exact hyz.symm
      · exact absurd rfl hab
    · rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hxz.ne]),
        Finset.card_insert_of_notMem (by simp [hyz.ne]), Finset.card_singleton]
  exact tri _ hcl

private lemma anchor_valid_and_compat
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Array ℕ) (B : Array (Array ℤ)) (V5 : Array (Array ℤ)) (d : Fin 5 → ℤ)
    (tri : G.CliqueFree 3)
    (no5 : ∀ v : V, ¬ ∃ b c d f : V, [v, b, c, d, f].Nodup ∧
      G.Adj v b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d f ∧ G.Adj f v)
    (hcap : {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5)
    (e : Fin 9 → V) (he : ∀ i j : Fin 9, G.Adj (e i) (e j) ↔ aBit a i j = true)
    (he_inj : Function.Injective e)
    (hB_sym : ∀ i j : Fin 9, bInt B i j = bInt B j i)
    (hAB : ∀ i j : Fin 9, (∑ k : Fin 9, aInt a i k * bInt B k j) = if i = j then 4 else 0)
    (hd : ∀ k : Fin 5, d k < 0)
    (hV5 : ∀ k l : Fin 5,
      (∑ i : Fin 9, ∑ j : Fin 9, v5Int V5 k i * aInt a i j * v5Int V5 l j) =
      if k = l then d k else 0)
    (_hA_diag : ∀ i : Fin 9, aBit a i i = false) :
    (∀ u : V, isValidMask a B (vMask G e u) = true) ∧
    (∀ u v : V, G.Adj u v → canAdjMask a B (vMask G e u) (vMask G e v) = true) ∧
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → canNonAdjMask a B (vMask G e u) (vMask G e v) = true) := by
  have hq_ek : ∀ k : Fin 9, ∀ u : V,
      ipInt B (vMask G e (e k)) (vMask G e u) = if G.Adj (e k) u then 4 else 0 := by
    intro k u
    unfold ipInt
    have h1 : ∀ i : Fin 9, (if (vMask G e (e k)).testBit i.val then (1 : ℤ) else 0) = aInt a i k := by
      intro i
      simp only [testBit_vMask, he i k, aInt]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin 9,
        (∑ i : Fin 9, aInt a i k * bInt B i j *
          if (vMask G e u).testBit j.val then 1 else 0) =
        (if k = j then 4 else 0) * (if (vMask G e u).testBit j.val then 1 else 0) := by
      intro j
      rw [← Finset.sum_mul]
      congr 1
      have hsymA : ∀ i : Fin 9, aInt a i k = aInt a k i := by
        intro i
        simp only [aInt, ← he i k, ← he k i, G.adj_comm]
      simp_rw [hsymA]
      exact hAB k j
    simp_rw [h2]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      testBit_vMask]
    split_ifs <;> ring
  have hq_le : ∀ u : V, qInt B (vMask G e u) ≤ 0 := by
    intro u
    by_cases hu : ∃ k : Fin 9, u = e k
    · obtain ⟨k, rfl⟩ := hu
      unfold qInt
      rw [hq_ek k (e k), if_neg (G.loopless.irrefl _)]
    · push Not at hu
      by_contra hgt
      push Not at hgt
      obtain ⟨hze, hdot⟩ := zVec_props G a B e he he_inj hB_sym hAB u hu
      let wu : Fin 9 → ℝ := fun i => if G.Adj (e i) u then 1 else 0
      let zu : V → ℝ := fun x =>
        (if x = u then (4 : ℝ) else 0) - ∑ j : Fin 9, if x = e j then (∑ k : Fin 9, (bInt B j k : ℝ) * wu k) else 0
      have hself : dotProduct zu ((G.adjMatrix ℝ).mulVec zu) =
          4 * ((if G.Adj u u then (4 : ℝ) else 0) - (ipInt B (vMask G e u) (vMask G e u) : ℝ)) := hdot u hu
      rw [if_neg (G.loopless.irrefl u), zero_sub] at hself
      have hz_neg : dotProduct zu ((G.adjMatrix ℝ).mulVec zu) < 0 := by
        rw [hself]
        have : (0 : ℝ) < (qInt B (vMask G e u) : ℝ) := by exact_mod_cast hgt
        unfold qInt at this
        linarith
      exact six_neg_from_orth G a V5 d hcap e he he_inj hd hV5 zu hze hz_neg
  have hschur : ∀ u v : V, u ≠ v →
      ((if G.Adj u v then (4 : ℤ) else 0) - ipInt B (vMask G e u) (vMask G e v)) ^ 2 ≤
      qInt B (vMask G e u) * qInt B (vMask G e v) := by
    intro u v huv
    by_cases hu : ∃ k : Fin 9, u = e k
    · obtain ⟨k, rfl⟩ := hu
      rw [hq_ek k v]
      have h0 : ((if G.Adj (e k) v then (4 : ℤ) else 0) - if G.Adj (e k) v then 4 else 0) ^ 2 = 0 := by ring
      rw [h0]
      exact mul_nonneg_of_nonpos_of_nonpos (hq_le (e k)) (hq_le v)
    · by_cases hv : ∃ k : Fin 9, v = e k
      · obtain ⟨k, rfl⟩ := hv
        have hip_sym : ipInt B (vMask G e u) (vMask G e (e k)) =
            ipInt B (vMask G e (e k)) (vMask G e u) := by
          unfold ipInt
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [hB_sym]; ring
        rw [hip_sym, hq_ek k u]
        have hadj_eq : (if G.Adj u (e k) then (4 : ℤ) else 0) = if G.Adj (e k) u then 4 else 0 := by
          simp [G.adj_comm]
        rw [hadj_eq]
        have h0 : ((if G.Adj (e k) u then (4 : ℤ) else 0) - if G.Adj (e k) u then 4 else 0) ^ 2 = 0 := by ring
        rw [h0]
        exact mul_nonneg_of_nonpos_of_nonpos (hq_le u) (hq_le (e k))
      · push Not at hu hv
        by_contra hlt
        push Not at hlt
        obtain ⟨hzu_orth, hzu_dot⟩ := zVec_props G a B e he he_inj hB_sym hAB u hu
        obtain ⟨hzv_orth, hzv_dot⟩ := zVec_props G a B e he he_inj hB_sym hAB v hv
        let wu : Fin 9 → ℝ := fun i => if G.Adj (e i) u then 1 else 0
        let wv : Fin 9 → ℝ := fun i => if G.Adj (e i) v then 1 else 0
        let zu : V → ℝ := fun x =>
          (if x = u then (4 : ℝ) else 0) - ∑ j : Fin 9, if x = e j then (∑ k : Fin 9, (bInt B j k : ℝ) * wu k) else 0
        let zv : V → ℝ := fun x =>
          (if x = v then (4 : ℝ) else 0) - ∑ j : Fin 9, if x = e j then (∑ k : Fin 9, (bInt B j k : ℝ) * wv k) else 0
        let q1 : ℝ := (qInt B (vMask G e u) : ℝ)
        let q2 : ℝ := (qInt B (vMask G e v) : ℝ)
        let s : ℝ := (((if G.Adj u v then (4 : ℤ) else 0) - ipInt B (vMask G e u) (vMask G e v) : ℤ) : ℝ)
        have hq1_le : q1 ≤ 0 := by dsimp only [q1]; exact_mod_cast hq_le u
        have hq2_le : q2 ≤ 0 := by dsimp only [q2]; exact_mod_cast hq_le v
        have hs_gt : q1 * q2 < s ^ 2 := by dsimp only [q1, q2, s]; exact_mod_cast hlt
        have hs_ne : s ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by norm_num)] at hs_gt
          have : 0 ≤ q1 * q2 := mul_nonneg_of_nonpos_of_nonpos hq1_le hq2_le
          linarith
        have h11 : dotProduct zu ((G.adjMatrix ℝ).mulVec zu) = 4 * (-q1) := by
          have h := hzu_dot u hu
          rw [if_neg (G.loopless.irrefl u), zero_sub] at h
          exact h
        have h22 : dotProduct zv ((G.adjMatrix ℝ).mulVec zv) = 4 * (-q2) := by
          have h := hzv_dot v hv
          rw [if_neg (G.loopless.irrefl v), zero_sub] at h
          exact h
        have h12 : dotProduct zu ((G.adjMatrix ℝ).mulVec zv) = 4 * s := by
          have h := hzv_dot u hu
          have hcast : (if G.Adj u v then (4 : ℝ) else 0) -
              (ipInt B (vMask G e u) (vMask G e v) : ℝ) = s := by
            simp only [s]; push_cast; split_ifs <;> ring
          rw [hcast] at h
          exact h
        have h21 : dotProduct zv ((G.adjMatrix ℝ).mulVec zu) = 4 * s := by
          have h := hzu_dot v hv
          have hip_sym : ipInt B (vMask G e v) (vMask G e u) =
              ipInt B (vMask G e u) (vMask G e v) := by
            unfold ipInt
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [hB_sym]; ring
          have hadj_eq : (if G.Adj v u then (4 : ℝ) else 0) = if G.Adj u v then 4 else 0 := by
            simp [G.adj_comm]
          rw [hip_sym, hadj_eq] at h
          have hcast : (if G.Adj u v then (4 : ℝ) else 0) -
              (ipInt B (vMask G e u) (vMask G e v) : ℝ) = s := by
            simp only [s]; push_cast; split_ifs <;> ring
          rw [hcast] at h
          exact h
        let α : ℝ := if q1 = 0 then (q2 - 1) * s else s
        let β : ℝ := if q1 = 0 then 2 * s ^ 2 else q1
        have hz_orth : ∀ i : Fin 9, (G.adjMatrix ℝ).mulVec (α • zu + β • zv) (e i) = 0 := by
          intro i
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
          have h1 : (G.adjMatrix ℝ).mulVec zu (e i) = 0 := hzu_orth i
          have h2 : (G.adjMatrix ℝ).mulVec zv (e i) = 0 := hzv_orth i
          rw [h1, h2]
          simp
        have hz_quad : dotProduct (α • zu + β • zv) ((G.adjMatrix ℝ).mulVec (α • zu + β • zv)) =
            4 * (α ^ 2 * (-q1) + 2 * α * β * s + β ^ 2 * (-q2)) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            add_dotProduct, dotProduct_add, dotProduct_add]
          simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul]
          rw [h11, h12, h21, h22]
          ring
        have hz_neg : dotProduct (α • zu + β • zv) ((G.adjMatrix ℝ).mulVec (α • zu + β • zv)) < 0 := by
          rw [hz_quad]
          by_cases hq1z : q1 = 0
          · simp only [α, β, hq1z, ↓reduceIte]
            have hcalc : 4 * (((q2 - 1) * s) ^ 2 * -0 + 2 * ((q2 - 1) * s) * (2 * s ^ 2) * s +
                (2 * s ^ 2) ^ 2 * -q2) = -16 * (s ^ 2) ^ 2 := by ring
            rw [hcalc]
            have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs_ne
            nlinarith
          · simp only [α, β, hq1z, ↓reduceIte]
            have hq1_lt : q1 < 0 := lt_of_le_of_ne hq1_le hq1z
            nlinarith
        exact six_neg_from_orth G a V5 d hcap e he he_inj hd hV5 (α • zu + β • zv) hz_orth hz_neg
  refine ⟨?_, ?_, ?_⟩
  · intro u
    simp only [isValidMask, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, hq_le u⟩
    · simp only [noC3Single, List.all_eq_true, List.mem_finRange, true_implies,
        Bool.not_eq_true', Bool.and_eq_false_iff]
      intro i j
      by_contra h
      simp only [not_or, Bool.not_eq_false] at h
      obtain ⟨⟨hi, hj⟩, hij⟩ := h
      exact no_triangle tri ((testBit_vMask G e u i).mp hi).symm ((he i j).mpr hij) ((testBit_vMask G e u j).mp hj).symm
    · simp only [noC5Single, List.all_eq_true, List.mem_finRange, true_implies,
        Bool.not_eq_true', Bool.and_eq_false_iff]
      intro i j
      by_contra h
      simp only [not_or, Bool.not_eq_false, bne_iff_ne] at h
      obtain ⟨⟨⟨hij, hi⟩, hj⟩, hp3⟩ := h
      simp only [hasP3, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        bne_iff_ne] at hp3
      obtain ⟨x, y, ⟨⟨⟨⟨⟨⟨⟨hxi, hxj⟩, hyi⟩, hyj⟩, hxy⟩, hix⟩, hxy_adj⟩, hyj_adj⟩⟩ := hp3
      have hiu : G.Adj (e i) u := (testBit_vMask G e u i).mp hi
      have hju : G.Adj (e j) u := (testBit_vMask G e u j).mp hj
      have h1 : G.Adj (e i) (e x) := (he i x).mpr hix
      have h2 : G.Adj (e x) (e y) := (he x y).mpr hxy_adj
      have h3 : G.Adj (e y) (e j) := (he y j).mpr hyj_adj
      have hnodup : [u, e i, e x, e y, e j].Nodup := by
        have hui : u ≠ e i := hiu.ne.symm
        have huj : u ≠ e j := hju.ne.symm
        have hu_x : u ≠ e x := fun h => no_triangle tri h2 h3 (h ▸ hju.symm)
        have hu_y : u ≠ e y := fun h => no_triangle tri h1 h2 (h ▸ hiu)
        simp [hui, hu_x, hu_y, huj, he_inj.ne hxi.symm, he_inj.ne hyi.symm,
          he_inj.ne hij, he_inj.ne hxy, he_inj.ne hxj, he_inj.ne hyj]
      exact no5 u ⟨e i, e x, e y, e j, hnodup, hiu.symm, h1, h2, h3, hju⟩
  · intro u v huv
    simp only [canAdjMask, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [List.all_eq_true, List.mem_finRange, true_implies,
        Bool.not_eq_true', Bool.and_eq_false_iff]
      intro i
      by_contra h
      simp only [not_or, Bool.not_eq_false] at h
      exact no_triangle tri huv ((testBit_vMask G e v i).mp h.2).symm ((testBit_vMask G e u i).mp h.1).symm
    · simp only [List.all_eq_true, List.mem_finRange, true_implies,
        Bool.not_eq_true', Bool.and_eq_false_iff]
      intro i j
      by_contra h
      simp only [not_or, Bool.not_eq_false] at h
      obtain ⟨⟨hi, hj⟩, hp2⟩ := h
      simp only [hasP2, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        bne_iff_ne] at hp2
      obtain ⟨x, ⟨⟨⟨hxi, hxj⟩, hix⟩, hxj_adj⟩⟩ := hp2
      have hiu : G.Adj (e i) u := (testBit_vMask G e u i).mp hi
      have hjv : G.Adj (e j) v := (testBit_vMask G e v j).mp hj
      have h1 : G.Adj (e i) (e x) := (he i x).mpr hix
      have h2 : G.Adj (e x) (e j) := (he x j).mpr hxj_adj
      have hui : u ≠ e i := hiu.ne.symm
      have hvj : v ≠ e j := hjv.ne.symm
      have hij : i ≠ j := fun h => no_triangle tri huv (h ▸ hjv.symm) hiu.symm
      have huv_ei : v ≠ e i := fun h => no_triangle tri h1 h2 (h ▸ hjv.symm)
      have huv_ej : u ≠ e j := fun h => no_triangle tri h1 h2 (h ▸ hiu)
      have hux : u ≠ e x := fun h => no_triangle tri (h ▸ huv) hjv.symm h2
      have hvx : v ≠ e x := fun h => no_triangle tri huv (h ▸ h1.symm) hiu.symm
      have hnodup : [u, v, e j, e x, e i].Nodup := by
        simp [huv.ne, huv_ej, hux, hui, hvj, hvx, huv_ei,
          he_inj.ne hxj.symm, he_inj.ne hij.symm, he_inj.ne hxi]
      exact no5 u ⟨v, e j, e x, e i, hnodup, huv, hjv.symm, h2.symm, h1.symm, hiu⟩
    · have h := hschur u v huv.ne
      simpa [huv] using h
  · intro u v huv hna
    simp only [canNonAdjMask, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · simp only [noNonAdjC5, List.all_eq_true, List.mem_finRange, true_implies,
        Bool.not_eq_true', Bool.and_eq_false_iff]
      intro c
      by_contra h
      simp only [not_or, Bool.not_eq_false, List.any_eq_true, List.mem_finRange,
        true_and, Bool.and_eq_true] at h
      obtain ⟨⟨hcu, hcv⟩, x, y, ⟨⟨hxu, hyv⟩, hxy⟩⟩ := h
      have hacu : G.Adj (e c) u := (testBit_vMask G e u c).mp hcu
      have hacv : G.Adj (e c) v := (testBit_vMask G e v c).mp hcv
      have haxu : G.Adj (e x) u := (testBit_vMask G e u x).mp hxu
      have hayv : G.Adj (e y) v := (testBit_vMask G e v y).mp hyv
      have haxy : G.Adj (e x) (e y) := (he x y).mpr hxy
      have hnodup : [u, e c, v, e y, e x].Nodup := by
        have huc : u ≠ e c := hacu.ne.symm
        have hvc : v ≠ e c := hacv.ne.symm
        have hux : u ≠ e x := haxu.ne.symm
        have hvy : v ≠ e y := hayv.ne.symm
        have hcy : e c ≠ e y := fun h => no_triangle tri (h ▸ haxy) hacu haxu
        have hcx : e c ≠ e x := fun h => no_triangle tri (h ▸ haxy) hayv hacv
        have huy : u ≠ e y := fun h => no_triangle tri (h ▸ hacu) hayv hacv
        have hvx : v ≠ e x := fun h => no_triangle tri (h ▸ hacv) haxu hacu
        simp [huc, huv, huy, hux, hvc.symm, hcy, hcx, hvy, hvx, haxy.ne.symm]
      exact no5 u ⟨e c, v, e y, e x, hnodup, hacu.symm, hacv, hayv.symm, haxy.symm, haxu⟩
    · have h := hschur u v huv
      simp only [hna, ↓reduceIte, zero_sub, neg_sq] at h
      exact h

private lemma common_nb_no_c5
    {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (a : Array ℕ) (tri : G.CliqueFree 3)
    (no5 : ∀ v : V, ¬ ∃ b c d f : V, [v, b, c, d, f].Nodup ∧
      G.Adj v b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d f ∧ G.Adj f v)
    (e : Fin 9 → V) (he : ∀ i j : Fin 9, G.Adj (e i) (e j) ↔ aBit a i j = true)
    {u w v : V} (huw : G.Adj u w) (huv : G.Adj u v) (hwv : w ≠ v) :
    noCommonNbC5 a (vMask G e w) (vMask G e v) = true := by
  have hna : ¬ G.Adj w v := fun h => no_triangle tri huw h huv
  simp only [noCommonNbC5, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.not_eq_true', Bool.and_eq_false_iff]
  intro x y
  by_contra h
  simp only [not_or, Bool.not_eq_false] at h
  obtain ⟨⟨hxw, hyv⟩, hxy⟩ := h
  have haxw : G.Adj (e x) w := (testBit_vMask G e w x).mp hxw
  have hayv : G.Adj (e y) v := (testBit_vMask G e v y).mp hyv
  have haxy : G.Adj (e x) (e y) := (he x y).mpr hxy
  have hnodup : [u, w, e x, e y, v].Nodup := by
    have hux : u ≠ e x := fun h => no_triangle tri haxy hayv (h ▸ huv)
    have huy : u ≠ e y := fun h => no_triangle tri haxy.symm haxw (h ▸ huw)
    have hwy : w ≠ e y := fun h => hna (h ▸ hayv)
    have hvx : v ≠ e x := fun h => hna (h ▸ haxw).symm
    simp [huw.ne, hux, huy, huv.ne, haxw.ne.symm, hwy, hwv, haxy.ne, hvx.symm, hayv.ne]
  exact no5 u ⟨w, e x, e y, v, hnodup, huw, haxw.symm, haxy, hayv, huv.symm⟩

private inductive SplitTree where
  | leaf (col : Array (Fin 5))
  | leafFlex (c1 c2 : Fin 5) (col : Array (Fin 5))
  | branch (p : ℕ) (pres : SplitTree) (abs : SplitTree)

private def getBool2 (M : Array (Array Bool)) (i j : ℕ) : Bool :=
  ((M[i]?).getD #[]).getD j false

private def checkTree (adjM nonAdjM commM : Array (Array Bool))
    (useFlex : Bool) (flexIdx : ℕ) (cur : List ℕ) : SplitTree → Bool
  | .leaf col =>
      cur.all fun i => cur.all fun j =>
        !getBool2 adjM i j || c5Adj (col.getD i 0) (col.getD j 0)
  | .leafFlex c1 c2 col =>
      useFlex &&
      !getBool2 adjM flexIdx flexIdx &&
      cur.all (fun i =>
        if i == flexIdx then true
        else
          (!getBool2 adjM flexIdx i || c5Adj c1 (col.getD i 0) || c5Adj c2 (col.getD i 0)) &&
          cur.all fun j =>
            if j == flexIdx then true
            else
              (!getBool2 adjM i j || c5Adj (col.getD i 0) (col.getD j 0)) &&
              (!getBool2 commM i j ||
                (c5Adj c1 (col.getD i 0) && c5Adj c1 (col.getD j 0)) ||
                (c5Adj c2 (col.getD i 0) && c5Adj c2 (col.getD j 0))))
  | .branch p pres abs =>
      checkTree adjM nonAdjM commM useFlex flexIdx
        (cur.filter fun i => i == p || getBool2 adjM p i || getBool2 nonAdjM p i) pres &&
      checkTree adjM nonAdjM commM useFlex flexIdx (cur.filter fun i => i != p) abs

private lemma evalTree
    {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (idx : V → ℕ) (adjM nonAdjM commM : Array (Array Bool))
    (useFlex : Bool) (flexIdx : ℕ)
    (hadj : ∀ u v : V, G.Adj u v → getBool2 adjM (idx u) (idx v) = true)
    (hnonadj : ∀ u v : V, u ≠ v → ¬ G.Adj u v → getBool2 nonAdjM (idx u) (idx v) = true)
    (hcomm : useFlex = true → ∀ u w v : V, idx u = flexIdx → G.Adj u w → G.Adj u v → w ≠ v →
      getBool2 commM (idx w) (idx v) = true)
    (cur : List ℕ) (t : SplitTree)
    (hcur : ∀ u : V, idx u ∈ cur)
    (hcheck : checkTree adjM nonAdjM commM useFlex flexIdx cur t = true) :
    ∃ f : V → Fin 5, ∀ u v, G.Adj u v → (f v = f u + 1 ∨ f u = f v + 1) := by
  induction t generalizing cur with
  | leaf col =>
    refine ⟨fun u => col.getD (idx u) 0, ?_⟩
    intro u v huv
    simp only [checkTree, List.all_eq_true] at hcheck
    have h1 := hcheck (idx u) (hcur u) (idx v) (hcur v)
    rw [hadj u v huv] at h1
    simpa [c5Adj, decide_eq_true_eq] using h1
  | leafFlex c1 c2 col =>
    classical
    let baseF : V → Fin 5 := fun u => col.getD (idx u) 0
    refine ⟨fun u => if idx u = flexIdx then
        (if ∃ w : V, G.Adj u w ∧ c5Adj c1 (baseF w) = false then c2 else c1)
      else baseF u, ?_⟩
    simp only [checkTree, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hcheck
    obtain ⟨⟨huf_true, hno_self⟩, hall⟩ := hcheck
    have hstep : ∀ u v : V, G.Adj u v → idx u = flexIdx →
        c5Adj (if ∃ w : V, G.Adj u w ∧ c5Adj c1 (baseF w) = false then c2 else c1) (baseF v) = true := by
      intro u v huv huf
      have hvf : idx v ≠ flexIdx := by
        intro hvf
        have := hadj u v huv
        rw [huf, hvf, hno_self] at this
        exact Bool.false_ne_true this
      have hvi := hall (idx v) (hcur v)
      simp only [beq_iff_eq, hvf, ↓reduceIte, Bool.and_eq_true] at hvi
      by_cases hex : ∃ w : V, G.Adj u w ∧ c5Adj c1 (baseF w) = false
      · rw [if_pos hex]
        obtain ⟨w, huw, hw1⟩ := hex
        have hwf : idx w ≠ flexIdx := by
          intro hwf
          have := hadj u w huw
          rw [huf, hwf, hno_self] at this
          exact Bool.false_ne_true this
        by_cases hwv : w = v
        · subst hwv
          have h1 := hvi.1
          have hfu : getBool2 adjM flexIdx (idx w) = true := by
            rw [← huf]; exact hadj u w huw
          rw [hfu] at h1
          simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
          rcases h1 with h1 | h2
          · change c5Adj c1 (baseF w) = true at h1
            rw [hw1] at h1
            exact False.elim (Bool.false_ne_true h1)
          · exact h2
        · have hc_wv := hcomm huf_true u w v huf huw huv hwv
          have hwi := hall (idx w) (hcur w)
          simp only [beq_iff_eq, hwf, ↓reduceIte, Bool.and_eq_true] at hwi
          have hpair := List.all_eq_true.mp hwi.2 (idx v) (hcur v)
          simp only [hvf, ↓reduceIte, Bool.and_eq_true] at hpair
          have h2 := hpair.2
          rw [hc_wv] at h2
          simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at h2
          rcases h2 with ⟨hw1', _⟩ | ⟨_, hv2⟩
          · change c5Adj c1 (baseF w) = true at hw1'
            rw [hw1] at hw1'
            exact False.elim (Bool.false_ne_true hw1')
          · exact hv2
      · rw [if_neg hex]
        push Not at hex
        have := hex v huv
        cases hc : c5Adj c1 (baseF v)
        · exact absurd hc this
        · rfl
    intro u v huv
    by_cases huf : idx u = flexIdx
    · have hvf : idx v ≠ flexIdx := by
        intro hvf
        have := hadj u v huv
        rw [huf, hvf, hno_self] at this
        exact Bool.false_ne_true this
      simp only [huf, hvf, ↓reduceIte]
      have hres := hstep u v huv huf
      simpa [c5Adj, decide_eq_true_eq] using hres
    · by_cases hvf : idx v = flexIdx
      · simp only [huf, hvf, ↓reduceIte]
        have hres := hstep v u huv.symm hvf
        have hres' : baseF u = (if ∃ w, G.Adj v w ∧ c5Adj c1 (baseF w) = false then c2 else c1) + 1 ∨
            (if ∃ w, G.Adj v w ∧ c5Adj c1 (baseF w) = false then c2 else c1) = baseF u + 1 := by
          simpa [c5Adj, decide_eq_true_eq] using hres
        exact hres'.symm
      · simp only [huf, hvf, ↓reduceIte]
        have hui := hall (idx u) (hcur u)
        simp only [beq_iff_eq, huf, ↓reduceIte, Bool.and_eq_true] at hui
        have hpair := List.all_eq_true.mp hui.2 (idx v) (hcur v)
        simp only [hvf, ↓reduceIte, Bool.and_eq_true] at hpair
        have h1 := hpair.1
        rw [hadj u v huv] at h1
        simpa [baseF, c5Adj, decide_eq_true_eq] using h1
  | branch p pres abs ih_pres ih_abs =>
    simp only [checkTree, Bool.and_eq_true] at hcheck
    by_cases hp : ∃ w : V, idx w = p
    · obtain ⟨w, hw⟩ := hp
      apply ih_pres (cur.filter fun i => i == p || getBool2 adjM p i || getBool2 nonAdjM p i)
      · intro u
        simp only [List.mem_filter, hcur u, true_and, Bool.or_eq_true, beq_iff_eq]
        by_cases hwu : w = u
        · left; left; rw [← hwu, hw]
        · by_cases hadj_wu : G.Adj w u
          · left; right; rw [← hw]; exact hadj w u hadj_wu
          · right; rw [← hw]; exact hnonadj w u hwu hadj_wu
      · exact hcheck.1
    · push Not at hp
      apply ih_abs (cur.filter fun i => i != p)
      · intro u
        simp only [List.mem_filter, hcur u, true_and, bne_iff_ne]
        exact hp u
      · exact hcheck.2

private lemma solve_anchor_via_tree
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Array ℕ) (B : Array (Array ℤ)) (V5 : Array (Array ℤ)) (d : Fin 5 → ℤ)
    (valid : Array ℕ) (adjM nonAdjM commM : Array (Array Bool))
    (useFlex : Bool) (flexIdx : ℕ) (tree : SplitTree)
    (tri : G.CliqueFree 3)
    (no5 : ∀ v : V, ¬ ∃ b c d f : V, [v, b, c, d, f].Nodup ∧
      G.Adj v b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d f ∧ G.Adj f v)
    (hcap : {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5)
    (e : Fin 9 → V) (he : ∀ i j : Fin 9, G.Adj (e i) (e j) ↔ aBit a i j = true)
    (hinj_rows : ∀ i j : Fin 9, (∀ k : Fin 9, aBit a i k = aBit a j k) → i = j)
    (hB_sym : ∀ i j : Fin 9, bInt B i j = bInt B j i)
    (hAB : ∀ i j : Fin 9, (∑ k : Fin 9, aInt a i k * bInt B k j) = if i = j then 4 else 0)
    (hd : ∀ k : Fin 5, d k < 0)
    (hV5 : ∀ k l : Fin 5,
      (∑ i : Fin 9, ∑ j : Fin 9, v5Int V5 k i * aInt a i j * v5Int V5 l j) =
      if k = l then d k else 0)
    (hA_diag : ∀ i : Fin 9, aBit a i i = false)
    (hvalid_mem : (List.range 512).all (fun m => !isValidMask a B m || valid.toList.contains m) = true)
    (hadj_tbl : (List.range valid.size).all (fun i => (List.range valid.size).all fun j =>
      !canAdjMask a B (valid.getD i 0) (valid.getD j 0) || getBool2 adjM i j) = true)
    (hnonadj_tbl : (List.range valid.size).all (fun i => (List.range valid.size).all fun j =>
      !canNonAdjMask a B (valid.getD i 0) (valid.getD j 0) || getBool2 nonAdjM i j) = true)
    (hcomm_tbl : (if useFlex then (List.range valid.size).all (fun i => (List.range valid.size).all fun j =>
      !(canAdjMask a B (valid.getD flexIdx 0) (valid.getD i 0) &&
        canAdjMask a B (valid.getD flexIdx 0) (valid.getD j 0) &&
        canNonAdjMask a B (valid.getD i 0) (valid.getD j 0) &&
        noCommonNbC5 a (valid.getD i 0) (valid.getD j 0)) || getBool2 commM i j) else true) = true)
    (hcheck : checkTree adjM nonAdjM commM useFlex flexIdx (List.range valid.size) tree = true) :
    ∃ f : V → Fin 5, ∀ u v, G.Adj u v → (f v = f u + 1 ∨ f u = f v + 1) := by
  have he_inj : Function.Injective e := by
    intro i j hij
    apply hinj_rows i j
    intro k
    have h1 : G.Adj (e i) (e k) ↔ G.Adj (e j) (e k) := by rw [hij]
    rw [he i k, he j k] at h1
    exact Bool.eq_iff_iff.mpr h1
  obtain ⟨hval, hadj, hnonadj⟩ :=
    anchor_valid_and_compat G a B V5 d tri no5 hcap e he he_inj hB_sym hAB hd hV5 hA_diag
  let idx : V → ℕ := fun u => valid.toList.idxOf (vMask G e u)
  have hmem_list : ∀ u : V, vMask G e u ∈ valid.toList := by
    intro u
    have h1 := List.all_eq_true.mp hvalid_mem (vMask G e u) (List.mem_range.mpr (vMask_lt G e u))
    rw [hval u] at h1
    simpa [List.contains_iff_mem] using h1
  have hidx_lt : ∀ u : V, idx u < valid.size := by
    intro u
    have h := List.idxOf_lt_length_of_mem (hmem_list u)
    simpa [idx] using h
  have hgetD : ∀ u : V, valid.getD (idx u) 0 = vMask G e u := by
    intro u
    have hlt := hidx_lt u
    have h1 : valid.getD (idx u) 0 = valid[idx u] := by
      simp [Array.getD, hlt]
    rw [h1]
    have h2 : valid[idx u] = valid.toList[idx u]'(by simpa using hlt) := rfl
    rw [h2]
    exact List.getElem_idxOf (by simpa using hlt)
  apply evalTree G idx adjM nonAdjM commM useFlex flexIdx ?_ ?_ ?_ (List.range valid.size) tree ?_ hcheck
  · intro u v huv
    have h1 := List.all_eq_true.mp hadj_tbl (idx u) (List.mem_range.mpr (hidx_lt u))
    have h2 := List.all_eq_true.mp h1 (idx v) (List.mem_range.mpr (hidx_lt v))
    rw [hgetD u, hgetD v, hadj u v huv] at h2
    simpa using h2
  · intro u v huv hna
    have h1 := List.all_eq_true.mp hnonadj_tbl (idx u) (List.mem_range.mpr (hidx_lt u))
    have h2 := List.all_eq_true.mp h1 (idx v) (List.mem_range.mpr (hidx_lt v))
    rw [hgetD u, hgetD v, hnonadj u v huv hna] at h2
    simpa using h2
  · intro huf_true u w v huf huw huv hwv
    rw [huf_true, if_pos rfl] at hcomm_tbl
    have hna : ¬ G.Adj w v := fun h => no_triangle tri huw h huv
    have h1 := List.all_eq_true.mp hcomm_tbl (idx w) (List.mem_range.mpr (hidx_lt w))
    have h2 := List.all_eq_true.mp h1 (idx v) (List.mem_range.mpr (hidx_lt v))
    have hget_f : valid.getD flexIdx 0 = vMask G e u := by rw [← huf, hgetD u]
    rw [hget_f, hgetD w, hgetD v, hadj u w huw, hadj u v huv, hnonadj w v hwv hna,
      common_nb_no_c5 a tri no5 e he huw huv hwv] at h2
    simpa using h2
  · intro u
    exact List.mem_range.mpr (hidx_lt u)


-- Anchor H2[0]
private def arr0 : Array ℕ := #[66,5,10,20,40,80,33,256,128]
private def matB0 : Array (Array ℤ) := #[
  #[-2, 2, 2, -2, -2, 2, 2, 0, 0],
  #[2, -2, 2, 2, -2, -2, 2, 0, 0],
  #[2, 2, -2, 2, 2, -2, -2, 0, 0],
  #[-2, 2, 2, -2, 2, 2, -2, 0, 0],
  #[-2, -2, 2, 2, -2, 2, 2, 0, 0],
  #[2, -2, -2, 2, 2, -2, 2, 0, 0],
  #[2, 2, -2, -2, 2, 2, -2, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 4],
  #[0, 0, 0, 0, 0, 0, 0, 4, 0]
]
private def matV0 : Array (Array ℤ) := #[
  #[-1, 1, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, -1, 1, 0, 0, 0, 0, 0],
  #[-1, 0, 1, 0, -1, 1, 0, 0, 0],
  #[-1, -1, 1, 1, -1, -1, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, -1, 1]
]
private def diag0 : Fin 5 → ℤ := fun k => match k with | ⟨0, _⟩ => -2 | ⟨1, _⟩ => -2 | ⟨2, _⟩ => -2 | ⟨3, _⟩ => -2 | ⟨4, _⟩ => -2
private def valid0 : Array ℕ := #[0,1,2,4,5,8,10,16,20,32,33,40,64,66,80,128,129,130,132,133,136,138,144,148,160,161,168,192,194,208,256,257,258,260,261,264,266,272,276,288,289,296,320,322,336]
private def adjM0 : Array (Array Bool) := #[
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false],
  #[false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false],
  #[false,false,false,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,false,false,false,true,true,false,false,false,false,false,false],
  #[false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,false],
  #[false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,false,false,false,true,false,false,false,true,false,true,false,false,false],
  #[false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,false,false,false],
  #[false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,false,true],
  #[false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true],
  #[false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true],
  #[false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,true,false,false,false,false],
  #[false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,true,true,true,false,false,false,false,true,false,true],
  #[false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,true,true,true,true,false,false,false,false],
  #[false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,true,false,false,false,true,false,true,true,true,false],
  #[false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,false,false,false,false,true,false,false],
  #[false,false,false,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,false,false,true,false,false,false,false,true,false,true],
  #[false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false],
  #[false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false],
  #[false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true,false,false,false,true,true,false,false,false,true,true,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,true,false,false],
  #[false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,false,false,true,false,true,false,false,false],
  #[false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,true,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,true,false,true,false,false,true,false,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,true,false,false,false,true,true,false,false,false,false,false,false,true,true,false,true,true,false,false,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,true,true,false,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,true,false,false,true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,true,true,true,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
]
private def nonAdjM0 : Array (Array Bool) := #[
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true],
  #[true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,false,true],
  #[true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true],
  #[true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true,true,true,false,false,true,true,true,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true],
  #[true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,false,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false],
  #[true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false],
  #[true,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false],
  #[true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true],
  #[true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,true,false,true,true,true,true,true,false,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,false,false],
  #[true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,false,false,true,true,true,false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false],
  #[true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,false,true,true,true,true,false,true,false,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,false,true,true,true,false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,false,true,true,false,false,true,true,true,true,true,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false],
  #[true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true,false,true,false,false,true,true,false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,false,false,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false],
  #[true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false],
  #[true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,false,true,true,true,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[true,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true,false,false,true,true,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,false,true,true,true,true,false,false,false,true,true,true,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false],
  #[true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,false,true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,false,true,true,false,false,false,true,true,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true,true,true,true,true,false,false,false],
  #[true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,false,false,true,true,true,false,true,false,true,true,true,true],
  #[true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,false,true,true,true,true,false,true,false,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,false,false,true,true,true,true,false,false,false,false],
  #[true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,true,false,false,true,true,false,false,true,true,true,true,true,false],
  #[true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,true,true,false,false,true,false,true,true,true,false],
  #[true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,false,false,true,true,true],
  #[true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,false,false,true,true,true,false,false,false],
  #[true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,false,false,true,true,true,false,false,false],
  #[true,true,true,true,true,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true,true,true,false,false,false],
  #[true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,true,false,true,true,false,true,true,true,true,false,false,false,true,true,true],
  #[true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,true,true,true,false,false,false,false,true,true,true],
  #[true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true,false,false,false,true,true,false,false,false,true,true,true]
]
private def commM0 : Array (Array Bool) := #[]
private def tree0 : SplitTree :=
  .branch 40
    (
    .branch 33
      (
      .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1,1,0,0,0,0,4,4,0,0,0,0]
      )
      (
      .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,3,0,0,0,0,0,0,3,0,0,0,0,0,0,0,4,4,0,0,4,2,0,0,0,4,4,2,0,0,0]
      )
    )
    (
    .branch 41
      (
      .branch 31
        (
        .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,3,0,0,0,0,0,0,0,0,0,0,0,3,0,0,2,4,0,0,0,2,0,0,0,2,0,2,0,0,0]
        )
        (
        .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,1,0,0,1,0,0,0,0,0,0,0,0,3,0,0,2,0,0,0,0,2,0,0,0,2,0,2,0,0,0]
        )
      )
      (
      .branch 38
        (
        .branch 31
          (
          .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4,0,1,1,0,0,1,1,0,0,0,0,0,0]
          )
          (
          .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,2,0,0,0,0,0,0,0,0,2,0,0,0,0,0,1,0,0,1,1,0,0,1,1,0,0,0,3,0,3]
          )
        )
        (
        .branch 34
          (
          .branch 37
            (
            .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4,0,1,1,0,0,1,0,0,0,0,0,0,0]
            )
            (
            .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,1,1,0,1,1,0,0,0,0,4,0,0,0,0,0]
            )
          )
          (
          .branch 43
            (
            .branch 35
              (
              .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0]
              )
              (
              .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,4,0,0,1,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,3]
              )
            )
            (
            .branch 36
              (
              .branch 39
                (
                .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0]
                )
                (
                .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,4,4,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0]
                )
              )
              (
              .branch 44
                (
                .branch 32
                  (
                  .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,3]
                  )
                  (
                  .leaf #[0,4,0,1,1,2,0,1,1,2,4,2,3,0,3,2,4,0,0,0,2,0,0,0,0,0,0,0,0,0,3,0,0,1,0,0,0,3,0,0,0,0,3,0,3]
                  )
                )
                (
                .branch 33
                  (
                  .branch 26
                    (
                    .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,2,0,0,0,0,2,0,0,0,2,0,2,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,3,0,0]
                    )
                    (
                    .branch 42
                      (
                      .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,2,0,0,0,0,2,0,0,0,2,0,0,0,0,0,1,0,0,1,0,0,0,1,0,0,0,0,3,0,0]
                      )
                      (
                      .branch 24
                        (
                        .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,0,0]
                        )
                        (
                        .branch 37
                          (
                          .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4,0,1,0,0,0,1,0,0,0,0,0,0,0]
                          )
                          (
                          .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,1,1,0,1,0,0,0,0,0,4,0,0,0,0,0]
                          )
                        )
                      )
                    )
                  )
                  (
                  .branch 31
                    (
                    .branch 37
                      (
                      .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4,0,0,0,0,0,1,0,0,0,0,0,0,0]
                      )
                      (
                      .branch 20
                        (
                        .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
                        )
                        (
                        .leaf #[0,4,0,1,1,2,0,3,1,2,4,2,3,0,3,3,0,0,0,0,0,0,3,0,0,0,0,3,0,3,4,4,0,0,0,2,0,0,0,4,0,0,0,0,0]
                        )
                      )
                    )
                    (
                    .branch 28
                      (
                      .branch 20
                        (
                        .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
                        )
                        (
                        .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,0,0,0,0,0,0,0,3,0,0,0,0,0,0,3,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0]
                        )
                      )
                      (
                      .branch 29
                        (
                        .branch 17
                          (
                          .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,0,0,0,0,0,0,0,3,0,0,0,0,0,0,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
                          )
                          (
                          .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,1,0,0,1,0,0,0,1,1,0,0,0,3,0,3,2,0,0,0,0,2,0,0,0,0,0,0,0,0,0]
                          )
                        )
                        (
                        .branch 26
                          (
                          .branch 17
                            (
                            .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,0,0,0,0,0,0,0,0,0,2,0,2,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
                            )
                            (
                            .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,2,4,0,0,0,2,2,0,0,2,4,2,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,3,0,0]
                            )
                          )
                          (
                          .branch 25
                            (
                            .branch 20
                              (
                              .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,2,4,0,0,0,2,0,0,0,4,4,0,0,0,0,3,0,0,0,0,0,0,3,0,0,0,0,0,0,0]
                              )
                              (
                              .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,4,4,0,1,1,0,0,0,0,4,4,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0]
                              )
                            )
                            (
                            .branch 39
                              (
                              .branch 17
                                (
                                .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0]
                                )
                                (
                                .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,1,0,0,1,0,0,0,1,1,0,0,0,3,0,0,2,0,0,0,0,2,0,0,0,2,0,0,0,0,0]
                                )
                              )
                              (
                              .branch 21
                                (
                                .branch 27
                                  (
                                  .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
                                  )
                                  (
                                  .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
                                  )
                                )
                                (
                                .branch 20
                                  (
                                  .branch 27
                                    (
                                    .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
                                    )
                                    (
                                    .branch 17
                                      (
                                      .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
                                      )
                                      (
                                      .leaf #[0,4,0,1,1,2,0,1,1,2,4,2,3,0,3,2,4,0,0,0,2,0,0,0,2,0,0,0,0,0,3,0,0,0,0,0,0,3,0,0,0,0,3,0,0]
                                      )
                                    )
                                  )
                                  (
                                  .branch 37
                                    (
                                    .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,4,4,2,0,0,0,0,0,0,4,0,0,0,0,0,3,0,0,0,0,0,0,3,0,0,0,0,0,0,0]
                                    )
                                    (
                                    .branch 42
                                      (
                                      .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,1,1,0,1,1,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0]
                                      )
                                      (
                                      .branch 17
                                        (
                                        .branch 24
                                          (
                                          .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
                                          )
                                          (
                                          .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
                                          )
                                        )
                                        (
                                        .branch 24
                                          (
                                          .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,1,1,0,1,1,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
                                          )
                                          (
                                          .branch 27
                                            (
                                            .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,1,0,0,1,0,0,0,1,1,0,0,0,3,0,0,2,0,0,0,0,2,0,0,0,0,0,0,0,0,0]
                                            )
                                            (
                                            .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,1,4,0,1,1,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
                                            )
                                          )
                                        )
                                      )
                                    )
                                  )
                                )
                              )
                            )
                          )
                        )
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )

private lemma arr0_inj_rows : ∀ i j : Fin 9, (∀ k : Fin 9, aBit arr0 i k = aBit arr0 j k) → i = j := by decide
private lemma arr0_B_sym : ∀ i j : Fin 9, bInt matB0 i j = bInt matB0 j i := by decide
private lemma arr0_AB : ∀ i j : Fin 9, (∑ k : Fin 9, aInt arr0 i k * bInt matB0 k j) = if i = j then 4 else 0 := by decide
private lemma arr0_hd : ∀ k : Fin 5, diag0 k < 0 := by decide
private lemma arr0_V5 : ∀ k l : Fin 5, (∑ i : Fin 9, ∑ j : Fin 9, v5Int matV0 k i * aInt arr0 i j * v5Int matV0 l j) = if k = l then diag0 k else 0 := by decide
private lemma arr0_diag : ∀ i : Fin 9, aBit arr0 i i = false := by decide
private lemma arr0_valid_mem : (List.range 512).all (fun m => !isValidMask arr0 matB0 m || valid0.toList.contains m) = true := by decide +kernel
private lemma arr0_adj_tbl : (List.range valid0.size).all (fun i => (List.range valid0.size).all fun j => !canAdjMask arr0 matB0 (valid0.getD i 0) (valid0.getD j 0) || getBool2 adjM0 i j) = true := by decide +kernel
private lemma arr0_nonadj_tbl : (List.range valid0.size).all (fun i => (List.range valid0.size).all fun j => !canNonAdjMask arr0 matB0 (valid0.getD i 0) (valid0.getD j 0) || getBool2 nonAdjM0 i j) = true := by decide +kernel
private lemma arr0_comm_tbl : (if false then (List.range valid0.size).all (fun i => (List.range valid0.size).all fun j => !(canAdjMask arr0 matB0 (valid0.getD 0 0) (valid0.getD i 0) && canAdjMask arr0 matB0 (valid0.getD 0 0) (valid0.getD j 0) && canNonAdjMask arr0 matB0 (valid0.getD i 0) (valid0.getD j 0) && noCommonNbC5 arr0 (valid0.getD i 0) (valid0.getD j 0)) || getBool2 commM0 i j) else true) = true := by decide +kernel
private lemma arr0_tree_ok : checkTree adjM0 nonAdjM0 commM0 false 0 (List.range valid0.size) tree0 = true := by decide +kernel


-- Anchor H2[1]
private def arr1 : Array ℕ := #[322,5,10,20,40,80,33,256,129]
private def matB1 : Array (Array ℤ) := #[
  #[-2, 2, 2, -2, -2, 2, 2, 2, 0],
  #[2, -2, 2, 2, -2, -2, 2, -2, 0],
  #[2, 2, -2, 2, 2, -2, -2, -2, 0],
  #[-2, 2, 2, -2, 2, 2, -2, 2, 0],
  #[-2, -2, 2, 2, -2, 2, 2, 2, 0],
  #[2, -2, -2, 2, 2, -2, 2, -2, 0],
  #[2, 2, -2, -2, 2, 2, -2, -2, 0],
  #[2, -2, -2, 2, 2, -2, -2, -2, 4],
  #[0, 0, 0, 0, 0, 0, 0, 4, 0]
]
private def matV1 : Array (Array ℤ) := #[
  #[-1, 1, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, -1, 1, 0, 0, 0, 0, 0],
  #[-1, 0, 1, 0, -1, 1, 0, 0, 0],
  #[-1, -1, 1, 1, -1, -1, 1, 0, 0],
  #[-1, 1, 1, -1, -1, 1, 1, 1, -2]
]
private def diag1 : Fin 5 → ℤ := fun k => match k with | ⟨0, _⟩ => -2 | ⟨1, _⟩ => -2 | ⟨2, _⟩ => -2 | ⟨3, _⟩ => -2 | ⟨4, _⟩ => -2
private def valid1 : Array ℕ := #[0,1,2,4,5,8,10,16,20,32,33,40,64,66,80,128,129,132,133,136,144,148,160,161,168,256,258,264,266,272,320,322,336]
private def adjM1 : Array (Array Bool) := #[
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,true,false],
  #[false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false],
  #[false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,true,false],
  #[false,false,false,true,false,false,false,true,true,false,false,false,false,false,false,true,false,true,true,false,true,true,false,false,false,false,false,false,false,true,false,false,false],
  #[false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,true,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,true,false,false,false,true,false,false,true,true,true,false,false,true,false,false,false,false,false],
  #[false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,true,false,false,false,false],
  #[false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true],
  #[false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true],
  #[false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,false,true,false,false,true],
  #[false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false],
  #[false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,false,true],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true],
  #[false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,true,false,false],
  #[false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,true,true,false],
  #[false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true],
  #[false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false,false,false],
  #[false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false],
  #[false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,true,false],
  #[false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false],
  #[false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,false,true,true,true,false,false,false,false,false,false,false,false,false],
  #[false,false,false,true,false,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,true,true,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false],
  #[false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,true,true,false,false,false,true,true,true,false,false,false,false,false,false,false,false],
  #[false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,true,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false]
]
private def nonAdjM1 : Array (Array Bool) := #[
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true],
  #[true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,true,false,true],
  #[true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,false,false,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false],
  #[true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false],
  #[true,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,false],
  #[true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,false,true,false,true,false,false,false,false,true,false,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,false,false,false,true,true,false],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false],
  #[true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,true,false,false,true,false,false,false,true,true,false],
  #[true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,false,false,false,false,false,true,false,false],
  #[true,true,true,true,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false,true,false,false,true,true,true,false,false,false,false,false,true,true,false],
  #[true,true,false,true,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true,false,true,true,false,false,false,false,true,false,false,false,false,true,false],
  #[true,true,true,true,true,false,false,true,true,true,true,false,true,false,true,true,true,true,true,false,true,true,false,false,false,false,true,false,false,false,true,true,false],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false,false,true,true,true,false,true,false,false,false,true,true,false],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,false,true,false,false,false,false,false,false],
  #[true,true,true,true,true,true,true,false,false,true,true,true,true,false,false,true,true,false,false,true,false,false,true,true,true,false,true,false,false,false,true,true,false],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true],
  #[true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,true,true,false],
  #[true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,true,true,false],
  #[true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,false,true,true,false,true,true,true,true,true,true,true,true,true],
  #[true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,true,true]
]
private def commM1 : Array (Array Bool) := #[
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,true],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,false,true],
  #[false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,false,true],
  #[false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false],
  #[false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,true,false,false],
  #[false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,true],
  #[false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,false,true],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,true]
]
private def tree1 : SplitTree :=
  .branch 21
    (
    .leafFlex 1 4 #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,0,1,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0]
    )
    (
    .branch 20
      (
      .leafFlex 1 4 #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,0,1,1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0]
      )
      (
      .branch 29
        (
        .leafFlex 1 4 #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,0,4,0,0,0,0,0,4,4,0,0,0,0,0,3,0,0,3]
        )
        (
        .leafFlex 1 4 #[0,1,0,1,1,2,2,3,3,4,1,4,0,0,0,0,1,1,1,4,0,0,4,4,4,0,0,2,2,0,0,0,0]
        )
      )
    )

private lemma arr1_inj_rows : ∀ i j : Fin 9, (∀ k : Fin 9, aBit arr1 i k = aBit arr1 j k) → i = j := by decide
private lemma arr1_B_sym : ∀ i j : Fin 9, bInt matB1 i j = bInt matB1 j i := by decide
private lemma arr1_AB : ∀ i j : Fin 9, (∑ k : Fin 9, aInt arr1 i k * bInt matB1 k j) = if i = j then 4 else 0 := by decide
private lemma arr1_hd : ∀ k : Fin 5, diag1 k < 0 := by decide
private lemma arr1_V5 : ∀ k l : Fin 5, (∑ i : Fin 9, ∑ j : Fin 9, v5Int matV1 k i * aInt arr1 i j * v5Int matV1 l j) = if k = l then diag1 k else 0 := by decide
private lemma arr1_diag : ∀ i : Fin 9, aBit arr1 i i = false := by decide
private lemma arr1_valid_mem : (List.range 512).all (fun m => !isValidMask arr1 matB1 m || valid1.toList.contains m) = true := by decide +kernel
private lemma arr1_adj_tbl : (List.range valid1.size).all (fun i => (List.range valid1.size).all fun j => !canAdjMask arr1 matB1 (valid1.getD i 0) (valid1.getD j 0) || getBool2 adjM1 i j) = true := by decide +kernel
private lemma arr1_nonadj_tbl : (List.range valid1.size).all (fun i => (List.range valid1.size).all fun j => !canNonAdjMask arr1 matB1 (valid1.getD i 0) (valid1.getD j 0) || getBool2 nonAdjM1 i j) = true := by decide +kernel
private lemma arr1_comm_tbl : (if true then (List.range valid1.size).all (fun i => (List.range valid1.size).all fun j => !(canAdjMask arr1 matB1 (valid1.getD 15 0) (valid1.getD i 0) && canAdjMask arr1 matB1 (valid1.getD 15 0) (valid1.getD j 0) && canNonAdjMask arr1 matB1 (valid1.getD i 0) (valid1.getD j 0) && noCommonNbC5 arr1 (valid1.getD i 0) (valid1.getD j 0)) || getBool2 commM1 i j) else true) = true := by decide +kernel
private lemma arr1_tree_ok : checkTree adjM1 nonAdjM1 commM1 true 15 (List.range valid1.size) tree1 = true := by decide +kernel


-- Anchor H2[2]
private def arr2 : Array ℕ := #[322,5,266,20,40,80,33,256,133]
private def matB2 : Array (Array ℤ) := #[
  #[-2, 2, 2, -2, -2, 2, 2, 0, 0],
  #[2, -2, 2, 2, -2, -2, 2, -4, 0],
  #[2, 2, -2, 2, 2, -2, -2, 0, 0],
  #[-2, 2, 2, -2, 2, 2, -2, 0, 0],
  #[-2, -2, 2, 2, -2, 2, 2, 0, 0],
  #[2, -2, -2, 2, 2, -2, 2, 0, 0],
  #[2, 2, -2, -2, 2, 2, -2, 0, 0],
  #[0, -4, 0, 0, 0, 0, 0, 0, 4],
  #[0, 0, 0, 0, 0, 0, 0, 4, 0]
]
private def matV2 : Array (Array ℤ) := #[
  #[-1, 1, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, -1, 1, 0, 0, 0, 0, 0],
  #[-1, 0, 1, 0, -1, 1, 0, 0, 0],
  #[-1, -1, 1, 1, -1, -1, 1, 0, 0],
  #[0, -1, 0, 0, 0, 0, 0, -1, 1]
]
private def diag2 : Fin 5 → ℤ := fun k => match k with | ⟨0, _⟩ => -2 | ⟨1, _⟩ => -2 | ⟨2, _⟩ => -2 | ⟨3, _⟩ => -2 | ⟨4, _⟩ => -2
private def valid2 : Array ℕ := #[0,1,2,4,5,8,10,16,20,32,33,40,64,66,80,128,129,132,133,144,148,160,161,256,258,264,266,320,322]
private def adjM2 : Array (Array Bool) := #[
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true],
  #[false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false],
  #[false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true],
  #[false,false,false,true,false,false,false,true,true,false,false,false,false,false,false,false,false,true,false,true,true,false,false,false,false,false,false,false,false],
  #[false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false],
  #[false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false],
  #[false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,true,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true],
  #[false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,false,false,false,false],
  #[false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,false,false],
  #[false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true],
  #[false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true],
  #[false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false],
  #[false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false],
  #[false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,true,false,false,false,true,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,true,false,false,false,false,true],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false],
  #[false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,true,false,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,false],
  #[false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,false,false,false,false],
  #[false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,true,true,false,false,true,false,false,false,false,false,false,false],
  #[false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,true,false,true,false,false,false,true,false,false,false,false,false,false]
]
private def nonAdjM2 : Array (Array Bool) := #[
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false],
  #[true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,false,false,false,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false],
  #[true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true],
  #[true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,false,false,true,true,false,true,false,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false],
  #[true,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true],
  #[true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,false,true,false,true,false,false,false,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,false,true,false,true],
  #[true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,false,false],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,false,true,false,false,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false],
  #[true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true,true,true,true,true,false,false,false,true,false,true,false,true],
  #[true,true,false,true,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true,true,true,false,false,false,true,false,false,false,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,false,false,true,true,true,true,false,false,true,true,false,true,false,true,false,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,false,true,false,true,true,true,true,false,false,true,true,false,true,false,true,false,false],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true],
  #[true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,false,false,false,false,false,false,true,true,true,true,true,true],
  #[true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,false,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,false,true,false,false,false,false,false,true,true,true,true,true,true],
  #[true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,true,true,true,false,true,true,true,true,true,true]
]
private def commM2 : Array (Array Bool) := #[]
private def tree2 : SplitTree :=
  .branch 19
    (
    .leaf #[0,4,0,1,1,0,0,1,1,2,4,2,3,0,3,1,4,1,1,1,1,0,0,0,0,0,0,0,0]
    )
    (
    .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,1,1,1,1,0,1,4,4,0,0,2,0,0,0]
    )

private lemma arr2_inj_rows : ∀ i j : Fin 9, (∀ k : Fin 9, aBit arr2 i k = aBit arr2 j k) → i = j := by decide
private lemma arr2_B_sym : ∀ i j : Fin 9, bInt matB2 i j = bInt matB2 j i := by decide
private lemma arr2_AB : ∀ i j : Fin 9, (∑ k : Fin 9, aInt arr2 i k * bInt matB2 k j) = if i = j then 4 else 0 := by decide
private lemma arr2_hd : ∀ k : Fin 5, diag2 k < 0 := by decide
private lemma arr2_V5 : ∀ k l : Fin 5, (∑ i : Fin 9, ∑ j : Fin 9, v5Int matV2 k i * aInt arr2 i j * v5Int matV2 l j) = if k = l then diag2 k else 0 := by decide
private lemma arr2_diag : ∀ i : Fin 9, aBit arr2 i i = false := by decide
private lemma arr2_valid_mem : (List.range 512).all (fun m => !isValidMask arr2 matB2 m || valid2.toList.contains m) = true := by decide +kernel
private lemma arr2_adj_tbl : (List.range valid2.size).all (fun i => (List.range valid2.size).all fun j => !canAdjMask arr2 matB2 (valid2.getD i 0) (valid2.getD j 0) || getBool2 adjM2 i j) = true := by decide +kernel
private lemma arr2_nonadj_tbl : (List.range valid2.size).all (fun i => (List.range valid2.size).all fun j => !canNonAdjMask arr2 matB2 (valid2.getD i 0) (valid2.getD j 0) || getBool2 nonAdjM2 i j) = true := by decide +kernel
private lemma arr2_comm_tbl : (if false then (List.range valid2.size).all (fun i => (List.range valid2.size).all fun j => !(canAdjMask arr2 matB2 (valid2.getD 0 0) (valid2.getD i 0) && canAdjMask arr2 matB2 (valid2.getD 0 0) (valid2.getD j 0) && canNonAdjMask arr2 matB2 (valid2.getD i 0) (valid2.getD j 0) && noCommonNbC5 arr2 (valid2.getD i 0) (valid2.getD j 0)) || getBool2 commM2 i j) else true) = true := by decide +kernel
private lemma arr2_tree_ok : checkTree adjM2 nonAdjM2 commM2 false 0 (List.range valid2.size) tree2 = true := by decide +kernel


-- Anchor H2[3]
private def arr3 : Array ℕ := #[194,5,10,276,40,80,33,257,136]
private def matB3 : Array (Array ℤ) := #[
  #[-1, 1, 1, -1, -2, 1, 2, 1, 1],
  #[1, -1, 3, 1, -2, -1, 2, -1, -1],
  #[1, 3, -1, 1, 2, -1, -2, -1, -1],
  #[-1, 1, 1, -1, 2, 1, -2, 1, 1],
  #[-2, -2, 2, 2, -4, 2, 4, -2, 2],
  #[1, -1, -1, 1, 2, -1, 2, -1, -1],
  #[2, 2, -2, -2, 4, 2, -4, 2, -2],
  #[1, -1, -1, 1, -2, -1, 2, -1, 3],
  #[1, -1, -1, 1, 2, -1, -2, 3, -1]
]
private def matV3 : Array (Array ℤ) := #[
  #[-1, 1, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, -1, 1, 0, 0, 0, 0, 0],
  #[-1, 0, 1, 0, -1, 1, 0, 0, 0],
  #[-1, -1, 1, 1, -1, -1, 1, 0, 0],
  #[-1, 1, 1, -1, -2, 1, 2, -3, 1]
]
private def diag3 : Fin 5 → ℤ := fun k => match k with | ⟨0, _⟩ => -2 | ⟨1, _⟩ => -2 | ⟨2, _⟩ => -2 | ⟨3, _⟩ => -2 | ⟨4, _⟩ => -4
private def valid3 : Array ℕ := #[0,1,2,4,5,8,10,16,20,32,33,40,64,66,80,128,130,136,138,192,194,256,257,260,261,272,276]
private def adjM3 : Array (Array Bool) := #[
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,false,false,true,true,false,false,false,false,false,false],
  #[false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false],
  #[false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true],
  #[false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true],
  #[false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,true],
  #[false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,false],
  #[false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true],
  #[false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,true],
  #[false,true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false],
  #[false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,false,false,false],
  #[false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,true,true,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,true,true,true,false,false,true,false,false,false,false,false,false],
  #[false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false]
]
private def nonAdjM3 : Array (Array Bool) := #[
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,true,true,true],
  #[true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,false,true,true,false,true,false,true,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false],
  #[true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,false],
  #[true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,false,false,true,true,true,true,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,false,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,false],
  #[true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,false,true,true,false,true,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,false,true,true],
  #[true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false],
  #[true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false],
  #[true,false,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true],
  #[true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,false,false,false,false,true,false,true,true,true,true,true,true],
  #[true,true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,true,false,true,false,true,true,true,true,true,true,true],
  #[true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true]
]
private def commM3 : Array (Array Bool) := #[]
private def tree3 : SplitTree :=
  .leaf #[0,1,0,1,1,2,0,3,1,4,4,2,0,0,3,0,0,0,0,0,0,1,1,1,1,1,1]

private lemma arr3_inj_rows : ∀ i j : Fin 9, (∀ k : Fin 9, aBit arr3 i k = aBit arr3 j k) → i = j := by decide
private lemma arr3_B_sym : ∀ i j : Fin 9, bInt matB3 i j = bInt matB3 j i := by decide
private lemma arr3_AB : ∀ i j : Fin 9, (∑ k : Fin 9, aInt arr3 i k * bInt matB3 k j) = if i = j then 4 else 0 := by decide
private lemma arr3_hd : ∀ k : Fin 5, diag3 k < 0 := by decide
private lemma arr3_V5 : ∀ k l : Fin 5, (∑ i : Fin 9, ∑ j : Fin 9, v5Int matV3 k i * aInt arr3 i j * v5Int matV3 l j) = if k = l then diag3 k else 0 := by decide
private lemma arr3_diag : ∀ i : Fin 9, aBit arr3 i i = false := by decide
private lemma arr3_valid_mem : (List.range 512).all (fun m => !isValidMask arr3 matB3 m || valid3.toList.contains m) = true := by decide +kernel
private lemma arr3_adj_tbl : (List.range valid3.size).all (fun i => (List.range valid3.size).all fun j => !canAdjMask arr3 matB3 (valid3.getD i 0) (valid3.getD j 0) || getBool2 adjM3 i j) = true := by decide +kernel
private lemma arr3_nonadj_tbl : (List.range valid3.size).all (fun i => (List.range valid3.size).all fun j => !canNonAdjMask arr3 matB3 (valid3.getD i 0) (valid3.getD j 0) || getBool2 nonAdjM3 i j) = true := by decide +kernel
private lemma arr3_comm_tbl : (if false then (List.range valid3.size).all (fun i => (List.range valid3.size).all fun j => !(canAdjMask arr3 matB3 (valid3.getD 0 0) (valid3.getD i 0) && canAdjMask arr3 matB3 (valid3.getD 0 0) (valid3.getD j 0) && canNonAdjMask arr3 matB3 (valid3.getD i 0) (valid3.getD j 0) && noCommonNbC5 arr3 (valid3.getD i 0) (valid3.getD j 0)) || getBool2 commM3 i j) else true) = true := by decide +kernel
private lemma arr3_tree_ok : checkTree adjM3 nonAdjM3 commM3 false 0 (List.range valid3.size) tree3 = true := by decide +kernel


-- Anchor H2[4]
private def arr4 : Array ℕ := #[194,261,10,276,40,80,33,257,138]
private def matB4 : Array (Array ℤ) := #[
  #[-2, 2, 0, -2, -2, 2, 2, 0, 2],
  #[2, -2, 4, 2, -2, -2, 2, 0, -2],
  #[0, 4, 0, 0, 0, 0, 0, -4, 0],
  #[-2, 2, 0, -2, 2, 2, -2, 0, 2],
  #[-2, -2, 0, 2, -2, 2, 2, 0, 2],
  #[2, -2, 0, 2, 2, -2, 2, 0, -2],
  #[2, 2, 0, -2, 2, 2, -2, 0, -2],
  #[0, 0, -4, 0, 0, 0, 0, 0, 4],
  #[2, -2, 0, 2, 2, -2, -2, 4, -2]
]
private def matV4 : Array (Array ℤ) := #[
  #[-1, 1, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, -1, 1, 0, 0, 0, 0, 0],
  #[-1, 0, 1, 0, -1, 1, 0, 0, 0],
  #[-1, -1, 1, 1, -1, -1, 1, 0, 0],
  #[-1, 1, 0, -1, -1, 1, 1, -2, 1]
]
private def diag4 : Fin 5 → ℤ := fun k => match k with | ⟨0, _⟩ => -2 | ⟨1, _⟩ => -2 | ⟨2, _⟩ => -2 | ⟨3, _⟩ => -2 | ⟨4, _⟩ => -2
private def valid4 : Array ℕ := #[0,1,2,4,5,8,10,16,20,32,33,40,64,66,80,128,130,136,138,192,194,256,257,260,261,272,276]
private def adjM4 : Array (Array Bool) := #[
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,false,false,true,true,false,false,false,false,false,false],
  #[false,true,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false],
  #[false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,true],
  #[false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true],
  #[false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,true,true,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,true,false,false,false,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,true],
  #[false,true,false,false,true,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,true,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false],
  #[false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,false],
  #[false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,false],
  #[false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,true],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true],
  #[false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false],
  #[false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false],
  #[false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,false,false,false],
  #[false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,false],
  #[false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false]
]
private def nonAdjM4 : Array (Array Bool) := #[
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true],
  #[true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,false,true,false,true,false,true,false,true,true,true,true,true,true,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false],
  #[true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,false],
  #[true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,false,true,true,true,true,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,false,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,false],
  #[true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,false,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,false,false,true],
  #[true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,false,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,true],
  #[true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,false,false],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false],
  #[true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true],
  #[true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,false,true,true,false,true,false,true,false,true,true,true,true,true,true],
  #[true,true,false,true,true,false,true,true,true,true,true,false,true,false,true,false,true,false,false,false,true,true,true,true,true,true,true],
  #[true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true]
]
private def commM4 : Array (Array Bool) := #[]
private def tree4 : SplitTree :=
  .leaf #[0,4,0,1,4,0,0,1,1,2,4,2,3,0,3,0,0,0,0,3,0,4,4,1,1,1,1]

private lemma arr4_inj_rows : ∀ i j : Fin 9, (∀ k : Fin 9, aBit arr4 i k = aBit arr4 j k) → i = j := by decide
private lemma arr4_B_sym : ∀ i j : Fin 9, bInt matB4 i j = bInt matB4 j i := by decide
private lemma arr4_AB : ∀ i j : Fin 9, (∑ k : Fin 9, aInt arr4 i k * bInt matB4 k j) = if i = j then 4 else 0 := by decide
private lemma arr4_hd : ∀ k : Fin 5, diag4 k < 0 := by decide
private lemma arr4_V5 : ∀ k l : Fin 5, (∑ i : Fin 9, ∑ j : Fin 9, v5Int matV4 k i * aInt arr4 i j * v5Int matV4 l j) = if k = l then diag4 k else 0 := by decide
private lemma arr4_diag : ∀ i : Fin 9, aBit arr4 i i = false := by decide
private lemma arr4_valid_mem : (List.range 512).all (fun m => !isValidMask arr4 matB4 m || valid4.toList.contains m) = true := by decide +kernel
private lemma arr4_adj_tbl : (List.range valid4.size).all (fun i => (List.range valid4.size).all fun j => !canAdjMask arr4 matB4 (valid4.getD i 0) (valid4.getD j 0) || getBool2 adjM4 i j) = true := by decide +kernel
private lemma arr4_nonadj_tbl : (List.range valid4.size).all (fun i => (List.range valid4.size).all fun j => !canNonAdjMask arr4 matB4 (valid4.getD i 0) (valid4.getD j 0) || getBool2 nonAdjM4 i j) = true := by decide +kernel
private lemma arr4_comm_tbl : (if false then (List.range valid4.size).all (fun i => (List.range valid4.size).all fun j => !(canAdjMask arr4 matB4 (valid4.getD 0 0) (valid4.getD i 0) && canAdjMask arr4 matB4 (valid4.getD 0 0) (valid4.getD j 0) && canNonAdjMask arr4 matB4 (valid4.getD i 0) (valid4.getD j 0) && noCommonNbC5 arr4 (valid4.getD i 0) (valid4.getD j 0)) || getBool2 commM4 i j) else true) = true := by decide +kernel
private lemma arr4_tree_ok : checkTree adjM4 nonAdjM4 commM4 false 0 (List.range valid4.size) tree4 = true := by decide +kernel


-- Anchor H2[5]
private def arr5 : Array ℕ := #[194,261,10,20,40,80,289,1,66]
private def matB5 : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 4, 0],
  #[0, -2, 2, 2, -2, -2, 2, 0, 2],
  #[0, 2, -2, 2, 2, -2, -2, 0, 2],
  #[0, 2, 2, -2, 2, 2, -2, 0, -2],
  #[0, -2, 2, 2, -2, 2, 2, 0, -2],
  #[0, -2, -2, 2, 2, -2, 2, 0, 2],
  #[0, 2, -2, -2, 2, 2, -2, 0, 2],
  #[4, 0, 0, 0, 0, 0, 0, 0, -4],
  #[0, 2, 2, -2, -2, 2, 2, -4, -2]
]
private def matV5 : Array (Array ℤ) := #[
  #[-1, 1, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, -1, 1, 0, 0, 0, 0, 0],
  #[-1, 0, 1, 0, -1, 1, 0, 0, 0],
  #[-1, -1, 1, 1, -1, -1, 1, 0, 0],
  #[0, -1, -1, 1, 1, -1, -1, 2, 1]
]
private def diag5 : Fin 5 → ℤ := fun k => match k with | ⟨0, _⟩ => -2 | ⟨1, _⟩ => -2 | ⟨2, _⟩ => -2 | ⟨3, _⟩ => -2 | ⟨4, _⟩ => -2
private def valid5 : Array ℕ := #[0,1,2,4,5,8,10,16,20,32,33,40,64,66,80,128,130,136,138,144,192,194,208,256,257,260,261,288,289]
private def adjM5 : Array (Array Bool) := #[
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false],
  #[false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,false],
  #[false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,true,false,false,true,true,false,false,false,false,false,false,false],
  #[false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false],
  #[false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false],
  #[false,false,false,false,false,true,false,false,false,true,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,false,true,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,false,true,true,true,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true],
  #[false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true],
  #[false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,true,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false],
  #[false,true,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,true,false,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false],
  #[false,true,false,false,false,true,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,true,false,false,true,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true],
  #[false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true],
  #[false,true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true],
  #[false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,false,false,false,true,true,false,false,false,false,false,false,false],
  #[false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,true,false,false,true,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,true,true,true,false,false,false,false,false,false]
]
private def nonAdjM5 : Array (Array Bool) := #[
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true],
  #[true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,false,false,false,true,false,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,false,true,true,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false],
  #[true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false],
  #[true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,true],
  #[true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true],
  #[true,false,true,true,false,true,true,true,false,true,false,true,true,true,true,true,true,true,true,false,true,true,false,false,true,false,true,false,true],
  #[true,false,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true,true,false,true,true,false,false,true,true,false,false,true],
  #[true,false,true,true,false,true,true,true,true,true,false,false,true,true,true,true,true,false,false,true,true,true,true,false,true,false,true,false,true],
  #[true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false],
  #[true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false],
  #[true,false,true,true,false,true,true,true,true,false,false,false,true,true,true,true,true,false,false,true,true,true,true,false,true,false,true,true,false],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,false,true,true,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,false,true,false,true,false,true,false,false,true,false,true,true,true,true,true,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,false,true,true,false,true,false,true,true,false,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,false,false,true,true,true,true,true,true]
]
private def commM5 : Array (Array Bool) := #[]
private def tree5 : SplitTree :=
  .branch 17
    (
    .leaf #[0,1,0,1,1,2,0,3,1,4,0,2,0,0,3,0,0,2,0,0,0,0,0,0,1,0,1,0,4]
    )
    (
    .leaf #[0,4,0,1,1,2,0,3,1,4,4,2,0,0,3,0,0,0,0,3,0,0,3,1,1,1,1,4,4]
    )

private lemma arr5_inj_rows : ∀ i j : Fin 9, (∀ k : Fin 9, aBit arr5 i k = aBit arr5 j k) → i = j := by decide
private lemma arr5_B_sym : ∀ i j : Fin 9, bInt matB5 i j = bInt matB5 j i := by decide
private lemma arr5_AB : ∀ i j : Fin 9, (∑ k : Fin 9, aInt arr5 i k * bInt matB5 k j) = if i = j then 4 else 0 := by decide
private lemma arr5_hd : ∀ k : Fin 5, diag5 k < 0 := by decide
private lemma arr5_V5 : ∀ k l : Fin 5, (∑ i : Fin 9, ∑ j : Fin 9, v5Int matV5 k i * aInt arr5 i j * v5Int matV5 l j) = if k = l then diag5 k else 0 := by decide
private lemma arr5_diag : ∀ i : Fin 9, aBit arr5 i i = false := by decide
private lemma arr5_valid_mem : (List.range 512).all (fun m => !isValidMask arr5 matB5 m || valid5.toList.contains m) = true := by decide +kernel
private lemma arr5_adj_tbl : (List.range valid5.size).all (fun i => (List.range valid5.size).all fun j => !canAdjMask arr5 matB5 (valid5.getD i 0) (valid5.getD j 0) || getBool2 adjM5 i j) = true := by decide +kernel
private lemma arr5_nonadj_tbl : (List.range valid5.size).all (fun i => (List.range valid5.size).all fun j => !canNonAdjMask arr5 matB5 (valid5.getD i 0) (valid5.getD j 0) || getBool2 nonAdjM5 i j) = true := by decide +kernel
private lemma arr5_comm_tbl : (if false then (List.range valid5.size).all (fun i => (List.range valid5.size).all fun j => !(canAdjMask arr5 matB5 (valid5.getD 0 0) (valid5.getD i 0) && canAdjMask arr5 matB5 (valid5.getD 0 0) (valid5.getD j 0) && canNonAdjMask arr5 matB5 (valid5.getD i 0) (valid5.getD j 0) && noCommonNbC5 arr5 (valid5.getD i 0) (valid5.getD j 0)) || getBool2 commM5 i j) else true) = true := by decide +kernel
private lemma arr5_tree_ok : checkTree adjM5 nonAdjM5 commM5 false 0 (List.range valid5.size) tree5 = true := by decide +kernel


-- Anchor H2[6]
private def arr6 : Array ℕ := #[194,261,138,276,40,80,33,5,10]
private def matB6 : Array (Array ℤ) := #[
  #[-2, 2, 2, -2, -2, 2, 2, 0, 0],
  #[2, -2, -2, 2, -2, -2, 2, 0, 4],
  #[2, -2, -2, 2, 2, -2, -2, 4, 0],
  #[-2, 2, 2, -2, 2, 2, -2, 0, 0],
  #[-2, -2, 2, 2, -2, 2, 2, 0, 0],
  #[2, -2, -2, 2, 2, -2, 2, 0, 0],
  #[2, 2, -2, -2, 2, 2, -2, 0, 0],
  #[0, 0, 4, 0, 0, 0, 0, 0, -4],
  #[0, 4, 0, 0, 0, 0, 0, -4, 0]
]
private def matV6 : Array (Array ℤ) := #[
  #[-1, 1, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, -1, 1, 0, 0, 0, 0, 0],
  #[-1, 0, 1, 0, -1, 1, 0, 0, 0],
  #[-1, -1, 1, 1, -1, -1, 1, 0, 0],
  #[0, -1, -1, 0, 0, 0, 0, 1, 1]
]
private def diag6 : Fin 5 → ℤ := fun k => match k with | ⟨0, _⟩ => -2 | ⟨1, _⟩ => -2 | ⟨2, _⟩ => -2 | ⟨3, _⟩ => -2 | ⟨4, _⟩ => -2
private def valid6 : Array ℕ := #[0,1,2,4,5,8,10,16,20,32,33,40,64,66,80,128,130,136,138,192,194,256,257,260,261,272,276]
private def adjM6 : Array (Array Bool) := #[
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,false,false,true,true,false,false,false,false,false,false],
  #[false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false],
  #[false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,false,false,false],
  #[false,false,false,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true],
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true],
  #[false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,false,false,false,false,true,false,false,false,false,false,true,false],
  #[false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true,false,false,false,false,false,false],
  #[false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,true],
  #[false,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false],
  #[false,true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,false,false],
  #[false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false],
  #[false,false,false,true,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true],
  #[false,false,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true],
  #[false,true,false,true,true,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,true,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false],
  #[false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,false,false,false],
  #[false,false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,false],
  #[false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,true,false,true,false,true,false,false,false,false,false,false],
  #[false,false,true,false,false,true,true,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false],
  #[false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false]
]
private def nonAdjM6 : Array (Array Bool) := #[
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,false,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false],
  #[true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,false,true,true,false,true,true,true,true,true,false,true,false,true,false,true,false,false,false,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,false,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,false],
  #[true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,false,true,false,true,true,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,false,true,false,false,true],
  #[true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,false,true],
  #[true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true],
  #[true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,false],
  #[true,true,true,false,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,false],
  #[true,true,true,true,false,true,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true],
  #[true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,false,true,false,true,false,true,false,true,true,true,true,true,true,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true],
  #[true,true,false,true,true,true,false,true,true,true,true,true,true,false,true,true,false,true,false,true,false,true,true,true,true,true,true],
  #[true,true,true,true,true,true,false,true,true,true,true,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true],
  #[true,true,true,true,true,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true]
]
private def commM6 : Array (Array Bool) := #[]
private def tree6 : SplitTree :=
  .leaf #[0,1,2,1,1,2,2,3,1,4,4,2,0,0,3,0,0,2,0,0,0,1,1,1,1,3,1]

private lemma arr6_inj_rows : ∀ i j : Fin 9, (∀ k : Fin 9, aBit arr6 i k = aBit arr6 j k) → i = j := by decide
private lemma arr6_B_sym : ∀ i j : Fin 9, bInt matB6 i j = bInt matB6 j i := by decide
private lemma arr6_AB : ∀ i j : Fin 9, (∑ k : Fin 9, aInt arr6 i k * bInt matB6 k j) = if i = j then 4 else 0 := by decide
private lemma arr6_hd : ∀ k : Fin 5, diag6 k < 0 := by decide
private lemma arr6_V5 : ∀ k l : Fin 5, (∑ i : Fin 9, ∑ j : Fin 9, v5Int matV6 k i * aInt arr6 i j * v5Int matV6 l j) = if k = l then diag6 k else 0 := by decide
private lemma arr6_diag : ∀ i : Fin 9, aBit arr6 i i = false := by decide
private lemma arr6_valid_mem : (List.range 512).all (fun m => !isValidMask arr6 matB6 m || valid6.toList.contains m) = true := by decide +kernel
private lemma arr6_adj_tbl : (List.range valid6.size).all (fun i => (List.range valid6.size).all fun j => !canAdjMask arr6 matB6 (valid6.getD i 0) (valid6.getD j 0) || getBool2 adjM6 i j) = true := by decide +kernel
private lemma arr6_nonadj_tbl : (List.range valid6.size).all (fun i => (List.range valid6.size).all fun j => !canNonAdjMask arr6 matB6 (valid6.getD i 0) (valid6.getD j 0) || getBool2 nonAdjM6 i j) = true := by decide +kernel
private lemma arr6_comm_tbl : (if false then (List.range valid6.size).all (fun i => (List.range valid6.size).all fun j => !(canAdjMask arr6 matB6 (valid6.getD 0 0) (valid6.getD i 0) && canAdjMask arr6 matB6 (valid6.getD 0 0) (valid6.getD j 0) && canNonAdjMask arr6 matB6 (valid6.getD i 0) (valid6.getD j 0) && noCommonNbC5 arr6 (valid6.getD i 0) (valid6.getD j 0)) || getBool2 commM6 i j) else true) = true := by decide +kernel
private lemma arr6_tree_ok : checkTree adjM6 nonAdjM6 commM6 false 0 (List.range valid6.size) tree6 = true := by decide +kernel


end OMA.P_Erdos128_erdos_128_R10_H1_R1_H2

open OMA.P_Erdos128_erdos_128_R10_H1_R1_H2 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R10_H1_R1.H2 := by
  intro V _ _ G _ tri no5 hcap a ha e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact solve_anchor_via_tree G arr0 matB0 matV0 diag0 valid0 adjM0 nonAdjM0 commM0 false 0 tree0
      tri no5 hcap e he arr0_inj_rows arr0_B_sym arr0_AB arr0_hd arr0_V5 arr0_diag
      arr0_valid_mem arr0_adj_tbl arr0_nonadj_tbl arr0_comm_tbl arr0_tree_ok
  · exact solve_anchor_via_tree G arr1 matB1 matV1 diag1 valid1 adjM1 nonAdjM1 commM1 true 15 tree1
      tri no5 hcap e he arr1_inj_rows arr1_B_sym arr1_AB arr1_hd arr1_V5 arr1_diag
      arr1_valid_mem arr1_adj_tbl arr1_nonadj_tbl arr1_comm_tbl arr1_tree_ok
  · exact solve_anchor_via_tree G arr2 matB2 matV2 diag2 valid2 adjM2 nonAdjM2 commM2 false 0 tree2
      tri no5 hcap e he arr2_inj_rows arr2_B_sym arr2_AB arr2_hd arr2_V5 arr2_diag
      arr2_valid_mem arr2_adj_tbl arr2_nonadj_tbl arr2_comm_tbl arr2_tree_ok
  · exact solve_anchor_via_tree G arr3 matB3 matV3 diag3 valid3 adjM3 nonAdjM3 commM3 false 0 tree3
      tri no5 hcap e he arr3_inj_rows arr3_B_sym arr3_AB arr3_hd arr3_V5 arr3_diag
      arr3_valid_mem arr3_adj_tbl arr3_nonadj_tbl arr3_comm_tbl arr3_tree_ok
  · exact solve_anchor_via_tree G arr4 matB4 matV4 diag4 valid4 adjM4 nonAdjM4 commM4 false 0 tree4
      tri no5 hcap e he arr4_inj_rows arr4_B_sym arr4_AB arr4_hd arr4_V5 arr4_diag
      arr4_valid_mem arr4_adj_tbl arr4_nonadj_tbl arr4_comm_tbl arr4_tree_ok
  · exact solve_anchor_via_tree G arr5 matB5 matV5 diag5 valid5 adjM5 nonAdjM5 commM5 false 0 tree5
      tri no5 hcap e he arr5_inj_rows arr5_B_sym arr5_AB arr5_hd arr5_V5 arr5_diag
      arr5_valid_mem arr5_adj_tbl arr5_nonadj_tbl arr5_comm_tbl arr5_tree_ok
  · exact solve_anchor_via_tree G arr6 matB6 matV6 diag6 valid6 adjM6 nonAdjM6 commM6 false 0 tree6
      tri no5 hcap e he arr6_inj_rows arr6_B_sym arr6_AB arr6_hd arr6_V5 arr6_diag
      arr6_valid_mem arr6_adj_tbl arr6_nonadj_tbl arr6_comm_tbl arr6_tree_ok
