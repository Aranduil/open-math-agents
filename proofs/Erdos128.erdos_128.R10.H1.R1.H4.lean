import OMAReductions.R_Erdos128_erdos_128_R10_H1_R1

namespace OMA.P_Erdos128_erdos_128_R10_H1_R1_H4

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

private def aBit (a : Array ℕ) (i j : Fin 10) : Bool :=
  ((a[i.val]?).getD 0).testBit j.val

private def aInt (a : Array ℕ) (i j : Fin 10) : ℤ :=
  if aBit a i j then 1 else 0

private def bInt (B : Array (Array ℤ)) (i j : Fin 10) : ℤ :=
  ((B[i.val]?).getD #[]).getD j.val 0

private def v5Int (V5 : Array (Array ℤ)) (k : Fin 5) (i : Fin 10) : ℤ :=
  ((V5[k.val]?).getD #[]).getD i.val 0

private def ipInt (B : Array (Array ℤ)) (m1 m2 : ℕ) : ℤ :=
  ∑ i : Fin 10, ∑ j : Fin 10,
    (if m1.testBit i.val then (1 : ℤ) else 0) * bInt B i j *
    (if m2.testBit j.val then (1 : ℤ) else 0)

private def qInt (B : Array (Array ℤ)) (m : ℕ) : ℤ :=
  ipInt B m m

private def hasP2 (a : Array ℕ) (i j : Fin 10) : Bool :=
  (List.finRange 10).any fun x => x != i && x != j && aBit a i x && aBit a x j

private def hasP3 (a : Array ℕ) (i j : Fin 10) : Bool :=
  (List.finRange 10).any fun x =>
    (List.finRange 10).any fun y =>
      x != i && x != j && y != i && y != j && x != y &&
      aBit a i x && aBit a x y && aBit a y j

private def noC3Single (a : Array ℕ) (m : ℕ) : Bool :=
  (List.finRange 10).all fun i =>
    (List.finRange 10).all fun j =>
      !(m.testBit i.val && m.testBit j.val && aBit a i j)

private def noC5Single (a : Array ℕ) (m : ℕ) : Bool :=
  (List.finRange 10).all fun i =>
    (List.finRange 10).all fun j =>
      !(i != j && m.testBit i.val && m.testBit j.val && hasP3 a i j)

private def isValidMask (a : Array ℕ) (B : Array (Array ℤ)) (m : ℕ) : Bool :=
  noC3Single a m && noC5Single a m && decide (qInt B m ≤ 0)

private def canAdjMask (a : Array ℕ) (B : Array (Array ℤ)) (m1 m2 : ℕ) : Bool :=
  (List.finRange 10).all (fun i => !(m1.testBit i.val && m2.testBit i.val)) &&
  (List.finRange 10).all (fun i => (List.finRange 10).all fun j =>
    !(m1.testBit i.val && m2.testBit j.val && hasP2 a i j)) &&
  decide ((1 - ipInt B m1 m2) ^ 2 ≤ qInt B m1 * qInt B m2)

private def canNonAdjMask (B : Array (Array ℤ)) (m1 m2 : ℕ) : Bool :=
  decide ((ipInt B m1 m2) ^ 2 ≤ qInt B m1 * qInt B m2)

private def c5Adj (x y : Fin 5) : Bool :=
  decide (y = x + 1 ∨ x = y + 1)

private def vMask {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Fin 10 → V) (u : V) : ℕ :=
  ∑ i : Fin 10, if G.Adj (e i) u then 2 ^ i.val else 0

private lemma vMask_lt {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Fin 10 → V) (u : V) : vMask G e u < 1024 := by
  have hle : vMask G e u ≤ ∑ i : Fin 10, 2 ^ i.val := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have hsum : (∑ i : Fin 10, 2 ^ i.val) = 1023 := by decide
  omega

private lemma testBit_vMask {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Fin 10 → V) (u : V) (k : Fin 10) :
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
      ∑ i ∈ Finset.range 10, if (if h : i < 10 then decide (G.Adj (e ⟨i, h⟩) u) else false)
        then 2 ^ i else 0 := by
    unfold vMask
    have h0 : (∑ i : Fin 10, if G.Adj (e i) u then 2 ^ i.val else 0) =
        ∑ i : Fin 10, if h : i.val < 10 then if G.Adj (e ⟨i.val, h⟩) u then 2 ^ i.val else 0 else 0 :=
      Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [h0, Fin.sum_univ_eq_sum_range (fun i => if h : i < 10 then if G.Adj (e ⟨i, h⟩) u then 2 ^ i else 0 else 0)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i < 10 := Finset.mem_range.mp hi
    simp [hlt]
  rw [hconv, hrec 10 _ k.val]
  simp [k.isLt]

private lemma six_neg_from_orth
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Array ℕ) (V5 : Array (Array ℤ))
    (hcap : {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5)
    (e : Fin 10 → V) (he : ∀ i j : Fin 10, G.Adj (e i) (e j) ↔ aBit a i j = true)
    (_he_inj : Function.Injective e)
    (hV5 : ∀ k l : Fin 5,
      (∑ i : Fin 10, ∑ j : Fin 10, v5Int V5 k i * aInt a i j * v5Int V5 l j) =
      if k = l then -2 else 0)
    (z : V → ℝ)
    (hz_orth : ∀ i : Fin 10, (G.adjMatrix ℝ).mulVec z (e i) = 0)
    (hz_neg : dotProduct z ((G.adjMatrix ℝ).mulVec z) < 0) : False := by
  let lift : Fin 5 → (V → ℝ) := fun k u =>
    ∑ i : Fin 10, if u = e i then (v5Int V5 k i : ℝ) else 0
  let T : (Fin 6 → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun c => (∑ k : Fin 5, c k.castSucc • lift k) + c 5 • z
      map_add' := fun c1 c2 => by
        ext u; simp [Finset.sum_add_distrib, add_mul]; ring
      map_smul' := fun r c => by
        ext u; simp [Finset.mul_sum, mul_add, mul_assoc] }
  have hlift_dot : ∀ k : Fin 5, ∀ y : V → ℝ,
      dotProduct (lift k) y = ∑ i : Fin 10, (v5Int V5 k i : ℝ) * y (e i) := by
    intro k y
    simp only [dotProduct, lift, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.sum_ite_eq']
  have hmul_lift : ∀ k : Fin 5, ∀ i : Fin 10,
      (G.adjMatrix ℝ).mulVec (lift k) (e i) =
      ∑ j : Fin 10, (aInt a i j : ℝ) * (v5Int V5 k j : ℝ) := by
    intro k i
    simp only [Matrix.mulVec, dotProduct, lift, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      SimpleGraph.adjMatrix_apply, aInt, he i j]
    split_ifs <;> simp
  have hll : ∀ k l : Fin 5,
      dotProduct (lift k) ((G.adjMatrix ℝ).mulVec (lift l)) = if k = l then -2 else 0 := by
    intro k l
    rw [hlift_dot]
    simp_rw [hmul_lift, Finset.mul_sum]
    have hcast : (∑ i : Fin 10, ∑ j : Fin 10,
        (v5Int V5 k i : ℝ) * ((aInt a i j : ℝ) * (v5Int V5 l j : ℝ))) =
        ((∑ i : Fin 10, ∑ j : Fin 10, v5Int V5 k i * aInt a i j * v5Int V5 l j : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hcast, hV5 k l]
    split_ifs <;> norm_num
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
      (∑ k : Fin 5, (-2 : ℝ) * (c k.castSucc) ^ 2) +
      dotProduct z ((G.adjMatrix ℝ).mulVec z) * (c 5) ^ 2 := by
    change dotProduct ((∑ k : Fin 5, c k.castSucc • lift k) + c 5 • z)
      ((G.adjMatrix ℝ).mulVec ((∑ k : Fin 5, c k.castSucc • lift k) + c 5 • z)) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul]
    simp_rw [Matrix.mulVec_smul]
    rw [add_dotProduct, dotProduct_add, dotProduct_add]
    have h1 : dotProduct (∑ k : Fin 5, c k.castSucc • lift k)
        (∑ l : Fin 5, c l.castSucc • (G.adjMatrix ℝ).mulVec (lift l)) =
        ∑ k : Fin 5, (-2 : ℝ) * (c k.castSucc) ^ 2 := by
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
  have hsum_le : ∑ k : Fin 5, (-2 : ℝ) * (c k.castSucc) ^ 2 ≤ 0 :=
    Finset.sum_nonpos fun k _ => by nlinarith [sq_nonneg (c k.castSucc)]
  have h5_le : dotProduct z ((G.adjMatrix ℝ).mulVec z) * (c 5) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt hz_neg) (sq_nonneg _)
  have hsum_neg : ∀ k0 : Fin 5, c k0.castSucc ≠ 0 →
      ∑ k : Fin 5, (-2 : ℝ) * (c k.castSucc) ^ 2 < 0 := by
    intro k0 hk0
    have hpos : 0 < ∑ k : Fin 5, (2 : ℝ) * (c k.castSucc) ^ 2 := by
      have h1 : (2 : ℝ) * (c k0.castSucc) ^ 2 ≤ ∑ k : Fin 5, (2 : ℝ) * (c k.castSucc) ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin 5 => (2 : ℝ) * (c k.castSucc) ^ 2)
          (fun k _ => by positivity) (Finset.mem_univ k0)
      have h2 : 0 < (2 : ℝ) * (c k0.castSucc) ^ 2 := by positivity
      linarith
    have hneg_eq : (∑ k : Fin 5, (-2 : ℝ) * (c k.castSucc) ^ 2) =
        -(∑ k : Fin 5, (2 : ℝ) * (c k.castSucc) ^ 2) := by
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
    (e : Fin 10 → V) (he : ∀ i j : Fin 10, G.Adj (e i) (e j) ↔ aBit a i j = true)
    (_he_inj : Function.Injective e)
    (_hB_sym : ∀ i j : Fin 10, bInt B i j = bInt B j i)
    (hAB : ∀ i j : Fin 10, (∑ k : Fin 10, aInt a i k * bInt B k j) = if i = j then 1 else 0)
    (u : V) (_hu : ∀ i : Fin 10, u ≠ e i) :
    let w : Fin 10 → ℝ := fun i => if G.Adj (e i) u then 1 else 0
    let z : V → ℝ := fun x =>
      (if x = u then 1 else 0) - ∑ j : Fin 10, if x = e j then (∑ k : Fin 10, (bInt B j k : ℝ) * w k) else 0
    (∀ i : Fin 10, (G.adjMatrix ℝ).mulVec z (e i) = 0) ∧
    (∀ v : V, (∀ i : Fin 10, v ≠ e i) →
      let wv : Fin 10 → ℝ := fun i => if G.Adj (e i) v then 1 else 0
      let zv : V → ℝ := fun x =>
        (if x = v then 1 else 0) - ∑ j : Fin 10, if x = e j then (∑ k : Fin 10, (bInt B j k : ℝ) * wv k) else 0
      dotProduct zv ((G.adjMatrix ℝ).mulVec z) =
        (if G.Adj v u then (1 : ℝ) else 0) - (ipInt B (vMask G e v) (vMask G e u) : ℝ)) := by
  intro w z
  have hze : ∀ i : Fin 10, (G.adjMatrix ℝ).mulVec z (e i) = 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, z, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsub : (∑ x : V, G.adjMatrix ℝ (e i) x *
        ∑ j : Fin 10, if x = e j then ∑ k : Fin 10, (bInt B j k : ℝ) * w k else 0) =
        ∑ k : Fin 10, ((∑ j : Fin 10, aInt a i j * bInt B j k : ℤ) : ℝ) * w k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ j : Fin 10,
          (∑ x : V, G.adjMatrix ℝ (e i) x *
            if x = e j then ∑ k : Fin 10, (bInt B j k : ℝ) * w k else 0) =
          (aInt a i j : ℝ) * ∑ k : Fin 10, (bInt B j k : ℝ) * w k := by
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
    simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, SimpleGraph.adjMatrix_apply, w]
    split_ifs <;> ring
  refine ⟨hze, ?_⟩
  intro v hv wv zv
  simp only [dotProduct, zv, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : (∑ x : V, (∑ j : Fin 10, if x = e j then ∑ k : Fin 10, (bInt B j k : ℝ) * wv k else 0) *
      (G.adjMatrix ℝ).mulVec z x) = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hze j, mul_zero]
  rw [h2, sub_zero]
  simp only [Matrix.mulVec, dotProduct, z, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    SimpleGraph.adjMatrix_apply]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep : ∀ j : Fin 10,
      (∑ x : V, (if G.Adj v x then (1 : ℝ) else 0) *
        if x = e j then ∑ k : Fin 10, (bInt B j k : ℝ) * w k else 0) =
      (if G.Adj (e j) v then (1 : ℝ) else 0) * ∑ k : Fin 10, (bInt B j k : ℝ) * w k := by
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
    (a : Array ℕ) (B : Array (Array ℤ)) (V5 : Array (Array ℤ))
    (tri : G.CliqueFree 3)
    (no5 : ∀ v : V, ¬ ∃ b c d f : V, [v, b, c, d, f].Nodup ∧
      G.Adj v b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d f ∧ G.Adj f v)
    (hcap : {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5)
    (e : Fin 10 → V) (he : ∀ i j : Fin 10, G.Adj (e i) (e j) ↔ aBit a i j = true)
    (he_inj : Function.Injective e)
    (hB_sym : ∀ i j : Fin 10, bInt B i j = bInt B j i)
    (hAB : ∀ i j : Fin 10, (∑ k : Fin 10, aInt a i k * bInt B k j) = if i = j then 1 else 0)
    (hV5 : ∀ k l : Fin 5,
      (∑ i : Fin 10, ∑ j : Fin 10, v5Int V5 k i * aInt a i j * v5Int V5 l j) =
      if k = l then -2 else 0)
    (_hA_diag : ∀ i : Fin 10, aBit a i i = false) :
    (∀ u : V, isValidMask a B (vMask G e u) = true) ∧
    (∀ u v : V, G.Adj u v → canAdjMask a B (vMask G e u) (vMask G e v) = true) ∧
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → canNonAdjMask B (vMask G e u) (vMask G e v) = true) := by
  have hq_ek : ∀ k : Fin 10, ∀ u : V,
      ipInt B (vMask G e (e k)) (vMask G e u) = if G.Adj (e k) u then 1 else 0 := by
    intro k u
    unfold ipInt
    have h1 : ∀ i : Fin 10, (if (vMask G e (e k)).testBit i.val then (1 : ℤ) else 0) = aInt a i k := by
      intro i
      simp only [testBit_vMask, he i k, aInt]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin 10,
        (∑ i : Fin 10, aInt a i k * bInt B i j *
          if (vMask G e u).testBit j.val then 1 else 0) =
        (if k = j then 1 else 0) * (if (vMask G e u).testBit j.val then 1 else 0) := by
      intro j
      rw [← Finset.sum_mul]
      congr 1
      have hsymA : ∀ i : Fin 10, aInt a i k = aInt a k i := by
        intro i
        simp only [aInt, ← he i k, ← he k i, G.adj_comm]
      simp_rw [hsymA]
      exact hAB k j
    simp_rw [h2]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      testBit_vMask]
  have hq_le : ∀ u : V, qInt B (vMask G e u) ≤ 0 := by
    intro u
    by_cases hu : ∃ k : Fin 10, u = e k
    · obtain ⟨k, rfl⟩ := hu
      unfold qInt
      rw [hq_ek k (e k), if_neg (G.loopless.irrefl _)]
    · push Not at hu
      by_contra hgt
      push Not at hgt
      obtain ⟨hze, hdot⟩ := zVec_props G a B e he he_inj hB_sym hAB u hu
      let wu : Fin 10 → ℝ := fun i => if G.Adj (e i) u then 1 else 0
      let zu : V → ℝ := fun x =>
        (if x = u then 1 else 0) - ∑ j : Fin 10, if x = e j then (∑ k : Fin 10, (bInt B j k : ℝ) * wu k) else 0
      have hself : dotProduct zu ((G.adjMatrix ℝ).mulVec zu) =
          (if G.Adj u u then (1 : ℝ) else 0) - (ipInt B (vMask G e u) (vMask G e u) : ℝ) := hdot u hu
      rw [if_neg (G.loopless.irrefl u), zero_sub] at hself
      have hz_neg : dotProduct zu ((G.adjMatrix ℝ).mulVec zu) < 0 := by
        rw [hself]
        have : (0 : ℝ) < (qInt B (vMask G e u) : ℝ) := by exact_mod_cast hgt
        unfold qInt at this
        linarith
      exact six_neg_from_orth G a V5 hcap e he he_inj hV5 zu hze hz_neg
  have hschur : ∀ u v : V, u ≠ v →
      ((if G.Adj u v then (1 : ℤ) else 0) - ipInt B (vMask G e u) (vMask G e v)) ^ 2 ≤
      qInt B (vMask G e u) * qInt B (vMask G e v) := by
    intro u v huv
    by_cases hu : ∃ k : Fin 10, u = e k
    · obtain ⟨k, rfl⟩ := hu
      rw [hq_ek k v]
      have h0 : ((if G.Adj (e k) v then (1 : ℤ) else 0) - if G.Adj (e k) v then 1 else 0) ^ 2 = 0 := by ring
      rw [h0]
      exact mul_nonneg_of_nonpos_of_nonpos (hq_le (e k)) (hq_le v)
    · by_cases hv : ∃ k : Fin 10, v = e k
      · obtain ⟨k, rfl⟩ := hv
        have hip_sym : ipInt B (vMask G e u) (vMask G e (e k)) =
            ipInt B (vMask G e (e k)) (vMask G e u) := by
          unfold ipInt
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [hB_sym]; ring
        rw [hip_sym, hq_ek k u]
        have hadj_eq : (if G.Adj u (e k) then (1 : ℤ) else 0) = if G.Adj (e k) u then 1 else 0 := by
          simp [G.adj_comm]
        rw [hadj_eq]
        have h0 : ((if G.Adj (e k) u then (1 : ℤ) else 0) - if G.Adj (e k) u then 1 else 0) ^ 2 = 0 := by ring
        rw [h0]
        exact mul_nonneg_of_nonpos_of_nonpos (hq_le u) (hq_le (e k))
      · push Not at hu hv
        by_contra hlt
        push Not at hlt
        obtain ⟨hzu_orth, hzu_dot⟩ := zVec_props G a B e he he_inj hB_sym hAB u hu
        obtain ⟨hzv_orth, hzv_dot⟩ := zVec_props G a B e he he_inj hB_sym hAB v hv
        let wu : Fin 10 → ℝ := fun i => if G.Adj (e i) u then 1 else 0
        let wv : Fin 10 → ℝ := fun i => if G.Adj (e i) v then 1 else 0
        let zu : V → ℝ := fun x =>
          (if x = u then 1 else 0) - ∑ j : Fin 10, if x = e j then (∑ k : Fin 10, (bInt B j k : ℝ) * wu k) else 0
        let zv : V → ℝ := fun x =>
          (if x = v then 1 else 0) - ∑ j : Fin 10, if x = e j then (∑ k : Fin 10, (bInt B j k : ℝ) * wv k) else 0
        let q1 : ℝ := (qInt B (vMask G e u) : ℝ)
        let q2 : ℝ := (qInt B (vMask G e v) : ℝ)
        let s : ℝ := (((if G.Adj u v then (1 : ℤ) else 0) - ipInt B (vMask G e u) (vMask G e v) : ℤ) : ℝ)
        have hq1_le : q1 ≤ 0 := by dsimp only [q1]; exact_mod_cast hq_le u
        have hq2_le : q2 ≤ 0 := by dsimp only [q2]; exact_mod_cast hq_le v
        have hs_gt : q1 * q2 < s ^ 2 := by dsimp only [q1, q2, s]; exact_mod_cast hlt
        have hs_ne : s ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by norm_num)] at hs_gt
          have : 0 ≤ q1 * q2 := mul_nonneg_of_nonpos_of_nonpos hq1_le hq2_le
          linarith
        have h11 : dotProduct zu ((G.adjMatrix ℝ).mulVec zu) = -q1 := by
          have h := hzu_dot u hu
          rw [if_neg (G.loopless.irrefl u), zero_sub] at h
          exact h
        have h22 : dotProduct zv ((G.adjMatrix ℝ).mulVec zv) = -q2 := by
          have h := hzv_dot v hv
          rw [if_neg (G.loopless.irrefl v), zero_sub] at h
          exact h
        have h12 : dotProduct zu ((G.adjMatrix ℝ).mulVec zv) = s := by
          have h := hzv_dot u hu
          have hcast : (if G.Adj u v then (1 : ℝ) else 0) -
              (ipInt B (vMask G e u) (vMask G e v) : ℝ) = s := by
            simp only [s]; push_cast; split_ifs <;> ring
          rw [hcast] at h
          exact h
        have h21 : dotProduct zv ((G.adjMatrix ℝ).mulVec zu) = s := by
          have h := hzu_dot v hv
          have hip_sym : ipInt B (vMask G e v) (vMask G e u) =
              ipInt B (vMask G e u) (vMask G e v) := by
            unfold ipInt
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [hB_sym]; ring
          have hadj_eq : (if G.Adj v u then (1 : ℝ) else 0) = if G.Adj u v then 1 else 0 := by
            simp [G.adj_comm]
          rw [hip_sym, hadj_eq] at h
          have hcast : (if G.Adj u v then (1 : ℝ) else 0) -
              (ipInt B (vMask G e u) (vMask G e v) : ℝ) = s := by
            simp only [s]; push_cast; split_ifs <;> ring
          rw [hcast] at h
          exact h
        let α : ℝ := if q1 = 0 then (q2 - 1) * s else s
        let β : ℝ := if q1 = 0 then 2 * s ^ 2 else q1
        have hz_orth : ∀ i : Fin 10, (G.adjMatrix ℝ).mulVec (α • zu + β • zv) (e i) = 0 := by
          intro i
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
          have h1 : (G.adjMatrix ℝ).mulVec zu (e i) = 0 := hzu_orth i
          have h2 : (G.adjMatrix ℝ).mulVec zv (e i) = 0 := hzv_orth i
          rw [h1, h2]
          simp
        have hz_quad : dotProduct (α • zu + β • zv) ((G.adjMatrix ℝ).mulVec (α • zu + β • zv)) =
            α ^ 2 * (-q1) + 2 * α * β * s + β ^ 2 * (-q2) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            add_dotProduct, dotProduct_add, dotProduct_add]
          simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul]
          rw [h11, h12, h21, h22]
          ring
        have hz_neg : dotProduct (α • zu + β • zv) ((G.adjMatrix ℝ).mulVec (α • zu + β • zv)) < 0 := by
          rw [hz_quad]
          by_cases hq1z : q1 = 0
          · simp only [α, β, hq1z, ↓reduceIte]
            have hcalc : ((q2 - 1) * s) ^ 2 * -0 + 2 * ((q2 - 1) * s) * (2 * s ^ 2) * s +
                (2 * s ^ 2) ^ 2 * -q2 = -4 * (s ^ 2) ^ 2 := by ring
            rw [hcalc]
            have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs_ne
            nlinarith
          · simp only [α, β, hq1z, ↓reduceIte]
            have hq1_lt : q1 < 0 := lt_of_le_of_ne hq1_le hq1z
            nlinarith
        exact six_neg_from_orth G a V5 hcap e he he_inj hV5 (α • zu + β • zv) hz_orth hz_neg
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
    simp only [canNonAdjMask, decide_eq_true_eq]
    have h := hschur u v huv
    simp only [hna, ↓reduceIte, zero_sub, neg_sq] at h
    exact h

private lemma not_forced_common_nb
    {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (tri : G.CliqueFree 3)
    (B : Array (Array ℤ)) (e : Fin 10 → V)
    (hnonadj : ∀ u v : V, u ≠ v → ¬ G.Adj u v → canNonAdjMask B (vMask G e u) (vMask G e v) = true)
    {m1 m2 : ℕ} (hm12 : m1 ≠ m2) (h12 : canNonAdjMask B m1 m2 = false)
    {w1 w2 u : V} (hw1 : vMask G e w1 = m1) (hw2 : vMask G e w2 = m2)
    (h1u : canNonAdjMask B m1 (vMask G e u) = false)
    (h2u : canNonAdjMask B m2 (vMask G e u) = false)
    (hm1u : m1 ≠ vMask G e u) (hm2u : m2 ≠ vMask G e u) : False := by
  have hw12 : w1 ≠ w2 := fun h => hm12 (hw1 ▸ hw2 ▸ congrArg (vMask G e) h)
  have hw1u : w1 ≠ u := fun h => hm1u (hw1 ▸ congrArg (vMask G e) h)
  have hw2u : w2 ≠ u := fun h => hm2u (hw2 ▸ congrArg (vMask G e) h)
  have hadj12 : G.Adj w1 w2 := by
    by_contra hna
    have := hnonadj w1 w2 hw12 hna
    rw [hw1, hw2, h12] at this
    exact Bool.false_ne_true this
  have hadj1u : G.Adj w1 u := by
    by_contra hna
    have := hnonadj w1 u hw1u hna
    rw [hw1, h1u] at this
    exact Bool.false_ne_true this
  have hadj2u : G.Adj w2 u := by
    by_contra hna
    have := hnonadj w2 u hw2u hna
    rw [hw2, h2u] at this
    exact Bool.false_ne_true this
  exact no_triangle tri hadj12 hadj2u hadj1u

-- Graph H4[0]
private def arr0 : Array ℕ := #[194,261,522,20,40,80,33,257,642,260]
private def matB0 : Array (Array ℤ) := #[
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, -1],
  #[1, -2, 1, 1, -1, -1, 1, 1, -1, 1],
  #[0, 1, 0, 0, 0, 0, 0, -1, 0, 0],
  #[0, 1, 0, 0, 1, 0, -1, 0, 0, -1],
  #[0, -1, 0, 1, 0, 0, 0, 1, 0, 0],
  #[0, -1, 0, 0, 0, 0, 1, 0, 0, 1],
  #[0, 1, 0, -1, 0, 1, 0, -1, 0, 0],
  #[0, 1, -1, 0, 1, 0, -1, 0, 1, -1],
  #[0, -1, 0, 0, 0, 0, 0, 1, 0, 1],
  #[-1, 1, 0, -1, 0, 1, 0, -1, 1, 0]
]
private def matV0 : Array (Array ℤ) := #[
  #[-1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, -1, 1, 0, 0, 0, 0, 0, 0],
  #[-1, 0, 1, 0, -1, 1, 0, 0, 0, 0],
  #[-1, -1, 1, 1, -1, -1, 1, 0, 0, 0],
  #[1, -2, 0, 1, 0, -1, 0, 2, -1, 1]
]

private def col0Pres (m : ℕ) : Fin 5 :=
  match m with
  | 0 => 0
  | 1 => 2
  | 8 => 1
  | 20 => 0
  | 32 => 4
  | 33 => 4
  | 40 => 4
  | 66 => 3
  | 80 => 0
  | 128 => 1
  | 136 => 1
  | 194 => 3
  | 208 => 3
  | 256 => 2
  | 257 => 2
  | 260 => 0
  | 261 => 2
  | 514 => 1
  | 522 => 1
  | 552 => 1
  | 642 => 1
  | 650 => 1
  | _ => 0

private def col0Abs (m : ℕ) : Fin 5 :=
  match m with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 4 => 0
  | 5 => 0
  | 8 => 1
  | 10 => 1
  | 16 => 0
  | 20 => 0
  | 32 => 2
  | 33 => 2
  | 40 => 4
  | 64 => 1
  | 66 => 1
  | 80 => 3
  | 128 => 1
  | 130 => 1
  | 136 => 1
  | 192 => 1
  | 194 => 1
  | 256 => 0
  | 257 => 0
  | 260 => 0
  | 261 => 0
  | 272 => 0
  | 276 => 0
  | 288 => 2
  | 289 => 2
  | 512 => 1
  | 514 => 1
  | 520 => 1
  | 522 => 1
  | 552 => 4
  | 576 => 1
  | 640 => 1
  | 642 => 1
  | 648 => 1
  | 650 => 1
  | 704 => 1
  | 706 => 1
  | _ => 0

-- Graph H4[1]
private def arr1 : Array ℕ := #[194,261,10,532,40,80,33,257,130,8]
private def matB1 : Array (Array ℤ) := #[
  #[0, 0, 0, 0, -1, 0, 1, 0, 0, 1],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, -1],
  #[0, 1, 0, 0, 0, 0, 0, -1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  #[-1, 0, 0, 0, 0, 1, 0, 0, 1, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, -1],
  #[1, 0, 0, 0, 0, 0, 0, 0, -1, 0],
  #[0, 0, -1, 0, 0, 0, 0, 0, 1, 1],
  #[0, 0, 0, 0, 1, 0, -1, 1, 0, -1],
  #[1, -1, 0, 1, 0, -1, 0, 1, -1, 0]
]
private def matV1 : Array (Array ℤ) := #[
  #[-1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, -1, 1, 0, 0, 0, 0, 0, 0],
  #[-1, 0, 1, 0, -1, 1, 0, 0, 0, 0],
  #[-1, -1, 1, 1, -1, -1, 1, 0, 0, 0],
  #[-1, 1, 0, -1, -1, 1, 1, -2, 1, 1]
]

private def col1Both (m : ℕ) : Fin 5 :=
  match m with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 5 => 0
  | 8 => 1
  | 10 => 1
  | 32 => 0
  | 33 => 0
  | 40 => 3
  | 64 => 1
  | 66 => 1
  | 80 => 4
  | 128 => 1
  | 130 => 1
  | 136 => 1
  | 138 => 1
  | 192 => 1
  | 194 => 1
  | 208 => 4
  | 256 => 0
  | 257 => 0
  | 261 => 0
  | 288 => 0
  | 289 => 0
  | 532 => 2
  | 788 => 2
  | _ => 0

private def col1Only1 (m : ℕ) : Fin 5 :=
  match m with
  | 0 => 0
  | 1 => 2
  | 2 => 0
  | 4 => 4
  | 5 => 4
  | 8 => 0
  | 10 => 0
  | 32 => 2
  | 33 => 2
  | 40 => 2
  | 64 => 3
  | 66 => 3
  | 80 => 3
  | 128 => 0
  | 130 => 0
  | 136 => 0
  | 138 => 0
  | 194 => 3
  | 208 => 3
  | 256 => 4
  | 257 => 4
  | 260 => 1
  | 261 => 4
  | 288 => 4
  | 289 => 4
  | 512 => 1
  | 528 => 1
  | 532 => 1
  | 592 => 1
  | 784 => 1
  | 788 => 1
  | _ => 0

private def col1No1 (m : ℕ) : Fin 5 :=
  match m with
  | 0 => 0
  | 2 => 0
  | 4 => 4
  | 5 => 4
  | 8 => 0
  | 10 => 0
  | 16 => 3
  | 20 => 1
  | 32 => 2
  | 33 => 2
  | 40 => 2
  | 64 => 3
  | 66 => 3
  | 80 => 3
  | 128 => 0
  | 130 => 0
  | 136 => 0
  | 138 => 0
  | 144 => 3
  | 192 => 3
  | 194 => 3
  | 208 => 3
  | 256 => 4
  | 257 => 4
  | 260 => 1
  | 261 => 4
  | 288 => 4
  | 289 => 4
  | 512 => 4
  | 516 => 1
  | 528 => 1
  | 532 => 1
  | 576 => 1
  | 592 => 1
  | 768 => 4
  | 769 => 4
  | 772 => 1
  | 773 => 4
  | 784 => 1
  | 788 => 1
  | _ => 0

-- Graph H4[2]
private def arr2 : Array ℕ := #[194,261,10,20,552,80,33,1,2,16]
private def matB2 : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, -1],
  #[0, 0, 1, 0, 0, 0, 0, 0, -1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  #[0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, -1],
  #[1, 0, 0, 0, 0, -1, 0, 0, -1, 1],
  #[0, 1, 0, -1, 0, 0, 0, -1, 0, 1],
  #[0, 0, -1, 0, 1, 0, -1, 1, 1, 0]
]
private def matV2 : Array (Array ℤ) := #[
  #[-1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, -1, 1, 0, 0, 0, 0, 0, 0],
  #[-1, 0, 1, 0, -1, 1, 0, 0, 0, 0],
  #[-1, -1, 1, 1, -1, -1, 1, 0, 0, 0],
  #[0, 1, 1, -1, -1, 0, 1, -2, -1, 1]
]

private def col2Both (m : ℕ) : Fin 5 :=
  match m with
  | 0 => 0
  | 1 => 0
  | 2 => 4
  | 4 => 3
  | 5 => 3
  | 10 => 2
  | 16 => 1
  | 20 => 3
  | 33 => 0
  | 64 => 1
  | 66 => 4
  | 80 => 1
  | 128 => 4
  | 130 => 4
  | 138 => 4
  | 144 => 1
  | 192 => 4
  | 194 => 4
  | 208 => 1
  | 256 => 0
  | 257 => 0
  | 260 => 3
  | 261 => 3
  | 272 => 3
  | 276 => 3
  | 289 => 0
  | 552 => 2
  | _ => 0

private def col2Only130 (m : ℕ) : Fin 5 :=
  match m with
  | 0 => 0
  | 1 => 0
  | 2 => 4
  | 4 => 0
  | 5 => 0
  | 8 => 4
  | 10 => 4
  | 16 => 1
  | 20 => 3
  | 33 => 0
  | 64 => 1
  | 66 => 4
  | 80 => 1
  | 128 => 1
  | 130 => 1
  | 136 => 4
  | 138 => 4
  | 144 => 1
  | 192 => 1
  | 194 => 1
  | 208 => 1
  | 256 => 3
  | 260 => 0
  | 261 => 0
  | 272 => 3
  | 276 => 3
  | 289 => 0
  | 512 => 2
  | 544 => 2
  | 545 => 0
  | 552 => 2
  | _ => 0

private def col2No130 (m : ℕ) : Fin 5 :=
  match m with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 4 => 4
  | 5 => 1
  | 8 => 0
  | 10 => 0
  | 16 => 2
  | 20 => 4
  | 32 => 1
  | 33 => 1
  | 40 => 3
  | 64 => 2
  | 66 => 0
  | 80 => 2
  | 128 => 2
  | 136 => 0
  | 138 => 0
  | 144 => 2
  | 192 => 0
  | 194 => 0
  | 208 => 2
  | 256 => 4
  | 257 => 4
  | 260 => 4
  | 261 => 4
  | 272 => 4
  | 276 => 4
  | 288 => 1
  | 289 => 1
  | 512 => 3
  | 513 => 1
  | 514 => 3
  | 520 => 3
  | 522 => 3
  | 544 => 3
  | 545 => 1
  | 552 => 3
  | _ => 0

-- Matrix certificates
private lemma arr0_inj_rows : ∀ i j : Fin 10, (∀ k : Fin 10, aBit arr0 i k = aBit arr0 j k) → i = j := by decide
private lemma arr0_B_sym : ∀ i j : Fin 10, bInt matB0 i j = bInt matB0 j i := by decide
private lemma arr0_AB : ∀ i j : Fin 10, (∑ k : Fin 10, aInt arr0 i k * bInt matB0 k j) = if i = j then 1 else 0 := by decide
private lemma arr0_V5 : ∀ k l : Fin 5, (∑ i : Fin 10, ∑ j : Fin 10, v5Int matV0 k i * aInt arr0 i j * v5Int matV0 l j) = if k = l then -2 else 0 := by decide
private lemma arr0_diag : ∀ i : Fin 10, aBit arr0 i i = false := by decide

private lemma arr1_inj_rows : ∀ i j : Fin 10, (∀ k : Fin 10, aBit arr1 i k = aBit arr1 j k) → i = j := by decide
private lemma arr1_B_sym : ∀ i j : Fin 10, bInt matB1 i j = bInt matB1 j i := by decide
private lemma arr1_AB : ∀ i j : Fin 10, (∑ k : Fin 10, aInt arr1 i k * bInt matB1 k j) = if i = j then 1 else 0 := by decide
private lemma arr1_V5 : ∀ k l : Fin 5, (∑ i : Fin 10, ∑ j : Fin 10, v5Int matV1 k i * aInt arr1 i j * v5Int matV1 l j) = if k = l then -2 else 0 := by decide
private lemma arr1_diag : ∀ i : Fin 10, aBit arr1 i i = false := by decide
private lemma arr1_cna_1_192 : canNonAdjMask matB1 1 192 = false := by decide

private lemma arr2_inj_rows : ∀ i j : Fin 10, (∀ k : Fin 10, aBit arr2 i k = aBit arr2 j k) → i = j := by decide
private lemma arr2_B_sym : ∀ i j : Fin 10, bInt matB2 i j = bInt matB2 j i := by decide
private lemma arr2_AB : ∀ i j : Fin 10, (∑ k : Fin 10, aInt arr2 i k * bInt matB2 k j) = if i = j then 1 else 0 := by decide
private lemma arr2_V5 : ∀ k l : Fin 5, (∑ i : Fin 10, ∑ j : Fin 10, v5Int matV2 k i * aInt arr2 i j * v5Int matV2 l j) = if k = l then -2 else 0 := by decide
private lemma arr2_diag : ∀ i : Fin 10, aBit arr2 i i = false := by decide
private lemma arr2_cna_130_257 : canNonAdjMask matB2 130 257 = false := by decide

-- Leaf lists and C5 homomorphism certificates
private def valid0 : List ℕ := (List.range 1024).filter (isValidMask arr0 matB0)
private def coex0 : List ℕ := valid0.filter (fun m => decide (m = 208) || canAdjMask arr0 matB0 208 m || canNonAdjMask matB0 208 m)
private def abs0 : List ℕ := valid0.filter (fun m => decide (m ≠ 208))

private lemma cert_col0Pres :
    coex0.all (fun m1 => coex0.all fun m2 =>
      !canAdjMask arr0 matB0 m1 m2 || c5Adj (col0Pres m1) (col0Pres m2)) = true := by
  decide +kernel

private lemma cert_col0Abs :
    abs0.all (fun m1 => abs0.all fun m2 =>
      !canAdjMask arr0 matB0 m1 m2 || c5Adj (col0Abs m1) (col0Abs m2)) = true := by
  decide +kernel

private def valid1 : List ℕ := (List.range 1024).filter (isValidMask arr1 matB1)
private def s1Both : List ℕ := valid1.filter (fun m =>
  (decide (m = 1) || canAdjMask arr1 matB1 1 m || canNonAdjMask matB1 1 m) &&
  (decide (m = 192) || canAdjMask arr1 matB1 192 m || canNonAdjMask matB1 192 m) &&
  !(decide (m ≠ 1) && decide (m ≠ 192) && !canNonAdjMask matB1 1 m && !canNonAdjMask matB1 192 m))
private def s1Only1 : List ℕ := valid1.filter (fun m =>
  (decide (m = 1) || canAdjMask arr1 matB1 1 m || canNonAdjMask matB1 1 m) && decide (m ≠ 192))
private def s1No1 : List ℕ := valid1.filter (fun m => decide (m ≠ 1))

private lemma cert_col1Both :
    s1Both.all (fun m1 => s1Both.all fun m2 =>
      !canAdjMask arr1 matB1 m1 m2 || c5Adj (col1Both m1) (col1Both m2)) = true := by
  decide +kernel

private lemma cert_col1Only1 :
    s1Only1.all (fun m1 => s1Only1.all fun m2 =>
      !canAdjMask arr1 matB1 m1 m2 || c5Adj (col1Only1 m1) (col1Only1 m2)) = true := by
  decide +kernel

private lemma cert_col1No1 :
    s1No1.all (fun m1 => s1No1.all fun m2 =>
      !canAdjMask arr1 matB1 m1 m2 || c5Adj (col1No1 m1) (col1No1 m2)) = true := by
  decide +kernel

private def valid2 : List ℕ := (List.range 1024).filter (isValidMask arr2 matB2)
private def s2Both : List ℕ := valid2.filter (fun m =>
  (decide (m = 130) || canAdjMask arr2 matB2 130 m || canNonAdjMask matB2 130 m) &&
  (decide (m = 257) || canAdjMask arr2 matB2 257 m || canNonAdjMask matB2 257 m) &&
  !(decide (m ≠ 130) && decide (m ≠ 257) && !canNonAdjMask matB2 130 m && !canNonAdjMask matB2 257 m))
private def s2Only130 : List ℕ := valid2.filter (fun m =>
  (decide (m = 130) || canAdjMask arr2 matB2 130 m || canNonAdjMask matB2 130 m) && decide (m ≠ 257))
private def s2No130 : List ℕ := valid2.filter (fun m => decide (m ≠ 130))

private lemma cert_col2Both :
    s2Both.all (fun m1 => s2Both.all fun m2 =>
      !canAdjMask arr2 matB2 m1 m2 || c5Adj (col2Both m1) (col2Both m2)) = true := by
  decide +kernel

private lemma cert_col2Only130 :
    s2Only130.all (fun m1 => s2Only130.all fun m2 =>
      !canAdjMask arr2 matB2 m1 m2 || c5Adj (col2Only130 m1) (col2Only130 m2)) = true := by
  decide +kernel

private lemma cert_col2No130 :
    s2No130.all (fun m1 => s2No130.all fun m2 =>
      !canAdjMask arr2 matB2 m1 m2 || c5Adj (col2No130 m1) (col2No130 m2)) = true := by
  decide +kernel

private lemma solve_arr0
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3)
    (no5 : ∀ v : V, ¬ ∃ b c d f : V, [v, b, c, d, f].Nodup ∧
      G.Adj v b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d f ∧ G.Adj f v)
    (hcap : {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5)
    (e : Fin 10 → V) (he : ∀ i j : Fin 10, G.Adj (e i) (e j) ↔ aBit arr0 i j = true) :
    ∃ f : V → Fin 5, ∀ u v, G.Adj u v → (f v = f u + 1 ∨ f u = f v + 1) := by
  have he_inj : Function.Injective e := by
    intro i j hij
    apply arr0_inj_rows i j
    intro k
    have h1 : G.Adj (e i) (e k) ↔ G.Adj (e j) (e k) := by rw [hij]
    rw [he i k, he j k] at h1
    exact Bool.eq_iff_iff.mpr h1
  obtain ⟨hval, hadj, hnonadj⟩ :=
    anchor_valid_and_compat G arr0 matB0 matV0 tri no5 hcap e he he_inj
      arr0_B_sym arr0_AB arr0_V5 arr0_diag
  by_cases h208 : ∃ w : V, vMask G e w = 208
  · obtain ⟨w, hw⟩ := h208
    refine ⟨fun u => col0Pres (vMask G e u), ?_⟩
    have hmem : ∀ u : V, vMask G e u ∈ coex0 := by
      intro u
      simp only [coex0, List.mem_filter, valid0, List.mem_range, vMask_lt, hval u,
        and_self, true_and, Bool.or_eq_true, decide_eq_true_eq]
      by_cases huw : w = u
      · left; left; rw [← huw, hw]
      · by_cases hwu : G.Adj w u
        · left; right; rw [← hw]; exact hadj w u hwu
        · right; rw [← hw]; exact hnonadj w u huw hwu
    intro u v huv
    have hc := List.all_eq_true.mp cert_col0Pres (vMask G e u) (hmem u)
    have hc2 := List.all_eq_true.mp hc (vMask G e v) (hmem v)
    rw [hadj u v huv] at hc2
    simpa [c5Adj, decide_eq_true_eq] using hc2
  · push Not at h208
    refine ⟨fun u => col0Abs (vMask G e u), ?_⟩
    have hmem : ∀ u : V, vMask G e u ∈ abs0 := by
      intro u
      simp [abs0, valid0, vMask_lt, hval u, h208 u]
    intro u v huv
    have hc := List.all_eq_true.mp cert_col0Abs (vMask G e u) (hmem u)
    have hc2 := List.all_eq_true.mp hc (vMask G e v) (hmem v)
    rw [hadj u v huv] at hc2
    simpa [c5Adj, decide_eq_true_eq] using hc2

private lemma solve_arr1
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3)
    (no5 : ∀ v : V, ¬ ∃ b c d f : V, [v, b, c, d, f].Nodup ∧
      G.Adj v b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d f ∧ G.Adj f v)
    (hcap : {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5)
    (e : Fin 10 → V) (he : ∀ i j : Fin 10, G.Adj (e i) (e j) ↔ aBit arr1 i j = true) :
    ∃ f : V → Fin 5, ∀ u v, G.Adj u v → (f v = f u + 1 ∨ f u = f v + 1) := by
  have he_inj : Function.Injective e := by
    intro i j hij
    apply arr1_inj_rows i j
    intro k
    have h1 : G.Adj (e i) (e k) ↔ G.Adj (e j) (e k) := by rw [hij]
    rw [he i k, he j k] at h1
    exact Bool.eq_iff_iff.mpr h1
  obtain ⟨hval, hadj, hnonadj⟩ :=
    anchor_valid_and_compat G arr1 matB1 matV1 tri no5 hcap e he he_inj
      arr1_B_sym arr1_AB arr1_V5 arr1_diag
  by_cases h1 : ∃ w1 : V, vMask G e w1 = 1
  · obtain ⟨w1, hw1⟩ := h1
    have hcoex1 : ∀ u : V, (decide (vMask G e u = 1) ||
        canAdjMask arr1 matB1 1 (vMask G e u) ||
        canNonAdjMask matB1 1 (vMask G e u)) = true := by
      intro u
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      by_cases huw : w1 = u
      · left; left; rw [← huw, hw1]
      · by_cases hwu : G.Adj w1 u
        · left; right; rw [← hw1]; exact hadj w1 u hwu
        · right; rw [← hw1]; exact hnonadj w1 u huw hwu
    by_cases h192 : ∃ w2 : V, vMask G e w2 = 192
    · obtain ⟨w2, hw2⟩ := h192
      refine ⟨fun u => col1Both (vMask G e u), ?_⟩
      have hmem : ∀ u : V, vMask G e u ∈ s1Both := by
        intro u
        simp only [s1Both, List.mem_filter, valid1, List.mem_range, vMask_lt, hval u,
          and_self, true_and, Bool.and_eq_true, hcoex1 u, true_and]
        constructor
        · simp only [Bool.or_eq_true, decide_eq_true_eq]
          by_cases huw : w2 = u
          · left; left; rw [← huw, hw2]
          · by_cases hwu : G.Adj w2 u
            · left; right; rw [← hw2]; exact hadj w2 u hwu
            · right; rw [← hw2]; exact hnonadj w2 u huw hwu
        · rw [Bool.not_eq_true']
          by_contra hbad
          have hbt : (decide (vMask G e u ≠ 1) && decide (vMask G e u ≠ 192) &&
              !canNonAdjMask matB1 1 (vMask G e u) &&
              !canNonAdjMask matB1 192 (vMask G e u)) = true := by
            cases hval_b : (decide (vMask G e u ≠ 1) && decide (vMask G e u ≠ 192) &&
                !canNonAdjMask matB1 1 (vMask G e u) &&
                !canNonAdjMask matB1 192 (vMask G e u))
            · exact absurd hval_b hbad
            · rfl
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbt
          exact not_forced_common_nb tri matB1 e hnonadj (by decide) arr1_cna_1_192
            hw1 hw2 hbt.1.2 hbt.2 hbt.1.1.1.symm hbt.1.1.2.symm
      intro u v huv
      have hc := List.all_eq_true.mp cert_col1Both (vMask G e u) (hmem u)
      have hc2 := List.all_eq_true.mp hc (vMask G e v) (hmem v)
      rw [hadj u v huv] at hc2
      simpa [c5Adj, decide_eq_true_eq] using hc2
    · push Not at h192
      refine ⟨fun u => col1Only1 (vMask G e u), ?_⟩
      have hmem : ∀ u : V, vMask G e u ∈ s1Only1 := by
        intro u
        simp [s1Only1, valid1, vMask_lt, hval u, hcoex1 u, h192 u]
      intro u v huv
      have hc := List.all_eq_true.mp cert_col1Only1 (vMask G e u) (hmem u)
      have hc2 := List.all_eq_true.mp hc (vMask G e v) (hmem v)
      rw [hadj u v huv] at hc2
      simpa [c5Adj, decide_eq_true_eq] using hc2
  · push Not at h1
    refine ⟨fun u => col1No1 (vMask G e u), ?_⟩
    have hmem : ∀ u : V, vMask G e u ∈ s1No1 := by
      intro u
      simp [s1No1, valid1, vMask_lt, hval u, h1 u]
    intro u v huv
    have hc := List.all_eq_true.mp cert_col1No1 (vMask G e u) (hmem u)
    have hc2 := List.all_eq_true.mp hc (vMask G e v) (hmem v)
    rw [hadj u v huv] at hc2
    simpa [c5Adj, decide_eq_true_eq] using hc2

private lemma solve_arr2
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3)
    (no5 : ∀ v : V, ¬ ∃ b c d f : V, [v, b, c, d, f].Nodup ∧
      G.Adj v b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d f ∧ G.Adj f v)
    (hcap : {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 5)
    (e : Fin 10 → V) (he : ∀ i j : Fin 10, G.Adj (e i) (e j) ↔ aBit arr2 i j = true) :
    ∃ f : V → Fin 5, ∀ u v, G.Adj u v → (f v = f u + 1 ∨ f u = f v + 1) := by
  have he_inj : Function.Injective e := by
    intro i j hij
    apply arr2_inj_rows i j
    intro k
    have h1 : G.Adj (e i) (e k) ↔ G.Adj (e j) (e k) := by rw [hij]
    rw [he i k, he j k] at h1
    exact Bool.eq_iff_iff.mpr h1
  obtain ⟨hval, hadj, hnonadj⟩ :=
    anchor_valid_and_compat G arr2 matB2 matV2 tri no5 hcap e he he_inj
      arr2_B_sym arr2_AB arr2_V5 arr2_diag
  by_cases h130 : ∃ w1 : V, vMask G e w1 = 130
  · obtain ⟨w1, hw1⟩ := h130
    have hcoex1 : ∀ u : V, (decide (vMask G e u = 130) ||
        canAdjMask arr2 matB2 130 (vMask G e u) ||
        canNonAdjMask matB2 130 (vMask G e u)) = true := by
      intro u
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      by_cases huw : w1 = u
      · left; left; rw [← huw, hw1]
      · by_cases hwu : G.Adj w1 u
        · left; right; rw [← hw1]; exact hadj w1 u hwu
        · right; rw [← hw1]; exact hnonadj w1 u huw hwu
    by_cases h257 : ∃ w2 : V, vMask G e w2 = 257
    · obtain ⟨w2, hw2⟩ := h257
      refine ⟨fun u => col2Both (vMask G e u), ?_⟩
      have hmem : ∀ u : V, vMask G e u ∈ s2Both := by
        intro u
        simp only [s2Both, List.mem_filter, valid2, List.mem_range, vMask_lt, hval u,
          and_self, true_and, Bool.and_eq_true, hcoex1 u, true_and]
        constructor
        · simp only [Bool.or_eq_true, decide_eq_true_eq]
          by_cases huw : w2 = u
          · left; left; rw [← huw, hw2]
          · by_cases hwu : G.Adj w2 u
            · left; right; rw [← hw2]; exact hadj w2 u hwu
            · right; rw [← hw2]; exact hnonadj w2 u huw hwu
        · rw [Bool.not_eq_true']
          by_contra hbad
          have hbt : (decide (vMask G e u ≠ 130) && decide (vMask G e u ≠ 257) &&
              !canNonAdjMask matB2 130 (vMask G e u) &&
              !canNonAdjMask matB2 257 (vMask G e u)) = true := by
            cases hval_b : (decide (vMask G e u ≠ 130) && decide (vMask G e u ≠ 257) &&
                !canNonAdjMask matB2 130 (vMask G e u) &&
                !canNonAdjMask matB2 257 (vMask G e u))
            · exact absurd hval_b hbad
            · rfl
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbt
          exact not_forced_common_nb tri matB2 e hnonadj (by decide) arr2_cna_130_257
            hw1 hw2 hbt.1.2 hbt.2 hbt.1.1.1.symm hbt.1.1.2.symm
      intro u v huv
      have hc := List.all_eq_true.mp cert_col2Both (vMask G e u) (hmem u)
      have hc2 := List.all_eq_true.mp hc (vMask G e v) (hmem v)
      rw [hadj u v huv] at hc2
      simpa [c5Adj, decide_eq_true_eq] using hc2
    · push Not at h257
      refine ⟨fun u => col2Only130 (vMask G e u), ?_⟩
      have hmem : ∀ u : V, vMask G e u ∈ s2Only130 := by
        intro u
        simp [s2Only130, valid2, vMask_lt, hval u, hcoex1 u, h257 u]
      intro u v huv
      have hc := List.all_eq_true.mp cert_col2Only130 (vMask G e u) (hmem u)
      have hc2 := List.all_eq_true.mp hc (vMask G e v) (hmem v)
      rw [hadj u v huv] at hc2
      simpa [c5Adj, decide_eq_true_eq] using hc2
  · push Not at h130
    refine ⟨fun u => col2No130 (vMask G e u), ?_⟩
    have hmem : ∀ u : V, vMask G e u ∈ s2No130 := by
      intro u
      simp [s2No130, valid2, vMask_lt, hval u, h130 u]
    intro u v huv
    have hc := List.all_eq_true.mp cert_col2No130 (vMask G e u) (hmem u)
    have hc2 := List.all_eq_true.mp hc (vMask G e v) (hmem v)
    rw [hadj u v huv] at hc2
    simpa [c5Adj, decide_eq_true_eq] using hc2

end OMA.P_Erdos128_erdos_128_R10_H1_R1_H4

open OMA.P_Erdos128_erdos_128_R10_H1_R1_H4 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R10_H1_R1.H4 := by
  intro V _ _ G _ tri no5 hcap a ha e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact solve_arr0 G tri no5 hcap e he
  · exact solve_arr1 G tri no5 hcap e he
  · exact solve_arr2 G tri no5 hcap e he
