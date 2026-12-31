import OMAStatements.S_mo_487238_c2

namespace MO487238C2Proof

open OMA.S_mo_487238_c2

-- Part 1: General cominuscule maximal parabolic theorem

lemma coeff_eq_of_sum_eq {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : CominusculeMaxParabolic n V) {c d : Fin n → ℕ}
    (h : ∑ i : Fin n, (c i : ℝ) • R.α i = ∑ i : Fin n, (d i : ℝ) • R.α i) :
    ∀ i : Fin n, c i = d i := by
  have hsub : ∑ i : Fin n, ((c i : ℝ) - (d i : ℝ)) • R.α i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have hzero :=
    (Fintype.linearIndependent_iff.mp R.α_linIndep) (fun i => (c i : ℝ) - (d i : ℝ)) hsub
  intro i
  exact Nat.cast_injective (sub_eq_zero.mp (hzero i))

lemma α_eq_sum_indicator {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : CominusculeMaxParabolic n V) (m : Fin n) :
    R.α m = ∑ j : Fin n, ((if j = m then 1 else 0 : ℕ) : ℝ) • R.α j := by
  rw [Finset.sum_eq_single m]
  · simp
  · intro j _ hjm
    simp [hjm]
  · intro hm
    exact (hm (Finset.mem_univ m)).elim

lemma coeff_α {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : CominusculeMaxParabolic n V) (m i : Fin n) :
    R.coeff (R.α m) i = if i = m then 1 else 0 := by
  have h1 : R.α m = ∑ j : Fin n, (R.coeff (R.α m) j : ℝ) • R.α j :=
    R.pos_decomp (R.α m) (R.α_mem_pos m)
  have h2 : R.α m = ∑ j : Fin n, ((if j = m then 1 else 0 : ℕ) : ℝ) • R.α j :=
    α_eq_sum_indicator R m
  exact coeff_eq_of_sum_eq R (h1.symm.trans h2) i

lemma neg_α_k_mem_cotangentWeights {n : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (R : CominusculeMaxParabolic n V) :
    -R.α R.k ∈ cotangentWeights R := by
  simp only [cotangentWeights, Finset.mem_image, Finset.mem_filter]
  refine ⟨R.α R.k, ⟨R.α_mem_pos R.k, ?_⟩, rfl⟩
  rw [coeff_α R R.k R.k]
  simp

lemma inner_α_pos {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : CominusculeMaxParabolic n V) (j : Fin n) :
    0 < inner ℝ (R.α j) (R.α j) :=
  real_inner_self_pos.mpr (R.α_linIndep.ne_zero j)

lemma neg_α_k_isLeviDominant {n : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (R : CominusculeMaxParabolic n V) :
    IsLeviDominant R (-R.α R.k) := by
  intro j hj
  unfold corootPair
  have hden : 0 < inner ℝ (R.α j) (R.α j) := inner_α_pos R j
  have hnum : 0 ≤ 2 * inner ℝ (-R.α R.k) (R.α j) := by
    rw [inner_neg_left]
    have hobt : inner ℝ (R.α R.k) (R.α j) ≤ 0 := R.α_obtuse R.k j hj.symm
    linarith
  exact div_nonneg hnum hden.le

lemma neg_α_k_isLeviHighest {n : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (R : CominusculeMaxParabolic n V) :
    IsLeviHighest R (-R.α R.k) := by
  refine ⟨neg_α_k_mem_cotangentWeights R, ?_⟩
  intro ν hν
  simp only [cotangentWeights, Finset.mem_image, Finset.mem_filter] at hν
  rcases hν with ⟨γ, ⟨hγpos, hγkpos⟩, rfl⟩
  have hγkle : R.coeff γ R.k ≤ 1 := R.cominuscule γ hγpos
  have hγkeq : R.coeff γ R.k = 1 := by omega
  let m : Fin n → ℕ := fun j => if j = R.k then 0 else R.coeff γ j
  refine ⟨m, by simp [m], ?_⟩
  have hsum : ∑ j : Fin n, (m j : ℝ) • R.α j + R.α R.k = γ := by
    rw [α_eq_sum_indicator R R.k, R.pos_decomp γ hγpos, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul]
    by_cases hjk : j = R.k
    · subst hjk
      simp [m, hγkeq]
    · simp [m, hjk]
  calc
    -R.α R.k - -γ = γ - R.α R.k := by abel
    _ = ∑ j : Fin n, (m j : ℝ) • R.α j := by
      rw [← hsum]
      abel

lemma leviHighest_unique {n : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (R : CominusculeMaxParabolic n V) (μ : V)
    (hμ : IsLeviHighest R μ) :
    μ = -R.α R.k := by
  have h1 : LeviLe R μ (-R.α R.k) := (neg_α_k_isLeviHighest R).2 μ hμ.1
  have h2 : LeviLe R (-R.α R.k) μ := hμ.2 (-R.α R.k) (neg_α_k_mem_cotangentWeights R)
  rcases h1 with ⟨m1, _, hm1⟩
  rcases h2 with ⟨m2, _, hm2⟩
  have hsum0 : ∑ j : Fin n, ((m1 j + m2 j : ℕ) : ℝ) • R.α j =
      ∑ j : Fin n, ((0 : ℕ) : ℝ) • R.α j := by
    have hadd : (-R.α R.k - μ) + (μ - -R.α R.k) = 0 := by abel
    rw [hm1, hm2, ← Finset.sum_add_distrib] at hadd
    calc
      ∑ j : Fin n, ((m1 j + m2 j : ℕ) : ℝ) • R.α j
          = ∑ j : Fin n, ((m1 j : ℝ) • R.α j + (m2 j : ℝ) • R.α j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            push_cast
            rw [add_smul]
      _ = 0 := hadd
      _ = ∑ j : Fin n, ((0 : ℕ) : ℝ) • R.α j := by simp
  have hm1_zero : ∀ j : Fin n, m1 j = 0 := by
    intro j
    have h0 := coeff_eq_of_sum_eq R hsum0 j
    omega
  have hdiff : -R.α R.k - μ = 0 := by
    rw [hm1]
    simp [hm1_zero]
  exact (sub_eq_zero.mp hdiff).symm

lemma neg_α_k_add_not_mem {n : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (R : CominusculeMaxParabolic n V) (j : Fin n) (hj : j ≠ R.k) :
    -R.α R.k + R.α j ∉ cotangentWeights R := by
  intro hmem
  simp only [cotangentWeights, Finset.mem_image, Finset.mem_filter] at hmem
  rcases hmem with ⟨γ, ⟨hγpos, _⟩, hγeq⟩
  have hγsum : γ + R.α j = R.α R.k := by
    have hneg : -(-γ) = -(-R.α R.k + R.α j) := congrArg Neg.neg hγeq
    rw [neg_neg] at hneg
    calc
      γ + R.α j = -(-R.α R.k + R.α j) + R.α j := by rw [hneg]
      _ = R.α R.k := by abel
  have heq :
      ∑ i : Fin n, ((R.coeff γ i + if i = j then 1 else 0 : ℕ) : ℝ) • R.α i =
      ∑ i : Fin n, ((if i = R.k then 1 else 0 : ℕ) : ℝ) • R.α i := by
    calc
      ∑ i : Fin n, ((R.coeff γ i + if i = j then 1 else 0 : ℕ) : ℝ) • R.α i
          = ∑ i : Fin n, (R.coeff γ i : ℝ) • R.α i +
            ∑ i : Fin n, ((if i = j then 1 else 0 : ℕ) : ℝ) • R.α i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            push_cast
            rw [add_smul]
      _ = γ + R.α j := by rw [← R.pos_decomp γ hγpos, ← α_eq_sum_indicator R j]
      _ = R.α R.k := hγsum
      _ = ∑ i : Fin n, ((if i = R.k then 1 else 0 : ℕ) : ℝ) • R.α i := α_eq_sum_indicator R R.k
  have hjc := coeff_eq_of_sum_eq R heq j
  simp [hj] at hjc

lemma part1 :
    ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (R : CominusculeMaxParabolic n V),
      -R.α R.k ∈ cotangentWeights R ∧
      IsLeviDominant R (-R.α R.k) ∧
      IsLeviHighest R (-R.α R.k) ∧
      (∀ μ : V, IsLeviHighest R μ → μ = -R.α R.k) ∧
      (∀ j : Fin n, j ≠ R.k → -R.α R.k + R.α j ∉ cotangentWeights R) := by
  intro n V _ _ R
  exact ⟨neg_α_k_mem_cotangentWeights R, neg_α_k_isLeviDominant R, neg_α_k_isLeviHighest R,
    leviHighest_unique R, neg_α_k_add_not_mem R⟩

-- Part 2: Explicit C_2 cominuscule parabolic system on EuclideanSpace ℝ (Fin 2)

noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

lemma vec2_apply_0 (x y : ℝ) : (vec2 x y).ofLp 0 = x := rfl
lemma vec2_apply_1 (x y : ℝ) : (vec2 x y).ofLp 1 = y := rfl

lemma inner_vec2 (x1 y1 x2 y2 : ℝ) :
    inner ℝ (vec2 x1 y1) (vec2 x2 y2) = x1 * x2 + y1 * y2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [vec2, dotProduct, Fin.sum_univ_two, mul_comm]

lemma vec2_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext i
  fin_cases i
  · exact h0
  · exact h1

noncomputable def c2α : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => vec2 1 (-1)
  | ⟨1, _⟩ => vec2 0 2

noncomputable def c2lam : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => vec2 1 0
  | ⟨1, _⟩ => vec2 1 1

lemma c2α_0 : c2α 0 = vec2 1 (-1) := rfl
lemma c2α_1 : c2α 1 = vec2 0 2 := rfl
lemma c2lam_0 : c2lam 0 = vec2 1 0 := rfl
lemma c2lam_1 : c2lam 1 = vec2 1 1 := rfl

lemma c2α_0_add_1 : c2α 0 + c2α 1 = vec2 1 1 := by
  apply vec2_ext
  · simp [c2α_0, c2α_1, vec2]
  · simp [c2α_0, c2α_1, vec2]; norm_num

lemma c2α_two_0_add_1 : (2 : ℝ) • c2α 0 + c2α 1 = vec2 2 0 := by
  apply vec2_ext <;> simp [c2α_0, c2α_1, vec2]

lemma vec2_ne_of_0 {x1 y1 x2 y2 : ℝ} (h : x1 ≠ x2) : vec2 x1 y1 ≠ vec2 x2 y2 := by
  intro heq
  apply h
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 0) heq

lemma vec2_ne_of_1 {x1 y1 x2 y2 : ℝ} (h : y1 ≠ y2) : vec2 x1 y1 ≠ vec2 x2 y2 := by
  intro heq
  apply h
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 1) heq

lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma c2α_linIndep : LinearIndependent ℝ c2α := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • c2α 0 + g 1 • c2α 1 = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have h0 : (g 0 • c2α 0 + g 1 • c2α 1).ofLp 0 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 0) hsum
  have h1 : (g 0 • c2α 0 + g 1 • c2α 1).ofLp 1 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 1) hsum
  simp [c2α_0, c2α_1, vec2] at h0 h1
  intro i
  rcases fin2_eq i with rfl | rfl
  · exact h0
  · linarith

lemma c2α_obtuse : ∀ i j : Fin 2, i ≠ j → inner ℝ (c2α i) (c2α j) ≤ 0 := by
  intro i j hij
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
  · exact (hij rfl).elim
  · rw [c2α_0, c2α_1, inner_vec2]; norm_num
  · rw [c2α_1, c2α_0, inner_vec2]; norm_num
  · exact (hij rfl).elim

noncomputable def c2PosRoots : Finset (EuclideanSpace ℝ (Fin 2)) :=
  open Classical in
  {c2α 0, c2α 1, c2α 0 + c2α 1, (2 : ℝ) • c2α 0 + c2α 1}

noncomputable def c2Coeff (v : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℕ :=
  open Classical in
  if v = c2α 0 then ![1, 0]
  else if v = c2α 1 then ![0, 1]
  else if v = c2α 0 + c2α 1 then ![1, 1]
  else if v = (2 : ℝ) • c2α 0 + c2α 1 then ![2, 1]
  else ![0, 0]

lemma c2r1_ne_r2 : c2α 0 ≠ c2α 1 := by
  rw [c2α_0, c2α_1]; exact vec2_ne_of_0 (by norm_num)

lemma c2r1_ne_r3 : c2α 0 ≠ c2α 0 + c2α 1 := by
  rw [c2α_0_add_1, c2α_0]; exact vec2_ne_of_1 (by norm_num)

lemma c2r1_ne_r4 : c2α 0 ≠ (2 : ℝ) • c2α 0 + c2α 1 := by
  rw [c2α_two_0_add_1, c2α_0]; exact vec2_ne_of_0 (by norm_num)

lemma c2r2_ne_r3 : c2α 1 ≠ c2α 0 + c2α 1 := by
  rw [c2α_0_add_1, c2α_1]; exact vec2_ne_of_0 (by norm_num)

lemma c2r2_ne_r4 : c2α 1 ≠ (2 : ℝ) • c2α 0 + c2α 1 := by
  rw [c2α_two_0_add_1, c2α_1]; exact vec2_ne_of_0 (by norm_num)

lemma c2r3_ne_r4 : c2α 0 + c2α 1 ≠ (2 : ℝ) • c2α 0 + c2α 1 := by
  rw [c2α_0_add_1, c2α_two_0_add_1]; exact vec2_ne_of_0 (by norm_num)

lemma c2Coeff_r1 : c2Coeff (c2α 0) = ![1, 0] := by
  unfold c2Coeff; simp

lemma c2Coeff_r2 : c2Coeff (c2α 1) = ![0, 1] := by
  unfold c2Coeff; simp [c2r1_ne_r2.symm]

lemma c2Coeff_r3 : c2Coeff (c2α 0 + c2α 1) = ![1, 1] := by
  unfold c2Coeff; simp [c2r1_ne_r3.symm, c2r2_ne_r3.symm]

lemma c2Coeff_r4 : c2Coeff ((2 : ℝ) • c2α 0 + c2α 1) = ![2, 1] := by
  unfold c2Coeff; simp [c2r1_ne_r4.symm, c2r2_ne_r4.symm, c2r3_ne_r4.symm]

noncomputable def c2R : CominusculeMaxParabolic 2 (EuclideanSpace ℝ (Fin 2)) where
  α := c2α
  α_linIndep := c2α_linIndep
  α_obtuse := c2α_obtuse
  posRoots := c2PosRoots
  α_mem_pos := by
    intro i
    unfold c2PosRoots
    rcases fin2_eq i with rfl | rfl
    · simp
    · simp
  coeff := c2Coeff
  pos_decomp := by
    intro γ hγ
    unfold c2PosRoots at hγ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with rfl | rfl | rfl | rfl
    · rw [c2Coeff_r1, Fin.sum_univ_two]; simp
    · rw [c2Coeff_r2, Fin.sum_univ_two]; simp
    · rw [c2Coeff_r3, Fin.sum_univ_two]; simp
    · rw [c2Coeff_r4, Fin.sum_univ_two]; simp
  k := 1
  cominuscule := by
    intro γ hγ
    unfold c2PosRoots at hγ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with rfl | rfl | rfl | rfl
    · rw [c2Coeff_r1]; simp
    · rw [c2Coeff_r2]; simp
    · rw [c2Coeff_r3]; simp
    · rw [c2Coeff_r4]; simp

lemma c2_corootPair_0 (x y : ℝ) : corootPair c2R (vec2 x y) 0 = x - y := by
  unfold corootPair
  change (2 * inner ℝ (vec2 x y) (c2α 0)) / inner ℝ (c2α 0) (c2α 0) = x - y
  rw [c2α_0, inner_vec2, inner_vec2]
  ring

lemma c2_corootPair_1 (x y : ℝ) : corootPair c2R (vec2 x y) 1 = y := by
  unfold corootPair
  change (2 * inner ℝ (vec2 x y) (c2α 1)) / inner ℝ (c2α 1) (c2α 1) = y
  rw [c2α_1, inner_vec2, inner_vec2]
  ring

lemma part2 :
    ∃ (R : CominusculeMaxParabolic 2 (EuclideanSpace ℝ (Fin 2)))
      (lam : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      R.k = 1 ∧
      (∀ i j : Fin 2, corootPair R (lam i) j = if i = j then 1 else 0) ∧
      let a1 := R.α 0
      let a2 := R.α 1
      let w0 := -a2
      let w1 := -(a1 + a2)
      let w2 := -((2 : ℝ) • a1 + a2)
      corootPair R a1 1 = -1 ∧
      corootPair R a2 0 = -2 ∧
      (∀ γ : EuclideanSpace ℝ (Fin 2),
        γ ∈ R.posRoots ↔ γ = a1 ∨ γ = a2 ∨ γ = a1 + a2 ∨ γ = (2 : ℝ) • a1 + a2) ∧
      (∀ μ : EuclideanSpace ℝ (Fin 2),
        μ ∈ cotangentWeights R ↔ μ = w0 ∨ μ = w1 ∨ μ = w2) ∧
      w0 ≠ w1 ∧ w0 ≠ w2 ∧ w1 ≠ w2 ∧
      w0 = (2 : ℝ) • lam 0 - (2 : ℝ) • lam 1 ∧
      w1 = -lam 1 ∧
      w2 = -((2 : ℝ) • lam 0) ∧
      corootPair R w0 0 = 2 ∧
      corootPair R w1 0 = 0 ∧
      corootPair R w2 0 = -2 ∧
      IsLeviDominant R w0 ∧
      IsLeviDominant R w1 ∧
      ¬ IsLeviDominant R w2 ∧
      IsLeviHighest R w0 ∧
      ¬ IsLeviHighest R w1 ∧
      w1 + a1 = w0 := by
  refine ⟨c2R, c2lam, rfl, ?_, ?_⟩
  · intro i j
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · rw [c2lam_0, c2_corootPair_0]; norm_num
    · rw [c2lam_0, c2_corootPair_1]; norm_num
    · rw [c2lam_1, c2_corootPair_0]; norm_num
    · rw [c2lam_1, c2_corootPair_1]; norm_num
  · dsimp only
    have hw0_eq : -c2R.α 1 = vec2 0 (-2) := by
      apply vec2_ext <;> simp [c2R, c2α_1, vec2]
    have hw1_eq : -(c2R.α 0 + c2R.α 1) = vec2 (-1) (-1) := by
      change -(c2α 0 + c2α 1) = vec2 (-1) (-1)
      rw [c2α_0_add_1]
      apply vec2_ext <;> simp [vec2]
    have hw2_eq : -((2 : ℝ) • c2R.α 0 + c2R.α 1) = vec2 (-2) 0 := by
      change -((2 : ℝ) • c2α 0 + c2α 1) = vec2 (-2) 0
      rw [c2α_two_0_add_1]
      apply vec2_ext <;> simp [vec2]
    have hcart1 : corootPair c2R (c2R.α 0) 1 = -1 := by
      change corootPair c2R (c2α 0) 1 = -1
      rw [c2α_0, c2_corootPair_1]
    have hcart2 : corootPair c2R (c2R.α 1) 0 = -2 := by
      change corootPair c2R (c2α 1) 0 = -2
      rw [c2α_1, c2_corootPair_0]
      norm_num
    have hpos : ∀ γ : EuclideanSpace ℝ (Fin 2),
        γ ∈ c2R.posRoots ↔
        γ = c2R.α 0 ∨ γ = c2R.α 1 ∨ γ = c2R.α 0 + c2R.α 1 ∨ γ = (2 : ℝ) • c2R.α 0 + c2R.α 1 := by
      intro γ
      change γ ∈ c2PosRoots ↔ _
      unfold c2PosRoots
      simp [c2R]
    have hcot : ∀ μ : EuclideanSpace ℝ (Fin 2),
        μ ∈ cotangentWeights c2R ↔
        μ = -c2R.α 1 ∨ μ = -(c2R.α 0 + c2R.α 1) ∨ μ = -((2 : ℝ) • c2R.α 0 + c2R.α 1) := by
      intro μ
      simp only [cotangentWeights, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨γ, ⟨hγpos, hγk⟩, rfl⟩
        change γ ∈ c2PosRoots at hγpos
        unfold c2PosRoots at hγpos
        simp only [Finset.mem_insert, Finset.mem_singleton] at hγpos
        rcases hγpos with rfl | rfl | rfl | rfl
        · change 0 < c2Coeff (c2α 0) 1 at hγk
          rw [c2Coeff_r1] at hγk
          simp at hγk
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · refine ⟨c2α 1, ⟨by unfold c2R c2PosRoots; simp, ?_⟩, rfl⟩
          change 0 < c2Coeff (c2α 1) 1
          rw [c2Coeff_r2]; simp
        · refine ⟨c2α 0 + c2α 1, ⟨by unfold c2R c2PosRoots; simp, ?_⟩, rfl⟩
          change 0 < c2Coeff (c2α 0 + c2α 1) 1
          rw [c2Coeff_r3]; simp
        · refine ⟨(2 : ℝ) • c2α 0 + c2α 1, ⟨by unfold c2R c2PosRoots; simp, ?_⟩, rfl⟩
          change 0 < c2Coeff ((2 : ℝ) • c2α 0 + c2α 1) 1
          rw [c2Coeff_r4]; simp
    have hw01 : -c2R.α 1 ≠ -(c2R.α 0 + c2R.α 1) := by
      rw [hw0_eq, hw1_eq]; exact vec2_ne_of_0 (by norm_num)
    have hw02 : -c2R.α 1 ≠ -((2 : ℝ) • c2R.α 0 + c2R.α 1) := by
      rw [hw0_eq, hw2_eq]; exact vec2_ne_of_0 (by norm_num)
    have hw12 : -(c2R.α 0 + c2R.α 1) ≠ -((2 : ℝ) • c2R.α 0 + c2R.α 1) := by
      rw [hw1_eq, hw2_eq]; exact vec2_ne_of_0 (by norm_num)
    have hw0_lam : -c2R.α 1 = (2 : ℝ) • c2lam 0 - (2 : ℝ) • c2lam 1 := by
      rw [hw0_eq]
      apply vec2_ext <;> simp [c2lam_0, c2lam_1, vec2]
    have hw1_lam : -(c2R.α 0 + c2R.α 1) = -c2lam 1 := by
      rw [hw1_eq]
      apply vec2_ext <;> simp [c2lam_1, vec2]
    have hw2_lam : -((2 : ℝ) • c2R.α 0 + c2R.α 1) = -((2 : ℝ) • c2lam 0) := by
      rw [hw2_eq]
      apply vec2_ext <;> simp [c2lam_0, vec2]
    have hp0 : corootPair c2R (-c2R.α 1) 0 = 2 := by
      rw [hw0_eq, c2_corootPair_0]; norm_num
    have hp1 : corootPair c2R (-(c2R.α 0 + c2R.α 1)) 0 = 0 := by
      rw [hw1_eq, c2_corootPair_0]; norm_num
    have hp2 : corootPair c2R (-((2 : ℝ) • c2R.α 0 + c2R.α 1)) 0 = -2 := by
      rw [hw2_eq, c2_corootPair_0]; norm_num
    have hdom0 : IsLeviDominant c2R (-c2R.α 1) :=
      neg_α_k_isLeviDominant c2R
    have hdom1 : IsLeviDominant c2R (-(c2R.α 0 + c2R.α 1)) := by
      intro j hj
      rcases fin2_eq j with rfl | rfl
      · rw [hp1]
      · exact (hj rfl).elim
    have hndom2 : ¬ IsLeviDominant c2R (-((2 : ℝ) • c2R.α 0 + c2R.α 1)) := by
      intro hdom
      have h0 : 0 ≤ corootPair c2R (-((2 : ℝ) • c2R.α 0 + c2R.α 1)) 0 :=
        hdom 0 (by decide)
      rw [hp2] at h0
      linarith
    have hhigh0 : IsLeviHighest c2R (-c2R.α 1) :=
      neg_α_k_isLeviHighest c2R
    have hnhigh1 : ¬ IsLeviHighest c2R (-(c2R.α 0 + c2R.α 1)) := by
      intro hh
      exact hw01 (leviHighest_unique c2R _ hh).symm
    have hadd : -(c2R.α 0 + c2R.α 1) + c2R.α 0 = -c2R.α 1 := by abel
    exact ⟨hcart1, hcart2, hpos, hcot, hw01, hw02, hw12, hw0_lam, hw1_lam, hw2_lam,
      hp0, hp1, hp2, hdom0, hdom1, hndom2, hhigh0, hnhigh1, hadd⟩

-- Part 3: Explicit irreducible 3-dimensional sl_2 representation on Fin 3 → ℂ

def matH : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(2 : ℂ), 0, 0], ![0, 0, 0], ![0, 0, -2]]

def matE : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(0 : ℂ), 2, 0], ![0, 0, 1], ![0, 0, 0]]

def matF : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(0 : ℂ), 0, 0], ![1, 0, 0], ![0, 2, 0]]

def eVec0 : Fin 3 → ℂ := Pi.single 0 1
def eVec1 : Fin 3 → ℂ := Pi.single 1 1
def eVec2 : Fin 3 → ℂ := Pi.single 2 1

lemma matH_mul_matE : matH * matE - matE * matH = (2 : ℂ) • matE := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matH, matE]

lemma matH_mul_matF : matH * matF - matF * matH = -(2 : ℂ) • matF := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matH, matF]

lemma matE_mul_matF : matE * matF - matF * matE = matH := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matH, matE, matF]

lemma matH_mulVec_0 (v : Fin 3 → ℂ) : matH.mulVec v 0 = 2 * v 0 := by
  simp [matH, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma matH_mulVec_1 (v : Fin 3 → ℂ) : matH.mulVec v 1 = 0 := by
  simp [matH, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma matH_mulVec_2 (v : Fin 3 → ℂ) : matH.mulVec v 2 = -2 * v 2 := by
  simp [matH, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma matH_eVec0 : matH.mulVec eVec0 = (2 : ℂ) • eVec0 := by
  ext i
  fin_cases i <;> simp [matH, eVec0]

lemma matH_eVec1 : matH.mulVec eVec1 = (0 : ℂ) • eVec1 := by
  ext i
  fin_cases i <;> simp [matH, eVec1]

lemma matH_eVec2 : matH.mulVec eVec2 = -(2 : ℂ) • eVec2 := by
  ext i
  fin_cases i <;> simp [matH, eVec2]

lemma matE_eVec0 : matE.mulVec eVec0 = 0 := by
  ext i
  fin_cases i <;> simp [matE, eVec0]

lemma matE_eVec1 : matE.mulVec eVec1 = (2 : ℂ) • eVec0 := by
  ext i
  fin_cases i <;> simp [matE, eVec0, eVec1]

lemma matE_eVec2 : matE.mulVec eVec2 = eVec1 := by
  ext i
  fin_cases i <;> simp [matE, eVec1, eVec2]

lemma matF_eVec0 : matF.mulVec eVec0 = eVec1 := by
  ext i
  fin_cases i <;> simp [matF, eVec0, eVec1]

lemma matF_eVec1 : matF.mulVec eVec1 = (2 : ℂ) • eVec2 := by
  ext i
  fin_cases i <;> simp [matF, eVec1, eVec2]

lemma matE_eVec1_ne_zero : matE.mulVec eVec1 ≠ 0 := by
  intro h
  have h0 := congr_fun h 0
  rw [matE_eVec1] at h0
  simp [eVec0] at h0

lemma matE_ker_iff (v : Fin 3 → ℂ) :
    matE.mulVec v = 0 ↔ ∃ c : ℂ, v = c • eVec0 := by
  constructor
  · intro hv
    have h0 := congr_fun hv 0
    have h1 := congr_fun hv 1
    simp [matE, dotProduct, Fin.sum_univ_three] at h0 h1
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i
    · simp [eVec0]
    · simp [eVec0, h0]
    · simp [eVec0, h1]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, matE_eVec0, smul_zero]

lemma proj_eVec0 (v : Fin 3 → ℂ) :
    (1 / 8 : ℂ) • (matH.mulVec (matH.mulVec v) + (2 : ℂ) • matH.mulVec v) = v 0 • eVec0 := by
  ext i
  fin_cases i
  · change (1 / 8 : ℂ) * (matH.mulVec (matH.mulVec v) 0 + (2 : ℂ) * matH.mulVec v 0) = v 0 * eVec0 0
    rw [matH_mulVec_0, matH_mulVec_0]
    simp [eVec0]; ring
  · change (1 / 8 : ℂ) * (matH.mulVec (matH.mulVec v) 1 + (2 : ℂ) * matH.mulVec v 1) = v 0 * eVec0 1
    rw [matH_mulVec_1, matH_mulVec_1]
    simp [eVec0]
  · change (1 / 8 : ℂ) * (matH.mulVec (matH.mulVec v) 2 + (2 : ℂ) * matH.mulVec v 2) = v 0 * eVec0 2
    rw [matH_mulVec_2, matH_mulVec_2]
    simp [eVec0]

lemma proj_eVec1 (v : Fin 3 → ℂ) :
    (-(1 / 4 : ℂ)) • (matH.mulVec (matH.mulVec v) - (4 : ℂ) • v) = v 1 • eVec1 := by
  ext i
  fin_cases i
  · change (-(1 / 4 : ℂ)) * (matH.mulVec (matH.mulVec v) 0 - (4 : ℂ) * v 0) = v 1 * eVec1 0
    rw [matH_mulVec_0, matH_mulVec_0]
    simp [eVec1]; ring
  · change (-(1 / 4 : ℂ)) * (matH.mulVec (matH.mulVec v) 1 - (4 : ℂ) * v 1) = v 1 * eVec1 1
    rw [matH_mulVec_1]
    simp [eVec1]
  · change (-(1 / 4 : ℂ)) * (matH.mulVec (matH.mulVec v) 2 - (4 : ℂ) * v 2) = v 1 * eVec1 2
    rw [matH_mulVec_2, matH_mulVec_2]
    simp [eVec1]; ring

lemma proj_eVec2 (v : Fin 3 → ℂ) :
    (1 / 8 : ℂ) • (matH.mulVec (matH.mulVec v) - (2 : ℂ) • matH.mulVec v) = v 2 • eVec2 := by
  ext i
  fin_cases i
  · change (1 / 8 : ℂ) * (matH.mulVec (matH.mulVec v) 0 - (2 : ℂ) * matH.mulVec v 0) = v 2 * eVec2 0
    rw [matH_mulVec_0, matH_mulVec_0]
    simp [eVec2]
  · change (1 / 8 : ℂ) * (matH.mulVec (matH.mulVec v) 1 - (2 : ℂ) * matH.mulVec v 1) = v 2 * eVec2 1
    rw [matH_mulVec_1, matH_mulVec_1]
    simp [eVec2]
  · change (1 / 8 : ℂ) * (matH.mulVec (matH.mulVec v) 2 - (2 : ℂ) * matH.mulVec v 2) = v 2 * eVec2 2
    rw [matH_mulVec_2, matH_mulVec_2]
    simp [eVec2]; ring

lemma vec3_decomp (v : Fin 3 → ℂ) :
    v = v 0 • eVec0 + v 1 • eVec1 + v 2 • eVec2 := by
  ext i
  fin_cases i <;> simp [eVec0, eVec1, eVec2]

lemma sl2_irreducible (W : Submodule ℂ (Fin 3 → ℂ))
    (hW : ∀ v ∈ W, matH.mulVec v ∈ W ∧ matE.mulVec v ∈ W ∧ matF.mulVec v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hne : ∃ v ∈ W, v ≠ 0 := by
      by_contra hall
      apply hbot
      rw [Submodule.eq_bot_iff]
      intro v hv
      by_contra hv0
      exact hall ⟨v, hv, hv0⟩
    rcases hne with ⟨v, hvW, hv0⟩
    have hHv : matH.mulVec v ∈ W := (hW v hvW).1
    have hHHv : matH.mulVec (matH.mulVec v) ∈ W := (hW _ hHv).1
    have hp0 : v 0 • eVec0 ∈ W := by
      rw [← proj_eVec0 v]
      exact W.smul_mem _ (W.add_mem hHHv (W.smul_mem _ hHv))
    have hp1 : v 1 • eVec1 ∈ W := by
      rw [← proj_eVec1 v]
      exact W.smul_mem _ (W.sub_mem hHHv (W.smul_mem _ hvW))
    have hp2 : v 2 • eVec2 ∈ W := by
      rw [← proj_eVec2 v]
      exact W.smul_mem _ (W.sub_mem hHHv (W.smul_mem _ hHv))
    have hscale : ∀ {c : ℂ} {u : Fin 3 → ℂ}, c ≠ 0 → c • u ∈ W → u ∈ W := by
      intro c u hc hcu
      have hinv := W.smul_mem c⁻¹ hcu
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hinv
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    have hbasis : eVec0 ∈ W ∧ eVec1 ∈ W ∧ eVec2 ∈ W := by
      by_cases hc0 : v 0 ≠ 0
      · have he0 : eVec0 ∈ W := hscale hc0 hp0
        have he1 : eVec1 ∈ W := by
          rw [← matF_eVec0]; exact (hW eVec0 he0).2.2
        have he2 : eVec2 ∈ W := by
          apply hscale h2ne
          rw [← matF_eVec1]; exact (hW eVec1 he1).2.2
        exact ⟨he0, he1, he2⟩
      · by_cases hc1 : v 1 ≠ 0
        · have he1 : eVec1 ∈ W := hscale hc1 hp1
          have he0 : eVec0 ∈ W := by
            apply hscale h2ne
            rw [← matE_eVec1]; exact (hW eVec1 he1).2.1
          have he2 : eVec2 ∈ W := by
            apply hscale h2ne
            rw [← matF_eVec1]; exact (hW eVec1 he1).2.2
          exact ⟨he0, he1, he2⟩
        · have hc2 : v 2 ≠ 0 := by
            intro hc2
            apply hv0
            ext i
            rcases fin3_eq i with rfl | rfl | rfl
            · exact not_not.mp hc0
            · exact not_not.mp hc1
            · exact hc2
          have he2 : eVec2 ∈ W := hscale hc2 hp2
          have he1 : eVec1 ∈ W := by
            rw [← matE_eVec2]; exact (hW eVec2 he2).2.1
          have he0 : eVec0 ∈ W := by
            apply hscale h2ne
            rw [← matE_eVec1]; exact (hW eVec1 he1).2.1
          exact ⟨he0, he1, he2⟩
    rcases hbasis with ⟨he0, he1, he2⟩
    rw [Submodule.eq_top_iff']
    intro x
    rw [vec3_decomp x]
    exact W.add_mem (W.add_mem (W.smul_mem _ he0) (W.smul_mem _ he1)) (W.smul_mem _ he2)

-- Explicit sp_4(ℂ) realization of the Levi sl_2(α_1) and opposite nilradical u_-

def spH1 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![(1 : ℂ), 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]

def spE1 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![(0 : ℂ), 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, -1, 0]]

def spF1 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![(0 : ℂ), 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 0, 0]]

def spU0 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![(0 : ℂ), 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 0]]

def spU1 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![(0 : ℂ), 0, 0, 0], ![0, 0, 0, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]]

def spU2 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![(0 : ℂ), 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]]

def spU : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ := ![spU0, spU1, spU2]

lemma spH1_inSp4 : InSp4 spH1 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [sympJ, spH1, Matrix.mul_apply, Fin.sum_univ_four]

lemma spE1_inSp4 : InSp4 spE1 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [sympJ, spE1, Matrix.mul_apply, Fin.sum_univ_four]

lemma spF1_inSp4 : InSp4 spF1 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [sympJ, spF1, Matrix.mul_apply, Fin.sum_univ_four]

lemma spU_inSp4 (i : Fin 3) : InSp4 (spU i) := by
  rcases fin3_eq i with rfl | rfl | rfl
  · ext r c; fin_cases r <;> fin_cases c <;>
      simp [sympJ, spU, spU0, Matrix.mul_apply, Fin.sum_univ_four]
  · ext r c; fin_cases r <;> fin_cases c <;>
      simp [sympJ, spU, spU1, Matrix.mul_apply, Fin.sum_univ_four]
  · ext r c; fin_cases r <;> fin_cases c <;>
      simp [sympJ, spU, spU2, Matrix.mul_apply, Fin.sum_univ_four]

lemma spU_linIndep : LinearIndependent ℂ spU := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • spU0 + g 1 • spU1 + g 2 • spU2 = 0 := by
    simpa [Fin.sum_univ_three, spU] using hg
  have h0 : (g 0 • spU0 + g 1 • spU1 + g 2 • spU2) 3 1 = 0 := by
    rw [hsum]; rfl
  have h1 : (g 0 • spU0 + g 1 • spU1 + g 2 • spU2) 2 1 = 0 := by
    rw [hsum]; rfl
  have h2 : (g 0 • spU0 + g 1 • spU1 + g 2 • spU2) 2 0 = 0 := by
    rw [hsum]; rfl
  simp [spU0, spU1, spU2] at h0 h1 h2
  intro i
  rcases fin3_eq i with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

lemma spU_col_2 (i : Fin 3) (r : Fin 4) : spU i r 2 = 0 := by
  rcases fin3_eq i with rfl | rfl | rfl
  · fin_cases r <;> simp [spU, spU0]
  · fin_cases r <;> simp [spU, spU1]
  · fin_cases r <;> simp [spU, spU2]

lemma spU_col_3 (i : Fin 3) (r : Fin 4) : spU i r 3 = 0 := by
  rcases fin3_eq i with rfl | rfl | rfl
  · fin_cases r <;> simp [spU, spU0]
  · fin_cases r <;> simp [spU, spU1]
  · fin_cases r <;> simp [spU, spU2]

lemma spU_row_0 (j : Fin 3) (c : Fin 4) : spU j 0 c = 0 := by
  rcases fin3_eq j with rfl | rfl | rfl
  · fin_cases c <;> simp [spU, spU0]
  · fin_cases c <;> simp [spU, spU1]
  · fin_cases c <;> simp [spU, spU2]

lemma spU_row_1 (j : Fin 3) (c : Fin 4) : spU j 1 c = 0 := by
  rcases fin3_eq j with rfl | rfl | rfl
  · fin_cases c <;> simp [spU, spU0]
  · fin_cases c <;> simp [spU, spU1]
  · fin_cases c <;> simp [spU, spU2]

lemma spU_mul_zero (i j : Fin 3) : spU i * spU j = 0 := by
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp [spU_row_0, spU_row_1, spU_col_2, spU_col_3]

lemma spU_abelian (i j : Fin 3) : spU i * spU j - spU j * spU i = 0 := by
  rw [spU_mul_zero, spU_mul_zero, sub_self]

lemma spH1_comm_spE1 : spH1 * spE1 - spE1 * spH1 = (2 : ℂ) • spE1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [spH1, spE1] <;> norm_num

lemma spH1_comm_spF1 : spH1 * spF1 - spF1 * spH1 = -(2 : ℂ) • spF1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [spH1, spF1] <;> norm_num

lemma spE1_comm_spF1 : spE1 * spF1 - spF1 * spE1 = spH1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [spH1, spE1, spF1]

lemma spH1_act (j : Fin 3) :
    spH1 * spU j - spU j * spH1 = ∑ i : Fin 3, matH i j • spU i := by
  rw [Fin.sum_univ_three]
  rcases fin3_eq j with rfl | rfl | rfl
  · ext r c; (fin_cases r <;> fin_cases c <;> simp [spH1, spU, spU0, matH]); norm_num
  · ext r c; fin_cases r <;> fin_cases c <;> simp [spH1, spU, spU1, matH]
  · ext r c; (fin_cases r <;> fin_cases c <;> simp [spH1, spU, spU2, matH]); norm_num

lemma spE1_act (j : Fin 3) :
    spE1 * spU j - spU j * spE1 = ∑ i : Fin 3, matE i j • spU i := by
  rw [Fin.sum_univ_three]
  rcases fin3_eq j with rfl | rfl | rfl
  · ext r c; fin_cases r <;> fin_cases c <;> simp [spE1, spU, spU0, matE]
  · ext r c; (fin_cases r <;> fin_cases c <;> simp [spE1, spU, spU0, spU1, matE]); norm_num
  · ext r c; fin_cases r <;> fin_cases c <;> simp [spE1, spU, spU1, spU2, matE]

lemma spF1_act (j : Fin 3) :
    spF1 * spU j - spU j * spF1 = ∑ i : Fin 3, matF i j • spU i := by
  rw [Fin.sum_univ_three]
  rcases fin3_eq j with rfl | rfl | rfl
  · ext r c; fin_cases r <;> fin_cases c <;> simp [spF1, spU, spU0, spU1, matF]
  · ext r c; (fin_cases r <;> fin_cases c <;> simp [spF1, spU, spU1, spU2, matF]); norm_num
  · ext r c; fin_cases r <;> fin_cases c <;> simp [spF1, spU, spU2, matF]

lemma part3 :
    ∃ (h1 e1 f1 : Matrix (Fin 4) (Fin 4) ℂ)
      (u : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
      (H E F : Matrix (Fin 3) (Fin 3) ℂ),
      InSp4 h1 ∧ InSp4 e1 ∧ InSp4 f1 ∧
      (∀ i : Fin 3, InSp4 (u i)) ∧
      LinearIndependent ℂ u ∧
      (∀ i j : Fin 3, u i * u j - u j * u i = 0) ∧
      h1 * e1 - e1 * h1 = (2 : ℂ) • e1 ∧
      h1 * f1 - f1 * h1 = -(2 : ℂ) • f1 ∧
      e1 * f1 - f1 * e1 = h1 ∧
      (∀ j : Fin 3, h1 * u j - u j * h1 = ∑ i : Fin 3, H i j • u i) ∧
      (∀ j : Fin 3, e1 * u j - u j * e1 = ∑ i : Fin 3, E i j • u i) ∧
      (∀ j : Fin 3, f1 * u j - u j * f1 = ∑ i : Fin 3, F i j • u i) ∧
      H * E - E * H = (2 : ℂ) • E ∧
      H * F - F * H = -(2 : ℂ) • F ∧
      E * F - F * E = H ∧
      H.mulVec (Pi.single 0 1) = (2 : ℂ) • Pi.single 0 1 ∧
      H.mulVec (Pi.single 1 1) = (0 : ℂ) • Pi.single 1 1 ∧
      H.mulVec (Pi.single 2 1) = -(2 : ℂ) • Pi.single 2 1 ∧
      E.mulVec (Pi.single 0 1) = 0 ∧
      E.mulVec (Pi.single 1 1) ≠ 0 ∧
      (∀ v : Fin 3 → ℂ, E.mulVec v = 0 ↔ ∃ c : ℂ, v = c • Pi.single 0 1) ∧
      (∀ W : Submodule ℂ (Fin 3 → ℂ),
        (∀ v ∈ W, H.mulVec v ∈ W ∧ E.mulVec v ∈ W ∧ F.mulVec v ∈ W) →
        W = ⊥ ∨ W = ⊤) :=
  ⟨spH1, spE1, spF1, spU, matH, matE, matF,
    spH1_inSp4, spE1_inSp4, spF1_inSp4, spU_inSp4, spU_linIndep, spU_abelian,
    spH1_comm_spE1, spH1_comm_spF1, spE1_comm_spF1,
    spH1_act, spE1_act, spF1_act,
    matH_mul_matE, matH_mul_matF, matE_mul_matF,
    matH_eVec0, matH_eVec1, matH_eVec2, matE_eVec0, matE_eVec1_ne_zero,
    matE_ker_iff, sl2_irreducible⟩

end MO487238C2Proof

theorem OMA.solution : type_of% @OMA.S_mo_487238_c2.main :=
  ⟨MO487238C2Proof.part1, MO487238C2Proof.part2, MO487238C2Proof.part3⟩
