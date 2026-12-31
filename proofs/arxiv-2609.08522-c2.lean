import OMAStatements.S_arxiv_2609_08522_c2
import Mathlib

namespace OMA.FW

open Matrix Finset OMA.S_arxiv_2609_08522_c2

variable {n : ℕ}

/-! ### The trace inner product -/

theorem ip_sum (X Y : Mat n) : ip X Y = ∑ i, ∑ j, X i j * Y i j := by
  simp only [ip, trace, Matrix.diag, mul_apply, transpose_apply]
  exact sum_comm

theorem ip_comm (X Y : Mat n) : ip X Y = ip Y X := by
  simp only [ip_sum, mul_comm]

theorem ip_add (X Y Z : Mat n) : ip X (Y + Z) = ip X Y + ip X Z := by
  simp [ip, mul_add]

theorem ip_sub (X Y Z : Mat n) : ip X (Y - Z) = ip X Y - ip X Z := by
  simp [ip, mul_sub]

theorem ip_smul (X Y : Mat n) (c : ℝ) : ip X (c • Y) = c * ip X Y := by
  simp [ip]

theorem sub_ip (X Y Z : Mat n) : ip (X - Y) Z = ip X Z - ip Y Z := by
  rw [ip_comm, ip_sub, ip_comm Z X, ip_comm Z Y]

theorem ip_self_nonneg (X : Mat n) : 0 ≤ ip X X := by
  rw [ip_sum]; exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg _

theorem fro_sq (X : Mat n) : fro X ^ 2 = ip X X := Real.sq_sqrt (ip_self_nonneg X)

theorem fro_nonneg (X : Mat n) : 0 ≤ fro X := Real.sqrt_nonneg _

theorem cs (X Y : Mat n) : ip X Y ≤ fro X * fro Y := by
  have h : ip X Y ^ 2 ≤ ip X X * ip Y Y := by
    simp only [ip_sum, ← Fintype.sum_prod_type']
    have := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n × Fin n)) (fun p => X p.1 p.2)
      (fun p => Y p.1 p.2)
    simpa only [sq] using this
  rw [fro, fro, ← Real.sqrt_mul (ip_self_nonneg X)]
  exact Real.le_sqrt_of_sq_le h

theorem fro_smul (X : Mat n) (c : ℝ) : fro (c • X) = |c| * fro X := by
  rw [fro, ip_smul, ip_comm, ip_smul, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg c),
    Real.sqrt_mul_self_eq_abs, fro]

theorem fro_neg (X : Mat n) : fro (-X) = fro X := by
  have := fro_smul X (-1); simpa using this

theorem fro_comm (X Y : Mat n) : fro (X - Y) = fro (Y - X) := by
  rw [← fro_neg, neg_sub]

theorem ip_conj {V : Mat n} (hV : Vᵀ * V = 1) (A B : Mat n) :
    ip (V * A * Vᵀ) (V * B * Vᵀ) = ip A B := by
  have h : (V * A * Vᵀ)ᵀ * (V * B * Vᵀ) = V * (Aᵀ * B * Vᵀ) := by
    simp only [transpose_mul, transpose_transpose]
    calc _ = V * (Aᵀ * (Vᵀ * V) * B * Vᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]
  rw [ip, h, trace_mul_comm, Matrix.mul_assoc, hV, Matrix.mul_one, ip]

theorem trace_conj {V : Mat n} (hV : Vᵀ * V = 1) (A : Mat n) : (V * A * Vᵀ).trace = A.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

theorem back {V : Mat n} (hV : Vᵀ * V = 1) (A : Mat n) : V * (Vᵀ * A * V) * Vᵀ = A := by
  have h := mul_eq_one_comm.1 hV
  calc _ = (V * Vᵀ) * A * (V * Vᵀ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.one_mul, Matrix.mul_one]

theorem ip_diag (g : Fin n → ℝ) (B : Mat n) : ip (diagonal g) B = ∑ i, g i * B i i := by
  simp [ip, trace, diagonal_mul]

/-! ### Spectral decompositions and ordered eigenvalues -/

theorem exists_spectral {A : Mat n} (hA : A.IsSymm) :
    ∃ (V : Mat n) (g : Fin n → ℝ), Vᵀ * V = 1 ∧ A = V * diagonal g * Vᵀ := by
  have hH : A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA
  refine ⟨(hH.eigenvectorUnitary : Mat n), hH.eigenvalues, ?_, ?_⟩
  · have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

theorem permute (V : Mat n) (g : Fin n → ℝ) (hV : Vᵀ * V = 1) (σ : Equiv.Perm (Fin n)) :
    (V.submatrix id σ)ᵀ * V.submatrix id σ = 1 ∧
      V.submatrix id σ * diagonal (g ∘ σ) * (V.submatrix id σ)ᵀ = V * diagonal g * Vᵀ := by
  constructor
  · have : (V.submatrix id σ)ᵀ * V.submatrix id σ = (Vᵀ * V).submatrix σ σ := by
      ext i j; simp [mul_apply]
    rw [this, hV]; ext i j; simp [one_apply]
  · ext i j
    rw [mul_apply, mul_apply]
    simp only [submatrix_apply, id, transpose_apply, mul_diagonal, Function.comp]
    exact Equiv.sum_comp σ fun k => V i k * g k * V j k

theorem exists_isEigen {A : Mat n} (hA : A.IsSymm) : ∃ V g, IsEigen A V g := by
  obtain ⟨V, g, h1, h2⟩ := exists_spectral hA
  obtain ⟨p1, p2⟩ := permute V g h1 (Tuple.sort g)
  exact ⟨_, _, p1, Tuple.monotone_sort g, by rw [p2]; exact h2⟩

theorem exists_desc {A : Mat n} (hA : A.IsSymm) :
    ∃ (P : Mat n) (l : Fin n → ℝ), Pᵀ * P = 1 ∧ Antitone l ∧ A = P * diagonal l * Pᵀ := by
  obtain ⟨V, g, h1, h2, h3⟩ := exists_isEigen hA
  obtain ⟨p1, p2⟩ := permute V g h1 Fin.revPerm
  refine ⟨_, _, p1, ?_, by rw [p2]; exact h3⟩
  intro i j hij
  exact h2 (Fin.rev_le_rev.2 hij)

theorem roots_eq {P : Mat n} {l : Fin n → ℝ} (hP : Pᵀ * P = 1) :
    (P * diagonal l * Pᵀ).charpoly.roots = univ.val.map l := by
  have h1 : (P * diagonal l * Pᵀ).charpoly = (diagonal l).charpoly := by
    rw [charpoly_mul_comm, ← Matrix.mul_assoc, hP, Matrix.one_mul]
  rw [h1, charpoly_diagonal]
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.X_sub_C_ne_zero _)]
  simp

theorem sort_eq {P : Mat n} {l : Fin n → ℝ} (hP : Pᵀ * P = 1) (hl : Antitone l) :
    (P * diagonal l * Pᵀ).charpoly.roots.sort (· ≥ ·) = List.ofFn l := by
  rw [roots_eq hP, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hl.sortedGE_ofFn

theorem ev_eq {X P : Mat n} {l : Fin n → ℝ} (hP : Pᵀ * P = 1) (hl : Antitone l)
    (hX : X = P * diagonal l * Pᵀ) (i : Fin n) : ev X i = l i := by
  rw [ev, hX, sort_eq hP hl, List.getD_eq_getElem _ _ (by simp)]
  simp

theorem ev_out {X : Mat n} (hX : X.IsSymm) {i : ℕ} (hi : n ≤ i) : ev X i = 0 := by
  obtain ⟨P, l, h1, h2, h3⟩ := exists_desc hX
  rw [ev, h3, sort_eq h1 h2, List.getD_eq_default _ _ (by simpa using hi)]

/-- Ascending eigenvalues are the reversed descending ones. -/
theorem ev_asc {A V : Mat n} {g : Fin n → ℝ} (h : IsEigen A V g) (i : Fin n) :
    ev A i = g (Fin.rev i) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨p1, p2⟩ := permute V g h1 Fin.revPerm
  exact ev_eq (l := g ∘ Fin.revPerm) p1 (fun i j hij => h2 (Fin.rev_le_rev.2 hij))
    (by rw [p2]; exact h3) i

/-! ### Weyl's inequality -/

theorem quad_form {P : Mat n} (l a : Fin n → ℝ) (hP : Pᵀ * P = 1) :
    (P *ᵥ a) ⬝ᵥ ((P * diagonal l * Pᵀ) *ᵥ (P *ᵥ a)) = ∑ i, l i * a i ^ 2 := by
  have h1 : (P * diagonal l * Pᵀ) *ᵥ (P *ᵥ a) = P *ᵥ (diagonal l *ᵥ a) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, hP, Matrix.mul_one, mulVec_mulVec]
  rw [h1, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hP, one_mulVec, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]; ring

theorem norm_form {P : Mat n} (a : Fin n → ℝ) (hP : Pᵀ * P = 1) :
    (P *ᵥ a) ⬝ᵥ (P *ᵥ a) = ∑ i, a i ^ 2 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hP, one_mulVec, dotProduct]
  exact sum_congr rfl fun i _ => by ring

theorem form_le (E : Mat n) (v : Fin n → ℝ) : v ⬝ᵥ (E *ᵥ v) ≤ fro E * (v ⬝ᵥ v) := by
  have h1 : v ⬝ᵥ (E *ᵥ v) = ip E (vecMulVec v v) := by
    rw [ip_sum, dotProduct]
    refine sum_congr rfl fun i _ => ?_
    rw [mulVec, dotProduct, mul_sum]
    exact sum_congr rfl fun j _ => by rw [vecMulVec_apply]; ring
  have h2 : fro (vecMulVec v v) = v ⬝ᵥ v := by
    have h3 : ip (vecMulVec v v) (vecMulVec v v) = (v ⬝ᵥ v) * (v ⬝ᵥ v) := by
      rw [ip_sum, dotProduct, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [vecMulVec_apply]; ring
    rw [fro, h3]
    exact Real.sqrt_mul_self (sum_nonneg fun i _ => mul_self_nonneg _)
  rw [h1, ← h2]; exact cs _ _

/-- A nonzero vector in the span of the first `i + 1` columns of `P` and orthogonal to the first `i`
columns of `Q`. -/
theorem exists_common (P Q : Mat n) (i : Fin n) : ∃ a : Fin n → ℝ, a ≠ 0 ∧ (∀ j, i < j → a j = 0) ∧
    ∀ j, j < i → (Qᵀ *ᵥ (P *ᵥ a)) j = 0 := by
  let F : (Fin n → ℝ) →ₗ[ℝ] ({j : Fin n // j < i} ⊕ {j : Fin n // i < j} → ℝ) :=
    LinearMap.pi fun s => match s with
      | .inl j => (LinearMap.proj j.1).comp ((Qᵀ).mulVecLin.comp P.mulVecLin)
      | .inr j => LinearMap.proj j.1
  have hd : Module.finrank ℝ ({j : Fin n // j < i} ⊕ {j : Fin n // i < j} → ℝ) <
      Module.finrank ℝ (Fin n → ℝ) := by
    have c1 : Fintype.card {j : Fin n // j < i} = i := by
      rw [Fintype.card_subtype, show filter (fun j => j < i) univ = Iio i by ext; simp, Fin.card_Iio]
    have c2 : Fintype.card {j : Fin n // i < j} = n - 1 - i := by
      rw [Fintype.card_subtype, show filter (fun j => i < j) univ = Ioi i by ext; simp, Fin.card_Ioi]
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
      c1, c2, Fintype.card_fin]
    have := i.2; omega
  obtain ⟨a, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hd)
  have h1 : F a = 0 := ha
  exact ⟨a, h0, fun j hj => congrFun h1 (.inr ⟨j, hj⟩), fun j hj => congrFun h1 (.inl ⟨j, hj⟩)⟩

theorem weyl {X Y : Mat n} (hX : X.IsSymm) (hY : Y.IsSymm) (i : ℕ) :
    ev X i - ev Y i ≤ fro (X - Y) := by
  by_cases hi : i < n
  swap
  · rw [ev_out hX (by omega), ev_out hY (by omega), sub_zero]; exact fro_nonneg _
  obtain ⟨P, l, p1, p2, p3⟩ := exists_desc hX
  obtain ⟨Q, m, q1, q2, q3⟩ := exists_desc hY
  have e1 := ev_eq p1 p2 p3 ⟨i, hi⟩
  have e2 := ev_eq q1 q2 q3 ⟨i, hi⟩
  simp only at e1 e2
  rw [e1, e2]
  obtain ⟨a, a0, a1, a2⟩ := exists_common P Q ⟨i, hi⟩
  obtain ⟨v, hv⟩ : ∃ v, v = P *ᵥ a := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Qᵀ *ᵥ v := ⟨_, rfl⟩
  have hvc : v = Q *ᵥ c := by
    rw [hc, mulVec_mulVec, mul_eq_one_comm.1 q1, one_mulVec]
  have n1 : v ⬝ᵥ v = ∑ j, a j ^ 2 := by rw [hv, norm_form a p1]
  have n2 : v ⬝ᵥ v = ∑ j, c j ^ 2 := by rw [hvc, norm_form c q1]
  have f1 : l ⟨i, hi⟩ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (X *ᵥ v) := by
    rw [n1, p3, hv, quad_form l a p1, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rcases le_or_gt j ⟨i, hi⟩ with h | h
    · exact mul_le_mul_of_nonneg_right (p2 h) (sq_nonneg _)
    · rw [a1 j h]; simp
  have f2 : v ⬝ᵥ (Y *ᵥ v) ≤ m ⟨i, hi⟩ * (v ⬝ᵥ v) := by
    have h5 := quad_form m c q1
    rw [← hvc, ← q3] at h5
    rw [n2, h5, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rcases lt_or_ge j ⟨i, hi⟩ with h | h
    · rw [hc, hv, a2 j h]; simp
    · exact mul_le_mul_of_nonneg_right (q2 h) (sq_nonneg _)
  have f3 := form_le (X - Y) v
  rw [sub_mulVec, dotProduct_sub] at f3
  have pos : 0 < v ⬝ᵥ v := by
    rw [n1]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 a0
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, by
      have : a j ≠ 0 := hj
      positivity⟩
  refine le_of_mul_le_mul_right ?_ pos
  rw [sub_mul]; linarith

/-! ### The trace inequality -/

theorem trace_lower {Y A V : Mat n} {g : Fin n → ℝ} (hY : Y.IsSymm) (hA : IsEigen A V g) :
    ∑ i : Fin n, g i * ev Y i ≤ ip A Y := by
  obtain ⟨h1, h2, h3⟩ := hA
  obtain ⟨Q, y, q1, q2, q3⟩ := exists_desc hY
  have hy : ∀ i : Fin n, ev Y i = y i := ev_eq q1 q2 q3
  simp only [hy]
  obtain ⟨M, hM⟩ : ∃ M, M = Vᵀ * Q := ⟨_, rfl⟩
  have m1 : Mᵀ * M = 1 := by
    rw [hM, transpose_mul, transpose_transpose]
    calc _ = Qᵀ * (V * Vᵀ) * Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_eq_one_comm.1 h1, Matrix.mul_one, q1]
  have m2 : M * Mᵀ = 1 := mul_eq_one_comm.1 m1
  have e1 : ip A Y = ∑ i, ∑ j, g i * y j * (M i j ^ 2) := by
    have : Y = V * (M * diagonal y * Mᵀ) * Vᵀ := by
      rw [← back h1 Y, q3, hM, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [this, h3, ip_conj h1, ip_diag]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_apply, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_diagonal, transpose_apply]; ring
  have hD : (of fun i j => M i j ^ 2 : Mat n) ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => sq_nonneg _, fun i => ?_, fun j => ?_⟩
    · have := congrFun (congrFun m2 i) i
      rw [mul_apply, one_apply_eq] at this
      rw [← this]; exact sum_congr rfl fun j _ => by rw [transpose_apply, of_apply]; ring
    · have := congrFun (congrFun m1 j) j
      rw [mul_apply, one_apply_eq] at this
      rw [← this]; exact sum_congr rfl fun i _ => by rw [transpose_apply, of_apply]; ring
  let φ : Mat n →ₗ[ℝ] ℝ :=
    { toFun := fun D => ∑ i, ∑ j, g i * y j * D i j
      map_add' := fun D E => by simp [mul_add, sum_add_distrib]
      map_smul' := fun c D => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring }
  have key : (doublyStochastic ℝ (Fin n) : Set (Mat n)) ⊆ {D | ∑ i, g i * y i ≤ φ D} := by
    rw [doublyStochastic_eq_convexHull_permMatrix]
    refine convexHull_min ?_ (convex_halfSpace_ge φ.isLinear _)
    rintro _ ⟨σ, rfl⟩
    have h4 : φ (σ.permMatrix ℝ) = ∑ i, g i * y (σ i) := by
      show ∑ i, ∑ j, g i * y j * (σ.permMatrix ℝ) i j = _
      refine sum_congr rfl fun i _ => ?_
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    rw [Set.mem_setOf_eq, h4]
    exact (h2.antivary q2).sum_mul_le_sum_mul_comp_perm
  rw [e1]
  exact key hD

/-! ### Points of the spectrahedron -/

theorem spec_symm {X : Mat n} (hX : X ∈ spec n) : X.IsSymm := by
  have := hX.1.isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

theorem spec_pos {X : Mat n} (hX : X ∈ spec n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have := hX.2; simp [trace] at this
  · exact h

theorem conj_psd {V S : Mat n} (hS : S.PosSemidef) : (V * S * Vᵀ).PosSemidef := by
  have := hS.mul_mul_conjTranspose_same V
  rwa [conjTranspose_eq_transpose_of_trivial] at this

theorem conj_spec {V S : Mat n} (hV : Vᵀ * V = 1) (hS : S ∈ spec n) : V * S * Vᵀ ∈ spec n :=
  ⟨conj_psd hS.1, by rw [trace_conj hV]; exact hS.2⟩

theorem conj_spec' {V S : Mat n} (hV : Vᵀ * V = 1) (hS : S ∈ spec n) : Vᵀ * S * V ∈ spec n := by
  have := conj_spec (V := Vᵀ) (by rw [transpose_transpose]; exact mul_eq_one_comm.1 hV) hS
  rwa [transpose_transpose] at this

theorem spec_desc {X : Mat n} (hX : X ∈ spec n) : ∃ (P : Mat n), Pᵀ * P = 1 ∧
    X = P * diagonal (fun i : Fin n => ev X i) * Pᵀ ∧ (∀ i : Fin n, 0 ≤ ev X i) ∧
    ∑ i : Fin n, ev X i = 1 ∧ ∀ i j : Fin n, i ≤ j → ev X j ≤ ev X i := by
  obtain ⟨P, l, p1, p2, p3⟩ := exists_desc (spec_symm hX)
  have hl : (fun i : Fin n => ev X i) = l := funext (ev_eq p1 p2 p3)
  have hD : diagonal l ∈ spec n := by
    have := conj_spec' p1 hX
    rwa [p3, show Pᵀ * (P * diagonal l * Pᵀ) * P = (Pᵀ * P) * diagonal l * (Pᵀ * P) by
      simp only [Matrix.mul_assoc], p1, Matrix.one_mul, Matrix.mul_one] at this
  refine ⟨P, p1, by rw [hl]; exact p3, fun i => ?_, ?_, fun i j hij => ?_⟩
  · have := hD.1.diag_nonneg (i := i)
    rw [diagonal_apply_eq] at this
    rw [congrFun hl i]; exact this
  · have := hD.2
    rw [trace_diagonal] at this
    rw [← this]; exact sum_congr rfl fun i _ => congrFun hl i
  · rw [show ev X i = l i from congrFun hl i, show ev X j = l j from congrFun hl j]; exact p2 hij

theorem ev_nonneg {X : Mat n} (hX : X ∈ spec n) (i : ℕ) : 0 ≤ ev X i := by
  by_cases h : i < n
  · obtain ⟨P, -, -, h1, -⟩ := spec_desc hX
    exact h1 ⟨i, h⟩
  · rw [ev_out (spec_symm hX) (by omega)]

theorem ev_anti {X : Mat n} (hX : X ∈ spec n) : Antitone (ev X) := by
  intro i j hij
  by_cases h : j < n
  · obtain ⟨P, -, -, -, -, h1⟩ := spec_desc hX
    exact h1 ⟨i, by omega⟩ ⟨j, h⟩ hij
  · rw [ev_out (spec_symm hX) (by omega)]; exact ev_nonneg hX i

theorem ev_sum {X : Mat n} (hX : X ∈ spec n) : ∑ i ∈ range n, ev X i = 1 := by
  obtain ⟨P, -, -, -, h1, -⟩ := spec_desc hX
  rw [← h1, Fin.sum_univ_eq_sum_range (fun i => ev X i)]

/-! ### Ranks -/

theorem filter_range {f : ℕ → ℝ} (hf : Antitone f) (d : ℝ) (m : ℕ) :
    {i ∈ range m | d < f i} = range #{i ∈ range m | d < f i} := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases h : d < f m
    · have : {i ∈ range (m + 1) | d < f i} = range (m + 1) :=
        filter_true_of_mem fun i hi => h.trans_le (hf (by have := mem_range.1 hi; omega))
      rw [this, card_range]
    · rw [range_add_one, filter_insert, if_neg h]; exact ih

theorem lt_count {f : ℕ → ℝ} (hf : Antitone f) (d : ℝ) (m i : ℕ) :
    i < #{i ∈ range m | d < f i} ↔ i < m ∧ d < f i := by
  rw [← mem_range, ← filter_range hf, mem_filter, mem_range]

theorem lt_thr {X : Mat n} (hX : X ∈ spec n) {d : ℝ} (i : ℕ) :
    i < thrRank X d ↔ i < n ∧ d < ev X i := lt_count (ev_anti hX) d n i

theorem thr_le (X : Mat n) (d : ℝ) : thrRank X d ≤ n :=
  (card_filter_le _ _).trans (by simp)

theorem lt_thr' {X : Mat n} (hX : X ∈ spec n) {d : ℝ} (hd : 0 ≤ d) (i : ℕ) :
    i < thrRank X d ↔ d < ev X i := by
  rw [lt_thr hX]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  by_contra h1
  rw [ev_out (spec_symm hX) (by omega)] at h; linarith

/-- The efficient rank is the thresholding rank, or one more than the largest rank so far. -/
theorem eff_cases {X : Mat n} (hX : X ∈ spec n) {d : ℝ} (hd : 0 ≤ d) (p : ℕ) :
    (ev X p ≤ d ∧ effRank p X d = thrRank X d) ∨
      (d < ev X p ∧ effRank p X d = p + 1 ∧ p + 1 ≤ thrRank X d) := by
  rcases le_or_gt (ev X p) d with h | h
  · refine .inl ⟨h, ?_⟩
    rw [effRank, if_pos h]
    refine Nat.le_antisymm ?_ ?_ <;> refine Nat.le_of_not_lt fun hlt => ?_
    · have h1 := (lt_count (ev_anti hX) d p _).1 hlt
      exact lt_irrefl _ ((lt_thr' hX hd _).2 h1.2)
    · have h1 := (lt_thr' hX hd _).1 hlt
      refine lt_irrefl _ ((lt_count (ev_anti hX) d p _).2 ⟨?_, h1⟩)
      by_contra h2
      have := ev_anti hX (Nat.le_of_not_lt h2)
      linarith
  · refine .inr ⟨h, ?_, (lt_thr' hX hd p).2 h⟩
    rw [effRank, if_neg (by linarith)]

theorem eff_le {X : Mat n} (hX : X ∈ spec n) {d : ℝ} (hd : 0 ≤ d) (p : ℕ) :
    effRank p X d ≤ thrRank X d := by
  rcases eff_cases hX hd p with h | h <;> omega

/-! ### The oracle point -/

/-- The eigenvalues of the oracle point. -/
noncomputable def wt (X : Mat n) (d : ℝ) (k : ℕ) (i : ℕ) : ℝ :=
  (if i < k then ev X i - d else 0) + (if i = 0 then 1 + k * d - ∑ j ∈ range k, ev X j else 0)

theorem sum_cut {k : ℕ} (hk : k ≤ n) (a : ℕ → ℝ) :
    ∑ i ∈ range n, (if i < k then a i else 0) = ∑ i ∈ range k, a i := by
  rw [← sum_filter]
  congr 1
  ext i; simp only [mem_filter, mem_range]; omega

theorem wt_sum {X : Mat n} (hn : 0 < n) {d : ℝ} {k : ℕ} (hk : k ≤ n) (h : ℕ → ℝ) :
    ∑ i : Fin n, h i * wt X d k i = h 0 + ∑ i ∈ range k, (ev X i - d) * (h i - h 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => h i * wt X d k i)]
  have e1 : ∀ i ∈ range n, h i * wt X d k i = (if i < k then h i * (ev X i - d) else 0) +
      (if i = 0 then h i * (1 + k * d - ∑ j ∈ range k, ev X j) else 0) := by
    intro i _; rw [wt]; split_ifs <;> ring
  rw [sum_congr rfl e1, sum_add_distrib, sum_cut hk (fun i => h i * (ev X i - d)),
    sum_ite_eq' (range n) 0, if_pos (mem_range.2 hn)]
  have e2 : ∑ i ∈ range k, (ev X i - d) * (h i - h 0) =
      ∑ i ∈ range k, h i * (ev X i - d) - h 0 * (∑ i ∈ range k, ev X i - k * d) := by
    have e3 : ∑ i ∈ range k, ev X i - k * d = ∑ i ∈ range k, (ev X i - d) := by
      rw [sum_sub_distrib]; simp
    rw [e3, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e2]; ring

theorem wt_nonneg {X : Mat n} (hX : X ∈ spec n) {d : ℝ} (hd : 0 ≤ d) {k : ℕ} (hk : k ≤ n)
    (h : ∀ i < k, d ≤ ev X i) (i : ℕ) : 0 ≤ wt X d k i := by
  have h1 : ∑ j ∈ range k, ev X j ≤ 1 := by
    rw [← ev_sum hX]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk) fun j _ _ => ev_nonneg hX j
  have h2 : 0 ≤ (k : ℝ) * d := by positivity
  rw [wt]
  refine add_nonneg ?_ ?_
  · split_ifs with hi
    · linarith [h i hi]
    · exact le_rfl
  · split_ifs
    · linarith
    · exact le_rfl

theorem oracle_eq (V X : Mat n) (d : ℝ) (k : ℕ) :
    oracle V X d k = V * diagonal (fun i : Fin n => wt X d k i) * Vᵀ := rfl

theorem oracle_face {X V : Mat n} (hX : X ∈ spec n) {d : ℝ} (hd : 0 ≤ d) {k : ℕ}
    (hk : k ≤ n) (h : ∀ i < k, d ≤ ev X i) : oracle V X d k ∈ face V (max k 1) := by
  refine ⟨diagonal fun i : Fin n => wt X d k i, ⟨?_, ?_⟩, ?_, oracle_eq V X d k⟩
  · exact posSemidef_diagonal_iff.2 fun i => wt_nonneg hX hd hk h i
  · rw [trace_diagonal]
    have := wt_sum (X := X) (spec_pos hX) (d := d) hk (fun _ => 1)
    simpa using this
  · intro i j hij
    by_cases e : i = j
    · subst e
      rw [diagonal_apply_eq, wt, if_neg (by omega), if_neg (by omega), add_zero]
    · exact diagonal_apply_ne _ e

theorem face_spec {V W : Mat n} (hV : Vᵀ * V = 1) {k : ℕ} (h : W ∈ face V k) : W ∈ spec n := by
  obtain ⟨S, h1, -, rfl⟩ := h
  exact conj_spec hV h1

/-- The oracle point does at least as well as every point of the spectrahedron whose eigenvalues are
at most `d` below those of `X`. -/
theorem oracle_le {X Y A V : Mat n} {g : Fin n → ℝ} (hX : X ∈ spec n) (hY : Y ∈ spec n)
    (hA : IsEigen A V g) {d : ℝ} {k : ℕ} (hk : k ≤ n) (h : ∀ i < k, ev X i - d ≤ ev Y i) :
    ip A (oracle V X d k) ≤ ip A Y := by
  refine le_trans ?_ (trace_lower (spec_symm hY) hA)
  have hn := spec_pos hX
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, ∀ i : Fin n, e i = g i :=
    ⟨fun i => if hi : i < n then g ⟨i, hi⟩ else 0, fun i => by simp⟩
  have e0 : ∀ i ∈ range n, e 0 ≤ e i := by
    intro i hi
    have := mem_range.1 hi
    have h1 := he ⟨0, hn⟩
    have h2 := he ⟨i, this⟩
    simp only at h1 h2
    rw [h1, h2]; exact hA.2.1 (Nat.zero_le i)
  have h3 : ip A (oracle V X d k) = ∑ i : Fin n, e i * wt X d k i := by
    rw [oracle_eq, hA.2.2, ip_conj hA.1, ip_diag]
    exact sum_congr rfl fun i _ => by rw [he, diagonal_apply_eq]
  have h4 : ∑ i : Fin n, g i * ev Y i = e 0 + ∑ i ∈ range n, ev Y i * (e i - e 0) := by
    calc _ = ∑ i ∈ range n, e i * ev Y i := by
          rw [← Fin.sum_univ_eq_sum_range (fun i => e i * ev Y i)]
          exact sum_congr rfl fun i _ => by rw [he]
      _ = e 0 * ∑ i ∈ range n, ev Y i + ∑ i ∈ range n, ev Y i * (e i - e 0) := by
          rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [ev_sum hY, mul_one]
  rw [h3, wt_sum hn hk, h4]
  gcongr
  calc _ ≤ ∑ i ∈ range k, ev Y i * (e i - e 0) := by
        refine sum_le_sum fun i hi => ?_
        have hi' := mem_range.1 hi
        exact mul_le_mul_of_nonneg_right (h i hi')
          (sub_nonneg.2 (e0 i (mem_range.2 (by omega))))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk) fun i hi _ =>
        mul_nonneg (ev_nonneg hY i) (sub_nonneg.2 (e0 i hi))

/-- A smaller rank gives a smaller value. -/
theorem oracle_mono {X A V : Mat n} {g : Fin n → ℝ} (hX : X ∈ spec n)
    (hA : IsEigen A V g) {d : ℝ} {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ n) (h : ∀ i < m, d ≤ ev X i) :
    ip A (oracle V X d k) ≤ ip A (oracle V X d m) := by
  have hn := spec_pos hX
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, ∀ i : Fin n, e i = g i :=
    ⟨fun i => if hi : i < n then g ⟨i, hi⟩ else 0, fun i => by simp⟩
  have h3 : ∀ k, ip A (oracle V X d k) = ∑ i : Fin n, e i * wt X d k i := by
    intro k
    rw [oracle_eq, hA.2.2, ip_conj hA.1, ip_diag]
    exact sum_congr rfl fun i _ => by rw [he, diagonal_apply_eq]
  rw [h3, h3, wt_sum hn (hkm.trans hm), wt_sum hn hm]
  refine add_le_add le_rfl
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hkm) fun i hi _ => ?_)
  have hi' := mem_range.1 hi
  refine mul_nonneg (sub_nonneg.2 (h i hi')) (sub_nonneg_of_le ?_)
  have h1 := he ⟨0, hn⟩
  have h2 := he ⟨i, by omega⟩
  simp only at h1 h2
  rw [h1, h2]; exact hA.2.1 (Nat.zero_le i)

/-! ### The spectral ball -/

theorem ball_ev {X Y : Mat n} (hX : X ∈ spec n) (hY : Y ∈ spec n) {d : ℝ} (hd : 0 ≤ d)
    (hB : Y ∈ ball X d) (i : ℕ) : ev X i - d ≤ ev Y i := by
  by_cases hi : i < n
  swap
  · rw [ev_out (spec_symm hX) (by omega)]; linarith [ev_nonneg hY i]
  obtain ⟨Q, l, h1, h2, h3, h4⟩ := hB
  obtain ⟨u, hu⟩ : ∃ u : Fin n → ℝ, u = fun i : Fin n => ev X i - d + n * d * l i := ⟨_, rfl⟩
  rw [← hu] at h4
  have hge : ∀ i : Fin n, ev X i - d ≤ u i := by
    intro i; rw [hu]
    have : 0 ≤ n * d * l i := by have := h2 i; positivity
    simp only; linarith
  by_contra hlt
  push Not at hlt
  /- more than `i` entries of `u` exceed the `(i + 1)`-st largest one -/
  obtain ⟨P, m, p1, p2, p3⟩ := exists_desc (spec_symm hY)
  have hm : ∀ j : Fin n, ev Y j = m j := ev_eq p1 p2 p3
  have hroots : univ.val.map u = univ.val.map m := by
    rw [← roots_eq h1, ← roots_eq p1, ← h4, ← p3]
  have hcard : #{j | ev Y i < u j} = #{j | ev Y i < m j} := by
    have e1 := congrArg (Multiset.countP (fun x => ev Y i < x)) hroots
    rw [Multiset.countP_map, Multiset.countP_map] at e1
    exact e1
  have c1 : #{j | ev Y i < m j} ≤ i := by
    have : ({j | ev Y i < m j} : Finset (Fin n)) ⊆ Iio ⟨i, hi⟩ := by
      intro j hj
      rw [mem_filter] at hj
      rw [mem_Iio]
      by_contra hge'
      have h5 := p2 (not_lt.1 hge')
      have h6 := hm ⟨i, hi⟩
      simp only at h6
      linarith [hj.2]
    calc _ ≤ #(Iio (⟨i, hi⟩ : Fin n)) := card_le_card this
      _ = i := by rw [Fin.card_Iio]
  have c2 : i + 1 ≤ #{j | ev Y i < u j} := by
    have : Iic (⟨i, hi⟩ : Fin n) ⊆ ({j | ev Y i < u j} : Finset (Fin n)) := by
      intro j hj
      rw [mem_Iic] at hj
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have h5 := ev_anti hX (show j.val ≤ i from hj)
      linarith [hge j]
    calc i + 1 = #(Iic (⟨i, hi⟩ : Fin n)) := by rw [Fin.card_Iic]
      _ ≤ _ := card_le_card this
  omega

theorem mem_ball_of {X Y Q : Mat n} {y : Fin n → ℝ} (hX : X ∈ spec n) {d : ℝ} (hd : 0 < d)
    (hQ : Qᵀ * Q = 1) (hy : ∑ i, y i = 1) (h : ∀ i : Fin n, ev X i - d ≤ y i)
    (hY : Y = Q * diagonal y * Qᵀ) : Y ∈ ball X d := by
  have hn : (0 : ℝ) < n := by exact_mod_cast spec_pos hX
  have hs : ∑ i : Fin n, ev X i = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ev X i), ev_sum hX]
  refine ⟨Q, fun i => (y i - ev X i + d) / (n * d), hQ, fun i => ?_, ?_, ?_⟩
  · have := h i; apply div_nonneg _ (by positivity); linarith
  · rw [← sum_div, sum_add_distrib, sum_sub_distrib, hy, hs]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self, zero_add,
      div_self (by positivity)]
  · rw [hY]; congr 3
    funext i; field_simp; ring

theorem oracle_thm : Oracle := by
  intro n X A V g d hX hA hd
  have ht : ∀ i < thrRank X d, d < ev X i := fun i hi => ((lt_thr hX i).1 hi).2
  have hsp : ∀ k, k ≤ thrRank X d → oracle V X d k ∈ face V (max k 1) := fun k hk =>
    oracle_face hX hd.le (hk.trans (thr_le X d)) fun i hi => (ht i (by omega)).le
  refine ⟨fun Y hY hXY => ?_, ⟨face_spec hA.1 (hsp _ le_rfl), ?_⟩, fun Y hY => ?_, fun p => ?_⟩
  · obtain ⟨Q, q1, q2, -, q4, -⟩ := spec_desc hY
    refine mem_ball_of hX hd q1 q4 (fun i => ?_) q2
    have := weyl (spec_symm hX) (spec_symm hY) i
    linarith
  · refine mem_ball_of hX hd hA.1 ?_ (fun i => ?_) (oracle_eq V X d _)
    · have := wt_sum (X := X) (spec_pos hX) (d := d) (thr_le X d) (fun _ => 1)
      simpa using this
    · have h0 := wt_nonneg hX hd.le (thr_le X d) (fun i hi => (ht i hi).le) i
      by_cases hi : i.val < thrRank X d
      · have h1 : ∑ j ∈ range (thrRank X d), ev X j ≤ 1 := by
          rw [← ev_sum hX]
          exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (thr_le X d))
            fun j _ _ => ev_nonneg hX j
        have h2 : 0 ≤ (thrRank X d : ℝ) * d := by positivity
        rw [wt, if_pos hi]
        split_ifs <;> linarith
      · have : ¬ d < ev X i := fun h => hi ((lt_thr hX _).2 ⟨i.2, h⟩)
        push Not at this
        linarith
  · exact oracle_le hX hY.1 hA (thr_le X d) fun i _ => ball_ev hX hY.1 hd.le hY.2 i
  · have h1 := eff_le hX hd.le p (d := d)
    exact ⟨h1, face_spec hA.1 (hsp _ h1), hsp _ h1,
      oracle_mono hX hA h1 (thr_le X d) fun i hi => (ht i hi).le⟩

/-! ### Geometry of the spectrahedron -/

theorem psd_entry {Z : Mat n} (hZ : Z.PosSemidef) (i j : Fin n) : Z i j ^ 2 ≤ Z i i * Z j j := by
  have h1 := (hZ.submatrix ![i, j]).det_nonneg
  rw [det_fin_two] at h1
  have h2 : Z j i = Z i j := by
    have := congrFun (congrFun hZ.isHermitian i) j
    simpa [conjTranspose_apply] using this
  simp only [submatrix_apply, cons_val_zero, cons_val_one] at h1
  rw [h2] at h1
  nlinarith

theorem ip_self_le {X : Mat n} (hX : X ∈ spec n) : ip X X ≤ 1 := by
  rw [ip_sum]
  calc _ ≤ ∑ i, ∑ j, X i i * X j j :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => by
          have := psd_entry hX.1 i j; nlinarith
    _ = X.trace * X.trace := by rw [trace, sum_mul_sum]; rfl
    _ = 1 := by rw [hX.2]; norm_num

theorem ip_nonneg {X Y : Mat n} (hX : X ∈ spec n) (hY : Y ∈ spec n) : 0 ≤ ip X Y := by
  obtain ⟨Q, q1, q2, q3, -⟩ := spec_desc hX
  rw [q2, ← back q1 Y, ip_conj q1, ip_diag]
  exact sum_nonneg fun i _ => mul_nonneg (q3 i) (conj_spec' q1 hY).1.diag_nonneg

theorem diam {X Y : Mat n} (hX : X ∈ spec n) (hY : Y ∈ spec n) : fro (X - Y) ^ 2 ≤ 2 := by
  rw [fro_sq, sub_ip, ip_sub, ip_sub, ip_comm Y X]
  linarith [ip_self_le hX, ip_self_le hY, ip_nonneg hX hY]

theorem fro_add (X Y : Mat n) : fro (X + Y) ≤ fro X + fro Y := by
  refine abs_le_of_sq_le_sq' ?_ (add_nonneg (fro_nonneg _) (fro_nonneg _)) |>.2
  rw [fro_sq, ip_add, ip_comm, ip_add, ip_comm (X + Y) Y, ip_add, ip_comm Y X]
  nlinarith [cs X Y, fro_sq X, fro_sq Y]

theorem spec_seg {X Y : Mat n} (hX : X ∈ spec n) (hY : Y ∈ spec n) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : X + t • (Y - X) ∈ spec n := by
  have e : X + t • (Y - X) = (1 - t) • X + t • Y := by module
  rw [e]
  refine ⟨(hX.1.smul (by linarith)).add (hY.1.smul h0), ?_⟩
  rw [trace_add, trace_smul, trace_smul, hX.2, hY.2]; simp

/-- Lemma 2.3: a point of the spectral set that uses the gap of the gradient. -/
theorem gap_lemma {A V X : Mat n} {g : Fin n → ℝ} (hA : IsEigen A V g) (hX : X ∈ spec n) {k : ℕ}
    (hk : 1 ≤ k) {δ : ℝ} (hg : ∀ i j : Fin n, i.val < k → k ≤ j.val → g i + δ ≤ g j)
    (hδ : 0 ≤ δ) :
    ∃ W ∈ face V k, ip A (W - X) ≤ -(δ / 2) * fro (X - W) ^ 2 := by
  have hn := spec_pos hX
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Vᵀ * X * V := ⟨_, rfl⟩
  have hZs : Z ∈ spec n := by rw [hZ]; exact conj_spec' hA.1 hX
  have hXZ : X = V * Z * Vᵀ := by rw [hZ, back hA.1]
  obtain ⟨o, ho⟩ : ∃ o : Fin n, o.val = 0 := ⟨⟨0, hn⟩, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin n → ℝ, a = fun i => if i.val < k then 1 else 0 := ⟨_, rfl⟩
  have a1 : ∀ i, a i * a i = a i := fun i => by rw [ha]; simp
  have a2 : ∀ i, 0 ≤ a i ∧ a i ≤ 1 := fun i => by rw [ha]; simp only; split_ifs <;> norm_num
  have ao : a o = 1 := by rw [ha]; simp only [ho]; rw [if_pos (by omega)]
  have hZt : ∑ i, Z i i = 1 := hZs.2
  have z0 : ∀ i, 0 ≤ Z i i := fun i => hZs.1.diag_nonneg
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ∑ i, (1 - a i) * Z i i := ⟨_, rfl⟩
  have τ0 : 0 ≤ τ := by
    rw [hτ]; exact sum_nonneg fun i _ => mul_nonneg (by linarith [(a2 i).2]) (z0 i)
  have τ1 : ∑ i, a i * Z i i = 1 - τ := by
    have h1 : ∑ i, a i * Z i i + τ = ∑ i, Z i i := by
      rw [hτ, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    linarith
  obtain ⟨S, hS⟩ : ∃ S : Mat n, S = diagonal a * Z * (diagonal a)ᵀ + τ • single o o (1 : ℝ) :=
    ⟨_, rfl⟩
  have hSa : ∀ i j, S i j = a i * Z i j * a j + if o = i ∧ o = j then τ else 0 := by
    intro i j
    rw [hS, Matrix.add_apply, diagonal_transpose, mul_diagonal, diagonal_mul, Matrix.smul_apply,
      single_apply]
    split_ifs <;> simp
  have hSii : ∀ i, S i i = a i * Z i i + if o = i then τ else 0 := by
    intro i; rw [hSa, mul_right_comm, a1]; simp only [and_self]
  have hEs : (single o o (1 : ℝ) : Mat n).PosSemidef := by
    have : (single o o (1 : ℝ) : Mat n) = diagonal (Pi.single o 1) := by
      ext i j
      rw [single_apply, diagonal_apply, Pi.single_apply]
      by_cases h1 : i = j
      · subst h1; simp [eq_comm]
      · rw [if_neg fun h => h1 (h.1.symm.trans h.2), if_neg h1]
    rw [this, posSemidef_diagonal_iff]
    intro i; rw [Pi.single_apply]; split_ifs <;> norm_num
  have hSp : S ∈ spec n := by
    refine ⟨?_, ?_⟩
    · rw [hS]; exact (conj_psd hZs.1).add (hEs.smul τ0)
    · have : S.trace = ∑ i, a i * Z i i + ∑ i, (if o = i then τ else 0) := by
        rw [trace, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [Matrix.diag_apply, hSii]
      rw [this, τ1, sum_ite_eq, if_pos (mem_univ _)]; ring
  refine ⟨V * S * Vᵀ, ⟨S, hSp, ?_, rfl⟩, ?_⟩
  · intro i j hij
    rw [hSa]
    have h1 : a i * Z i j * a j = 0 := by
      rw [ha]; rcases hij with h | h
      · simp [not_lt.2 h]
      · simp [not_lt.2 h]
    have h2 : ¬ (o = i ∧ o = j) := by
      rintro ⟨h3, h4⟩
      rcases hij with h | h
      · rw [← h3] at h; omega
      · rw [← h4] at h; omega
    rw [h1, if_neg h2, add_zero]
  · have e1 : ip A (V * S * Vᵀ - X) = g o * τ - ∑ i, g i * ((1 - a i) * Z i i) := by
      rw [ip_sub, hXZ, hA.2.2, ip_conj hA.1, ip_conj hA.1, ip_diag, ip_diag, ← sum_sub_distrib]
      have : ∀ i, g i * S i i - g i * Z i i =
          (if o = i then g i * τ else 0) - g i * ((1 - a i) * Z i i) := by
        intro i
        rw [hSii]
        split_ifs <;> ring
      rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, sum_ite_eq, if_pos (mem_univ _)]
    have e2 : (g o + δ) * τ ≤ ∑ i, g i * ((1 - a i) * Z i i) := by
      rw [hτ, mul_sum]
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i.val < k
      · have : a i = 1 := by rw [ha]; simp [hi]
        rw [this]; simp
      · exact mul_le_mul_of_nonneg_right (hg o i (by omega) (by omega))
          (mul_nonneg (by linarith [(a2 i).2]) (z0 i))
    have e3 : fro (X - V * S * Vᵀ) ^ 2 ≤ 2 * τ := by
      have : X - V * S * Vᵀ = V * (Z - S) * Vᵀ := by rw [mul_sub, sub_mul, ← hXZ]
      rw [this, fro_sq, ip_conj hA.1, ip_sum]
      have h1 : ∀ i j, (Z - S) i j * (Z - S) i j ≤
          (if o = i then if o = j then τ * τ else 0 else 0) +
            (Z i i * Z j j - (a i * Z i i) * (a j * Z j j)) := by
        intro i j
        have hp := psd_entry hZs.1 i j
        have hq := mul_nonneg (z0 i) (z0 j)
        rw [Matrix.sub_apply, hSa]
        by_cases hi : i.val < k
        · by_cases hj : j.val < k
          · have h1 : a i = 1 := by rw [ha]; simp [hi]
            have h2 : a j = 1 := by rw [ha]; simp [hj]
            rw [h1, h2]
            by_cases h5 : o = i ∧ o = j
            · rw [if_pos h5, if_pos h5.1, if_pos h5.2]; apply le_of_eq; ring
            · rw [if_neg h5, show Z i j - (1 * Z i j * 1 + 0) = 0 by ring]
              have : 0 ≤ (if o = i then if o = j then τ * τ else 0 else 0) := by
                split_ifs <;> nlinarith
              linarith
          · have h2 : a j = 0 := by rw [ha]; simp [hj]
            have h4 : ¬ o = j := by rintro rfl; exact hj (by omega)
            simp only [h2, h4, and_false, if_false]
            split_ifs <;> nlinarith
        · have h2 : a i = 0 := by rw [ha]; simp [hi]
          have h4 : ¬ o = i := by rintro rfl; exact hi (by omega)
          simp only [h2, h4, false_and, if_false]
          nlinarith
      refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j).trans (le_of_eq ?_)
      simp only [sum_add_distrib, sum_sub_distrib]
      rw [← sum_mul_sum, ← sum_mul_sum, hZt, τ1]
      have h2 : ∑ i : Fin n, ∑ j : Fin n, (if o = i then if o = j then τ * τ else 0 else 0) = τ * τ := by
        rw [sum_eq_single o (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
        simp
      rw [h2]; ring
    rw [e1]
    have : δ / 2 * fro (X - V * S * Vᵀ) ^ 2 ≤ δ / 2 * (2 * τ) := by gcongr
    nlinarith

/-! ### Smooth convex functions -/

theorem sm_lower {f : Mat n → ℝ} {G : Mat n → Mat n} {L : ℝ} (h : Smooth f G L) {X Y : Mat n}
    (hX : X ∈ spec n) (hY : Y ∈ spec n) : f X + ip (G X) (Y - X) ≤ f Y := by
  have h1 := (hasDerivWithinAt_Ioi_iff_Ici.2 (h.grad X hX Y hY))
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h1
  have h2 : ip (G X) (Y - X) ≤ f Y - f X := by
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have h3 := h.convex.2 hX hY (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
    rw [show (1 - t) • X + t • Y = X + t • (Y - X) by module] at h3
    rw [slope_def_field, sub_zero, div_le_iff₀ ht.1]
    simp only [zero_smul, add_zero]
    simp only [smul_eq_mul] at h3
    linarith
  linarith

theorem sm_lip {f : Mat n → ℝ} {G : Mat n → Mat n} {L : ℝ} (h : Smooth f G L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X ∈ spec n, ∀ Y ∈ spec n, |f X - f Y| ≤ M * fro (X - Y) := by
  by_cases hne : ∃ X₀, X₀ ∈ spec n
  swap
  · exact ⟨0, le_rfl, fun X hX => absurd ⟨X, hX⟩ hne⟩
  obtain ⟨X₀, h0⟩ := hne
  have hb : ∀ X ∈ spec n, fro (G X) ≤ fro (G X₀) + |L| * 2 := by
    intro X hX
    have h1 : fro (X - X₀) ≤ 2 := by nlinarith [diam hX h0, fro_nonneg (X - X₀)]
    calc _ = fro (G X₀ + (G X - G X₀)) := by congr 1; abel
      _ ≤ _ := fro_add _ _
      _ ≤ fro (G X₀) + L * fro (X - X₀) := by gcongr; exact h.lip X hX X₀ h0
      _ ≤ fro (G X₀) + |L| * 2 := by
          gcongr
          · exact fro_nonneg _
          · exact le_abs_self L
  refine ⟨fro (G X₀) + |L| * 2, add_nonneg (fro_nonneg _) (by positivity), ?_⟩
  have key : ∀ X ∈ spec n, ∀ Y ∈ spec n, f X - f Y ≤ (fro (G X₀) + |L| * 2) * fro (X - Y) := by
    intro X hX Y hY
    have h1 := sm_lower h hX hY
    have h2 := cs (G X) (X - Y)
    have h3 : ip (G X) (Y - X) = -ip (G X) (X - Y) := by rw [ip_sub, ip_sub]; ring
    have h4 : fro (G X) * fro (X - Y) ≤ (fro (G X₀) + |L| * 2) * fro (X - Y) :=
      mul_le_mul_of_nonneg_right (hb X hX) (fro_nonneg _)
    linarith
  intro X hX Y hY
  rw [abs_le]
  have := key Y hY X hX
  rw [fro_comm] at this
  exact ⟨by linarith, key X hX Y hY⟩

theorem sm_upper {f : Mat n → ℝ} {G : Mat n → Mat n} {L : ℝ} (h : Smooth f G L) {X Y : Mat n}
    (hX : X ∈ spec n) (hY : Y ∈ spec n) :
    f Y ≤ f X + ip (G X) (Y - X) + L / 2 * fro (Y - X) ^ 2 := by
  obtain ⟨M, M0, hM⟩ := sm_lip h
  obtain ⟨D, hD⟩ : ∃ D, D = Y - X := ⟨_, rfl⟩
  have hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, X + t • D ∈ spec n := fun t ht => by
    rw [hD]; exact spec_seg hX hY ht.1 ht.2
  have hdiff : ∀ s t : ℝ, X + s • D - (X + t • D) = (s - t) • D := fun s t => by module
  have hcont : ContinuousOn (fun t : ℝ => f (X + t • D)) (Set.Icc 0 1) := by
    have : LipschitzOnWith (Real.toNNReal (M * fro D)) (fun t : ℝ => f (X + t • D))
        (Set.Icc 0 1) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs' t ht => ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg M0 (fro_nonneg _))]
      refine (hM _ (hs s hs') _ (hs t ht)).trans (le_of_eq ?_)
      rw [hdiff, fro_smul]; ring
    exact this.continuousOn
  have hder : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => f (X + t • D)) (ip (G (X + t • D)) D) (Set.Ici t) t := by
    intro t ht
    have h1 := h.grad _ (hs t ⟨ht.1, ht.2.le⟩) Y hY
    have h2 : Y - (X + t • D) = (1 - t) • D := by rw [hD]; module
    rw [h2, ip_smul] at h1
    have h3 : 0 < 1 - t := by linarith [ht.2]
    have h4 : HasDerivWithinAt (fun u : ℝ => (u - t) / (1 - t)) (1 / (1 - t)) (Set.Ici t) t :=
      (((hasDerivAt_id t).sub_const t).div_const (1 - t)).hasDerivWithinAt
    have h5 : (0 : ℝ) = (t - t) / (1 - t) := by simp
    rw [h5] at h1
    have h6 := h1.comp t h4 (by
      intro u hu
      rw [Set.mem_Ici] at hu ⊢
      exact div_le_div_of_nonneg_right (by linarith) h3.le)
    have h7 : ((fun s : ℝ => f (X + t • D + s • (1 - t) • D)) ∘ fun u : ℝ => (u - t) / (1 - t)) =
        fun u : ℝ => f (X + u • D) := by
      funext u
      simp only [Function.comp]
      congr 1
      rw [smul_smul, div_mul_cancel₀ _ h3.ne', add_assoc, ← add_smul]
      congr 2; ring
    rw [h7] at h6
    exact h6.congr_deriv (by field_simp)
  have key := image_le_of_deriv_right_le_deriv_boundary hcont hder
    (B := fun t => f X + t * ip (G X) D + L / 2 * t ^ 2 * fro D ^ 2)
    (B' := fun t => ip (G X) D + L * t * fro D ^ 2) (by simp) (by fun_prop)
    (fun t _ => by
      have : HasDerivAt (fun t : ℝ => f X + t * ip (G X) D + L / 2 * t ^ 2 * fro D ^ 2)
          (ip (G X) D + L * t * fro D ^ 2) t := by
        have h1 := ((hasDerivAt_id t).mul_const (ip (G X) D)).const_add (f X)
        have h2 := (((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (fro D ^ 2))
        exact (h1.add h2).congr_deriv (by push_cast; ring)
      exact this.hasDerivWithinAt)
    (fun t ht => by
      have h1 := cs (G (X + t • D) - G X) D
      have h2 := h.lip _ (hs t ⟨ht.1, ht.2.le⟩) X hX
      have h3 : X + t • D - X = t • D := by abel
      rw [h3, fro_smul, abs_of_nonneg ht.1] at h2
      rw [sub_ip] at h1
      have h4 := mul_le_mul_of_nonneg_right h2 (fro_nonneg D)
      nlinarith) (Set.right_mem_Icc.2 zero_le_one)
  have e : X + (1 : ℝ) • D = Y := by rw [hD]; module
  simp only [e] at key
  rw [← hD]; linarith

/-! ### Runs -/

theorem face_mono {V : Mat n} {k m : ℕ} (h : k ≤ m) : face V k ⊆ face V m := by
  rintro W ⟨S, h1, h2, h3⟩
  exact ⟨S, h1, fun i j hij => h2 i j (by omega), h3⟩

/-- Both rules give a feasible point that is at least as good as the fixed step. -/
theorem rule_good {f : Mat n → ℝ} {rule : Rule n} (hr : rule ∈ ({Erso f, Corrective f} : Set (Rule n)))
    {t : ℕ} {X V Y X' : Mat n} {k : ℕ} (hV : Vᵀ * V = 1) (hX : X ∈ spec n)
    (hY : Y ∈ face V (max k 1)) (h : rule t X V k Y X') :
    X' ∈ spec n ∧ f X' ≤ f (X + (2 / (t + 2) : ℝ) • (Y - X)) := by
  have hY' := face_spec hV hY
  have h2 : (0 : ℝ) ≤ 2 / (t + 2) := by positivity
  have h3 : (2 / (t + 2) : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [t.cast_nonneg (α := ℝ)]
  rcases hr with rfl | rfl
  · obtain ⟨η, h0, h1, h4, h5⟩ := h
    exact ⟨by rw [h4]; exact spec_seg hX hY' h0 h1, h5⟩
  · obtain ⟨⟨η, h0, h1, W, hW, h4⟩, h5⟩ := h
    exact ⟨by rw [h4]; exact spec_seg hX (face_spec hV hW) h0 h1, h5 _ h2 h3 Y hY⟩

section run

variable {f : Mat n → ℝ} {G : Mat n → Mat n} {L μ : ℝ} {rule : Rule n}
  {X : ℕ → Mat n} {b d : ℕ → ℝ} {k : ℕ → ℕ}

theorem d_nonneg (R : Run f G μ rule X b d k) (t : ℕ) : 0 ≤ d t := by
  rw [R.level]; exact Real.sqrt_nonneg _

theorem eff_facts {Y : Mat n} (hY : Y ∈ spec n) {c : ℝ} (hc : 0 ≤ c) (p : ℕ) :
    effRank p Y c ≤ n ∧ ∀ i < effRank p Y c, c ≤ ev Y i := by
  have h1 := eff_le hY hc p
  exact ⟨h1.trans (thr_le _ _), fun i hi => ((lt_thr hY i).1 (by omega)).2.le⟩

/-- The level bounds the distance to a nearest minimizer. -/
theorem near_opt (hμ : 0 < μ) (hG : Growth f μ) {Y : Mat n} (hY : Y ∈ spec n) {c : ℝ}
    (hc : ∀ W ∈ spec n, c ≤ f W) : ∃ Z ∈ Opt f, fro (Y - Z) ≤ √(2 * (f Y - c) / μ) := by
  obtain ⟨Z, hZ, h1⟩ := hG Y hY
  refine ⟨Z, hZ, Real.le_sqrt_of_sq_le (h1.trans ?_)⟩
  have := hc Z hZ.1
  rw [div_mul_eq_mul_div]
  gcongr

/-- The basic invariants. -/
theorem invariant (hS : Smooth f G L) (hμ : 0 < μ) (hG : Growth f μ)
    (hr : rule ∈ ({Erso f, Corrective f} : Set (Rule n))) (R : Run f G μ rule X b d k) (t : ℕ) :
    X t ∈ spec n ∧ ∀ Y ∈ spec n, b t ≤ f Y := by
  induction t with
  | zero => exact ⟨R.start, R.low⟩
  | succ t ih =>
    obtain ⟨hX, hb⟩ := ih
    obtain ⟨V, g, hV, h1, h2⟩ := R.next t
    have hf := eff_facts hX (d_nonneg R t) ((range (t + 1)).sup k)
    rw [← R.rank t] at hf
    have hor := oracle_face (V := V) hX (d_nonneg R t) hf.1 hf.2
    refine ⟨(rule_good hr hV.1 hX hor h2).1, fun Y hY => ?_⟩
    rw [h1]
    refine max_le (hb Y hY) ?_
    obtain ⟨Z, hZ, h3⟩ := near_opt hμ hG hX hb
    rw [← R.level] at h3
    have h4 := oracle_le (Y := Z) hX hZ.1 hV (d := d t) hf.1 fun i _ => by
      have := weyl (spec_symm hX) (spec_symm hZ.1) i
      linarith
    have h5 := sm_lower hS hX hZ.1
    have h6 := hZ.2 Y hY
    rw [ip_sub] at h5 ⊢
    linarith

/-- One step of the primal-dual gap. -/
theorem gap_step (hS : Smooth f G L) (hL : 0 ≤ L) (hμ : 0 < μ) (hG : Growth f μ)
    (hr : rule ∈ ({Erso f, Corrective f} : Set (Rule n))) (R : Run f G μ rule X b d k) (t : ℕ) :
    f (X (t + 1)) - b (t + 1) ≤
      (1 - 2 / (t + 2)) * (f (X t) - b t) + 4 * L / (t + 2) ^ 2 := by
  obtain ⟨hX, hb⟩ := invariant hS hμ hG hr R t
  obtain ⟨V, g, hV, h1, h2⟩ := R.next t
  have hf := eff_facts hX (d_nonneg R t) ((range (t + 1)).sup k)
  rw [← R.rank t] at hf
  have hor := oracle_face (V := V) hX (d_nonneg R t) hf.1 hf.2
  have h3 := (rule_good hr hV.1 hX hor h2).2
  have hY := face_spec hV.1 hor
  generalize oracle V (X t) (d t) (k (t + 1)) = Y at h1 h3 hY
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 2 / (t + 2) := ⟨_, rfl⟩
  have a0 : 0 ≤ α := by rw [hα]; positivity
  have a1 : α ≤ 1 := by
    rw [hα, div_le_one (by positivity)]; linarith [t.cast_nonneg (α := ℝ)]
  rw [← hα] at h3 ⊢
  have h4 := sm_upper hS hX (spec_seg hX hY a0 a1)
  rw [add_sub_cancel_left, ip_smul, fro_smul, abs_of_nonneg a0, mul_pow] at h4
  have h5 := diam hY hX
  have h6 : L / 2 * (α ^ 2 * fro (Y - X t) ^ 2) ≤ L / 2 * (α ^ 2 * 2) := by gcongr
  have h7 : f (X t) + ip (G (X t)) (Y - X t) ≤ b (t + 1) := by rw [h1]; exact le_max_right _ _
  have h8 : b t ≤ b (t + 1) := by rw [h1]; exact le_max_left _ _
  have h9 : 4 * L / (t + 2) ^ 2 = L * α ^ 2 := by rw [hα, div_pow]; ring
  rw [h9]
  have h10 := mul_le_mul_of_nonneg_left h7 a0
  have h11 := mul_le_mul_of_nonneg_left h8 (sub_nonneg.2 a1)
  nlinarith

theorem sublinear (hS : Smooth f G L) (hL : 0 ≤ L) (hμ : 0 < μ) (hG : Growth f μ)
    (hr : rule ∈ ({Erso f, Corrective f} : Set (Rule n))) (R : Run f G μ rule X b d k) (t : ℕ) :
    f (X (t + 1)) - b (t + 1) ≤ 4 * L / (t + 2) := by
  have key : ∀ t : ℕ, ((t : ℝ) + 1) * (t + 2) * (f (X (t + 1)) - b (t + 1)) ≤ 4 * (t + 1) * L := by
    intro t
    induction t with
    | zero =>
      have := gap_step hS hL hμ hG hr R 0
      norm_num at this ⊢; linarith
    | succ t ih =>
      have h1 := gap_step hS hL hμ hG hr R (t + 1)
      push_cast at h1 ⊢
      have p3 : (0 : ℝ) < t + 1 + 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (t + 1 + 1) * (t + 1 + 2) by positivity)
      have h3 : ((t : ℝ) + 1 + 1) * (t + 1 + 2) * ((1 - 2 / (t + 1 + 2)) *
          (f (X (t + 1)) - b (t + 1)) + 4 * L / (t + 1 + 2) ^ 2) =
          (t + 1) * (t + 2) * (f (X (t + 1)) - b (t + 1)) + 4 * L * ((t + 1 + 1) / (t + 1 + 2)) := by
        field_simp; ring
      have h4 : ((t : ℝ) + 1 + 1) / (t + 1 + 2) ≤ 1 := by rw [div_le_one p3]; linarith
      have h5 : 4 * L * (((t : ℝ) + 1 + 1) / (t + 1 + 2)) ≤ 4 * L * 1 := by gcongr
      rw [h3] at h2
      linarith
  have h1 := key t
  have p1 : (0 : ℝ) < t + 1 := by positivity
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ p1
  linarith

/-! ### Ranks along a run -/

theorem rank_eq {Z : Mat n} (hZ : Z ∈ spec n) : Z.rank = thrRank Z 0 := by
  obtain ⟨P, p1, p2, p3, -⟩ := spec_desc hZ
  have hu : IsUnit P.det := by
    have := congrArg det p1
    rw [det_mul, det_one] at this
    exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact this)
  have hu' : IsUnit Pᵀ.det := by rwa [det_transpose]
  conv_lhs => rw [p2]
  rw [rank_mul_eq_left_of_isUnit_det _ _ hu', rank_mul_eq_right_of_isUnit_det _ _ hu, rank_diagonal,
    Fintype.card_subtype, thrRank]
  refine card_bij (fun i _ => i.val) (fun i hi => ?_) (fun i _ j _ h => Fin.ext h) fun i hi => ?_
  · rw [mem_filter] at hi ⊢
    exact ⟨mem_range.2 i.2, lt_of_le_of_ne (p3 i) (Ne.symm hi.2)⟩
  · rw [mem_filter, mem_range] at hi
    exact ⟨⟨i, hi.1⟩, by rw [mem_filter]; exact ⟨mem_univ _, hi.2.ne'⟩, rfl⟩

theorem rank_facts {Z : Mat n} (hZ : Z ∈ spec n) {r : ℕ} (h : Z.rank = r) :
    1 ≤ r ∧ r ≤ n ∧ ∀ i, i < r ↔ 0 < ev Z i := by
  rw [rank_eq hZ] at h
  have h1 : ∀ i, i < r ↔ 0 < ev Z i := fun i => by rw [← h]; exact lt_thr' hZ le_rfl i
  refine ⟨?_, by rw [← h]; exact thr_le _ _, h1⟩
  by_contra h2
  have h3 : ∑ i ∈ range n, ev Z i ≤ 0 := sum_nonpos fun i _ => by
    have := h1 i
    by_contra h4
    have := this.2 (by linarith); omega
  rw [ev_sum hZ] at h3; linarith

/-- The thresholding rank never exceeds the rank of the minimizers. -/
theorem thr_le_opt {Y Z : Mat n} (hY : Y ∈ spec n) (hZ : Z ∈ spec n) {c : ℝ} (hc : 0 ≤ c)
    (h : fro (Y - Z) ≤ c) {r : ℕ} (hr : Z.rank = r) : thrRank Y c ≤ r := by
  by_contra h1
  have h2 := (lt_thr' hY hc r).1 (by omega)
  have h3 := weyl (spec_symm hY) (spec_symm hZ) r
  have h4 := (rank_facts hZ hr).2.2 r
  have h5 : ev Z r ≤ 0 := by
    by_contra h6
    have := h4.2 (by linarith); omega
  linarith

theorem thr_ge_opt {Y Z : Mat n} (hY : Y ∈ spec n) (hZ : Z ∈ spec n) {c l : ℝ} (hc : 0 ≤ c)
    (h : fro (Y - Z) ≤ c) {r : ℕ} (hr : 1 ≤ r) (hl : l ≤ ev Z (r - 1)) (hl0 : 0 < l)
    (hcl : c ≤ l / 3) : r ≤ thrRank Y c := by
  have h3 := weyl (spec_symm hZ) (spec_symm hY) (r - 1)
  rw [fro_comm] at h3
  have := (lt_thr' hY hc (r - 1)).2 (by linarith)
  omega

/-- The level is small after the burn-in. -/
theorem level_small (hL : 0 < L) (hμ : 0 < μ) {l u : ℝ} (hl : 0 < l) {t : ℕ}
    (hu : u ≤ 4 * L / (t + 1)) (ht : 72 * L / (μ * l ^ 2) ≤ t + 1) : √(2 * u / μ) ≤ l / 3 := by
  rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hμ]
  have p : (0 : ℝ) < t + 1 := by positivity
  rw [div_le_iff₀ (by positivity)] at ht
  rw [le_div_iff₀ p] at hu
  refine le_of_mul_le_mul_right ?_ p
  nlinarith

theorem adaptive_part {l δ : ℝ} {r : ℕ} (hS : Smooth f G L) (hL : 0 < L) (hμ : 0 < μ)
    (hG : Growth f μ) (hC : StrictWith f G r l δ)
    (hr : rule ∈ ({Erso f, Corrective f} : Set (Rule n))) (R : Run f G μ rule X b d k) :
    (∀ t, k (t + 1) ≤ thrRank (X t) (d t) ∧ thrRank (X t) (d t) ≤ r ∧ max (k (t + 1)) 1 ≤ r) ∧
      (∀ t : ℕ, 1 ≤ t → 72 * L / (μ * l ^ 2) ≤ t + 1 → thrRank (X t) (d t) = r) ∧
      (∀ t : ℕ, r + 1 ≤ t → 72 * L / (μ * l ^ 2) + r ≤ t + 1 → k (t + 1) = r) := by
  obtain ⟨l0, δ0, hC⟩ := hC
  have near : ∀ t, ∃ Z ∈ Opt f, fro (X t - Z) ≤ d t := fun t => by
    obtain ⟨hX, hb⟩ := invariant hS hμ hG hr R t
    rw [R.level]; exact near_opt hμ hG hX hb
  have hX := fun t => (invariant hS hμ hG hr R t).1
  have P1 : ∀ t, k (t + 1) ≤ thrRank (X t) (d t) ∧ thrRank (X t) (d t) ≤ r ∧
      max (k (t + 1)) 1 ≤ r := by
    intro t
    obtain ⟨Z, hZ, h1⟩ := near t
    have h2 := thr_le_opt (hX t) hZ.1 (d_nonneg R t) h1 (hC Z hZ).1
    have h3 := eff_le (hX t) (d_nonneg R t) ((range (t + 1)).sup k)
    rw [← R.rank t] at h3
    exact ⟨h3, h2, max_le (h3.trans h2) (rank_facts hZ.1 (hC Z hZ).1).1⟩
  have P2 : ∀ t : ℕ, 1 ≤ t → 72 * L / (μ * l ^ 2) ≤ t + 1 → thrRank (X t) (d t) = r := by
    intro t ht h1
    obtain ⟨Z, hZ, h2⟩ := near t
    refine le_antisymm (P1 t).2.1 (thr_ge_opt (hX t) hZ.1 (d_nonneg R t) h2
      (rank_facts hZ.1 (hC Z hZ).1).1 (hC Z hZ).2.1 l0 ?_)
    rw [R.level]
    refine level_small hL hμ l0 ?_ h1
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    refine (sublinear hS hL.le hμ hG hr R t).trans (le_of_eq ?_)
    push_cast; ring
  refine ⟨P1, P2, fun t ht h1 => ?_⟩
  have kr : ∀ s, k s ≤ r := by
    intro s
    rcases s with _ | s
    · rw [R.rank0]; omega
    · exact (P1 s).1.trans (P1 s).2.1
  have pr : ∀ s, (range s).sup k ≤ r := fun s => Finset.sup_le fun i _ => kr i
  have step : ∀ s, t - r ≤ s → s ≤ t → (k (s + 1) = r ∨ k (s + 1) = (range (s + 1)).sup k + 1) := by
    intro s h2 h3
    have h4 := P2 s (by omega) (by
      have h5 : t - r + r = t := by omega
      have h6 : ((t - r : ℕ) : ℝ) + r = t := by exact_mod_cast h5
      have h7 : ((t - r : ℕ) : ℝ) ≤ s := by exact_mod_cast h2
      linarith)
    rcases eff_cases (hX s) (d_nonneg R s) ((range (s + 1)).sup k) with h | h
    · left; rw [R.rank s, h.2, h4]
    · right; rw [R.rank s, h.2.1]
  /- the largest rank so far grows until it reaches `r` -/
  have grow : ∀ j ≤ r, j ≤ (range (t - r + j + 1)).sup k := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      have h2 := ih (by omega)
      have h3 : k (t - r + j + 1) ≤ (range (t - r + (j + 1) + 1)).sup k :=
        le_sup (f := k) (mem_range.2 (by omega))
      rcases step (t - r + j) (by omega) (by omega) with h | h
      · omega
      · omega
  have h2 := grow r le_rfl
  rw [show t - r + r + 1 = t + 1 by omega] at h2
  have h3 := pr (t + 1)
  rcases step t (by omega) le_rfl with h | h
  · exact h
  · have := kr (t + 1); omega

theorem adaptive : Adaptive := by
  intro n f G L μ l δ r hS hL hμ hG hC rule hr X b d k R Z hZ
  refine ⟨fun t => ?_, adaptive_part hS hL hμ hG hC hr R⟩
  obtain ⟨hX, hb⟩ := invariant hS hμ hG hr R t
  refine ⟨hX, hb Z hZ.1, fun ht => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  refine (sublinear hS hL.le hμ hG hr R t).trans (le_of_eq ?_)
  push_cast; ring

/-! ### The linear rate -/

/-- The gradient at an iterate close to the minimizers has a gap of at least `δ / 3`. -/
theorem grad_gap {A₁ A₂ V : Mat n} {g : Fin n → ℝ} (h1 : A₁.IsSymm) (h2 : A₂.IsSymm)
    (hV : IsEigen A₁ V g) {δ : ℝ} {r : ℕ} (r1 : 1 ≤ r) (h : fro (A₁ - A₂) ≤ δ / 3)
    (hg : r < n → ev A₂ (n - r) + δ ≤ ev A₂ (n - r - 1)) :
    ∀ i j : Fin n, i.val < r → r ≤ j.val → g i + δ / 3 ≤ g j := by
  intro i j hi hj
  have hrn : r < n := by omega
  have g1 := hg hrn
  have w1 := weyl h1 h2 (n - r)
  have w2 := weyl h2 h1 (n - r - 1)
  rw [fro_comm] at w2
  have e1 := ev_asc hV ⟨n - r, by omega⟩
  have e2 := ev_asc hV ⟨n - r - 1, by omega⟩
  simp only at e1 e2
  have m1 : g i ≤ ev A₁ (n - r) := by
    rw [e1]; apply hV.2.1; rw [Fin.le_def, Fin.val_rev]; simp only; omega
  have m2 : ev A₁ (n - r - 1) ≤ g j := by
    rw [e2]; apply hV.2.1; rw [Fin.le_def, Fin.val_rev]; simp only; omega
  linarith

/-- The arithmetic of one step: `u` is the gap, `p` the squared distance from the minimizer to the
spectral set, `q` the squared distance from the iterate to the minimizer. -/
theorem rate_scalar {δ u v p q w s : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hδ : 0 < δ) (p0 : 0 ≤ p)
    (hq : q ≤ 2 / μ * u) (hw : w ≤ 2 * p + 2 * q) (hs : s ≤ -(δ / 6) * p - u) (u0 : 0 ≤ u)
    (h : ∀ η : ℝ, 0 ≤ η → η ≤ 1 → v ≤ u + η * s + L / 2 * (η ^ 2 * w)) :
    v ≤ (1 - min (1 / 2) (min (μ / (8 * L)) (δ / (12 * L)))) * u := by
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (min (μ / (4 * L)) (δ / (6 * L))) := ⟨_, rfl⟩
  have η0 : 0 ≤ η := by rw [hη]; positivity
  have η1 : η ≤ 1 := by rw [hη]; exact min_le_left _ _
  have η2 : η * (4 * L) ≤ μ := by
    rw [← le_div_iff₀ (by positivity), hη]; exact (min_le_right _ _).trans (min_le_left _ _)
  have η3 : η * (6 * L) ≤ δ := by
    rw [← le_div_iff₀ (by positivity), hη]; exact (min_le_right _ _).trans (min_le_right _ _)
  have a5 : min (1 / 2) (min (μ / (8 * L)) (δ / (12 * L))) = η / 2 := by
    rw [hη, show μ / (8 * L) = μ / (4 * L) / 2 by ring, show δ / (12 * L) = δ / (6 * L) / 2 by ring,
      min_div_div_right (by norm_num), min_div_div_right (by norm_num)]
  rw [a5]
  have a1 : L / 2 * (η ^ 2 * w) ≤ L / 2 * (η ^ 2 * (2 * p + 2 * (2 / μ * u))) := by
    gcongr; linarith
  have a2 : L * η ^ 2 * p ≤ η * (δ / 6) * p := by
    refine mul_le_mul_of_nonneg_right ?_ p0
    nlinarith
  have a3 : L * η ^ 2 * (2 / μ * u) ≤ η / 2 * u := by
    have : L * η ^ 2 * (2 / μ) ≤ η / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hμ]; nlinarith
    calc _ = L * η ^ 2 * (2 / μ) * u := by ring
      _ ≤ _ := by gcongr
  have a4 : η * s ≤ η * (-(δ / 6) * p - u) := by gcongr
  have a6 := h η η0 η1
  linarith

theorem linear_step {l δ : ℝ} {r : ℕ} (hS : Smooth f G L) (hL : 0 < L) (hμ : 0 < μ)
    (hG : Growth f μ) (hC : StrictWith f G r l δ) (R : Run f G μ (Corrective f) X b d k)
    {Z : Mat n} (hZ : Z ∈ Opt f) {t : ℕ} (ht : r + 1 ≤ t)
    (h1 : 72 * L / (μ * l ^ 2) + r ≤ t + 1) (h2 : 72 * L ^ 3 / (μ * δ ^ 2) ≤ t + 1) :
    f (X (t + 1)) - f Z ≤
      (1 - min (1 / 2) (min (μ / (8 * L)) (δ / (12 * L)))) * (f (X t) - f Z) := by
  have hr : Corrective f ∈ ({Erso f, Corrective f} : Set (Rule n)) := by simp
  obtain ⟨hX, hb⟩ := invariant hS hμ hG hr R t
  have hk := (adaptive_part hS hL hμ hG hC hr R).2.2 t ht h1
  obtain ⟨l0, δ0, hC⟩ := hC
  obtain ⟨W, hW, hd⟩ := hG _ hX
  have hfW : f W = f Z := le_antisymm (hW.2 Z hZ.1) (hZ.2 W hW.1)
  rw [hfW] at hd
  obtain ⟨V, g, hV, -, hrule⟩ := R.next t
  obtain ⟨r1, rn, -⟩ := rank_facts hW.1 (hC W hW).1
  rw [hk] at hrule
  simp only [Corrective, max_eq_left r1] at hrule
  have hsub : f (X t) - f Z ≤ 4 * L / (t + 1) := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have h3 := sublinear hS hL.le hμ hG hr R s
    have h4 := hb Z hZ.1
    push_cast
    rw [show (s : ℝ) + 1 + 1 = s + 2 by ring]; linarith
  /- the gradient at the iterate has a gap of at least `δ / 3` -/
  have hgr : fro (G (X t) - G W) ≤ δ / 3 := by
    refine (hS.lip _ hX _ hW.1).trans ?_
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow]
    have p : (0 : ℝ) < t + 1 := by positivity
    rw [div_le_iff₀ (by positivity)] at h2
    calc _ ≤ L ^ 2 * (2 / μ * (4 * L / (t + 1))) := by gcongr; exact hd.trans (by gcongr)
      _ = 8 * L ^ 3 / (μ * (t + 1)) := by field_simp; ring
      _ ≤ (δ / 3) ^ 2 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
  have hgap := grad_gap (hS.symm _ hX) (hS.symm _ hW.1) hV r1 hgr (hC W hW).2.2
  obtain ⟨T, hT, h3⟩ : ∃ T ∈ face V r, ip (G (X t)) (T - W) ≤ -(δ / 6) * fro (W - T) ^ 2 := by
    obtain ⟨T, h4, h5⟩ := gap_lemma hV hW.1 r1 hgap (by positivity)
    exact ⟨T, h4, h5.trans (le_of_eq (by ring))⟩
  have hTs := face_spec hV.1 hT
  have h6 := sm_lower hS hX hW.1
  rw [hfW] at h6
  have h7 : ip (G (X t)) (T - X t) = ip (G (X t)) (T - W) + ip (G (X t)) (W - X t) := by
    simp only [ip_sub]; ring
  have h8 : fro (T - X t) ^ 2 ≤ 2 * fro (W - T) ^ 2 + 2 * fro (X t - W) ^ 2 := by
    have e : T - X t = -((W - T) + (X t - W)) := by abel
    have h9 := fro_add (W - T) (X t - W)
    rw [e, fro_neg]
    nlinarith [fro_nonneg (W - T + (X t - W)), sq_nonneg (fro (W - T) - fro (X t - W))]
  refine rate_scalar hL hμ δ0 (sq_nonneg (fro (W - T))) hd h8 (s := ip (G (X t)) (T - X t))
    (by linarith) (sub_nonneg.2 (hZ.2 _ hX)) fun η η0 η1 => ?_
  have h4 := hrule.2 η η0 η1 T hT
  have h5 := sm_upper hS hX (spec_seg hX hTs η0 η1)
  rw [add_sub_cancel_left, ip_smul, fro_smul, abs_of_nonneg η0, mul_pow] at h5
  linarith

theorem linear : Linear := by
  intro n f G L μ l δ r hS hL hμ hG hC X b d k R Z hZ t ht h1 h2
  exact linear_step hS hL hμ hG hC R hZ ht h1 h2

end run

/-! ### Compactness -/

section compact

theorem cont_ip (A : Mat n) : Continuous fun X : Mat n => ip A X := by
  simp only [ip_sum]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_apply_apply i j)

theorem cont_fro (A : Mat n) : Continuous fun X : Mat n => fro (X - A) := by
  unfold fro
  refine Real.continuous_sqrt.comp ?_
  simp only [ip_sum]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply_apply i j).sub continuous_const).mul
      ((continuous_apply_apply i j).sub continuous_const)

theorem closed_spec : IsClosed (spec n) := by
  have e : spec n = {X : Mat n | Xᵀ = X} ∩ (⋂ v : Fin n → ℝ, {X : Mat n | 0 ≤ v ⬝ᵥ (X *ᵥ v)}) ∩
      {X : Mat n | X.trace = 1} := by
    ext X
    simp only [spec, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
      posSemidef_iff_dotProduct_mulVec, IsHermitian, conjTranspose_eq_transpose_of_trivial,
      star_trivial]
  rw [e]
  refine ((isClosed_eq (by fun_prop) continuous_id).inter
    (isClosed_iInter fun v => isClosed_le continuous_const ?_)).inter
    (isClosed_eq (by fun_prop) continuous_const)
  fun_prop

theorem compact_spec : IsCompact (spec n) := by
  have h : IsCompact {X : Mat n | ∀ i j, X i j ∈ Set.Icc (-1 : ℝ) 1} := by
    have := isCompact_univ_pi (X := fun _ : Fin n => Fin n → ℝ)
      (s := fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1)
      fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have e : {X : Mat n | ∀ i j, X i j ∈ Set.Icc (-1 : ℝ) 1} =
        (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1 : Set (Fin n → Fin n → ℝ)) := by
      refine Set.ext fun X => ?_
      exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
    rw [e]
    exact this
  refine h.of_isClosed_subset closed_spec fun X hX i j => ?_
  have h1 : X i j ^ 2 ≤ 1 := by
    refine le_trans ?_ (ip_self_le hX)
    rw [ip_sum]
    calc _ = X i j * X i j := by ring
      _ ≤ ∑ j, X i j * X i j :=
          single_le_sum (f := fun j => X i j * X i j) (fun _ _ => mul_self_nonneg _) (mem_univ j)
      _ ≤ _ := single_le_sum (f := fun i => ∑ j, X i j * X i j)
          (fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _) (mem_univ i)
  exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h1)

/-- Functions that are Lipschitz in the Frobenius norm are continuous. -/
theorem cont_of_fro {φ : Mat n → ℝ} {K : Set (Mat n)} {M : ℝ}
    (h : ∀ X ∈ K, ∀ Y ∈ K, |φ X - φ Y| ≤ M * fro (X - Y)) : ContinuousOn φ K := by
  intro Y hY
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Filter.Tendsto (fun X => M * fro (X - Y)) (nhdsWithin Y K) (nhds 0) := by
    have := ((cont_fro Y).const_mul M).continuousWithinAt (s := K) (x := Y)
    have e : M * fro (Y - Y) = 0 := by rw [sub_self, fro, ip_sum]; simp
    rw [ContinuousWithinAt, e] at this
    exact this
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with X hX
  rw [Real.dist_eq]; exact h X hX Y hY

theorem cont_f {f : Mat n → ℝ} {G : Mat n → Mat n} {L : ℝ} (hS : Smooth f G L) :
    ContinuousOn f (spec n) := by
  obtain ⟨M, -, hM⟩ := sm_lip hS
  exact cont_of_fro hM

theorem compact_face {V : Mat n} (k : ℕ) : IsCompact (face V k) := by
  have h1 : IsCompact (spec n ∩ {S : Mat n | ∀ i j : Fin n, k ≤ i.val ∨ k ≤ j.val → S i j = 0}) := by
    refine compact_spec.inter_right ?_
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_id.matrix_elem i j) continuous_const
  have h2 : face V k = (fun S : Mat n => V * S * Vᵀ) ''
      (spec n ∩ {S : Mat n | ∀ i j : Fin n, k ≤ i.val ∨ k ≤ j.val → S i j = 0}) := by
    ext W
    simp only [face, Set.mem_setOf_eq, Set.mem_image, Set.mem_inter_iff]
    exact ⟨fun ⟨S, a, b, c⟩ => ⟨S, ⟨a, b⟩, c.symm⟩, fun ⟨S, ⟨a, b⟩, c⟩ => ⟨S, a, b, c.symm⟩⟩
  rw [h2]
  exact h1.image (by fun_prop)

theorem exists_corrective {f : Mat n → ℝ} {G : Mat n → Mat n} {L : ℝ} (hS : Smooth f G L)
    {X V : Mat n} (hX : X ∈ spec n) (hV : Vᵀ * V = 1) {k : ℕ} (hne : (face V k).Nonempty) :
    ∃ X', (∃ η : ℝ, 0 ≤ η ∧ η ≤ 1 ∧ ∃ W ∈ face V k, X' = X + η • (W - X)) ∧
      ∀ η : ℝ, 0 ≤ η → η ≤ 1 → ∀ W ∈ face V k, f X' ≤ f (X + η • (W - X)) := by
  have h1 : IsCompact ((fun p : ℝ × Mat n => X + p.1 • (p.2 - X)) ''
      (Set.Icc 0 1 ×ˢ face V k)) :=
    (isCompact_Icc.prod (compact_face k)).image (by fun_prop)
  have h2 : (fun p : ℝ × Mat n => X + p.1 • (p.2 - X)) '' (Set.Icc 0 1 ×ˢ face V k) ⊆ spec n := by
    rintro _ ⟨⟨η, W⟩, ⟨h3, h4⟩, rfl⟩
    exact spec_seg hX (face_spec hV h4) h3.1 h3.2
  obtain ⟨W₀, hW₀⟩ := hne
  obtain ⟨X', ⟨⟨η, W⟩, ⟨h3, h4⟩, h5⟩, h6⟩ := h1.exists_isMinOn
    ⟨_, ⟨(0, W₀), ⟨⟨le_rfl, zero_le_one⟩, hW₀⟩, rfl⟩⟩ ((cont_f hS).mono h2)
  refine ⟨X', ⟨η, h3.1, h3.2, W, h4, h5.symm⟩, fun η h0 h1 W hW => ?_⟩
  exact h6 ⟨(η, W), ⟨⟨h0, h1⟩, hW⟩, rfl⟩

/-- One step can always be made. -/
theorem exists_next {f : Mat n → ℝ} {G : Mat n → Mat n} {L : ℝ} (hS : Smooth f G L) {rule : Rule n}
    (hr : rule ∈ ({Erso f, Corrective f} : Set (Rule n))) (t : ℕ) (X : spec n) {c : ℝ} (hc : 0 ≤ c)
    (p : ℕ) : ∃ (X' : spec n) (V : Mat n), (∃ g : Fin n → ℝ, IsEigen (G X.1) V g) ∧
      rule t X.1 V (effRank p X.1 c) (oracle V X.1 c (effRank p X.1 c)) X'.1 := by
  obtain ⟨V, g, hV⟩ := exists_isEigen (hS.symm _ X.2)
  have hf := eff_facts X.2 hc p
  have hor := oracle_face (V := V) X.2 hc hf.1 hf.2
  rcases hr with rfl | rfl
  · have h2 : (0 : ℝ) ≤ 2 / (t + 2) := by positivity
    have h3 : (2 / (t + 2) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [t.cast_nonneg (α := ℝ)]
    exact ⟨⟨_, spec_seg X.2 (face_spec hV.1 hor) h2 h3⟩, V, ⟨g, hV⟩, _, h2, h3, rfl, le_rfl⟩
  · obtain ⟨X', h1, h2⟩ := exists_corrective hS X.2 hV.1 ⟨_, hor⟩
    refine ⟨⟨X', ?_⟩, V, ⟨g, hV⟩, h1, h2⟩
    obtain ⟨η, h3, h4, W, hW, rfl⟩ := h1
    exact spec_seg X.2 (face_spec hV.1 hW) h3 h4

theorem runs : Runs := by
  intro n f G L μ X₀ b₀ hS hμ h0 hb rule hr
  have hc : ∀ (X : spec n) (b : ℝ), 0 ≤ √(2 * (f X.1 - b) / μ) := fun X b => Real.sqrt_nonneg _
  choose nx nV hE hR using fun (t : ℕ) (X : spec n) (b : ℝ) (p : ℕ) =>
    exists_next hS hr t X (hc X b) p
  /- the state: iterate, lower bound, efficient rank, largest efficient rank so far -/
  let F : ℕ → spec n × ℝ × ℕ × ℕ → spec n × ℝ × ℕ × ℕ := fun t s =>
    let c := √(2 * (f s.1.1 - s.2.1) / μ)
    let k := effRank s.2.2.2 s.1.1 c
    (nx t s.1 s.2.1 s.2.2.2,
      max s.2.1 (f s.1.1 + ip (G s.1.1) (oracle (nV t s.1 s.2.1 s.2.2.2) s.1.1 c k - s.1.1)),
      k, max s.2.2.2 k)
  let st : ℕ → spec n × ℝ × ℕ × ℕ := fun t => Nat.rec (⟨X₀, h0⟩, b₀, 0, 0) F t
  have hst : ∀ t, st (t + 1) = F t (st t) := fun t => rfl
  have hp : ∀ t, (st t).2.2.2 = (range (t + 1)).sup fun t => (st t).2.2.1 := by
    intro t
    induction t with
    | zero => simp [st]
    | succ t ih =>
      rw [range_add_one, sup_insert, ← ih, hst]
      exact max_comm _ _
  refine ⟨fun t => (st t).1.1, fun t => (st t).2.1, fun t => √(2 * (f (st t).1.1 - (st t).2.1) / μ),
    fun t => (st t).2.2.1, rfl, rfl, h0, hb, rfl, fun t => rfl, fun t => ?_, fun t => ?_⟩
  · show (F t (st t)).2.2.1 = _
    rw [← hp]
  · obtain ⟨g, hg⟩ := hE t (st t).1 (st t).2.1 (st t).2.2.2
    exact ⟨_, g, hg, rfl, hR t (st t).1 (st t).2.1 (st t).2.2.2⟩

/-! ### Constants from compactness -/

theorem compact_opt {f : Mat n → ℝ} {G : Mat n → Mat n} {L : ℝ} (hS : Smooth f G L)
    (hne : (Opt f).Nonempty) : IsCompact (Opt f) := by
  obtain ⟨Z, hZ⟩ := hne
  have e : Opt f = spec n ∩ f ⁻¹' Set.Iic (f Z) := by
    ext W
    exact ⟨fun h => ⟨h.1, h.2 Z hZ.1⟩, fun h => ⟨h.1, fun Y hY => le_trans h.2 (hZ.2 Y hY)⟩⟩
  rw [e]
  exact compact_spec.of_isClosed_subset
    ((cont_f hS).preimage_isClosed_of_isClosed closed_spec isClosed_Iic) Set.inter_subset_left

theorem pos_lower {K : Set (Mat n)} (hK : IsCompact K) {φ : Mat n → ℝ} {M : ℝ}
    (h : ∀ X ∈ K, ∀ Y ∈ K, |φ X - φ Y| ≤ M * fro (X - Y)) (hp : ∀ X ∈ K, 0 < φ X) :
    ∃ l : ℝ, 0 < l ∧ ∀ X ∈ K, l ≤ φ X := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨X, hX, h1⟩ := hK.exists_isMinOn hne (cont_of_fro h)
    exact ⟨φ X, hp X hX, fun Y hY => h1 hY⟩

theorem ev_lip {X Y : Mat n} (hX : X.IsSymm) (hY : Y.IsSymm) (i : ℕ) :
    |ev X i - ev Y i| ≤ fro (X - Y) := by
  rw [abs_le]
  have h1 := weyl hX hY i
  have h2 := weyl hY hX i
  rw [fro_comm] at h2
  exact ⟨by linarith, h1⟩

theorem strict_const {f : Mat n → ℝ} {G : Mat n → Mat n} {L : ℝ} (hS : Smooth f G L)
    (hne : (Opt f).Nonempty) {r : ℕ} (h : Strict f G r) : ∃ l δ, StrictWith f G r l δ := by
  have hK := compact_opt hS hne
  obtain ⟨l, l0, hl⟩ := pos_lower hK (φ := fun Z => ev Z (r - 1)) (M := 1)
    (fun X hX Y hY => by rw [one_mul]; exact ev_lip (spec_symm hX.1) (spec_symm hY.1) _)
    (fun Z hZ => by
      obtain ⟨r1, -, h1⟩ := rank_facts hZ.1 (h Z hZ).1
      exact (h1 (r - 1)).1 (by omega))
  by_cases hrn : r < n
  · obtain ⟨δ, δ0, hδ⟩ := pos_lower hK (φ := fun Z => ev (G Z) (n - r - 1) - ev (G Z) (n - r))
      (M := 2 * L) (fun X hX Y hY => by
        have h1 := abs_le.1 (ev_lip (hS.symm _ hX.1) (hS.symm _ hY.1) (n - r - 1))
        have h2 := abs_le.1 (ev_lip (hS.symm _ hX.1) (hS.symm _ hY.1) (n - r))
        have h3 := hS.lip _ hX.1 _ hY.1
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
      (fun Z hZ => sub_pos.2 ((h Z hZ).2 hrn))
    exact ⟨l, δ, l0, δ0, fun Z hZ => ⟨(h Z hZ).1, hl Z hZ, fun _ => by have := hδ Z hZ; linarith⟩⟩
  · exact ⟨l, 1, l0, one_pos, fun Z hZ => ⟨(h Z hZ).1, hl Z hZ, fun h' => absurd h' hrn⟩⟩

theorem answer : Answer := by
  intro n f G L μ r hS hμ hG hC
  rcases (Opt f).eq_empty_or_nonempty with he | hne
  · exact ⟨0, 0, le_rfl, one_pos, fun X b d k _ Z hZ => by rw [he] at hZ; exact absurd hZ (by simp)⟩
  obtain ⟨M, hM⟩ : ∃ M, M = max L 1 := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have hS' : Smooth f G M := ⟨hS.convex, hS.symm, hS.grad, fun X hX Y hY =>
    (hS.lip X hX Y hY).trans (mul_le_mul_of_nonneg_right (by rw [hM]; exact le_max_left _ _)
      (fro_nonneg _))⟩
  obtain ⟨l, δ, hW⟩ := strict_const hS' hne hC
  have δ0 := hW.2.1
  obtain ⟨T, hT⟩ := exists_nat_ge (72 * M / (μ * l ^ 2) + 72 * M ^ 3 / (μ * δ ^ 2) + r + 1)
  have t1 : 0 ≤ 72 * M / (μ * l ^ 2) := by positivity
  have t2 : 0 ≤ 72 * M ^ 3 / (μ * δ ^ 2) := by positivity
  have t3 : r + 1 ≤ T := by
    have : ((r + 1 : ℕ) : ℝ) ≤ T := by push_cast; linarith
    exact_mod_cast this
  have q1 : min (1 / 2) (min (μ / (8 * M)) (δ / (12 * M))) ≤ 1 / 2 := min_le_left _ _
  have q0 : 0 < min (1 / 2) (min (μ / (8 * M)) (δ / (12 * M))) := by positivity
  refine ⟨T, 1 - min (1 / 2) (min (μ / (8 * M)) (δ / (12 * M))), by linarith, by linarith,
    fun X b d k R Z hZ => ?_⟩
  have hr : Corrective f ∈ ({Erso f, Corrective f} : Set (Rule n)) := by simp
  obtain ⟨a1, -, a3⟩ := adaptive_part hS' M0 hμ hG hW hr R
  have cast : ∀ t, T ≤ t → (T : ℝ) ≤ t := fun t h => by exact_mod_cast h
  refine ⟨fun t => (a1 t).2.2, fun t ht => a3 t (by omega) (by have := cast t ht; linarith),
    fun j => ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := cast (T + j) (by omega)
    have h2 := linear_step hS' M0 hμ hG hW R hZ (t := T + j) (by omega) (by linarith) (by linarith)
    rw [pow_succ', mul_assoc]
    exact h2.trans (mul_le_mul_of_nonneg_left ih (by linarith))

end compact
end OMA.FW

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_08522_c2.main :=
  ⟨OMA.FW.oracle_thm, OMA.FW.runs, OMA.FW.adaptive, OMA.FW.linear, OMA.FW.answer⟩
