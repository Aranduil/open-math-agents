import OMAStatements.S_mo_408148_c2

open OMA.S_mo_408148_c2

namespace OMA.P_mo_408148_c2

/-! ### Part 0: Basic matrix, permutation, and unitary-equivalence lemmas -/

abbrev mkQ {R : Type*} [CommRing R] [StarRing R] (A : Mat R) : UnitaryMatMonoid R :=
  Quotient.mk (unitarySetoid R) A

lemma mkQ_sound {R : Type*} [CommRing R] [StarRing R] {A B : Mat R}
    (h : UnitarilyEquiv A B) : mkQ A = mkQ B :=
  Quotient.sound h

lemma mkQ_exact {R : Type*} [CommRing R] [StarRing R] {A B : Mat R}
    (h : mkQ A = mkQ B) : UnitarilyEquiv A B :=
  Quotient.exact h

lemma reindex_finCongr_eq {R : Type*} {r c : ℕ} {hr : r = r} {hc : c = c}
    (M : Matrix (Fin r) (Fin c) R) :
    Matrix.reindex (finCongr hr) (finCongr hc) M = M := by
  ext i j; rfl

lemma mat_eq_of_subsingleton {R : Type*} [Subsingleton R] {A B : Mat R}
    (hr : A.rows = B.rows) (hc : A.cols = B.cols) : A = B := by
  cases A with
  | mk rA cA eA =>
    cases B with
    | mk rB cB eB =>
      dsimp only at hr hc
      subst hr; subst hc
      congr 1
      ext i j
      exact Subsingleton.elim _ _

lemma unitarilyEquiv_rows {R : Type*} [CommRing R] [StarRing R] {A B : Mat R}
    (h : UnitarilyEquiv A B) : A.rows = B.rows :=
  h.1

lemma unitarilyEquiv_cols {R : Type*} [CommRing R] [StarRing R] {A B : Mat R}
    (h : UnitarilyEquiv A B) : A.cols = B.cols :=
  h.2.1

def permMat {R : Type*} [CommRing R] {m : ℕ} (σ : Fin m ≃ Fin m) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => if σ i = j then 1 else 0

lemma permMat_conjTranspose {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    (σ : Fin m ≃ Fin m) :
    (permMat (R := R) σ).conjTranspose = permMat σ.symm := by
  ext i j
  simp only [permMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : σ j = i
  · have h' : σ.symm i = j := by rw [← h, Equiv.symm_apply_apply]
    simp [h, h']
  · have h' : σ.symm i ≠ j := fun hEq => h (by rw [← hEq, Equiv.apply_symm_apply])
    simp [h, h']

lemma permMat_mul {R : Type*} [CommRing R] {m n : ℕ}
    (σ : Fin m ≃ Fin m) (M : Matrix (Fin m) (Fin n) R) :
    permMat (R := R) σ * M = Matrix.of fun i j => M (σ i) j := by
  ext i j
  simp [permMat, Matrix.mul_apply]

lemma mul_permMat {R : Type*} [CommRing R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (τ : Fin n ≃ Fin n) :
    M * permMat (R := R) τ = Matrix.of fun i j => M i (τ.symm j) := by
  ext i j
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (τ.symm j)]
  · simp
  · intro k _ hk
    have hk' : τ k ≠ j := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
    simp [hk']
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma permMat_isUnitary {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    (σ : Fin m ≃ Fin m) : IsUnitaryMat (permMat (R := R) σ) := by
  constructor
  · rw [permMat_conjTranspose, permMat_mul]
    ext i j
    simp [permMat, Matrix.one_apply]
  · rw [permMat_conjTranspose, permMat_mul]
    ext i j
    simp [permMat, Matrix.one_apply]

lemma unitarilyEquiv_of_equiv {R : Type*} [CommRing R] [StarRing R]
    {A B : Mat R} (er : Fin A.rows ≃ Fin B.rows) (ec : Fin A.cols ≃ Fin B.cols)
    (h : ∀ i j, A.entries (er.symm i) (ec.symm j) = B.entries i j) :
    UnitarilyEquiv A B := by
  have hr : A.rows = B.rows := by simpa using Fintype.card_congr er
  have hc : A.cols = B.cols := by simpa using Fintype.card_congr ec
  cases A with
  | mk rA cA eA =>
    cases B with
    | mk rB cB eB =>
      dsimp only at hr hc er ec h
      subst hr; subst hc
      refine ⟨rfl, rfl, permMat er.symm, permMat ec,
        permMat_isUnitary er.symm, permMat_isUnitary ec, ?_⟩
      rw [reindex_finCongr_eq]
      ext i j
      rw [mul_permMat, permMat_mul]
      exact h i j

lemma reindex_mul_reindex {R : Type*} [CommRing R] {α β γ α' β' γ' : Type*}
    [Fintype β] [Fintype β'] (e1 : α ≃ α') (e2 : β ≃ β') (e3 : γ ≃ γ')
    (M : Matrix α β R) (N : Matrix β γ R) :
    Matrix.reindex e1 e2 M * Matrix.reindex e2 e3 N = Matrix.reindex e1 e3 (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e2.symm _ _ (fun k => by simp)

lemma reindex_conjTranspose {R : Type*} [Star R] {α β α' β' : Type*}
    (e1 : α ≃ α') (e2 : β ≃ β') (M : Matrix α β R) :
    (Matrix.reindex e1 e2 M).conjTranspose = Matrix.reindex e2 e1 M.conjTranspose := by
  ext i j; rfl

lemma isUnitaryMat_fromBlocks {R : Type*} [CommRing R] [StarRing R] {m n : ℕ}
    {U₁ : Matrix (Fin m) (Fin m) R} {U₂ : Matrix (Fin n) (Fin n) R}
    (h1 : IsUnitaryMat U₁) (h2 : IsUnitaryMat U₂) :
    IsUnitaryMat (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks U₁ 0 0 U₂)) := by
  constructor
  · rw [reindex_conjTranspose, reindex_mul_reindex, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply]
    simp [h1.1, h2.1, Matrix.fromBlocks_one]
  · rw [reindex_conjTranspose, reindex_mul_reindex, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply]
    simp [h1.2, h2.2, Matrix.fromBlocks_one]

lemma dsum_congr {R : Type*} [CommRing R] [StarRing R] {A₁ B₁ A₂ B₂ : Mat R}
    (h1 : UnitarilyEquiv A₁ B₁) (h2 : UnitarilyEquiv A₂ B₂) :
    UnitarilyEquiv (dsum A₁ A₂) (dsum B₁ B₂) := by
  rcases h1 with ⟨hr1, hc1, U1, V1, hU1, hV1, hEq1⟩
  rcases h2 with ⟨hr2, hc2, U2, V2, hU2, hV2, hEq2⟩
  cases A₁ with | mk rA1 cA1 eA1 =>
  cases B₁ with | mk rB1 cB1 eB1 =>
  cases A₂ with | mk rA2 cA2 eA2 =>
  cases B₂ with | mk rB2 cB2 eB2 =>
  dsimp only at hr1 hc1 hr2 hc2 hEq1 hEq2
  subst hr1; subst hc1; subst hr2; subst hc2
  rw [reindex_finCongr_eq] at hEq1 hEq2
  dsimp only [dsum]
  refine ⟨rfl, rfl,
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks U1 0 0 U2),
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks V1 0 0 V2),
    isUnitaryMat_fromBlocks hU1 hU2, isUnitaryMat_fromBlocks hV1 hV2, ?_⟩
  rw [reindex_finCongr_eq, reindex_mul_reindex, reindex_mul_reindex,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hEq1, hEq2]

lemma dsum_comm_equiv {R : Type*} [CommRing R] [StarRing R] (A B : Mat R) :
    UnitarilyEquiv (dsum A B) (dsum B A) := by
  cases A with | mk rA cA eA =>
  cases B with | mk rB cB eB =>
  dsimp only [dsum]
  let er : Fin (rA + rB) ≃ Fin (rB + rA) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  let ec : Fin (cA + cB) ≃ Fin (cB + cA) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  refine unitarilyEquiv_of_equiv er ec fun i j => ?_
  dsimp only [er, ec, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumComm_symm, Equiv.symm_apply_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp

lemma dsum_assoc_equiv {R : Type*} [CommRing R] [StarRing R] (A B C : Mat R) :
    UnitarilyEquiv (dsum (dsum A B) C) (dsum A (dsum B C)) := by
  cases A with | mk rA cA eA =>
  cases B with | mk rB cB eB =>
  cases C with | mk rC cC eC =>
  dsimp only [dsum]
  let er : Fin ((rA + rB) + rC) ≃ Fin (rA + (rB + rC)) :=
    finSumFinEquiv.symm.trans
      (((finSumFinEquiv.symm.sumCongr (Equiv.refl _)).trans
        (Equiv.sumAssoc _ _ _)).trans
        (((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv))
  let ec : Fin ((cA + cB) + cC) ≃ Fin (cA + (cB + cC)) :=
    finSumFinEquiv.symm.trans
      (((finSumFinEquiv.symm.sumCongr (Equiv.refl _)).trans
        (Equiv.sumAssoc _ _ _)).trans
        (((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv))
  refine unitarilyEquiv_of_equiv er ec fun i j => ?_
  dsimp only [er, ec, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumCongr_symm,
    Equiv.refl_symm, Equiv.symm_apply_apply]
  rcases finSumFinEquiv.symm i with i1 | i23
  · rcases finSumFinEquiv.symm j with j1 | j23
    · simp
    · rcases hj23 : finSumFinEquiv.symm j23 with j2 | j3 <;> simp [hj23]
  · rcases hi23 : finSumFinEquiv.symm i23 with i2 | i3
    · rcases finSumFinEquiv.symm j with j1 | j23
      · simp [hi23]
      · rcases hj23 : finSumFinEquiv.symm j23 with j2 | j3 <;> simp [hi23, hj23]
    · rcases finSumFinEquiv.symm j with j1 | j23
      · simp [hi23]
      · rcases hj23 : finSumFinEquiv.symm j23 with j2 | j3 <;> simp [hi23, hj23]

lemma dsum_zero_left_equiv {R : Type*} [CommRing R] [StarRing R] (A : Mat R) :
    UnitarilyEquiv (dsum (emptyMat R) A) A := by
  cases A with | mk rA cA eA =>
  dsimp only [dsum, emptyMat]
  let er : Fin (0 + rA) ≃ Fin rA :=
    finSumFinEquiv.symm.trans (Equiv.emptySum (Fin 0) (Fin rA))
  let ec : Fin (0 + cA) ≃ Fin cA :=
    finSumFinEquiv.symm.trans (Equiv.emptySum (Fin 0) (Fin cA))
  refine unitarilyEquiv_of_equiv er ec fun i j => ?_
  dsimp only [er, ec, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
    Equiv.emptySum_symm_apply, Matrix.fromBlocks_apply₂₂]

lemma dsum_zero_right_equiv {R : Type*} [CommRing R] [StarRing R] (A : Mat R) :
    UnitarilyEquiv (dsum A (emptyMat R)) A := by
  cases A with | mk rA cA eA =>
  dsimp only [dsum, emptyMat]
  let er : Fin (rA + 0) ≃ Fin rA :=
    finSumFinEquiv.symm.trans (Equiv.sumEmpty (Fin rA) (Fin 0))
  let ec : Fin (cA + 0) ≃ Fin cA :=
    finSumFinEquiv.symm.trans (Equiv.sumEmpty (Fin cA) (Fin 0))
  refine unitarilyEquiv_of_equiv er ec fun i j => ?_
  dsimp only [er, ec, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
    Equiv.sumEmpty_symm_apply, Matrix.fromBlocks_apply₁₁]

lemma scalarMat_zero_equiv {R : Type*} [CommRing R] [StarRing R] :
    UnitarilyEquiv (scalarMat (0 : R)) (dsum (rowPadMat R) (colPadMat R)) := by
  dsimp only [dsum, scalarMat, rowPadMat, colPadMat]
  let er : Fin 1 ≃ Fin (1 + 0) :=
    (Equiv.sumEmpty (Fin 1) (Fin 0)).symm.trans finSumFinEquiv
  let ec : Fin 1 ≃ Fin (0 + 1) :=
    (Equiv.emptySum (Fin 0) (Fin 1)).symm.trans finSumFinEquiv
  refine unitarilyEquiv_of_equiv er ec fun i j => ?_
  have hi : finSumFinEquiv.symm i = Sum.inl (0 : Fin 1) := by
    rcases finSumFinEquiv.symm i with a | b
    · exact congrArg Sum.inl (Subsingleton.elim a 0)
    · exact b.elim0
  have hj : finSumFinEquiv.symm j = Sum.inr (0 : Fin 1) := by
    rcases finSumFinEquiv.symm j with a | b
    · exact a.elim0
    · exact congrArg Sum.inr (Subsingleton.elim b 0)
  dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
  rw [hi, hj]
  simp

/-! ### Part 1: Clause (1) — Parent Note 1 -/

lemma clause1 (R : Type) [CommRing R] :
    (∀ A B : Mat R, dsum A B = dsum B A) ↔ Subsingleton R := by
  constructor
  · intro h
    let entry00 : Mat R → R := fun M =>
      if hM : 0 < M.rows ∧ 0 < M.cols then M.entries ⟨0, hM.1⟩ ⟨0, hM.2⟩ else 0
    have h10 : entry00 (dsum (scalarMat (1 : R)) (scalarMat (0 : R))) =
        entry00 (dsum (scalarMat (0 : R)) (scalarMat (1 : R))) :=
      congrArg entry00 (h (scalarMat 1) (scalarMat 0))
    have hfin : finSumFinEquiv.symm (⟨0, by decide⟩ : Fin (1 + 1)) = Sum.inl 0 := by decide
    have hL : entry00 (dsum (scalarMat (1 : R)) (scalarMat (0 : R))) = 1 := by
      dsimp only [entry00, dsum, scalarMat]
      rw [dif_pos (by decide)]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hfin,
        Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
    have hR : entry00 (dsum (scalarMat (0 : R)) (scalarMat (1 : R))) = 0 := by
      dsimp only [entry00, dsum, scalarMat]
      rw [dif_pos (by decide)]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hfin,
        Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
    rw [hL, hR] at h10
    exact subsingleton_of_zero_eq_one h10.symm
  · intro _ A B
    exact mat_eq_of_subsingleton (Nat.add_comm A.rows B.rows) (Nat.add_comm A.cols B.cols)

/-! ### Part 2: Clause (2) — AddCommMonoid structure on UnitaryMatMonoid R -/

lemma clause2 (R : Type*) [CommRing R] [StarRing R] :
    ∃ inst : AddCommMonoid (UnitaryMatMonoid R),
      (@Zero.zero _ inst.toZero = Quotient.mk (unitarySetoid R) (emptyMat R)) ∧
      (∀ A B : Mat R,
        @HAdd.hAdd _ _ _ (@instHAdd _ inst.toAdd)
          (Quotient.mk (unitarySetoid R) A) (Quotient.mk (unitarySetoid R) B) =
        Quotient.mk (unitarySetoid R) (dsum A B)) ∧
      (Quotient.mk (unitarySetoid R) (scalarMat (0 : R)) =
        @HAdd.hAdd _ _ _ (@instHAdd _ inst.toAdd)
          (Quotient.mk (unitarySetoid R) (rowPadMat R))
          (Quotient.mk (unitarySetoid R) (colPadMat R))) := by
  let zeroVal : UnitaryMatMonoid R := mkQ (emptyMat R)
  let addVal : UnitaryMatMonoid R → UnitaryMatMonoid R → UnitaryMatMonoid R :=
    Quotient.lift₂ (fun A B => mkQ (dsum A B))
      (fun _ _ _ _ h1 h2 => mkQ_sound (dsum_congr h1 h2))
  let inst : AddCommMonoid (UnitaryMatMonoid R) :=
    { zero := zeroVal
      add := addVal
      add_assoc := fun x y z =>
        Quotient.inductionOn₃ x y z fun A B C => mkQ_sound (dsum_assoc_equiv A B C)
      zero_add := fun x =>
        Quotient.inductionOn x fun A => mkQ_sound (dsum_zero_left_equiv A)
      add_zero := fun x =>
        Quotient.inductionOn x fun A => mkQ_sound (dsum_zero_right_equiv A)
      add_comm := fun x y =>
        Quotient.inductionOn₂ x y fun A B => mkQ_sound (dsum_comm_equiv A B)
      nsmul := fun n x => Nat.rec zeroVal (fun _ acc => addVal acc x) n
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl }
  refine ⟨inst, rfl, fun _ _ => rfl, ?_⟩
  exact mkQ_sound scalarMat_zero_equiv

/-! ### Part 3A: Clause (3) for zero rings -/

lemma clause3_subsingleton (R : Type*) [CommRing R] [StarRing R] [Subsingleton R]
    [inst : AddCommMonoid (UnitaryMatMonoid R)]
    (_h0 : @Zero.zero _ inst.toZero = Quotient.mk (unitarySetoid R) (emptyMat R))
    (hadd : ∀ A B : Mat R,
      @HAdd.hAdd _ _ _ (@instHAdd _ inst.toAdd)
        (Quotient.mk (unitarySetoid R) A) (Quotient.mk (unitarySetoid R) B) =
      Quotient.mk (unitarySetoid R) (dsum A B)) :
    Nonempty (UnitaryMatMonoid R ≃+ (Fin 2 →₀ ℕ)) := by
  let fMat : Mat R → (Fin 2 →₀ ℕ) :=
    fun A => A.rows • Finsupp.single (0 : Fin 2) (1 : ℕ) + A.cols • Finsupp.single 1 1
  let toF : UnitaryMatMonoid R → (Fin 2 →₀ ℕ) :=
    Quotient.lift fMat (fun _ _ (h : UnitarilyEquiv _ _) => by
      dsimp only [fMat]
      rw [unitarilyEquiv_rows h, unitarilyEquiv_cols h])
  let invF : (Fin 2 →₀ ℕ) → UnitaryMatMonoid R :=
    fun f => mkQ ⟨f 0, f 1, 0⟩
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun x => Quotient.inductionOn x fun A => by
      change mkQ ⟨fMat A 0, fMat A 1, 0⟩ = mkQ A
      have h0' : fMat A 0 = A.rows := by simp [fMat]
      have h1' : fMat A 1 = A.cols := by simp [fMat]
      have hEq : (⟨fMat A 0, fMat A 1, 0⟩ : Mat R) = A :=
        mat_eq_of_subsingleton h0' h1'
      rw [hEq]
    right_inv := fun f => by
      change fMat ⟨f 0, f 1, 0⟩ = f
      dsimp only [fMat]
      ext i
      fin_cases i <;> simp
    map_add' := fun x y => Quotient.inductionOn₂ x y fun A B => by
      change toF (mkQ A + mkQ B) = fMat A + fMat B
      rw [hadd A B]
      change fMat (dsum A B) = fMat A + fMat B
      dsimp only [fMat, dsum]
      ext i
      fin_cases i <;> simp
  }⟩

/-! ### Part 3B: Clause (3) for ℝ and ℂ via unified RCLike SVD and charpoly -/

section RCLikeSVD

variable {𝕜 : Type} [RCLike 𝕜]

lemma charpoly_fin0 {R : Type*} [CommRing R] (M : Matrix (Fin 0) (Fin 0) R) :
    M.charpoly = 1 := by
  rw [Matrix.charpoly, Matrix.det_isEmpty]

lemma charpoly_fin1 {R : Type*} [CommRing R] (M : Matrix (Fin 1) (Fin 1) R) :
    M.charpoly = Polynomial.X - Polynomial.C (M 0 0) := by
  have hM : M = Matrix.diagonal (fun _ : Fin 1 => M 0 0) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj; simp
  rw [hM, Matrix.charpoly_diagonal]
  simp

lemma filterMap_singleton {α β : Type*} (f : α → Option β) (a : α) :
    Multiset.filterMap f ({a} : Multiset α) =
      match f a with | none => 0 | some b => {b} := by
  cases h : f a with
  | none =>
    rw [show ({a} : Multiset α) = a ::ₘ 0 from rfl, Multiset.filterMap_cons_none a 0 h,
      Multiset.filterMap_zero]
  | some b =>
    rw [show ({a} : Multiset α) = a ::ₘ 0 from rfl, Multiset.filterMap_cons_some f a 0 h,
      Multiset.filterMap_zero]
    rfl

lemma charpoly_gram_eq_of_unitarilyEquiv {A B : Mat 𝕜} (h : UnitarilyEquiv A B) :
    (A.entries.conjTranspose * A.entries).charpoly =
      (B.entries.conjTranspose * B.entries).charpoly := by
  rcases h with ⟨hr, hc, U, V, hU, hV, hEq⟩
  cases A with | mk rA cA eA =>
  cases B with | mk rB cB eB =>
  dsimp only at hr hc hEq
  subst hr; subst hc
  rw [reindex_finCongr_eq] at hEq
  rw [← hEq]
  have h1 : (U * eA * V).conjTranspose * (U * eA * V) =
      V.conjTranspose * (eA.conjTranspose * eA * V) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.conjTranspose U, hU.1, Matrix.one_mul]
  rw [h1, Matrix.charpoly_mul_comm, Matrix.mul_assoc (eA.conjTranspose * eA), hV.2, Matrix.mul_one]

lemma charpoly_gram_dsum (A B : Mat 𝕜) :
    ((dsum A B).entries.conjTranspose * (dsum A B).entries).charpoly =
      (A.entries.conjTranspose * A.entries).charpoly *
        (B.entries.conjTranspose * B.entries).charpoly := by
  cases A with | mk rA cA eA =>
  cases B with | mk rB cB eB =>
  change ((Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks eA 0 0 eB)).conjTranspose *
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks eA 0 0 eB)).charpoly =
      (eA.conjTranspose * eA).charpoly * (eB.conjTranspose * eB).charpoly
  rw [reindex_conjTranspose, reindex_mul_reindex, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]

noncomputable def svMultiset (A : Mat 𝕜) : Multiset (Set.Ioi (0 : ℝ)) :=
  (A.entries.conjTranspose * A.entries).charpoly.roots.filterMap fun z =>
    if h : 0 < RCLike.re z then
      some ⟨Real.sqrt (RCLike.re z), Set.mem_Ioi.mpr (Real.sqrt_pos.mpr h)⟩
    else none

lemma svMultiset_congr {A B : Mat 𝕜} (h : UnitarilyEquiv A B) :
    svMultiset A = svMultiset B := by
  unfold svMultiset
  rw [charpoly_gram_eq_of_unitarilyEquiv h]

lemma svMultiset_dsum (A B : Mat 𝕜) :
    svMultiset (dsum A B) = svMultiset A + svMultiset B := by
  unfold svMultiset
  rw [charpoly_gram_dsum]
  have hne : (A.entries.conjTranspose * A.entries).charpoly *
      (B.entries.conjTranspose * B.entries).charpoly ≠ 0 :=
    mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero
  rw [Polynomial.roots_mul hne, Multiset.filterMap_add]

lemma attach_map_congr {α β : Type*} {s₁ s₂ : Multiset α} (h : s₁ = s₂)
    (f₁ : {x // x ∈ s₁} → β) (f₂ : {x // x ∈ s₂} → β)
    (hf : ∀ (x : α) (h1 : x ∈ s₁) (h2 : x ∈ s₂), f₁ ⟨x, h1⟩ = f₂ ⟨x, h2⟩) :
    s₁.attach.map f₁ = s₂.attach.map f₂ := by
  subst h
  exact Multiset.map_congr rfl fun ⟨x, hx⟩ _ => hf x hx hx

lemma multiset_filterMap_pos_sqrt {α : Type*} (f : α → ℝ) (s : Multiset α) :
    s.filterMap (fun j =>
      if h : 0 < f j then
        some (⟨Real.sqrt (f j), Set.mem_Ioi.mpr (Real.sqrt_pos.mpr h)⟩ : Set.Ioi (0 : ℝ))
      else none) =
    (s.filter fun j => 0 < f j).attach.map fun j =>
      (⟨Real.sqrt (f j.1),
        Set.mem_Ioi.mpr (Real.sqrt_pos.mpr (by
          have hj := j.2
          exact (Multiset.mem_filter.mp hj).2))⟩ : Set.Ioi (0 : ℝ)) := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a t ih
    by_cases ha : 0 < f a
    · rw [Multiset.filterMap_cons_some _ a t (dif_pos ha), ih]
      symm
      rw [attach_map_congr (Multiset.filter_cons_of_pos t ha) _
        (fun j : {x // x ∈ a ::ₘ Multiset.filter (fun j => 0 < f j) t} =>
          (⟨Real.sqrt (f j.1),
            Set.mem_Ioi.mpr (Real.sqrt_pos.mpr (by
              have hj := j.2
              rcases Multiset.mem_cons.mp hj with heq | hmem
              · rw [heq]; exact ha
              · exact (Multiset.mem_filter.mp hmem).2))⟩ : Set.Ioi (0 : ℝ)))
        (fun _ _ _ => rfl)]
      rw [Multiset.attach_cons, Multiset.map_cons, Multiset.map_map]
      rfl
    · rw [Multiset.filterMap_cons_none a t (dif_neg ha), ih]
      exact attach_map_congr (Multiset.filter_cons_of_neg t ha).symm _ _ (fun _ _ _ => rfl)

lemma svMultiset_eq_eigenvalues (A : Mat 𝕜) :
    let hH := Matrix.isHermitian_conjTranspose_mul_self A.entries
    let S : Finset (Fin A.cols) := Finset.univ.filter fun j => 0 < hH.eigenvalues j
    svMultiset A =
      S.attach.val.map fun j =>
        (⟨Real.sqrt (hH.eigenvalues j.1),
          Set.mem_Ioi.mpr (Real.sqrt_pos.mpr (by
            have hj := j.2
            exact (Finset.mem_filter.mp hj).2))⟩ : Set.Ioi (0 : ℝ)) := by
  intro hH S
  unfold svMultiset
  rw [hH.roots_charpoly_eq_eigenvalues, Multiset.filterMap_map]
  have hsimp :
      ((fun z : 𝕜 =>
        if h : 0 < RCLike.re z then
          some (⟨Real.sqrt (RCLike.re z), Set.mem_Ioi.mpr (Real.sqrt_pos.mpr h)⟩ : Set.Ioi (0 : ℝ))
        else none) ∘ (RCLike.ofReal ∘ hH.eigenvalues)) =
      (fun j : Fin A.cols =>
        if h : 0 < hH.eigenvalues j then
          some (⟨Real.sqrt (hH.eigenvalues j), Set.mem_Ioi.mpr (Real.sqrt_pos.mpr h)⟩ : Set.Ioi (0 : ℝ))
        else none) := by
    funext j
    simp [Function.comp_apply, RCLike.ofReal_re]
  rw [hsimp, multiset_filterMap_pos_sqrt]
  rfl

lemma svMultiset_card_eq_filter (A : Mat 𝕜) :
    (svMultiset A).card =
      (Finset.univ.filter fun j : Fin A.cols =>
        0 < (Matrix.isHermitian_conjTranspose_mul_self A.entries).eigenvalues j).card := by
  rw [svMultiset_eq_eigenvalues A, Multiset.card_map]
  exact Finset.card_attach

lemma svMultiset_card_le_cols (A : Mat 𝕜) : (svMultiset A).card ≤ A.cols := by
  rw [svMultiset_card_eq_filter A]
  have hle := Finset.card_filter_le (Finset.univ : Finset (Fin A.cols))
    (fun j => 0 < (Matrix.isHermitian_conjTranspose_mul_self A.entries).eigenvalues j)
  simpa using hle

/-- Diagonal matrix `r x r` with entries `d : Fin r -> R`. -/
def diagMat {R : Type*} [Zero R] {r : ℕ} (d : Fin r → R) : Mat R :=
  ⟨r, r, Matrix.diagonal d⟩

/-- Block-diagonal matrix `(r + p) x (r + q)` with `d` on the first `r` diagonal entries. -/
def diagPadMat {R : Type*} [Zero R] {r : ℕ} (d : Fin r → R) (p q : ℕ) : Mat R :=
  dsum (dsum (diagMat d) ⟨p, 0, Matrix.of fun _ j => j.elim0⟩)
    ⟨0, q, Matrix.of fun i => i.elim0⟩

lemma rowPad_pow_equiv {R : Type*} [CommRing R] [StarRing R]
    [inst : AddCommMonoid (UnitaryMatMonoid R)]
    (h0 : @Zero.zero _ inst.toZero = mkQ (emptyMat R))
    (hadd : ∀ A B : Mat R, mkQ A + mkQ B = mkQ (dsum A B)) :
    ∀ p : ℕ, mkQ ⟨p, 0, Matrix.of fun _ j => j.elim0⟩ = p • mkQ (rowPadMat R)
  | 0 => by
    have h0' : (0 : UnitaryMatMonoid R) = mkQ (emptyMat R) := h0
    rw [zero_smul, h0']
    exact mkQ_sound (unitarilyEquiv_of_equiv (Equiv.refl _) (Equiv.refl _) fun _ j => j.elim0)
  | p + 1 => by
    rw [add_smul, one_smul, ← rowPad_pow_equiv h0 hadd p, hadd]
    refine mkQ_sound ?_
    dsimp only [dsum, rowPadMat]
    refine unitarilyEquiv_of_equiv (Equiv.refl _) (finCongr (by decide : 0 = 0 + 0)) fun _ j => ?_
    exact (finSumFinEquiv.symm j).elim Fin.elim0 Fin.elim0

lemma colPad_pow_equiv {R : Type*} [CommRing R] [StarRing R]
    [inst : AddCommMonoid (UnitaryMatMonoid R)]
    (h0 : @Zero.zero _ inst.toZero = mkQ (emptyMat R))
    (hadd : ∀ A B : Mat R, mkQ A + mkQ B = mkQ (dsum A B)) :
    ∀ q : ℕ, mkQ ⟨0, q, Matrix.of fun i => i.elim0⟩ = q • mkQ (colPadMat R)
  | 0 => by
    have h0' : (0 : UnitaryMatMonoid R) = mkQ (emptyMat R) := h0
    rw [zero_smul, h0']
    exact mkQ_sound (unitarilyEquiv_of_equiv (Equiv.refl _) (Equiv.refl _) fun i => i.elim0)
  | q + 1 => by
    rw [add_smul, one_smul, ← colPad_pow_equiv h0 hadd q, hadd]
    refine mkQ_sound ?_
    dsimp only [dsum, colPadMat]
    refine unitarilyEquiv_of_equiv (finCongr (by decide : 0 = 0 + 0)) (Equiv.refl _) fun i _ => ?_
    exact (finSumFinEquiv.symm i).elim Fin.elim0 Fin.elim0

lemma diagMat_sum_equiv {R : Type*} [CommRing R] [StarRing R]
    [inst : AddCommMonoid (UnitaryMatMonoid R)]
    (h0 : @Zero.zero _ inst.toZero = mkQ (emptyMat R))
    (hadd : ∀ A B : Mat R, mkQ A + mkQ B = mkQ (dsum A B)) :
    ∀ {r : ℕ} (d : Fin r → R),
      mkQ (diagMat d) = ∑ k : Fin r, mkQ (scalarMat (d k))
  | 0, d => by
    have h0' : (0 : UnitaryMatMonoid R) = mkQ (emptyMat R) := h0
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [h0']
    exact mkQ_sound (unitarilyEquiv_of_equiv (Equiv.refl _) (Equiv.refl _) fun i => i.elim0)
  | r + 1, d => by
    rw [Fin.sum_univ_castSucc, ← diagMat_sum_equiv h0 hadd (fun k : Fin r => d k.castSucc), hadd]
    refine mkQ_sound ?_
    dsimp only [diagMat, dsum, scalarMat]
    refine unitarilyEquiv_of_equiv (Equiv.refl _) (Equiv.refl _) fun i j => ?_
    dsimp only at i j ⊢
    change Matrix.diagonal d i j =
      Matrix.fromBlocks (Matrix.diagonal fun k => d k.castSucc) 0 0
        (Matrix.of fun _ _ => d (Fin.last r))
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    rcases hi : finSumFinEquiv.symm i with a | b <;> rcases hj : finSumFinEquiv.symm j with c | e
    · have hi' : i = a.castAdd 1 := ((Equiv.symm_apply_eq _).mp hi)
      have hj' : j = c.castAdd 1 := ((Equiv.symm_apply_eq _).mp hj)
      subst hi'; subst hj'
      have ha : a.castAdd 1 = a.castSucc := rfl
      have hc : c.castAdd 1 = c.castSucc := rfl
      rw [ha, hc]
      simp [Matrix.diagonal_apply]
    · have hi' : i = a.castAdd 1 := ((Equiv.symm_apply_eq _).mp hi)
      have hj' : j = Fin.natAdd r e := ((Equiv.symm_apply_eq _).mp hj)
      have hne : i ≠ j := by
        rw [hi', hj']
        intro hEq
        have := congrArg Fin.val hEq
        simp at this
        omega
      simp [hne]
    · have hi' : i = Fin.natAdd r b := ((Equiv.symm_apply_eq _).mp hi)
      have hj' : j = c.castAdd 1 := ((Equiv.symm_apply_eq _).mp hj)
      have hne : i ≠ j := by
        rw [hi', hj']
        intro hEq
        have := congrArg Fin.val hEq
        simp at this
        omega
      simp [hne]
    · have hi' : i = Fin.natAdd r b := ((Equiv.symm_apply_eq _).mp hi)
      have hj' : j = Fin.natAdd r e := ((Equiv.symm_apply_eq _).mp hj)
      have hb : b = 0 := Subsingleton.elim _ _
      have he : e = 0 := Subsingleton.elim _ _
      subst hb; subst he
      have hi'' : i = Fin.last r := by
        ext; rw [hi']; simp
      have hj'' : j = Fin.last r := by
        ext; rw [hj']; simp
      subst hi''; subst hj''
      simp

/-- Core SVD theorem: every matrix `A` over `𝕜` (with `[RCLike 𝕜]`) satisfies
    `S.card ≤ A.rows` and is unitarily equivalent to `diagPadMat` of its
    positive singular values padded with `A.rows - r` zero rows and `A.cols - r` zero cols. -/
lemma svd_decomposition (A : Mat 𝕜) :
    let hH := Matrix.isHermitian_conjTranspose_mul_self A.entries
    let S : Finset (Fin A.cols) := Finset.univ.filter fun j => 0 < hH.eigenvalues j
    S.card ≤ A.rows ∧
      ∃ (eS : Fin S.card ≃ S),
        UnitarilyEquiv A
          (diagPadMat (fun k => RCLike.ofReal (Real.sqrt (hH.eigenvalues (eS k).1)))
            (A.rows - S.card) (A.cols - S.card)) := by
  cases A with | mk m n e =>
  dsimp only
  set hH := Matrix.isHermitian_conjTranspose_mul_self e
  set S : Finset (Fin n) := Finset.univ.filter fun j => 0 < hH.eigenvalues j
  have hnonneg : ∀ j : Fin n, 0 ≤ hH.eigenvalues j :=
    Matrix.eigenvalues_conjTranspose_mul_self_nonneg e
  let V : Matrix (Fin n) (Fin n) 𝕜 := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜)
  have hV_unit : IsUnitaryMat V := by
    have hmem := hH.eigenvectorUnitary.2
    exact ⟨hmem.1, hmem.2⟩
  let B : Matrix (Fin m) (Fin n) 𝕜 := e * V
  have hBB : B.conjTranspose * B = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    have hspec := hH.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [B, V, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using hspec
  let w : Fin n → EuclideanSpace 𝕜 (Fin m) := fun j => WithLp.toLp 2 (fun i => B i j)
  have hinner_w : ∀ j k : Fin n,
      inner 𝕜 (w j) (w k) = if j = k then RCLike.ofReal (hH.eigenvalues j) else 0 := by
    intro j k
    rw [EuclideanSpace.inner_toLp_toLp]
    have h1 : dotProduct (fun i => B i k) (star fun i => B i j) = (B.conjTranspose * B) j k := by
      simp only [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, hBB, Matrix.diagonal_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  have hw_zero : ∀ j : Fin n, j ∉ S → w j = 0 := by
    intro j hj
    have hle : hH.eigenvalues j ≤ 0 := by
      by_contra hlt
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hlt⟩)
    have heq0 : hH.eigenvalues j = 0 := le_antisymm hle (hnonneg j)
    have hnorm : inner 𝕜 (w j) (w j) = 0 := by
      rw [hinner_w j j, if_pos rfl, heq0]
      simp
    exact inner_self_eq_zero.mp hnorm
  let u : S → EuclideanSpace 𝕜 (Fin m) :=
    fun j => RCLike.ofReal (K := 𝕜) ((Real.sqrt (hH.eigenvalues j.1))⁻¹) • w j.1
  have hu_ortho : Orthonormal 𝕜 u := by
    rw [orthonormal_iff_ite]
    intro j k
    have hj_pos : 0 < hH.eigenvalues j.1 := (Finset.mem_filter.mp j.2).2
    have hsq_pos : 0 < Real.sqrt (hH.eigenvalues j.1) := Real.sqrt_pos.mpr hj_pos
    simp only [u, inner_smul_left, inner_smul_right, hinner_w, RCLike.conj_ofReal]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl, if_pos rfl]
      rw [← mul_assoc, ← map_mul, ← map_mul]
      have hval : (Real.sqrt (hH.eigenvalues j.1))⁻¹ * (Real.sqrt (hH.eigenvalues j.1))⁻¹ *
          hH.eigenvalues j.1 = 1 := by
        have hne : Real.sqrt (hH.eigenvalues j.1) ≠ 0 := hsq_pos.ne'
        have hsq : Real.sqrt (hH.eigenvalues j.1) * Real.sqrt (hH.eigenvalues j.1) =
            hH.eigenvalues j.1 := Real.mul_self_sqrt hj_pos.le
        field_simp [hne]
        linarith
      rw [hval, map_one]
    · have hval : j.1 ≠ k.1 := fun h => hjk (Subtype.ext h)
      rw [if_neg hval, if_neg hjk, mul_zero, mul_zero]
  have hcard_le : S.card ≤ m := by
    have hli := hu_ortho.linearIndependent
    have hle := hli.fintype_card_le_finrank
    simpa [finrank_euclideanSpace_fin, Fintype.card_coe] using hle
  refine ⟨hcard_le, ?_⟩
  let r := S.card
  let eS : Fin r ≃ S := (Fintype.equivOfCardEq (by simp [r])).symm
  refine ⟨eS, ?_⟩
  let sSet : Set (Fin m) := {i : Fin m | i.val < r}
  let vExt : Fin m → EuclideanSpace 𝕜 (Fin m) := fun i =>
    if h : i.val < r then u (eS ⟨i.val, h⟩) else 0
  have hvExt_ortho : Orthonormal 𝕜 (sSet.domRestrict vExt) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.1.val < r := a.2
    have hb : b.1.val < r := b.2
    simp only [Set.domRestrict_apply, vExt, dif_pos ha, dif_pos hb]
    rw [orthonormal_iff_ite.mp hu_ortho (eS ⟨a.1.val, ha⟩) (eS ⟨b.1.val, hb⟩)]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : eS ⟨a.1.val, ha⟩ ≠ eS ⟨b.1.val, hb⟩ := by
        intro hEq
        have hfin := eS.injective hEq
        have hval : a.1.val = b.1.val := congrArg (Fin.val (n := r)) hfin
        exact hab (Subtype.ext (Fin.ext hval))
      rw [if_neg hne, if_neg hab]
  have hfinrank : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)) = Fintype.card (Fin m) := by
    simp
  obtain ⟨b, hb⟩ := hvExt_ortho.exists_orthonormalBasis_extension_of_card_eq hfinrank
  have hb_cast : ∀ k : Fin r, b (Fin.castLE hcard_le k) = u (eS k) := by
    intro k
    have hk : Fin.castLE hcard_le k ∈ sSet := k.isLt
    have := hb (Fin.castLE hcard_le k) hk
    simpa [vExt, dif_pos k.isLt] using this
  let U0 : Matrix (Fin m) (Fin m) 𝕜 := (EuclideanSpace.basisFun (Fin m) 𝕜).toBasis.toMatrix b.toBasis
  have hU0_unit : IsUnitaryMat U0 :=
    ⟨(EuclideanSpace.basisFun (Fin m) 𝕜).toMatrix_orthonormalBasis_conjTranspose_mul_self b,
     (EuclideanSpace.basisFun (Fin m) 𝕜).toMatrix_orthonormalBasis_self_mul_conjTranspose b⟩
  let U : Matrix (Fin m) (Fin m) 𝕜 := U0.conjTranspose
  have hU_unit : IsUnitaryMat U :=
    ⟨by simpa [U, Matrix.conjTranspose_conjTranspose] using hU0_unit.2,
     by simpa [U, Matrix.conjTranspose_conjTranspose] using hU0_unit.1⟩
  have hU0_apply : ∀ a i : Fin m, U0 a i = b i a := by
    intro a i
    simp [U0, Module.Basis.toMatrix_apply]
  let C : Matrix (Fin m) (Fin n) 𝕜 := U * e * V
  have hC_apply : ∀ i : Fin m, ∀ j : Fin n, C i j = inner 𝕜 (b i) (w j) := by
    intro i j
    have hmul : C = U * B := by simp only [C, B, Matrix.mul_assoc]
    rw [hmul, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [U, Matrix.conjTranspose_apply, hU0_apply, dotProduct, Pi.star_apply, w]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hAC : UnitarilyEquiv ⟨m, n, e⟩ ⟨m, n, C⟩ :=
    ⟨rfl, rfl, U, V, hU_unit, hV_unit, by rw [reindex_finCongr_eq]⟩
  have hC_diag : UnitarilyEquiv ⟨m, n, C⟩
      (diagPadMat (fun k => RCLike.ofReal (Real.sqrt (hH.eigenvalues (eS k).1)))
        (m - r) (n - r)) := by
    have hrn_le : r ≤ n := by
      simpa [r] using Finset.card_filter_le (Finset.univ : Finset (Fin n))
        (fun j => 0 < hH.eigenvalues j)
    have hrm : m = (r + (m - r)) + 0 := by omega
    have hrn : n = (r + 0) + (n - r) := by omega
    let eSc : Fin (n - r) ≃ (Sᶜ : Finset (Fin n)) :=
      (Fintype.equivOfCardEq (by simp [r])).symm
    let er : Fin m ≃ Fin ((r + (m - r)) + 0) := finCongr hrm
    let eSplit : Fin r ⊕ Fin (n - r) ≃ Fin n :=
      { toFun := fun x => match x with
          | Sum.inl k => (eS k).1
          | Sum.inr l => (eSc l).1
        invFun := fun j =>
          if hj : j ∈ S then Sum.inl (eS.symm ⟨j, hj⟩)
          else Sum.inr (eSc.symm ⟨j, Finset.mem_compl.mpr hj⟩)
        left_inv := fun x => by
          cases x with
          | inl k =>
            have hk : (eS k).1 ∈ S := (eS k).2
            simp [hk]
          | inr l =>
            have hl : (eSc l).1 ∉ S := Finset.mem_compl.mp (eSc l).2
            simp [hl]
        right_inv := fun j => by
          by_cases hj : j ∈ S <;> simp [hj] }
    let ec : Fin n ≃ Fin ((r + 0) + (n - r)) :=
      eSplit.symm.trans
        ((((Equiv.sumEmpty (Fin r) (Fin 0)).symm.trans finSumFinEquiv).sumCongr
          (Equiv.refl (Fin (n - r)))).trans finSumFinEquiv)
    dsimp only [diagPadMat, diagMat, dsum]
    refine unitarilyEquiv_of_equiv er ec fun i j => ?_
    dsimp only at i j ⊢
    change C (er.symm i) (ec.symm j) =
      Matrix.fromBlocks
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks
            (Matrix.diagonal fun k => RCLike.ofReal (K := 𝕜) (Real.sqrt (hH.eigenvalues (eS k).1)))
            0 0 (Matrix.of fun _ j => j.elim0)))
        0 0 (Matrix.of fun i => i.elim0)
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    rcases hi0 : finSumFinEquiv.symm i with i1 | i2
    · rcases hj0 : finSumFinEquiv.symm j with j1 | jCol
      · change C (er.symm i) (ec.symm j) =
          Matrix.fromBlocks
            (Matrix.diagonal fun k => RCLike.ofReal (K := 𝕜) (Real.sqrt (hH.eigenvalues (eS k).1)))
            0 0 (Matrix.of fun _ j => j.elim0)
            (finSumFinEquiv.symm i1) (finSumFinEquiv.symm j1)
        rcases hi1 : finSumFinEquiv.symm i1 with k | iRow
        · rcases hj1 : finSumFinEquiv.symm j1 with l | jZero
          · have hir : er.symm i = Fin.castLE hcard_le k := by
              have hi_eq : i = finSumFinEquiv (Sum.inl i1) :=
                (Equiv.symm_apply_eq _).mp hi0
              have hi1_eq : i1 = finSumFinEquiv (Sum.inl k) :=
                (Equiv.symm_apply_eq _).mp hi1
              ext
              simp [er, hi_eq, hi1_eq]
            have hjc : ec.symm j = (eS l).1 := by
              have hj_eq : j = finSumFinEquiv (Sum.inl j1) :=
                (Equiv.symm_apply_eq _).mp hj0
              have hj1_eq : j1 = finSumFinEquiv (Sum.inl l) :=
                (Equiv.symm_apply_eq _).mp hj1
              simp [ec, hj_eq, hj1_eq, eSplit]
            rw [hC_apply, hir, hjc, hb_cast k]
            have hw_eq : w (eS l).1 =
                RCLike.ofReal (K := 𝕜) (Real.sqrt (hH.eigenvalues (eS l).1)) • u (eS l) := by
              have hl_pos : 0 < hH.eigenvalues (eS l).1 := (Finset.mem_filter.mp (eS l).2).2
              have hne : Real.sqrt (hH.eigenvalues (eS l).1) ≠ 0 := (Real.sqrt_pos.mpr hl_pos).ne'
              simp only [u, smul_smul, ← map_mul, mul_inv_cancel₀ hne, map_one, one_smul]
            rw [hw_eq, inner_smul_right, orthonormal_iff_ite.mp hu_ortho (eS k) (eS l)]
            simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, eS.injective.eq_iff]
            by_cases hkl : k = l <;> simp [hkl]
          · exact jZero.elim0
        · rcases hj1 : finSumFinEquiv.symm j1 with l | jZero
          · have hir : er.symm i ≠ Fin.castLE hcard_le l := by
              have hi_eq : i = finSumFinEquiv (Sum.inl i1) :=
                (Equiv.symm_apply_eq _).mp hi0
              have hi1_eq : i1 = finSumFinEquiv (Sum.inr iRow) :=
                (Equiv.symm_apply_eq _).mp hi1
              intro hEq
              have hv := congrArg Fin.val hEq
              simp [er, hi_eq, hi1_eq] at hv
              omega
            have hjc : ec.symm j = (eS l).1 := by
              have hj_eq : j = finSumFinEquiv (Sum.inl j1) :=
                (Equiv.symm_apply_eq _).mp hj0
              have hj1_eq : j1 = finSumFinEquiv (Sum.inl l) :=
                (Equiv.symm_apply_eq _).mp hj1
              simp [ec, hj_eq, hj1_eq, eSplit]
            rw [hC_apply, hjc]
            have hw_eq : w (eS l).1 =
                RCLike.ofReal (K := 𝕜) (Real.sqrt (hH.eigenvalues (eS l).1)) •
                  b (Fin.castLE hcard_le l) := by
              rw [hb_cast l]
              have hl_pos : 0 < hH.eigenvalues (eS l).1 := (Finset.mem_filter.mp (eS l).2).2
              have hne : Real.sqrt (hH.eigenvalues (eS l).1) ≠ 0 := (Real.sqrt_pos.mpr hl_pos).ne'
              simp only [u, smul_smul, ← map_mul, mul_inv_cancel₀ hne, map_one, one_smul]
            rw [hw_eq, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, if_neg hir, mul_zero]
            simp
          · exact jZero.elim0
      · have hjc : ec.symm j = (eSc jCol).1 := by
          have hj_eq : j = finSumFinEquiv (Sum.inr jCol) :=
            (Equiv.symm_apply_eq _).mp hj0
          simp [ec, hj_eq, eSplit]
        rw [hC_apply, hjc, hw_zero _ (Finset.mem_compl.mp (eSc jCol).2), inner_zero_right]
        simp
    · exact i2.elim0
  exact (unitarySetoid 𝕜).iseqv.trans hAC hC_diag

lemma svMultiset_card_le_rows (A : Mat 𝕜) : (svMultiset A).card ≤ A.rows := by
  rw [svMultiset_card_eq_filter A]
  exact (svd_decomposition A).1

noncomputable def svFinsupp (A : Mat 𝕜) : (Set.Ioi (0 : ℝ) ⊕ Fin 2) →₀ ℕ :=
  (svMultiset A).toFinsupp.mapDomain Sum.inl
    + (A.rows - (svMultiset A).card) • Finsupp.single (Sum.inr 0) 1
    + (A.cols - (svMultiset A).card) • Finsupp.single (Sum.inr 1) 1

lemma svFinsupp_congr {A B : Mat 𝕜} (h : UnitarilyEquiv A B) :
    svFinsupp A = svFinsupp B := by
  unfold svFinsupp
  rw [svMultiset_congr h, unitarilyEquiv_rows h, unitarilyEquiv_cols h]

lemma svFinsupp_dsum (A B : Mat 𝕜) :
    svFinsupp (dsum A B) = svFinsupp A + svFinsupp B := by
  unfold svFinsupp
  rw [svMultiset_dsum, Multiset.toFinsupp_add, Finsupp.mapDomain_add, Multiset.card_add]
  have hAr := svMultiset_card_le_rows A
  have hBr := svMultiset_card_le_rows B
  have hAc := svMultiset_card_le_cols A
  have hBc := svMultiset_card_le_cols B
  have hr : (dsum A B).rows - ((svMultiset A).card + (svMultiset B).card) =
      (A.rows - (svMultiset A).card) + (B.rows - (svMultiset B).card) := by
    dsimp only [dsum]; omega
  have hc : (dsum A B).cols - ((svMultiset A).card + (svMultiset B).card) =
      (A.cols - (svMultiset A).card) + (B.cols - (svMultiset B).card) := by
    dsimp only [dsum]; omega
  rw [hr, hc, add_smul, add_smul]
  abel

lemma svFinsupp_empty : svFinsupp (emptyMat 𝕜) = 0 := by
  have hms : svMultiset (emptyMat 𝕜) = 0 := by
    unfold svMultiset
    have hcp : ((emptyMat 𝕜).entries.conjTranspose * (emptyMat 𝕜).entries).charpoly = 1 :=
      charpoly_fin0 _
    rw [hcp, Polynomial.roots_one]
    rfl
  unfold svFinsupp
  rw [hms]
  simp [emptyMat]

lemma svFinsupp_rowPad :
    svFinsupp (rowPadMat 𝕜) = Finsupp.single (Sum.inr 0) 1 := by
  have hms : svMultiset (rowPadMat 𝕜) = 0 := by
    unfold svMultiset
    have hcp : ((rowPadMat 𝕜).entries.conjTranspose * (rowPadMat 𝕜).entries).charpoly = 1 :=
      charpoly_fin0 _
    rw [hcp, Polynomial.roots_one]
    rfl
  unfold svFinsupp
  rw [hms]
  simp [rowPadMat]

lemma svFinsupp_colPad :
    svFinsupp (colPadMat 𝕜) = Finsupp.single (Sum.inr 1) 1 := by
  have hms : svMultiset (colPadMat 𝕜) = 0 := by
    unfold svMultiset
    let M : Matrix (Fin 1) (Fin 1) 𝕜 :=
      (colPadMat 𝕜).entries.conjTranspose * (colPadMat 𝕜).entries
    have hcp : M.charpoly = Polynomial.X := by
      rw [charpoly_fin1 M]
      have h00 : M 0 0 = 0 := by
        change ∑ k : Fin 0, star (k.elim0 : 𝕜) * (k.elim0 : 𝕜) = 0
        simp
      rw [h00, map_zero, sub_zero]
    change M.charpoly.roots.filterMap _ = 0
    rw [hcp, Polynomial.roots_X, filterMap_singleton]
    simp
  unfold svFinsupp
  rw [hms]
  simp [colPadMat]

lemma svFinsupp_scalarPos (s : Set.Ioi (0 : ℝ)) :
    svFinsupp (scalarMat (RCLike.ofReal (K := 𝕜) s.1)) = Finsupp.single (Sum.inl s) 1 := by
  have hs : 0 < s.1 := s.2
  have hsq_pos : 0 < s.1 * s.1 := mul_pos hs hs
  have hms : svMultiset (scalarMat (RCLike.ofReal (K := 𝕜) s.1)) = {s} := by
    unfold svMultiset
    let M : Matrix (Fin 1) (Fin 1) 𝕜 :=
      (scalarMat (RCLike.ofReal (K := 𝕜) s.1)).entries.conjTranspose *
        (scalarMat (RCLike.ofReal (K := 𝕜) s.1)).entries
    have hcp : M.charpoly =
        Polynomial.X - Polynomial.C (RCLike.ofReal (K := 𝕜) (s.1 * s.1)) := by
      rw [charpoly_fin1 M]
      have h00 : M 0 0 = RCLike.ofReal (K := 𝕜) (s.1 * s.1) := by
        change ∑ _k : Fin 1,
            star (RCLike.ofReal (K := 𝕜) s.1) * RCLike.ofReal (K := 𝕜) s.1 =
          RCLike.ofReal (K := 𝕜) (s.1 * s.1)
        simp [RCLike.star_def, RCLike.conj_ofReal]
      rw [h00]
    change M.charpoly.roots.filterMap _ = {s}
    rw [hcp, Polynomial.roots_X_sub_C, filterMap_singleton]
    simp only [RCLike.ofReal_re, dif_pos hsq_pos]
    congr 1
    exact Subtype.ext (Real.sqrt_mul_self hs.le)
  unfold svFinsupp
  rw [hms]
  simp [scalarMat, Multiset.toFinsupp_singleton]

lemma clause3_rclike
    [inst : AddCommMonoid (UnitaryMatMonoid 𝕜)]
    (h0 : @Zero.zero _ inst.toZero = mkQ (emptyMat 𝕜))
    (hadd : ∀ A B : Mat 𝕜, mkQ A + mkQ B = mkQ (dsum A B)) :
    Nonempty (UnitaryMatMonoid 𝕜 ≃+ ((Set.Ioi (0 : ℝ) ⊕ Fin 2) →₀ ℕ)) := by
  let Φfun : UnitaryMatMonoid 𝕜 → ((Set.Ioi (0 : ℝ) ⊕ Fin 2) →₀ ℕ) :=
    Quotient.lift svFinsupp (fun _ _ (h : UnitarilyEquiv _ _) => svFinsupp_congr h)
  let Φ : UnitaryMatMonoid 𝕜 →+ ((Set.Ioi (0 : ℝ) ⊕ Fin 2) →₀ ℕ) :=
    { toFun := Φfun
      map_zero' := by
        have h0' : (0 : UnitaryMatMonoid 𝕜) = mkQ (emptyMat 𝕜) := h0
        rw [h0']
        exact svFinsupp_empty
      map_add' := fun x y => Quotient.inductionOn₂ x y fun A B => by
        change Φfun (mkQ A + mkQ B) = Φfun (mkQ A) + Φfun (mkQ B)
        rw [hadd A B]
        exact svFinsupp_dsum A B }
  let gen : (Set.Ioi (0 : ℝ) ⊕ Fin 2) → UnitaryMatMonoid 𝕜 := fun x =>
    match x with
    | Sum.inl s => mkQ (scalarMat (RCLike.ofReal s.1))
    | Sum.inr 0 => mkQ (rowPadMat 𝕜)
    | Sum.inr 1 => mkQ (colPadMat 𝕜)
  let Ψ : ((Set.Ioi (0 : ℝ) ⊕ Fin 2) →₀ ℕ) →+ UnitaryMatMonoid 𝕜 :=
    Finsupp.liftAddHom fun x =>
      { toFun := fun n => n • gen x
        map_zero' := zero_smul ℕ (gen x)
        map_add' := fun a b => add_smul a b (gen x) }
  have hΨ_single : ∀ x n, Ψ (Finsupp.single x n) = n • gen x := by
    intro x n
    simp [Ψ]
  have hΦΨ : ∀ f, Φ (Ψ f) = f := by
    have hcomp : Φ.comp Ψ = AddMonoidHom.id _ := by
      apply Finsupp.addHom_ext'
      intro x
      apply AddMonoidHom.ext_nat
      change Φ (Ψ (Finsupp.single x 1)) = Finsupp.single x 1
      rw [hΨ_single, one_smul]
      rcases x with s | i
      · exact svFinsupp_scalarPos s
      · fin_cases i
        · exact svFinsupp_rowPad
        · exact svFinsupp_colPad
    intro f
    exact DFunLike.congr_fun hcomp f
  have hΨΦ : ∀ x, Ψ (Φ x) = x := by
    intro x
    refine Quotient.inductionOn x fun A => ?_
    set hH := Matrix.isHermitian_conjTranspose_mul_self A.entries
    set S : Finset (Fin A.cols) := Finset.univ.filter fun j => 0 < hH.eigenvalues j
    obtain ⟨_, eS, hSVD⟩ := svd_decomposition A
    have hA_eq : mkQ A =
        (∑ k : Fin S.card,
          mkQ (scalarMat (RCLike.ofReal (Real.sqrt (hH.eigenvalues (eS k).1))))) +
        (A.rows - S.card) • mkQ (rowPadMat 𝕜) +
        (A.cols - S.card) • mkQ (colPadMat 𝕜) := by
      rw [mkQ_sound hSVD]
      dsimp only [diagPadMat]
      rw [← hadd, ← hadd, diagMat_sum_equiv h0 hadd, rowPad_pow_equiv h0 hadd,
        colPad_pow_equiv h0 hadd]
    change Ψ (svFinsupp A) = mkQ A
    rw [hA_eq]
    unfold svFinsupp
    rw [map_add, map_add, map_nsmul, map_nsmul, hΨ_single, hΨ_single, one_smul, one_smul]
    have hms_eq : svMultiset A =
        (Finset.univ : Finset (Fin S.card)).val.map fun k =>
          (⟨Real.sqrt (hH.eigenvalues (eS k).1),
            Set.mem_Ioi.mpr (Real.sqrt_pos.mpr (by
              have hk := (eS k).2
              exact (Finset.mem_filter.mp hk).2))⟩ : Set.Ioi (0 : ℝ)) := by
      rw [svMultiset_eq_eigenvalues A]
      have hcard : S.attach.val = (Finset.univ : Finset (Fin S.card)).val.map eS := by
        have hbij : (Finset.univ : Finset (Fin S.card)).map eS.toEmbedding = S.attach := by
          ext j
          simp
        simpa [Finset.map_val] using congrArg Finset.val hbij.symm
      rw [hcard, Multiset.map_map]
      rfl
    have hcard_ms : (svMultiset A).card = S.card := by
      rw [hms_eq]
      simp [S]
    rw [hcard_ms]
    congr 2
    rw [hms_eq]
    have hsum_ms : ∀ (t : Finset (Fin S.card)),
        Ψ (((t.val.map fun k =>
          (⟨Real.sqrt (hH.eigenvalues (eS k).1),
            Set.mem_Ioi.mpr (Real.sqrt_pos.mpr (by
              have hk := (eS k).2
              exact (Finset.mem_filter.mp hk).2))⟩ : Set.Ioi (0 : ℝ))).toFinsupp).mapDomain Sum.inl) =
        ∑ k ∈ t, mkQ (scalarMat (RCLike.ofReal (Real.sqrt (hH.eigenvalues (eS k).1)))) := by
      intro t
      classical
      refine Finset.induction_on t ?_ ?_
      · simp
      · intro a s has ih
        rw [Finset.sum_insert has, Finset.insert_val_of_notMem has, Multiset.map_cons,
          ← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
          Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add, hΨ_single, one_smul, ih]
    exact hsum_ms Finset.univ
  exact ⟨AddEquiv.mk ⟨Φ, Ψ, hΨΦ, hΦΨ⟩ Φ.map_add⟩

end RCLikeSVD

/-! ### Part 4: Clause (4) — Non-freeness over products `R₁ × R₂` and `(ZMod 6, id)` -/

section NonFreeness

lemma mat_eq_emptyMat_of_zero_dims {R : Type*} {A : Mat R}
    (hr : A.rows = 0) (hc : A.cols = 0) : A = emptyMat R := by
  cases A with
  | mk r c e =>
    dsimp only at hr hc
    subst hr; subst hc
    congr 1
    ext i
    exact i.elim0

lemma mk_eq_zero_iff {R : Type*} [CommRing R] [StarRing R]
    [inst : AddCommMonoid (UnitaryMatMonoid R)]
    (h0 : @Zero.zero _ inst.toZero = mkQ (emptyMat R))
    (A : Mat R) :
    mkQ A = 0 ↔ A.rows = 0 ∧ A.cols = 0 := by
  have h0' : (0 : UnitaryMatMonoid R) = mkQ (emptyMat R) := h0
  rw [h0']
  constructor
  · intro h
    have hEq := mkQ_exact h
    exact ⟨unitarilyEquiv_rows hEq, unitarilyEquiv_cols hEq⟩
  · rintro ⟨hr, hc⟩
    rw [mat_eq_emptyMat_of_zero_dims hr hc]

lemma deg_eq_one_of_indecomp {M : Type*} [AddCommMonoid M] {α : Type*}
    (e : M ≃+ (α →₀ ℕ)) {x : M} (hx0 : x ≠ 0)
    (hind : ∀ u v : M, u + v = x → u = 0 ∨ v = 0) :
    (e x).sum (fun _ n => n) = 1 := by
  have hfx : e x ≠ 0 := fun h => hx0 (e.injective (by simpa using h))
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hfx
  have hpos : 1 ≤ e x a := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))
  let g1 : α →₀ ℕ := Finsupp.single a 1
  let g2 : α →₀ ℕ := e x - g1
  have hadd_g : g1 + g2 = e x := by
    ext b
    simp only [Finsupp.add_apply, g1, g2, Finsupp.tsub_apply]
    by_cases hba : a = b
    · subst hba; simp; omega
    · simp [hba]
  have huv : e.symm g1 + e.symm g2 = x := by
    rw [← map_add, hadd_g, AddEquiv.symm_apply_apply]
  have hu0 : e.symm g1 ≠ 0 := by
    intro h
    have hg1 : g1 = 0 := by simpa using congrArg e h
    have := DFunLike.congr_fun hg1 a
    simp [g1] at this
  have hv0 : e.symm g2 = 0 := (hind _ _ huv).resolve_left hu0
  have hg2 : g2 = 0 := by simpa using congrArg e hv0
  have hfx_eq : e x = g1 := by rw [← hadd_g, hg2, add_zero]
  rw [hfx_eq]
  simp [g1]

lemma rowPad_indecomp {R : Type*} [CommRing R] [StarRing R]
    [inst : AddCommMonoid (UnitaryMatMonoid R)]
    (h0 : @Zero.zero _ inst.toZero = mkQ (emptyMat R))
    (hadd : ∀ A B : Mat R, mkQ A + mkQ B = mkQ (dsum A B)) :
    mkQ (rowPadMat R) ≠ 0 ∧
      ∀ u v : UnitaryMatMonoid R, u + v = mkQ (rowPadMat R) → u = 0 ∨ v = 0 := by
  constructor
  · intro h
    have := (mk_eq_zero_iff h0 (rowPadMat R)).mp h
    simp [rowPadMat] at this
  · intro u v huv
    refine Quotient.inductionOn₂ u v (fun A B h => ?_) huv
    change mkQ A + mkQ B = mkQ (rowPadMat R) at h
    rw [hadd A B] at h
    have hEq := mkQ_exact h
    have hr : A.rows + B.rows = 1 := unitarilyEquiv_rows hEq
    have hc : A.cols + B.cols = 0 := unitarilyEquiv_cols hEq
    have hAc : A.cols = 0 := by omega
    have hBc : B.cols = 0 := by omega
    by_cases hAr : A.rows = 0
    · left; exact (mk_eq_zero_iff h0 A).mpr ⟨hAr, hAc⟩
    · right; exact (mk_eq_zero_iff h0 B).mpr ⟨by omega, hBc⟩

lemma colPad_indecomp {R : Type*} [CommRing R] [StarRing R]
    [inst : AddCommMonoid (UnitaryMatMonoid R)]
    (h0 : @Zero.zero _ inst.toZero = mkQ (emptyMat R))
    (hadd : ∀ A B : Mat R, mkQ A + mkQ B = mkQ (dsum A B)) :
    mkQ (colPadMat R) ≠ 0 ∧
      ∀ u v : UnitaryMatMonoid R, u + v = mkQ (colPadMat R) → u = 0 ∨ v = 0 := by
  constructor
  · intro h
    have := (mk_eq_zero_iff h0 (colPadMat R)).mp h
    simp [colPadMat] at this
  · intro u v huv
    refine Quotient.inductionOn₂ u v (fun A B h => ?_) huv
    change mkQ A + mkQ B = mkQ (colPadMat R) at h
    rw [hadd A B] at h
    have hEq := mkQ_exact h
    have hr : A.rows + B.rows = 0 := unitarilyEquiv_rows hEq
    have hc : A.cols + B.cols = 1 := unitarilyEquiv_cols hEq
    have hAr : A.rows = 0 := by omega
    have hBr : B.rows = 0 := by omega
    by_cases hAc : A.cols = 0
    · left; exact (mk_eq_zero_iff h0 A).mpr ⟨hAr, hAc⟩
    · right; exact (mk_eq_zero_iff h0 B).mpr ⟨hBr, by omega⟩

lemma scalarMat_indecomp {R : Type*} [CommRing R] [StarRing R]
    [inst : AddCommMonoid (UnitaryMatMonoid R)]
    (h0 : @Zero.zero _ inst.toZero = mkQ (emptyMat R))
    (hadd : ∀ A B : Mat R, mkQ A + mkQ B = mkQ (dsum A B))
    {x : R} (hx : x ≠ 0) :
    mkQ (scalarMat x) ≠ 0 ∧
      ∀ u v : UnitaryMatMonoid R, u + v = mkQ (scalarMat x) → u = 0 ∨ v = 0 := by
  constructor
  · intro h
    have := (mk_eq_zero_iff h0 (scalarMat x)).mp h
    simp [scalarMat] at this
  · intro u v huv
    refine Quotient.inductionOn₂ u v (fun A B h => ?_) huv
    change mkQ A + mkQ B = mkQ (scalarMat x) at h
    rw [hadd A B] at h
    have hEq := mkQ_exact h
    have hr : A.rows + B.rows = 1 := unitarilyEquiv_rows hEq
    have hc : A.cols + B.cols = 1 := unitarilyEquiv_cols hEq
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hA0, hB0⟩
    have hA_ne : ¬ (A.rows = 0 ∧ A.cols = 0) := fun hp => hA0 ((mk_eq_zero_iff h0 A).mpr hp)
    have hB_ne : ¬ (B.rows = 0 ∧ B.cols = 0) := fun hp => hB0 ((mk_eq_zero_iff h0 B).mpr hp)
    have hentries_zero : (dsum A B).entries = 0 := by
      cases A with | mk rA cA eA =>
      cases B with | mk rB cB eB =>
      dsimp only [dsum] at hr hc hA_ne hB_ne ⊢
      ext i j
      dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases finSumFinEquiv.symm i with a | b <;> rcases finSumFinEquiv.symm j with c | d
      · exfalso
        have hAr : rA = 1 := by have := a.isLt; omega
        have hAc : cA = 1 := by have := c.isLt; omega
        exact hB_ne ⟨by omega, by omega⟩
      · rfl
      · rfl
      · exfalso
        have hBr : rB = 1 := by have := b.isLt; omega
        have hBc : cB = 1 := by have := d.isLt; omega
        exact hA_ne ⟨by omega, by omega⟩
    rcases hEq with ⟨hr', hc', U, V, _, _, hMat⟩
    rw [hentries_zero, Matrix.mul_zero, Matrix.zero_mul] at hMat
    dsimp only [scalarMat] at hMat
    have h00 := congrFun (congrFun hMat (0 : Fin 1)) (0 : Fin 1)
    simp at h00
    exact hx h00.symm

lemma not_free_of_relation {R : Type*} [CommRing R] [StarRing R]
    [inst : AddCommMonoid (UnitaryMatMonoid R)]
    (h0 : @Zero.zero _ inst.toZero = mkQ (emptyMat R))
    (hadd : ∀ A B : Mat R, mkQ A + mkQ B = mkQ (dsum A B))
    {a b c : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hrel : UnitarilyEquiv (dsum (scalarMat a) (scalarMat b))
      (dsum (scalarMat c) (scalarMat (0 : R))))
    (α : Type*) : IsEmpty (UnitaryMatMonoid R ≃+ (α →₀ ℕ)) := by
  refine ⟨fun e => ?_⟩
  let deg : UnitaryMatMonoid R → ℕ := fun x => (e x).sum (fun _ n => n)
  have hdeg_add : ∀ x y, deg (x + y) = deg x + deg y := by
    intro x y
    simp only [deg, map_add]
    exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have hda : deg (mkQ (scalarMat a)) = 1 :=
    deg_eq_one_of_indecomp e (scalarMat_indecomp h0 hadd ha).1 (scalarMat_indecomp h0 hadd ha).2
  have hdb : deg (mkQ (scalarMat b)) = 1 :=
    deg_eq_one_of_indecomp e (scalarMat_indecomp h0 hadd hb).1 (scalarMat_indecomp h0 hadd hb).2
  have hdc : deg (mkQ (scalarMat c)) = 1 :=
    deg_eq_one_of_indecomp e (scalarMat_indecomp h0 hadd hc).1 (scalarMat_indecomp h0 hadd hc).2
  have hdr : deg (mkQ (rowPadMat R)) = 1 :=
    deg_eq_one_of_indecomp e (rowPad_indecomp h0 hadd).1 (rowPad_indecomp h0 hadd).2
  have hdcol : deg (mkQ (colPadMat R)) = 1 :=
    deg_eq_one_of_indecomp e (colPad_indecomp h0 hadd).1 (colPad_indecomp h0 hadd).2
  have hq : mkQ (scalarMat a) + mkQ (scalarMat b) =
      mkQ (scalarMat c) + (mkQ (rowPadMat R) + mkQ (colPadMat R)) := by
    rw [hadd (scalarMat a) (scalarMat b), hadd (rowPadMat R) (colPadMat R),
      ← mkQ_sound scalarMat_zero_equiv, hadd (scalarMat c) (scalarMat 0)]
    exact mkQ_sound hrel
  have hdeg_eq := congrArg deg hq
  rw [hdeg_add, hdeg_add, hdeg_add, hda, hdb, hdc, hdr, hdcol] at hdeg_eq
  omega

lemma dsum_scalar_entries {R : Type*} [CommRing R] (x y : R) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => x) 0 0
        (Matrix.of fun (_ _ : Fin 1) => y)) =
      (!![x, 0; 0, y] : Matrix (Fin (1 + 1)) (Fin (1 + 1)) R) := by
  have h0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
  have h1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
  apply Matrix.ext
  intro i j
  dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [h0, h1]

lemma clause4_prod (R₁ R₂ : Type*) [CommRing R₁] [StarRing R₁] [Nontrivial R₁]
    [CommRing R₂] [StarRing R₂] [Nontrivial R₂]
    [inst : AddCommMonoid (UnitaryMatMonoid (R₁ × R₂))]
    (h0 : @Zero.zero _ inst.toZero = mkQ (emptyMat (R₁ × R₂)))
    (hadd : ∀ A B : Mat (R₁ × R₂), mkQ A + mkQ B = mkQ (dsum A B))
    (α : Type*) : IsEmpty (UnitaryMatMonoid (R₁ × R₂) ≃+ (α →₀ ℕ)) := by
  let e1 : R₁ × R₂ := (1, 0)
  let e2 : R₁ × R₂ := (0, 1)
  let e12 : R₁ × R₂ := (1, 1)
  have ha : e1 ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have hb : e2 ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hc : e12 ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  let U : Matrix (Fin (1 + 1)) (Fin (1 + 1)) (R₁ × R₂) := !![e1, e2; e2, e1]
  have hU_star : U.conjTranspose = U := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [U, e1, e2, Matrix.conjTranspose_apply, Prod.ext_iff]
  have hU_sq : U * U = 1 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [U, e1, e2, Matrix.mul_apply, Fin.sum_univ_two]
  have hU_unit : IsUnitaryMat U := ⟨by rw [hU_star, hU_sq], by rw [hU_star, hU_sq]⟩
  have hrel : UnitarilyEquiv (dsum (scalarMat e1) (scalarMat e2))
      (dsum (scalarMat e12) (scalarMat (0 : R₁ × R₂))) := by
    dsimp only [dsum, scalarMat]
    refine ⟨rfl, rfl, U, U, hU_unit, hU_unit, ?_⟩
    rw [reindex_finCongr_eq, dsum_scalar_entries, dsum_scalar_entries]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [U, e1, e2, e12, Matrix.mul_apply, Fin.sum_univ_two]
  exact not_free_of_relation h0 hadd ha hb hc hrel α

lemma clause4_zmod6 :
    letI : StarRing (ZMod 6) := starRingOfComm
    ∀ [inst : AddCommMonoid (UnitaryMatMonoid (ZMod 6))],
      (@Zero.zero _ inst.toZero = Quotient.mk (unitarySetoid (ZMod 6)) (emptyMat (ZMod 6))) →
      (∀ A B : Mat (ZMod 6),
        @HAdd.hAdd _ _ _ (@instHAdd _ inst.toAdd)
          (Quotient.mk (unitarySetoid (ZMod 6)) A)
          (Quotient.mk (unitarySetoid (ZMod 6)) B) =
        Quotient.mk (unitarySetoid (ZMod 6)) (dsum A B)) →
      ∀ (α : Type*), IsEmpty (UnitaryMatMonoid (ZMod 6) ≃+ (α →₀ ℕ)) := by
  let _ : StarRing (ZMod 6) := starRingOfComm
  intro inst h0 hadd α
  have ha : (2 : ZMod 6) ≠ 0 := by decide
  have hb : (3 : ZMod 6) ≠ 0 := by decide
  have hc : (1 : ZMod 6) ≠ 0 := by decide
  let U : Matrix (Fin (1 + 1)) (Fin (1 + 1)) (ZMod 6) := !![(2 : ZMod 6), 3; 3, 4]
  let V : Matrix (Fin (1 + 1)) (Fin (1 + 1)) (ZMod 6) := !![(4 : ZMod 6), 3; 3, 4]
  have hU_unit : IsUnitaryMat U := by
    constructor <;>
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> decide
  have hV_unit : IsUnitaryMat V := by
    constructor <;>
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> decide
  have hrel : UnitarilyEquiv (dsum (scalarMat (2 : ZMod 6)) (scalarMat (3 : ZMod 6)))
      (dsum (scalarMat (1 : ZMod 6)) (scalarMat (0 : ZMod 6))) := by
    dsimp only [dsum, scalarMat]
    refine ⟨rfl, rfl, U, V, hU_unit, hV_unit, ?_⟩
    rw [reindex_finCongr_eq, dsum_scalar_entries, dsum_scalar_entries]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [U, V, Matrix.mul_apply, Fin.sum_univ_two] <;> decide
  exact not_free_of_relation h0 hadd ha hb hc hrel α

end NonFreeness

end OMA.P_mo_408148_c2

theorem OMA.solution : type_of% @OMA.S_mo_408148_c2.main := by
  refine ⟨OMA.P_mo_408148_c2.clause1, OMA.P_mo_408148_c2.clause2, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro R _ _ _ inst h0 hadd
      exact OMA.P_mo_408148_c2.clause3_subsingleton R h0 hadd
    · intro inst h0 hadd
      exact OMA.P_mo_408148_c2.clause3_rclike (𝕜 := ℝ) h0 hadd
    · intro inst h0 hadd
      exact OMA.P_mo_408148_c2.clause3_rclike (𝕜 := ℂ) h0 hadd
  · refine ⟨?_, OMA.P_mo_408148_c2.clause4_zmod6⟩
    intro R₁ R₂ _ _ _ _ _ _ inst h0 hadd α
    exact OMA.P_mo_408148_c2.clause4_prod R₁ R₂ h0 hadd α
