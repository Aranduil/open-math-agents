import OMAStatements.S_mo_365299_c2

open OMA.S_mo_365299_c2
open scoped Matrix

private theorem scaleProj {q D : ℕ} (hq : 1 ≤ q)
    (p : {I : Finset (Fin D) // I.card = q} → ℝ) (c : ℝ) (hc : c ≠ 0) :
    pluckerProj hq (c • p) = pluckerProj hq p := by
  have hs (a : Fin D) (S : {S : Finset (Fin D) // S.card = q - 1}) :
      signedPlucker hq (c • p) a S = c * signedPlucker hq p a S := by
    unfold signedPlucker
    split <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring
  ext a b
  simp only [pluckerProj, Matrix.of_apply, hs, Pi.smul_apply, smul_eq_mul, mul_pow]
  simp_rw [show ∀ x y : ℝ, c * x * (c * y) = c ^ 2 * (x * y) by intros; ring]
  simp only [← Finset.mul_sum, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

private theorem gramNorm {q D : ℕ} (X : Matrix (Fin D) (Fin q) ℝ)
    (hX : Xᵀ * X = 1) :
    (∑ a : Fin D, ∑ b : Fin D, ((X * Xᵀ) a b) ^ 2) = q := by
  let P := X * Xᵀ
  have hsym (a b : Fin D) : P a b = P b a := by
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hid : P * P = P := by
    simp [P, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ X Xᵀ, hX]
  calc
    _ = ∑ a, (P * P) a a := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [Matrix.mul_apply, pow_two]
      apply Finset.sum_congr rfl
      intro b _
      rw [← hsym a b]
      rfl
    _ = ∑ i : Fin q, (Xᵀ * X) i i := by
      rw [hid]
      simp only [P, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
    _ = q := by simp [hX]


open Matrix Finset

-- The rectangular determinant lemmas come from mo-38547.R1.H1.
-- Portions copyright (c) 2026 Juan Pablo Traverso Gianini.
-- Adapted from MatrixTreeLib/MatrixTree.lean under the Apache License, Version 2.0.
private theorem det_mul_eq_sum_fun {R : Type*} [CommRing R] {m k : ℕ} (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin m) R) :
    (A * B).det = ∑ p : Fin m → Fin k, (A.submatrix id p).det * ∏ i, B (p i) i := by
  simp only [det_apply', mul_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum, sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id, Finset.prod_mul_distrib, mul_assoc]

private theorem det_submatrix_eq_zero_of_not_injective {R : Type*} [CommRing R] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) R) (p : Fin m → Fin k) (hp : ¬ Function.Injective p) :
    (A.submatrix id p).det = 0 := by
  simp only [Function.Injective, not_forall] at hp
  obtain ⟨i, j, hij, hne⟩ := hp
  exact det_zero_of_column_eq hne (fun l => by simp [hij])

private theorem sum_perm_eq_det {R : Type*} [CommRing R] {m k : ℕ} (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin m) R) (e : Fin m → Fin k) :
    ∑ τ : Equiv.Perm (Fin m), (A.submatrix id (e ∘ τ)).det * ∏ i, B (e (τ i)) i =
      (A.submatrix id e).det * (B.submatrix e id).det := by
  have h : ∀ τ : Equiv.Perm (Fin m), A.submatrix id (e ∘ τ) = (A.submatrix id e).submatrix id τ :=
    fun τ => rfl
  simp only [h, det_permute', det_apply' (B.submatrix e id), mul_sum, submatrix_apply, id]
  refine Finset.sum_congr rfl fun τ _ => ?_
  ring

private theorem rectDet {R : Type*} [CommRing R] {m k : ℕ} (A : Matrix (Fin m) (Fin k) R)
    (B : Matrix (Fin k) (Fin m) R) :
    (A * B).det = ∑ S : {S : Finset (Fin k) // S.card = m},
      (A.submatrix id (S.1.orderEmbOfFin S.2)).det *
        (B.submatrix (S.1.orderEmbOfFin S.2) id).det := by
  classical
  set F : (Fin m → Fin k) → R := fun p => (A.submatrix id p).det * ∏ i, B (p i) i with hF
  rw [det_mul_eq_sum_fun]
  have h1 : ∑ p : Fin m → Fin k, F p = ∑ p ∈ univ.filter Function.Injective, F p := by
    refine (Finset.sum_subset (filter_subset _ _) fun p _ hp => ?_).symm
    simp only [mem_filter, mem_univ, true_and] at hp
    simp [hF, det_submatrix_eq_zero_of_not_injective A p hp]
  have h2 : ∑ p ∈ univ.filter Function.Injective, F p =
      ∑ p : {p : Fin m → Fin k // Function.Injective p}, F p.1 :=
    Finset.sum_subtype _ (by simp) F
  let g : (Σ _ : {S : Finset (Fin k) // S.card = m}, Equiv.Perm (Fin m)) →
      {p : Fin m → Fin k // Function.Injective p} := fun x =>
    ⟨x.1.1.orderEmbOfFin x.1.2 ∘ x.2, (x.1.1.orderEmbOfFin x.1.2).injective.comp x.2.injective⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨⟨S, hS⟩, τ⟩ ⟨⟨S', hS'⟩, τ'⟩ h
      simp only [g, Subtype.mk.injEq] at h
      have hSS : S = S' := by
        have := congrArg Set.range h
        rw [Set.range_comp, Set.range_comp, Equiv.range_eq_univ, Equiv.range_eq_univ,
          Set.image_univ, Set.image_univ, range_orderEmbOfFin, range_orderEmbOfFin] at this
        exact_mod_cast this
      subst hSS
      have : τ = τ' := by
        ext i
        have := congrFun h i
        simp only [Function.comp_apply] at this
        exact congrArg Fin.val ((S.orderEmbOfFin hS).injective this)
      subst this
      rfl
    · rintro ⟨p, hp⟩
      have hc : (univ.image p).card = m := by
        rw [card_image_of_injective _ hp, card_univ, Fintype.card_fin]
      have hmem : ∀ i, p i ∈ univ.image p := fun i => mem_image_of_mem p (mem_univ i)
      let t : Fin m → Fin m := fun i => ((univ.image p).orderIsoOfFin hc).symm ⟨p i, hmem i⟩
      have ht : ∀ i, (univ.image p).orderEmbOfFin hc (t i) = p i := by
        intro i
        rw [← coe_orderIsoOfFin_apply]
        simp [t]
      have htinj : Function.Injective t := by
        intro i j hij
        apply hp
        rw [← ht i, ← ht j, hij]
      refine ⟨⟨⟨univ.image p, hc⟩, Equiv.ofBijective t (Finite.injective_iff_bijective.mp htinj)⟩,
        ?_⟩
      ext i
      simp [g, ht]
  rw [h1, h2, ← hg.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun S _ => ?_
  exact sum_perm_eq_det A B (S.1.orderEmbOfFin S.2)

private theorem signSquare (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private theorem consMinor {n D : ℕ} (X : Matrix (Fin D) (Fin (n + 1)) ℝ)
    (a : Fin D) (S : {S : Finset (Fin D) // S.card = n}) :
    signedPlucker (by omega : 1 ≤ n + 1) (plucker X) a
      ⟨S.1, by simpa using S.2⟩ =
    (X.submatrix (Fin.cons a (S.1.orderEmbOfFin S.2)) id).det := by
  by_cases ha : a ∈ S.1
  · obtain ⟨j, hj⟩ : a ∈ Set.range (S.1.orderEmbOfFin S.2) := by
      simpa [range_orderEmbOfFin] using ha
    rw [show signedPlucker (by omega : 1 ≤ n + 1) (plucker X) a
      ⟨S.1, by simpa using S.2⟩ = 0 by simp [signedPlucker, ha]]
    symm
    exact det_zero_of_row_eq (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm
      (funext fun k => by simp [hj])
  · let T := insert a S.1
    have hT : T.card = n + 1 := by simp [T, card_insert_of_notMem ha, S.2]
    let e := T.orderEmbOfFin hT
    obtain ⟨i, hi⟩ : a ∈ Set.range e := by simp [e, T, range_orderEmbOfFin]
    have he : (fun j => e (i.succAbove j)) = S.1.orderEmbOfFin S.2 := by
      apply orderEmbOfFin_unique S.2 _ (e.strictMono.comp (Fin.strictMono_succAbove _))
      intro j
      have hm := orderEmbOfFin_mem T hT (i.succAbove j)
      have hn : e (i.succAbove j) ≠ a := fun h => Fin.succAbove_ne i j (e.injective (h.trans hi.symm))
      exact (mem_insert.mp hm).resolve_left hn
    have hr : (Iio i).map e.toEmbedding = S.1.filter (· < a) := by
      ext x
      simp only [mem_map, mem_Iio, mem_filter]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hlt : e j < a := hi ▸ e.strictMono hj
        exact ⟨(mem_insert.mp (orderEmbOfFin_mem T hT j)).resolve_left hlt.ne, hlt⟩
      · rintro ⟨hx, hxa⟩
        obtain ⟨j, hj⟩ : x ∈ Set.range e := by
          simpa [e, T, range_orderEmbOfFin, mem_insert, hx]
        exact ⟨j, e.strictMono.lt_iff_lt.mp (hj.symm ▸ hi.symm ▸ hxa), hj⟩
    have hc : (S.1.filter (· < a)).card = (i : ℕ) := by
      rw [← hr, card_map, Fin.card_Iio]
    simp only [signedPlucker, ha, dite_false, plucker, hc]
    change (-1 : ℝ) ^ (i : ℕ) * (X.submatrix e id).det = _
    rw [det_succ_row _ i, det_succ_row_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [submatrix_apply, id, hi, Fin.cons_zero, Fin.cons_succ, pow_add]
    have hm : (X.submatrix e id).submatrix i.succAbove j.succAbove =
        (X.submatrix (Fin.cons a (S.1.orderEmbOfFin S.2)) id).submatrix Fin.succ j.succAbove := by
      ext x y
      simp only [submatrix_apply, id, Fin.cons_succ]
      rw [← he]
    rw [hm, ← mul_assoc ((-1 : ℝ) ^ (i : ℕ)), ← mul_assoc ((-1 : ℝ) ^ (i : ℕ)),
      ← mul_assoc ((-1 : ℝ) ^ (i : ℕ)), signSquare, one_mul]

private theorem pluckerNorm {q D : ℕ} (X : Matrix (Fin D) (Fin q) ℝ)
    (hX : Xᵀ * X = 1) :
    ∑ I : {I : Finset (Fin D) // I.card = q}, (plucker X I) ^ 2 = 1 := by
  have h := rectDet Xᵀ X
  simp only [hX, det_one, ← transpose_submatrix, det_transpose, ← pow_two] at h
  exact h.symm

private theorem recover {q D : ℕ} (hq : 1 ≤ q) (X : Matrix (Fin D) (Fin q) ℝ)
    (hX : Xᵀ * X = 1) : pluckerProj hq (plucker X) = X * Xᵀ := by
  cases q with
  | zero => omega
  | succ n =>
    ext a b
    simp only [pluckerProj, of_apply, pluckerNorm X hX, div_one]
    let minor (S : {S : Finset (Fin D) // S.card = n}) (i : Fin (n + 1)) :=
      (X.submatrix (S.1.orderEmbOfFin S.2) i.succAbove).det
    have hm (a : Fin D) (S : {S : Finset (Fin D) // S.card = n}) :
        signedPlucker (by omega : 1 ≤ n + 1) (plucker X) a
          ⟨S.1, by simpa using S.2⟩ =
        ∑ i : Fin (n + 1), ((-1 : ℝ) ^ (i : ℕ) * X a i) * minor S i := by
      rw [consMinor, det_succ_row_zero]
      simp [minor, submatrix_submatrix, Function.comp_def]
    have hpair (i j : Fin (n + 1)) :
        ∑ S : {S : Finset (Fin D) // S.card = n}, minor S i * minor S j =
          if i = j then 1 else 0 := by
      let A := X.submatrix id i.succAbove
      let B := X.submatrix id j.succAbove
      have h := rectDet Aᵀ B
      have hg : Aᵀ * B = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).submatrix
          i.succAbove j.succAbove := by
        rw [← hX]
        rfl
      simp only [← transpose_submatrix, det_transpose] at h
      change (Aᵀ * B).det = ∑ S : {S : Finset (Fin D) // S.card = n},
        minor S i * minor S j at h
      rw [← h, hg]
      split_ifs with hij
      · subst j
        rw [submatrix_one _ (Fin.succAbove_right_injective), det_one]
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
        apply det_eq_zero_of_row_eq_zero k
        intro l
        simp [hk, one_apply_ne, Fin.ne_succAbove]
    change (∑ S : {S : Finset (Fin D) // S.card = n},
      signedPlucker hq (plucker X) a ⟨S.1, by simpa using S.2⟩ *
      signedPlucker hq (plucker X) b ⟨S.1, by simpa using S.2⟩) = (X * Xᵀ) a b
    simp_rw [hm, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (univ : Finset {S : Finset (Fin D) // S.card = n}))
      (t := (univ : Finset (Fin (n + 1))))]
    simp_rw [show ∀ u v w z : ℝ, u * v * (w * z) = (u * w) * (v * z) by intros; ring,
      ← Finset.mul_sum, hpair, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq,
      Matrix.mul_apply, transpose_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_mul_mul_comm, signSquare, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_365299_c2.main := by
  intro q D hq _
  refine ⟨pluckerNorm, scaleProj hq, recover hq, ?_⟩
  intro X Y hX hY
  rw [pluckerDist, recover hq X hX, recover hq Y hY]
  refine ⟨rfl, congrArg Real.sqrt ?_⟩
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [gramNorm X hX, gramNorm Y hY]
  ring
