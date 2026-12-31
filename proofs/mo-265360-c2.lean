import OMAStatements.S_mo_265360_c2

open OMA.S_mo_265360_c2 Matrix Finset AddSubgroup AddMonoidHom

theorem OMA.solution : type_of% @OMA.S_mo_265360_c2.main := by
  intro n q A d hq h
  have : NeZero q := ⟨hq.ne'⟩
  have : ∀ i, NeZero (d i) := fun i => ⟨(Nat.pos_of_dvd_of_pos (h i) hq).ne'⟩
  let φ : (Fin n → ZMod q) →+ (∀ i, ZMod (d i)) :=
    ⟨⟨fun x i => ∑ j, (A i j : ZMod (d i)) * ZMod.castHom (h i) _ (x j), by ext; simp⟩,
      fun x y => by ext; simp [map_add, mul_add, sum_add_distrib]⟩
  let r : (Fin n → ℤ) →+ (∀ i, ZMod (d i)) :=
    ⟨⟨fun y i => (y i : ZMod (d i)), by ext; simp⟩, fun _ _ => by ext; simp⟩
  have hr : Function.Surjective r := fun z => by
    choose y hy using fun i => ZMod.intCast_surjective (z i); exact ⟨y, funext hy⟩
  let M := fromCols A (diagonal fun i => (d i : ℤ))
  let L := φ.range.comap r
  have hL : ∀ y, y ∈ L ↔ ∃ x, M.mulVec x = y := fun y => by
    simp only [L, mem_comap, AddMonoidHom.mem_range]
    refine ⟨?_, fun ⟨x, hx⟩ => ⟨fun j => x (.inl j), ?_⟩⟩
    · rintro ⟨x, hx⟩
      choose u hu using fun j => ZMod.intCast_surjective (x j)
      choose t ht using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub (A.mulVec u i) (y i) (d i)).1
        (by simpa [φ, r, mulVec, dotProduct, ← hu, ZMod.cast_intCast (h i)] using congrFun hx i)
      exact ⟨Sum.elim u t, by ext i; simp [M, fromCols_mulVec, mulVec_diagonal]; linarith [ht i]⟩
    · ext i; subst hx
      simp only [φ, r, M, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply,
        fromCols_mulVec, mulVec_diagonal]
      simp [mulVec, dotProduct, ZMod.cast_intCast (h i)]
  have hfin : L.FiniteIndex :=
    ⟨by rw [index_comap_of_surjective _ hr]; exact index_ne_zero_of_finite⟩
  have hidx : L.index = minorGcd A d := by
    let b : Module.Basis (Fin n) ℤ L :=
      Module.finBasisOfFinrankEq ℤ L (by rw [finrank_eq_of_finiteIndex]; simp)
    let B : Matrix (Fin n) (Fin n) ℤ := of fun i j => (b j : Fin n → ℤ) i
    have hB : L.index = B.det.natAbs := by
      rw [index_eq_natAbs_det (Pi.basisFun ℤ (Fin n)) L b, Module.Basis.det_apply]; congr 2
    apply Nat.dvd_antisymm
    · refine dvd_gcd fun f _ => ?_
      rw [hB, Int.natAbs_dvd_natAbs]
      have hc : ∀ k, M.col k ∈ L := fun k => (hL _).2 ⟨Pi.single k 1, by simp⟩
      have hsub : M.submatrix id f = B * of fun i j => b.repr ⟨M.col (f j), hc (f j)⟩ i := by
        ext i j
        have h1 := congrArg (fun z : L => (z : Fin n → ℤ) i) (b.sum_repr ⟨M.col (f j), hc (f j)⟩)
        simp only [val_finsetSum, Finset.sum_apply] at h1
        rw [Matrix.mul_apply]; refine Eq.trans h1.symm (sum_congr rfl fun k _ => ?_); simp [B, mul_comm]
      rw [hsub, det_mul]; exact dvd_mul_right _ _
    · choose X hX using fun j => (hL _).1 (b j).2
      have hBX : B = M * (of X).transpose := by
        ext i j; simp [B, ← congrFun (hX j) i, Matrix.mul_apply, mulVec, dotProduct]
      rw [hB, ← Int.natCast_dvd, hBX, ← det_transpose]
      have htr : (M * (of X).transpose).transpose =
          fun i => ∑ k, X i k • M.transpose k := by
        ext i j; simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
      have hexp : (M * (of X).transpose).transpose.det =
          ∑ f : Fin n → Fin n ⊕ Fin n, (∏ i, X i (f i)) * (M.submatrix id f).det := by
        change (detRowAlternating (n := Fin n) (R := ℤ)).toMultilinearMap _ = _
        rw [htr, MultilinearMap.map_sum]
        refine sum_congr rfl fun f _ => ?_
        rw [MultilinearMap.map_smul_univ, smul_eq_mul]; congr 1
        rw [← det_transpose (M.submatrix id f)]; rfl
      rw [hexp]; refine dvd_sum fun f _ => Dvd.dvd.mul_left ?_ _
      rw [Int.natCast_dvd]; exact gcd_dvd (mem_univ f)
  have hcard : Nat.card {x : Fin n → Fin q // ∀ i, ∑ j, A i j * ((x j : ℕ) : ℤ) ≡ 0 [ZMOD (d i : ℤ)]} =
      Nat.card φ.ker := by
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun x => ?_)
    rw [mem_ker, funext_iff]; refine forall_congr' fun i => ?_
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero]; rfl
  have h1 := φ.ker.card_mul_index
  have h2 := φ.range.card_mul_index
  rw [index_ker, Nat.card_pi] at h1
  rw [Nat.card_pi, ← index_comap_of_surjective _ hr, hidx] at h2
  have hG : (∏ _ : Fin n, Nat.card (ZMod q)) = (∏ i, q / d i) * ∏ i, Nat.card (ZMod (d i)) := by
    rw [← prod_mul_distrib]; refine prod_congr rfl fun i _ => ?_; simp [Nat.div_mul_cancel (h i)]
  rw [hcard]; apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := φ.range))
  rw [h1, hG, ← h2]; ring
