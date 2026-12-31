import OMAStatements.S_arxiv_2502_04051_c2

/-!
Refutation of the Hom-Dixmier Conjecture with `n = 4`, `m = 1`, `k = k' = (1, 0, 0, 0)`; the
construction works over every field of characteristic zero.

A polynomial map `F` with `det J(F) = 1` gives the endomorphism `y_i ↦ F_i(y)`,
`x_i ↦ ∑_j N_ij(y) x_j` of the Weyl algebra, `N` the inverse transpose of `J(F)`, here an adjugate.
If it is surjective then every `y_i` is a polynomial in the `F_j`, so `F` is injective. We take
`F = (y_0, G(y_1, y_2, y_3))`, where `G` is, up to scaling and order of the coordinates, the
three-dimensional map with constant Jacobian determinant that Levent Alpöge announced in July 2026.
Because `y_0` is untouched the endomorphism commutes with `y_0 ↦ y_0 + 1`.
-/

namespace OMA.P_arxiv_2502_04051_c2

open MvPolynomial Matrix OMA.S_arxiv_2502_04051_c2

variable {K : Type} [Field K] {n : ℕ} {A : Type} [Ring A] [Algebra K A]

theorem exists_iota (Y : Fin n → A) (hY : ∀ i j, Y i * Y j = Y j * Y i) :
    ∃ ι : MvPolynomial (Fin n) K →ₐ[K] A, ∀ i, ι (X i) = Y i := by
  letI := Algebra.adjoinCommRingOfComm K (s := Set.range Y)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hY i j)
  exact ⟨(Algebra.adjoin K (Set.range Y)).val.comp <| aeval fun i =>
    ⟨Y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, fun i => by simp⟩

theorem x_iota (Xx : Fin n → A) (ι : MvPolynomial (Fin n) K →ₐ[K] A)
    (hxy : ∀ i j, Xx i * ι (X j) - ι (X j) * Xx i = if i = j then 1 else 0)
    (i : Fin n) (p : MvPolynomial (Fin n) K) :
    Xx i * ι p = ι p * Xx i + ι (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [← algebraMap_eq, Algebra.commutes]
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]; abel
  | mul_X p j hp =>
    rw [map_mul, ← mul_assoc, hp, add_mul, mul_assoc, sub_eq_iff_eq_add'.mp (hxy i j), pderiv_mul]
    simp [Pi.single_apply, eq_comm, apply_ite ι, mul_add, mul_assoc]; abel

/-- The derivation `∑_j f_j ∂_j`. -/
noncomputable def D (f : Fin n → MvPolynomial (Fin n) K) :
    Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) :=
  ∑ j, f j • pderiv j

theorem D_eq (f : Fin n → MvPolynomial (Fin n) K) (p : MvPolynomial (Fin n) K) :
    D f p = ∑ j, f j * pderiv j p := by
  rw [D, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]; rfl

theorem D_X (f : Fin n → MvPolynomial (Fin n) K) (i : Fin n) : D f (X i) = f i := by
  simp [D_eq, Pi.single_apply]

/-- A derivation vanishing on all `G m` is zero when the Jacobian determinant of `G` is not. -/
theorem D_zero (G : Fin n → MvPolynomial (Fin n) K) (h : (of fun a b => pderiv a (G b)).det ≠ 0)
    (δ : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) (hδ : ∀ m, δ (G m) = 0) :
    δ = 0 := by
  have e : δ = D fun j => δ (X j) := derivation_ext fun j => by rw [D_X]
  have := eq_zero_of_vecMul_eq_zero h (v := fun j => δ (X j)) <| funext fun m =>
    show ∑ j, δ (X j) * pderiv j (G m) = 0 by rw [← D_eq, ← e, hδ]
  exact derivation_ext fun j => congrFun this j

/-- The operator `∑_j f_j x_j`. -/
noncomputable def T (Xx : Fin n → A) (ι : MvPolynomial (Fin n) K →ₐ[K] A)
    (f : Fin n → MvPolynomial (Fin n) K) : A :=
  ∑ j, ι (f j) * Xx j

theorem T_iota (Xx : Fin n → A) (ι : MvPolynomial (Fin n) K →ₐ[K] A)
    (hxy : ∀ i j, Xx i * ι (X j) - ι (X j) * Xx i = if i = j then 1 else 0)
    (f : Fin n → MvPolynomial (Fin n) K) (p : MvPolynomial (Fin n) K) :
    T Xx ι f * ι p = ι p * T Xx ι f + ι (D f p) := by
  rw [D_eq, map_sum, T, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, x_iota Xx ι hxy, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    ← map_mul, mul_comm p]

theorem T_comm (Xx : Fin n → A) (hxx : ∀ i j, Xx i * Xx j = Xx j * Xx i)
    (ι : MvPolynomial (Fin n) K →ₐ[K] A)
    (hxy : ∀ i j, Xx i * ι (X j) - ι (X j) * Xx i = if i = j then 1 else 0)
    (N : Fin n → Fin n → MvPolynomial (Fin n) K)
    (h : ∀ a b j, D (N a) (N b j) = D (N b) (N a j)) (i l : Fin n) :
    T Xx ι (N i) * T Xx ι (N l) = T Xx ι (N l) * T Xx ι (N i) := by
  have key : ∀ f g : Fin n → MvPolynomial (Fin n) K, T Xx ι f * T Xx ι g =
      (∑ j, ∑ c, ι (g j * f c) * (Xx c * Xx j)) + ∑ j, ι (D f (g j)) * Xx j := by
    intro f g
    simp only [T.eq_def Xx ι g, Finset.mul_sum, ← mul_assoc, T_iota Xx ι hxy, add_mul,
      Finset.sum_add_distrib]
    simp only [T, Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]
  rw [key, key, Finset.sum_comm]
  simp only [mul_comm, hxx, h i l]

theorem w_xx (i j : Fin n) : x K n i * x K n j = x K n j * x K n i :=
  sub_eq_zero.mp <| by simpa [x] using RingQuot.mkAlgHom_rel K (WeylRel.xx (K := K) i j)

theorem w_yy (i j : Fin n) : y K n i * y K n j = y K n j * y K n i :=
  sub_eq_zero.mp <| by simpa [y] using RingQuot.mkAlgHom_rel K (WeylRel.yy (K := K) i j)

theorem w_xy (i j : Fin n) :
    x K n i * y K n j - y K n j * x K n i = if i = j then 1 else 0 := by
  simpa [x, y, apply_ite] using RingQuot.mkAlgHom_rel K (WeylRel.xy (K := K) i j)

theorem exists_lift (Xx Y : Fin n → A)
    (hxx : ∀ i j, Xx i * Xx j = Xx j * Xx i) (hyy : ∀ i j, Y i * Y j = Y j * Y i)
    (hxy : ∀ i j, Xx i * Y j - Y j * Xx i = if i = j then 1 else 0) :
    ∃ f : Weyl K n →ₐ[K] A, (∀ i, f (x K n i) = Xx i) ∧ ∀ i, f (y K n i) = Y i := by
  have h : ∀ ⦃a b⦄, WeylRel K n a b →
      FreeAlgebra.lift K (Sum.elim Xx Y) a = FreeAlgebra.lift K (Sum.elim Xx Y) b := by
    rintro _ _ (⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩) <;>
      simp [freeX, freeY, apply_ite (FreeAlgebra.lift K _), *]
  exact ⟨RingQuot.liftAlgHom K ⟨_, h⟩, fun i => by simp [x, freeX], fun i => by simp [y, freeY]⟩

theorem weyl_ext (f g : Weyl K n →ₐ[K] A)
    (hx : ∀ i, f (x K n i) = g (x K n i)) (hy : ∀ i, f (y K n i) = g (y K n i)) : f = g :=
  RingQuot.ringQuot_ext' K _ _ <| FreeAlgebra.hom_ext <| funext <| Sum.rec hx hy

theorem twist_x (k : Fin n → K) (i : Fin n) : twist k (x K n i) = x K n i := by
  simp [twist, x, freeX]

theorem twist_y (k : Fin n → K) (i : Fin n) :
    twist k (y K n i) = y K n i + algebraMap K (Weyl K n) (k i) := by
  simp [twist, y, freeY]

/-- Translations commute with the partial derivatives. -/
theorem aeval_pderiv (k : Fin n → K) (i : Fin n) (p : MvPolynomial (Fin n) K) :
    bind₁ (fun j => X j + C (k j)) (pderiv i p) =
      pderiv i (bind₁ (fun j => X j + C (k j)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [← algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, Pi.single_apply, apply_ite]

/-- An étale polynomial map that is not injective and commutes with a translation gives a
homomorphism of hom-associative Weyl algebras that is nonzero and not surjective. -/
theorem general (k : Fin n → K) (G : Fin n → MvPolynomial (Fin n) K)
    (hdet : (of fun a b => pderiv a (G b)).det = 1)
    (hF : ∀ i, bind₁ (fun j => X j + C (k j)) (G i) = G i + C (k i))
    (p q : Fin n → K) (hpq : p ≠ q) (hFpq : ∀ i, aeval p (G i) = aeval q (G i)) :
    ∃ φ : Weyl K n →ₐ[K] Weyl K n, (∀ a, φ (twist k a) = twist k (φ a)) ∧
      φ.toLinearMap ≠ 0 ∧ ¬ Function.Surjective φ := by
  obtain ⟨ι, hι⟩ := exists_iota (K := K) (y K n) w_yy
  have hxy : ∀ i j, x K n i * ι (X j) - ι (X j) * x K n i = if i = j then 1 else 0 :=
    fun i j => hι j ▸ w_xy i j
  let N := adjugate (of fun a b => pderiv a (G b))
  have hN : N * of (fun a b => pderiv a (G b)) = 1 := by rw [adjugate_mul, hdet, one_smul]
  have hD : ∀ i l, D (N i) (G l) = if i = l then 1 else 0 := fun i l =>
    (D_eq _ _).trans ((congrFun₂ hN i l).trans one_apply)
  have hC : ∀ a b j, D (N a) (N b j) = D (N b) (N a j) := fun a b j => by
    simpa [Derivation.commutator_apply, D_X, sub_eq_zero] using congrArg (· (X j))
      (D_zero G (hdet ▸ one_ne_zero) ⁅D (N a), D (N b)⁆ fun m => by
        simp [Derivation.commutator_apply, hD, apply_ite])
  -- the endomorphism
  obtain ⟨φ, hφx, hφy⟩ := exists_lift (K := K) (fun i => T (x K n) ι (N i)) (fun i => ι (G i))
    (T_comm (x K n) w_xx ι hxy N hC)
    (fun i j => ((Commute.all (G i) (G j)).map ι).eq)
    (fun i j => by simp [T_iota (x K n) ι hxy, hD, apply_ite ι])
  -- the action of the Weyl algebra on polynomials
  obtain ⟨ρ, hρx, hρy⟩ := exists_lift (K := K) (A := Module.End K (MvPolynomial (Fin n) K))
    (fun i => (pderiv (R := K) i).toLinearMap) (fun i => Algebra.lmul K _ (X i))
    (fun i j => LinearMap.ext fun p => sub_eq_zero.mp <| congrArg (· p) <|
      show ⁅pderiv (R := K) i, pderiv j⁆ = 0 from derivation_ext fun m => by
        simp [Derivation.commutator_apply, Pi.single_apply, apply_ite])
    (fun i j => by rw [← map_mul, mul_comm, map_mul])
    (fun i j => LinearMap.ext fun p => by
      change pderiv i (X j * p) - X j * pderiv i p = _
      split_ifs with h <;> simp [h, eq_comm])
  have hρι : ∀ p q, ρ (ι p) q = p * q := fun p q =>
    congrArg (· q) (AlgHom.congr_fun (show ρ.comp ι = Algebra.lmul K (MvPolynomial (Fin n) K) from
      algHom_ext fun i => by simp [hι, hρy]) p)
  have hρT : ∀ i p, ρ (T (x K n) ι (N i)) p = D (N i) p := fun i p => by
    simp [D_eq, T, hρι, hρx]
  have hσM : (bind₁ fun j => X j + C (k j)).mapMatrix (of fun a b => pderiv a (G b)) =
      of fun a b => pderiv a (G b) := by
    ext1 a b
    simp [aeval_pderiv, hF]
  have hNk : ∀ i j, bind₁ (fun j => X j + C (k j)) (N i j) = N i j := fun i j =>
    congrFun₂ ((AlgHom.map_adjugate _ _).trans (congrArg adjugate hσM)) i j
  have hc : ∀ c, ι (C c) = algebraMap K _ c := ι.commutes
  have hσ : ∀ p, twist k (ι p) = ι (bind₁ (fun j => X j + C (k j)) p) :=
    AlgHom.congr_fun (show (twist k).comp ι = ι.comp (bind₁ fun j => X j + C (k j)) from
      algHom_ext fun i => by simp [hι, twist_y, hc])
  refine ⟨φ, AlgHom.congr_fun (weyl_ext (φ.comp (twist k)) ((twist k).comp φ)
    (fun i => by simp [twist_x, hφx, T, hσ, hNk]) fun i => by simp [twist_y, hφy, hσ, hF, hc]),
    fun h0 => by simpa using congrArg (fun f => ρ (f 1) 1) h0, fun hs => ?_⟩
  -- not surjective
  have hDF : ∀ i p, D (N i) (bind₁ G p) = bind₁ G (pderiv i p) := fun i p => by
    induction p using MvPolynomial.induction_on with
    | C c => simp [← algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [hp, hD, Pi.single_apply, apply_ite, eq_comm]
  have key : ∀ f q, ρ (φ (RingQuot.mkAlgHom K (WeylRel K n) f)) (bind₁ G q) =
      bind₁ G (ρ (RingQuot.mkAlgHom K (WeylRel K n) f) q) := fun f => by
    induction f using FreeAlgebra.induction with
    | grade0 c => simp
    | grade1 s =>
      intro q
      simp only [x, y, freeX, freeY] at hφx hφy hρx hρy
      rcases s with i | i <;> simp [hφx, hφy, hρx, hρy, hρT, hDF, hρι]
    | mul a b ha hb => simp [ha, hb]
    | add a b ha hb => simp [ha, hb]
  refine hpq (funext fun i => ?_)
  obtain ⟨a, ha⟩ := hs (y K n i)
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective K (WeylRel K n) a
  have h := key f 1
  rw [map_one, ha, hρy] at h
  have hev : ∀ r : Fin n → K, r i = aeval (fun j => aeval r (G j))
      (ρ (RingQuot.mkAlgHom K (WeylRel K n) f) 1) := fun r => by
    simpa [aeval_bind₁] using congrArg (aeval r) h
  rw [hev p, hev q, funext hFpq]

/-- The polynomial map. -/
noncomputable def F : Fin 4 → MvPolynomial (Fin 4) K :=
  ![X 0,
    X 2 + 3 * X 1 * (1 + 2 * X 1 * X 2) ^ 2 * X 3 + 12 * X 1 * X 2 ^ 2 * (2 + 3 * X 1 * X 2),
    (1 + 2 * X 1 * X 2) ^ 3 * X 3 + 4 * X 2 ^ 2 * (1 + 2 * X 1 * X 2) * (2 + 3 * X 1 * X 2),
    X 1 - 3 * X 1 ^ 2 * X 2 - X 1 ^ 3 * X 3]

theorem hdet : (of fun a b => pderiv a (F b : MvPolynomial (Fin 4) K)).det = 1 := by
  have hn : ∀ (i : Fin 4) (m : ℕ) [m.AtLeastTwo],
      pderiv i (OfNat.ofNat m : MvPolynomial (Fin 4) K) = 0 :=
    fun i m _ => Derivation.map_natCast _ m
  simp [det_succ_row_zero, Fin.sum_univ_succ, F, hn]
  ring

/-- For every field of characteristic zero and every `c`, the algebra `A_4^k` with
`k = (c, 0, 0, 0)` has a nonzero endomorphism that is not surjective. -/
theorem example4 [CharZero K] (c : K) :
    ∃ φ : Weyl K 4 →ₐ[K] Weyl K 4, (∀ a, φ (twist ![c, 0, 0, 0] a) = twist ![c, 0, 0, 0] (φ a)) ∧
      φ.toLinearMap ≠ 0 ∧ ¬ Function.Surjective φ := by
  refine general ![c, 0, 0, 0] F hdet (fun i => by fin_cases i <;> simp [F, map_ofNat])
    ![0, 0, 0, -1 / 8] ![0, 1, -3 / 4, 13 / 4] (fun h => ?_) fun i => ?_
  · simpa using congrFun h 1
  · fin_cases i <;> simp [F] <;> norm_num

end OMA.P_arxiv_2502_04051_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2502_04051_c2.main) := by
  intro h
  obtain ⟨φ, h1, h2, h3⟩ := OMA.P_arxiv_2502_04051_c2.example4 (K := ℚ) 1
  have hk : {i | (![1, 0, 0, 0] : Fin 4 → ℚ) i ≠ 0}.ncard = 1 :=
    Set.ncard_eq_one.mpr ⟨0, by ext i; fin_cases i <;> simp⟩
  exact h3 (h ℚ 4 1 (by norm_num) ![1, 0, 0, 0] ![1, 0, 0, 0] hk hk φ.toLinearMap
    ⟨fun a b => (h1 _).trans (congrArg _ (map_mul φ a b)), h1⟩ h2).2
