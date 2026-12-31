import OMAStatements.S_mo_322350_c2

namespace OMA.P_mo_322350_c2

open OMA.S_mo_322350_c2

section Bundle

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] {K : Subgroup G}

/-- The point of `ℙ(E)` over the base point given by a nonzero vector. -/
def pt (φ : Representation ℂ K V) (v : V) (hv : v ≠ 0) : ProjBundle φ :=
  Quotient.mk (projSetoid φ) ⟨Bundle.mk φ 1 v, fun g H => by
    obtain ⟨k, -, h⟩ := Quotient.exact H
    exact hv (by simpa using congrArg (φ k⁻¹) (show 0 = φ k v from h).symm)⟩

theorem homogeneous_iff (φ : Representation ℂ K V) : IsHomogeneous φ ↔ TransitiveOnLines φ := by
  constructor
  · intro H v w hv hw
    obtain ⟨a, ha⟩ := H (pt φ v hv) (pt φ w hw)
    obtain ⟨c, hc⟩ := Quotient.exact ha
    obtain ⟨k, -, h⟩ := Quotient.exact hc
    exact ⟨k, c⁻¹, by simp [show w = φ k (c • v) from h]⟩
  · rintro H ⟨⟨⟨g, v⟩, hv⟩⟩ ⟨⟨⟨h, w⟩, hw⟩⟩
    obtain ⟨k, c, hk⟩ := H v w (by rintro rfl; exact hv g rfl) (by rintro rfl; exact hw h rfl)
    exact ⟨h * k * g⁻¹, Quotient.sound ⟨c⁻¹, Quotient.sound ⟨k, by simp, by simp [hk]⟩⟩⟩

theorem irreducible_of (φ : Representation ℂ K V) [Nontrivial V]
    (H : ∀ W : Submodule ℂ V, (∀ k v, v ∈ W → φ k v ∈ W) → (∃ v ∈ W, v ≠ 0) → W = ⊤) :
    φ.IsIrreducible := by
  have : Nontrivial (Subrepresentation φ) :=
    ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
  exact .mk fun W => or_iff_not_imp_left.2 fun h => Subrepresentation.ext
    (H _ (fun k v hv => W.apply_mem_toSubmodule k hv)
      (Submodule.exists_mem_ne_zero_of_ne_bot fun h' => h (Subrepresentation.ext h')))

theorem irreducible_of_lines (φ : Representation ℂ K V) [Nontrivial V] (H : TransitiveOnLines φ) :
    φ.IsIrreducible := by
  refine irreducible_of φ fun W hW ⟨v, hv, hv0⟩ => Submodule.eq_top_iff'.2 fun w => ?_
  obtain rfl | hw := eq_or_ne w 0
  · exact W.zero_mem
  obtain ⟨k, c, hk⟩ := H v w hv0 hw
  exact (W.smul_mem_iff' c).1 (hk ▸ hW k v hv)

end Bundle

section Grassmannian

open Matrix

variable {p q : ℕ}

abbrev Dl (p q : ℕ) := Module.Dual ℂ (Matrix (Fin p) (Fin q) ℂ)

theorem blk (k : blockUnitary p q) : ∃ A ∈ unitaryGroup (Fin p) ℂ,
    ∃ D ∈ unitaryGroup (Fin q) ℂ, k.1.1 = fromBlocks A 0 0 D := by
  have h := fromBlocks_toBlocks k.1.1
  rw [k.2.1, k.2.2] at h
  have hk := mem_unitaryGroup_iff.1 k.1.2
  rw [← h, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one,
    fromBlocks_inj] at hk
  simp [← star_eq_conjTranspose] at hk
  exact ⟨_, mem_unitaryGroup_iff.2 hk.1, _, mem_unitaryGroup_iff.2 hk.2, h.symm⟩

theorem tangent_apply (k : blockUnitary p q) (X : Matrix (Fin p) (Fin q) ℂ) {A D}
    (h : k.1.1 = fromBlocks A 0 0 D) : tangentRep p q k X = A * X * Dᴴ := by
  change (k.1.1 * offDiag X * (k.1⁻¹).1).toBlocks₁₂ = _
  simp [h, UnitaryGroup.inv_val, offDiag, star_eq_conjTranspose, fromBlocks_conjTranspose,
    fromBlocks_multiply]

theorem cot_exists (k : blockUnitary p q) : ∃ A ∈ unitaryGroup (Fin p) ℂ,
    ∃ D ∈ unitaryGroup (Fin q) ℂ, ∀ (f : Dl p q) X, cotangentRep p q k f X = f (A * X * Dᴴ) := by
  obtain ⟨A, hA, D, hD, h⟩ := blk k⁻¹
  exact ⟨A, hA, D, hD, fun f X => congrArg f (tangent_apply _ X h)⟩

theorem exists_cot {A : Matrix (Fin p) (Fin p) ℂ} (hA : A ∈ unitaryGroup (Fin p) ℂ)
    {D : Matrix (Fin q) (Fin q) ℂ} (hD : D ∈ unitaryGroup (Fin q) ℂ) :
    ∃ k : blockUnitary p q, ∀ (f : Dl p q) X, cotangentRep p q k f X = f (A * X * Dᴴ) := by
  have hk : fromBlocks A 0 0 D ∈ unitaryGroup (Fin p ⊕ Fin q) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hA hD ⊢
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, hA, hD]
  let k : blockUnitary p q := ⟨⟨_, hk⟩, by simp [blockUnitary]⟩
  exact ⟨k⁻¹, fun f X => congrArg f (tangent_apply _ X (congrArg (·.1.1) (inv_inv k)))⟩

/-- The coordinate functional. -/
def e (i : Fin p) (j : Fin q) : Dl p q := entryLinearMap ℂ ℂ i j

theorem e_apply (i : Fin p) (j : Fin q) (X) : e i j X = X i j := rfl

theorem e_ne_zero (i : Fin p) (j : Fin q) : e i j ≠ 0 := fun h => by
  simpa [e_apply] using LinearMap.congr_fun h (single i j 1)

theorem refl_mem {n : ℕ} (i : Fin n) : single i i (2 : ℂ) - 1 ∈ unitaryGroup (Fin n) ℂ := by
  have h : IsStarProjection (single i i (1 : ℂ)) :=
    ⟨by simp [IsIdempotentElem], by simp [IsSelfAdjoint, star_eq_conjTranspose]⟩
  simpa [two_mul, ← single_add, one_add_one_eq_two] using h.two_mul_sub_one_mem_unitary

theorem swap_mem {n : ℕ} (i a : Fin n) : swap ℂ i a ∈ unitaryGroup (Fin n) ℂ :=
  mem_unitaryGroup_iff.2 (by simp [star_eq_conjTranspose, swap_mul_self])

theorem cot_irreducible (i₀ : Fin p) (j₀ : Fin q) : (cotangentRep p q).IsIrreducible := by
  have : Nontrivial (Dl p q) := ⟨⟨_, _, e_ne_zero i₀ j₀⟩⟩
  refine irreducible_of _ fun W hW ⟨f, hf, hf0⟩ => ?_
  obtain ⟨i, j, hij⟩ : ∃ i j, f (single i j 1) ≠ 0 := by
    by_contra! h
    exact hf0 (ext_linearMap ℂ fun i j => LinearMap.ext_ring (h i j))
  -- cut `f` down to the coordinate functional `e i j`
  have h1 : e i j ∈ W := by
    obtain ⟨k, hk⟩ := exists_cot (refl_mem i) (one_mem (unitaryGroup (Fin q) ℂ))
    obtain ⟨l, hl⟩ := exists_cot (one_mem (unitaryGroup (Fin p) ℂ)) (refl_mem j)
    have m := W.add_mem (hW k f hf) hf
    have hm : ∀ Y, (cotangentRep p q k f + f) Y = f (single i i (2 : ℂ) * Y) := fun Y => by
      simp [hk, Matrix.sub_mul]
    refine (W.smul_mem_iff (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hij)).1 ?_
    convert W.add_mem (hW l _ m) m
    refine LinearMap.ext fun X => ?_
    have hX : single i i (2 : ℂ) * (X * single j j (2 : ℂ)) = (4 * X i j) • single i j (1 : ℂ) := by
      rw [← Matrix.mul_assoc, single_mul_mul_single, smul_single, smul_eq_mul]
      ring_nf
    rw [LinearMap.add_apply, hl, ← map_add, hm]
    simp [Matrix.mul_sub, hX, -smul_single, e_apply, mul_right_comm]
  refine Submodule.eq_top_iff'.2 fun g => ?_
  rw [show g = ∑ a, ∑ b, g (single a b 1) • e a b from
    ext_linearMap ℂ fun a b => LinearMap.ext_ring (by simp [e_apply, single_apply, ite_and])]
  refine W.sum_mem fun a _ => W.sum_mem fun b _ => W.smul_mem _ ?_
  obtain ⟨k, hk⟩ := exists_cot (swap_mem i a) (swap_mem j b)
  convert hW k _ h1
  exact LinearMap.ext fun X => by simp [hk, e_apply]

theorem exists_unitary_col {n : ℕ} (i₀ : Fin n) (x : Fin n → ℂ) (hx : x ≠ 0) :
    ∃ A ∈ unitaryGroup (Fin n) ℂ, ∃ c : ℂ, c ≠ 0 ∧ A *ᵥ (Pi.single i₀ 1) = c • x := by
  let y : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
  have hy : y ≠ 0 := fun h => hx (by simpa [y] using h)
  have ho : Orthonormal ℂ (({i₀} : Set (Fin n)).domRestrict
      (fun _ : Fin n => ((‖y‖ : ℂ)⁻¹) • y)) :=
    ⟨fun _ => norm_smul_inv_norm hy, Subsingleton.pairwise⟩
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨_, (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b,
    (‖y‖ : ℂ)⁻¹, by simpa using hy, ?_⟩
  ext i
  have := hb i₀ rfl
  simp [Module.Basis.toMatrix_apply, this, y]

theorem exists_unitary {n : ℕ} (hn : 1 ≤ n) (x y : Fin n → ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ A ∈ unitaryGroup (Fin n) ℂ, ∃ c : ℂˣ, A *ᵥ x = c • y := by
  obtain ⟨A, hA, a, ha, h1⟩ := exists_unitary_col ⟨0, hn⟩ x hx
  obtain ⟨B, hB, b, hb, h2⟩ := exists_unitary_col ⟨0, hn⟩ y hy
  refine ⟨B * star A, mul_mem hB (Unitary.star_mem hA), Units.mk0 (a⁻¹ * b) (by simp [ha, hb]), ?_⟩
  rw [(eq_inv_smul_iff₀ ha).2 h1.symm, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc,
    mem_unitaryGroup_iff'.1 hA, Matrix.mul_one, h2]
  exact smul_smul ..

theorem lines_of {n : ℕ} (hn : 1 ≤ n) (v : Fin n → Matrix (Fin p) (Fin q) ℂ)
    (hv : ∀ f g : Dl p q, (∀ i, f (v i) = g (v i)) → f = g)
    (H : ∀ A ∈ unitaryGroup (Fin n) ℂ, ∃ B ∈ unitaryGroup (Fin p) ℂ,
      ∃ D ∈ unitaryGroup (Fin q) ℂ, ∀ i, B * v i * Dᴴ = ∑ j, A i j • v j) :
    TransitiveOnLines (cotangentRep p q) := by
  intro f g hf hg
  have hne : ∀ f : Dl p q, f ≠ 0 → (fun i => f (v i)) ≠ 0 := fun f hf h => hf (hv f 0 (congrFun h))
  obtain ⟨A, hA, c, h⟩ := exists_unitary hn _ _ (hne f hf) (hne g hg)
  obtain ⟨B, hB, D, hD, h'⟩ := H A hA
  obtain ⟨k, hk⟩ := exists_cot hB hD
  refine ⟨k, c, hv _ _ fun i => ?_⟩
  simp only [hk, h', map_sum, map_smul]
  exact congrFun h i

theorem lines_q_one (hp : 1 ≤ p) : TransitiveOnLines (cotangentRep p 1) := by
  refine lines_of hp (single · 0 1) (fun f g h => ext_linearMap ℂ fun i j => LinearMap.ext_ring ?_)
    fun A hA => ⟨Aᵀ, transpose_mem_unitaryGroup_iff.2 hA, 1, one_mem _, fun i => ?_⟩
  · rw [Subsingleton.elim j 0]
    exact h i
  · ext a b
    simp [Matrix.sum_apply, single_apply, mul_apply, ite_and, Subsingleton.elim b 0]

theorem lines_p_one (hq : 1 ≤ q) : TransitiveOnLines (cotangentRep 1 q) := by
  refine lines_of hq (single 0 · 1) (fun f g h => ext_linearMap ℂ fun i j => LinearMap.ext_ring ?_)
    fun A hA => ⟨1, one_mem _, star A, Unitary.star_mem hA, fun i => ?_⟩
  · rw [Subsingleton.elim i 0]
    exact h j
  · ext a b
    simp [Matrix.sum_apply, single_apply, mul_apply, Subsingleton.elim a 0,
      star_eq_conjTranspose]

theorem e_single (A : Matrix (Fin p) (Fin p) ℂ) (D : Matrix (Fin q) (Fin q) ℂ) (i a : Fin p)
    (j b : Fin q) : e i j (A * single a b (1 : ℂ) * Dᴴ) = A i a * star (D j b) := by
  simp [e_apply, mul_apply, single_apply, ite_and]

theorem not_lines (hp : 2 ≤ p) (hq : 2 ≤ q) : ¬ TransitiveOnLines (cotangentRep p q) := by
  intro H
  have := Fin.nontrivial_iff_two_le.2 hp
  have := Fin.nontrivial_iff_two_le.2 hq
  obtain ⟨i, i', hi⟩ := exists_pair_ne (Fin p)
  obtain ⟨j, j', hj⟩ := exists_pair_ne (Fin q)
  obtain ⟨k, c, hk⟩ := H (e i j) (e i j + e i' j') (e_ne_zero i j) fun h => by
    simpa [e_apply, hi] using LinearMap.congr_fun h (single i j 1)
  obtain ⟨A, -, D, -, h⟩ := cot_exists k
  have E : ∀ a b, A i a * star (D j b) = c * (e i j (single a b 1) + e i' j' (single a b 1)) := by
    intro a b
    rw [← e_single, ← h, hk]
    rfl
  have : A i i * star (D j j) * (A i i' * star (D j j')) =
      A i i * star (D j j') * (A i i' * star (D j j)) := by ring
  rw [E, E, E, E] at this
  simp [e_apply, hi, hj, hi.symm, hj.symm] at this

theorem not_nonzero (i : Fin p) (j : Fin q) : ¬ TransitiveOnNonzero (cotangentRep p q) := by
  intro H
  obtain ⟨k, hk⟩ := H _ _ (e_ne_zero i j) (smul_ne_zero two_ne_zero (e_ne_zero i j))
  obtain ⟨A, hA, D, hD, h⟩ := cot_exists k
  have E : A i i * star (D j j) = 2 := by
    rw [← e_single, ← h, hk]
    simp [e_apply]
  have := mul_le_one₀ (entry_norm_bound_of_unitary hA i i) (norm_nonneg _)
    (entry_norm_bound_of_unitary hD j j)
  rw [← norm_star (D j j), ← norm_mul, E] at this
  norm_num at this

end Grassmannian

end OMA.P_mo_322350_c2

open OMA.P_mo_322350_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_322350_c2.main := by
  refine ⟨fun G V _ _ _ K φ => ?_, fun p q hp hq =>
    ⟨cot_irreducible ⟨0, hp⟩ ⟨0, hq⟩, ?_, not_nonzero ⟨0, hp⟩ ⟨0, hq⟩⟩⟩
  · rw [homogeneous_iff]
    exact ⟨.rfl, fun H v w hv hw => let ⟨k, hk⟩ := H v w hv hw; ⟨k, 1, by rw [hk, one_smul]⟩,
      fun _ => irreducible_of_lines φ⟩
  · rw [homogeneous_iff]
    refine ⟨fun H => ?_, ?_⟩
    · by_contra! h
      exact not_lines (by omega) (by omega) H
    · rintro (rfl | rfl)
      exacts [lines_p_one hq, lines_q_one hp]
