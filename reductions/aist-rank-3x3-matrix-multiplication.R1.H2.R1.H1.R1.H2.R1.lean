import OMAReductions.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1

-- Reduction aist-rank-3x3-matrix-multiplication.R1.H2.R1.H1.R1.H2.R1 of step aist-rank-3x3-matrix-multiplication.R1.H2.R1.H1.R1.H2
-- Credit: @neurofoo

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402810 (via LTS Wiki)
-- Credit: @iKzN for the parent section formulation and slice coordinates.
-- The rank-nullity and basis-extraction argument is adapted from the
-- 47-product section proof, with a new application to the minor locus.
-- Credit: @nobody519
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/375705
-- Related normalization of vectors by a signed pivot: @iKzN.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405028

/-!
# Recover the nine left directions from the rational minor locus

Keep the thirteen pairs of directions. In their span plus the target
slices, test whether the rational matrices with vanishing two by two
minors span the whole space. Accounting for the retained span first
leaves only nine dimensions, so at most nine such matrices supply
all the missing directions. Their normalized columns give the sections.

This trades the parent's nine explicit choices of left directions for
a quadratic test on a space of dimension at most 22. It does not give
a rational multiplication scheme. H1 is proved, H2 is open.
-/

namespace OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1_H2_R1

open Finset Submodule Module

/-- Recover at most nine missing generators modulo the retained span. -/
def H1 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (S T : Submodule ℚ V), finrank ℚ T ≤ 9 → ∀ Z : Set V, 0 ∈ Z →
    span ℚ Z = S ⊔ T →
    ∃ f : Fin 9 → V, (∀ i, f i ∈ Z) ∧ S ⊔ T ≤ span ℚ (Set.range f) ⊔ S

/-- Only 26 projective directions in the outer search. Each inner
condition is the span of the rational points of explicit quadrics. -/
def H2 : Prop :=
    let T := Submodule.span ℚ (Set.range fun k : Fin 3 × Fin 3 =>
      Matrix.of fun p q : Fin 3 × Fin 3 =>
        if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1 : ℚ) else 0)
    let Dir := {x : (Fin 3 × Fin 3) → ℚ // (∃ p, x p = 1) ∧ ∀ p, |x p| ≤ 1}
    ∃ a b : Fin 13 → Dir,
      let G := Set.range fun i => Matrix.vecMulVec (a i).val (b i).val
      let M := Submodule.span ℚ G ⊔ T
      M ≤ Submodule.span ℚ {m | m ∈ M ∧ ∀ i j k l, m i j * m k l = m i l * m k j}

lemma extractNine : H1 := by
  classical
  intro V _ _ _ S T ht Z hz he
  let R := S ⊔ T
  have le : S ≤ R := le_sup_left
  have upper : finrank ℚ R ≤ finrank ℚ S + finrank ℚ T :=
    finrank_add_le_finrank_add_finrank S T
  let Q := span ℚ (S.mkQ '' Z)
  have dim : finrank ℚ Q ≤ 9 := by
    have rn := (S.mkQ.comp R.subtype).finrank_range_add_finrank_ker
    rw [← finrank_map_subtype_eq R, LinearMap.ker_comp, map_comap_eq,
        range_subtype, LinearMap.range_comp, range_subtype,
        S.ker_mkQ, inf_eq_right.mpr le] at rn
    unfold Q
    rw [← map_span, he]
    change finrank ℚ (R.map S.mkQ) ≤ 9
    omega
  obtain ⟨z,hz',basis,_⟩ := exists_fun_fin_finrank_span_eq ℚ (S.mkQ '' Z)
  have pre (i : Fin (finrank ℚ Q)) : ∃ x ∈ Z, S.mkQ x = z i := hz' i
  let y (i : Fin (finrank ℚ Q)) := Classical.choose (pre i)
  have spec (i : Fin (finrank ℚ Q)) : y i ∈ Z ∧ S.mkQ (y i) = z i :=
    Classical.choose_spec (pre i)
  let f : Fin 9 → V := fun i => if h : i.val < finrank ℚ Q then y ⟨i.val,h⟩ else 0
  refine ⟨f, ?_, ?_⟩
  · intro i
    unfold f
    split
    · exact (spec _).1
    · exact hz
  · change R ≤ span ℚ (Set.range f) ⊔ S
    rw [← S.ker_mkQ, ← comap_map_eq, ← map_le_iff_le_comap]
    have e : R = span ℚ Z := he.symm
    rw [e, map_span, ← basis, map_span]
    apply span_mono
    rintro _ ⟨i,rfl⟩
    refine ⟨y i, ⟨Fin.castLE dim i, ?_⟩, (spec i).2⟩
    change (if h : i.val < finrank ℚ Q then y ⟨i.val,h⟩ else 0) = y i
    rw [dif_pos i.isLt]

/-- Use a largest entry of the matrix itself. This avoids a choice of
an arbitrary factorization, and a zero matrix is valid padding. -/
lemma factorMinor {I : Type} [Fintype I] [Nonempty I] (m : Matrix I I ℚ)
    (h : ∀ i j k l, m i j * m k l = m i l * m k j) :
    ∃ (x : {u : I → ℚ // (∃ p, u p = 1) ∧ ∀ p, |u p| ≤ 1}) (y : I → ℚ),
      m = Matrix.vecMulVec x.val y := by
  classical
  obtain ⟨⟨k,l⟩,_,best⟩ := exists_max_image (univ : Finset (I × I))
    (fun p => |m p.1 p.2|) univ_nonempty
  have bound (i j : I) : |m i j| ≤ |m k l| := best (i,j) (mem_univ _)
  by_cases zero : m k l = 0
  · refine ⟨⟨fun _ => 1, ⟨k,rfl⟩, fun _ => by simp⟩, fun _ => 0, ?_⟩
    ext i j
    change m i j = (1:ℚ) * 0
    have e := bound i j
    rw [zero, abs_zero] at e
    linarith [le_abs_self (m i j), neg_le_abs (m i j)]
  · refine ⟨⟨fun i => m i l / m k l, ⟨k,div_self zero⟩, ?_⟩, m k, ?_⟩
    · intro i
      rw [abs_div, div_le_iff₀ (abs_pos.mpr zero), one_mul]
      exact bound i l
    · ext i j
      change m i j = m i l / m k l * m k j
      rw [div_mul_eq_mul_div, eq_div_iff zero]
      exact h i j k l

theorem main : H1 → H2 → OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1.H2 := by
  classical
  intro pick found
  let T := Submodule.span ℚ (Set.range fun k : Fin 3 × Fin 3 =>
      Matrix.of fun p q : Fin 3 × Fin 3 =>
        if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1 : ℚ) else 0)
  let Dir := {x : (Fin 3 × Fin 3) → ℚ // (∃ p, x p = 1) ∧ ∀ p, |x p| ≤ 1}
  change ∃ a b : Fin 13 → Dir,
      let G := Set.range fun i => Matrix.vecMulVec (a i).val (b i).val
      let M := Submodule.span ℚ G ⊔ T
      M ≤ Submodule.span ℚ {m | m ∈ M ∧ ∀ i j k l, m i j * m k l = m i l * m k j} at found
  obtain ⟨a,b,cover⟩ := found
  let G := Set.range fun i => Matrix.vecMulVec (a i).val (b i).val
  let S := span ℚ G
  let M := S ⊔ T
  let Z : Set (Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ) := {m | m ∈ M ∧ ∀ i j k l, m i j * m k l = m i l * m k j}
  have dim : finrank ℚ T ≤ 9 := by
    let slice := fun k : Fin 3 × Fin 3 => Matrix.of fun p q : Fin 3 × Fin 3 =>
      if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1 : ℚ) else 0
    have upper : finrank ℚ T ≤ Fintype.card (Fin 3 × Fin 3) :=
      finrank_range_le_card slice
    exact upper.trans (by decide)
  have eq : span ℚ Z = M := le_antisymm (span_le.mpr fun _ h => h.1) cover
  have hz : 0 ∈ Z := by
    refine ⟨M.zero_mem, ?_⟩
    simp
  obtain ⟨f,hf,gen⟩ := pick _ S T dim Z hz eq
  choose l y hl using fun i => factorMinor (f i) (hf i).2
  refine ⟨a,b,l,gen.trans (sup_le ?_ (span_mono Set.subset_union_left))⟩
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact subset_span (Or.inr ⟨(hf i).1,i,y i,hl i⟩)

theorem converse (full : OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1.H2) : H2 := by
  obtain ⟨a,b,l,cover⟩ := full
  let T := Submodule.span ℚ (Set.range fun k : Fin 3 × Fin 3 =>
      Matrix.of fun p q : Fin 3 × Fin 3 =>
        if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1 : ℚ) else 0)
  let G := Set.range fun i => Matrix.vecMulVec (a i).val (b i).val
  have sub : span ℚ G ≤ span ℚ G ⊔ T := le_sup_left
  refine ⟨a,b,cover.trans (span_mono ?_)⟩
  intro m h
  constructor
  · rcases h with ⟨j,rfl⟩ | h
    · exact sub (subset_span ⟨j,rfl⟩)
    · exact h.1
  · rcases h with ⟨j,rfl⟩ | ⟨_,j,y,rfl⟩ <;> intros <;>
      simp only [Matrix.vecMulVec_apply] <;> ring

end OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1_H2_R1
