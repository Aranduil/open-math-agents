import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction aist-rank-4x4-matrix-multiplication-char0.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step aist-rank-4x4-matrix-multiplication-char0.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @neurofoo
-- Source: https://arxiv.org/abs/2506.13131
-- Uses the affine coordinates, dual test and normalized_iff of @iKzN.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/398016 (via LTS Wiki)
-- Adapts the dual extension proof by @jmillertasirio.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/399637
-- The quotient extraction adapts the section argument by @nobody519.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/375705
-- Earlier minor-locus approach for 3 by 3 by @neurofoo.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405058

/-!
# Eighteen completions for the rational 4 by 4 search

The outer choices are 31 pairs of 15 affine coordinates. The sixteen
additional left directions are recovered from the span. For fixed pairs, search only
their span S. A matrix A in S has at most eighteen listed completions.
Test membership in M and vanishing of the two by two minors, and ask
whether the surviving rational matrices span M.

The new elimination uses the block structure of multiplication. Adding
a target changes every diagonal block by the same matrix. If block 01
has a nonzero entry, any such pivot determines block 22. Otherwise
block 00 or 11 must vanish. This gives sixteen pivot cases and two
zero cases. At most one distinct completion per A survives, by injectivity
modulo the target. The converse proves that no solutions are lost.
The remaining rational spanning question is open.
-/

namespace OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset Submodule Module
open OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1_H2_R1
  (dual_test normalized_iff)

/-- Select at most sixteen generators modulo the retained space. -/
def H1 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (S T : Submodule ℚ V), finrank ℚ T ≤ 16 → ∀ Z : Set V, 0 ∈ Z →
    span ℚ Z = S ⊔ T →
    ∃ f : Fin 16 → V, (∀ i, f i ∈ Z) ∧ S ⊔ T ≤ span ℚ (Set.range f) ⊔ S

/-- Each output candidate is specified by A and one of eighteen cases. -/
def H2 : Prop :=
  let I := Fin 4 × Fin 4
  let J := {p : I // p ≠ (0,0)}
  let lift := fun (x : J → ℚ) (p : I) =>
    if h : p = (0,0) then 1 - ∑ q, x q else x ⟨p,h⟩
  let t := fun k : I => Matrix.of fun p q : I =>
    if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1 : ℚ) else 0
  ∃ a b : Fin 31 → J → ℚ,
    let g := fun i => Matrix.vecMulVec (lift (a i)) (lift (b i))
    let S := span ℚ (Set.range g)
    let M := S ⊔ span ℚ (Set.range t)
    M ≤ span ℚ {m | m ∈ M ∧ (∀ i j k l, m i j * m k l = m i l * m k j) ∧
      ∃ A ∈ S, m - A ∈ span ℚ (Set.range t) ∧ ∃ j : Fin 4, ∃ r : Fin 4 × Fin 4,
        ((j = 2 ∧ A (r.1,0) (1,r.2) ≠ 0) ∨ (j < 2 ∧ r = (0,0))) ∧
        ∀ p q : Fin 4 × Fin 4, m p q = A p q +
          if p.2 = q.1 then
            (if j = 2 then A (p.1,2) (1,r.2) * A (r.1,0) (2,q.2) / A (r.1,0) (1,r.2)
             else 0) - A (p.1,j) (j,q.2)
          else 0}

lemma extractSixteen : H1 := by
  classical
  intro V _ _ _ S T ht Z hz he
  let R := S ⊔ T
  have le : S ≤ R := le_sup_left
  have upper : finrank ℚ R ≤ finrank ℚ S + finrank ℚ T :=
    finrank_add_le_finrank_add_finrank S T
  let Q := span ℚ (S.mkQ '' Z)
  have dim : finrank ℚ Q ≤ 16 := by
    have rn := (S.mkQ.comp R.subtype).finrank_range_add_finrank_ker
    rw [← finrank_map_subtype_eq R, LinearMap.ker_comp, map_comap_eq,
        range_subtype, LinearMap.range_comp, range_subtype,
        S.ker_mkQ, inf_eq_right.mpr le] at rn
    unfold Q
    rw [← map_span, he]
    change finrank ℚ (R.map S.mkQ) ≤ 16
    omega
  obtain ⟨z,hz',basis,_⟩ := exists_fun_fin_finrank_span_eq ℚ (S.mkQ '' Z)
  have pre (i : Fin (finrank ℚ Q)) : ∃ x ∈ Z, S.mkQ x = z i := hz' i
  let y (i : Fin (finrank ℚ Q)) := Classical.choose (pre i)
  have spec (i : Fin (finrank ℚ Q)) : y i ∈ Z ∧ S.mkQ (y i) = z i :=
    Classical.choose_spec (pre i)
  let f : Fin 16 → V := fun i => if h : i.val < finrank ℚ Q then y ⟨i.val,h⟩ else 0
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

lemma factorMinor {I : Type} (m : Matrix I I ℚ)
    (h : ∀ i j k l, m i j * m k l = m i l * m k j) :
    ∃ x y : I → ℚ, m = Matrix.vecMulVec x y := by
  by_cases hz : ∀ i j, m i j = 0
  · refine ⟨0,0,?_⟩
    ext i j
    simp [Matrix.vecMulVec_apply, hz]
  push Not at hz
  obtain ⟨k,l,nz⟩ := hz
  refine ⟨fun i => m i l / m k l, m k, ?_⟩
  ext i j
  change m i j = m i l / m k l * m k j
  rw [div_mul_eq_mul_div, eq_div_iff nz]
  exact h i j k l

lemma extendSection : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V U _ _ _ _ M L w
  constructor
  · intro hw
    have hw' : w ∈ (M ⊓ L.range).dualAnnihilator := by
      apply (Submodule.mem_dualAnnihilator w).mpr
      intro x hx
      obtain ⟨hm, y, rfl⟩ := Submodule.mem_inf.mp hx
      exact hw y hm
    rw [Subspace.dualAnnihilator_inf_eq] at hw'
    obtain ⟨d, hd, e, he, rfl⟩ := Submodule.mem_sup.mp hw'
    refine ⟨d, (Submodule.mem_dualAnnihilator d).mp hd, ?_⟩
    intro y
    rw [LinearMap.add_apply, (Submodule.mem_dualAnnihilator e).mp he _ (L.mem_range_self y),
      add_zero]
  · rintro ⟨d, hd, agree⟩ y hy
    exact (agree y).trans (hd _ hy)


/-- The target changes each diagonal block by exactly the same amount. -/
lemma blockShape (V : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ)
    (hv : V ∈ span ℚ (Set.range fun k : Fin 4 × Fin 4 =>
      Matrix.of fun p q : Fin 4 × Fin 4 =>
        if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1:ℚ) else 0))
    (p q : Fin 4 × Fin 4) (j : Fin 4) :
    V p q = if p.2 = q.1 then V (p.1,j) (j,q.2) else 0 := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k,rfl⟩ := hz
    by_cases e : p.2 = q.1 <;> simp [Matrix.of_apply,e]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Matrix.add_apply]
    rw [hx,hy]
    split <;> simp
  | smul c x _ hx =>
    simp only [Matrix.smul_apply]
    rw [hx]
    split <;> simp

/-- Two rank-at-most-one arrays with the same off-diagonal entries
    agree in at least one diagonal position. Three indices suffice. -/
lemma someDiagonal (m n : Fin 4 → Fin 4 → ℚ)
    (hm : ∀ i j k l, m i j * m k l = m i l * m k j)
    (hn : ∀ i j k l, n i j * n k l = n i l * n k j)
    (off : ∀ i j, i ≠ j → m i j = n i j) : ∃ j, m j j = n j j := by
  by_cases pivot : ∃ i j, i ≠ j ∧ m i j ≠ 0
  · obtain ⟨i,j,hij,h⟩ := pivot
    have third : ∀ a b : Fin 4, ∃ k : Fin 4, k ≠ a ∧ k ≠ b := by decide
    obtain ⟨k,hki,hkj⟩ := third i j
    refine ⟨k,mul_right_cancel₀ h ?_⟩
    rw [hm k k i j,off k j hkj,off i k hki.symm,off i j hij,hn k k i j]
  push Not at pivot
  have pair (x : Fin 4 → Fin 4 → ℚ)
      (hx : ∀ i j k l, x i j * x k l = x i l * x k j)
      (hz : ∀ i j, i ≠ j → x i j = 0) (a b : Fin 4) (hne : a ≠ b) :
      x a a = 0 ∨ x b b = 0 := by
    apply mul_eq_zero.mp
    rw [hx a a b b,hz a b hne,zero_mul]
  have left := pair m hm pivot
  have right := pair n hn (fun i j h => (off i j h).symm.trans (pivot i j h))
  by_cases h : m 0 0 = 0
  · by_cases h' : n 0 0 = 0
    · exact ⟨0,h.trans h'.symm⟩
    rcases left 1 2 (by decide) with a | b
    · exact ⟨1,a.trans ((right 0 1 (by decide)).resolve_left h').symm⟩
    · exact ⟨2,b.trans ((right 0 2 (by decide)).resolve_left h').symm⟩
  · rcases right 1 2 (by decide) with a | b
    · exact ⟨1,((left 0 1 (by decide)).resolve_left h).trans a.symm⟩
    · exact ⟨2,((left 0 2 (by decide)).resolve_left h).trans b.symm⟩

/-- For a fixed retained element, at most one distinct completion
    can pass the tests. More generally the projection modulo the
    target is injective on the entire rank-at-most-one locus. -/
theorem uniqueCompletion (m n : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ)
    (hm : ∀ i j k l, m i j * m k l = m i l * m k j)
    (hn : ∀ i j k l, n i j * n k l = n i l * n k j)
    (h : m - n ∈ span ℚ (Set.range fun k : Fin 4 × Fin 4 =>
      Matrix.of fun p q : Fin 4 × Fin 4 =>
        if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1:ℚ) else 0)) : m = n := by
  ext p q
  have off (i j : Fin 4) (hij : i ≠ j) :
      m (p.1,i) (j,q.2) = n (p.1,i) (j,q.2) := by
    apply sub_eq_zero.mp
    have eq := blockShape _ h (p.1,i) (j,q.2) 0
    rw [if_neg hij] at eq
    exact eq
  obtain ⟨a,ha⟩ := someDiagonal
    (fun i j => m (p.1,i) (j,q.2)) (fun i j => n (p.1,i) (j,q.2))
    (fun i j k l => hm (p.1,i) (j,q.2) (p.1,k) (l,q.2))
    (fun i j k l => hn (p.1,i) (j,q.2) (p.1,k) (l,q.2)) off
  have e := blockShape _ h p q a
  simp only [Matrix.sub_apply, ha, sub_self, ite_self] at e
  exact sub_eq_zero.mp e

/-- Recover all diagonal entries of a rank-at-most-one element from
    an element of the retained span alone. -/
lemma completeBlock (S : Submodule ℚ (Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ))
    (m : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ)
    (hm : m ∈ S ⊔ span ℚ (Set.range fun k : Fin 4 × Fin 4 =>
      Matrix.of fun p q : Fin 4 × Fin 4 =>
        if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1:ℚ) else 0))
    (minor : ∀ i j k l, m i j * m k l = m i l * m k j) :
    ∃ A ∈ S, m - A ∈ span ℚ (Set.range fun k : Fin 4 × Fin 4 =>
      Matrix.of fun p q : Fin 4 × Fin 4 =>
        if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1:ℚ) else 0) ∧
      ∃ j : Fin 4, ∃ r : Fin 4 × Fin 4,
        ((j = 2 ∧ A (r.1,0) (1,r.2) ≠ 0) ∨ (j < 2 ∧ r = (0,0))) ∧
        ∀ p q : Fin 4 × Fin 4, m p q = A p q +
          if p.2 = q.1 then
            (if j = 2 then A (p.1,2) (1,r.2) * A (r.1,0) (2,q.2) / A (r.1,0) (1,r.2)
             else 0) - A (p.1,j) (j,q.2)
          else 0 := by
  obtain ⟨A,hA,V,hV,hAV⟩ := Submodule.mem_sup.mp hm
  have recov (p q : Fin 4 × Fin 4) (j : Fin 4) :
      m p q = A p q + if p.2 = q.1 then
        m (p.1,j) (j,q.2) - A (p.1,j) (j,q.2) else 0 := by
    rw [← hAV]
    simp only [Matrix.add_apply]
    rw [blockShape V hV p q j]
    split <;> ring
  have off (a b c d : Fin 4) (hbc : b ≠ c) : m (a,b) (c,d) = A (a,b) (c,d) := by
    rw [recov (a,b) (c,d) 0, if_neg hbc, add_zero]
  have key : ∃ j : Fin 4, ∃ r : Fin 4 × Fin 4,
      ((j = 2 ∧ A (r.1,0) (1,r.2) ≠ 0) ∨ (j < 2 ∧ r = (0,0))) ∧
      ∀ i l : Fin 4, m (i,j) (j,l) =
        if j = 2 then A (i,2) (1,r.2) * A (r.1,0) (2,l) / A (r.1,0) (1,r.2)
        else 0 := by
    by_cases pivot : ∃ a d : Fin 4, m (a,0) (1,d) ≠ 0
    · obtain ⟨a,d,h⟩ := pivot
      have nz : A (a,0) (1,d) ≠ 0 := by
        rw [← off a 0 1 d (by decide)]
        exact h
      refine ⟨2,(a,d),Or.inl ⟨rfl,nz⟩,?_⟩
      intro i l
      rw [if_pos rfl]
      change m (i,2) (2,l) = A (i,2) (1,d) * A (a,0) (2,l) / A (a,0) (1,d)
      rw [← off i 2 1 d (by decide), ← off a 0 2 l (by decide),
          ← off a 0 1 d (by decide), eq_div_iff h]
      exact minor (i,2) (2,l) (a,0) (1,d)
    push Not at pivot
    by_cases zero : ∀ i l : Fin 4, m (i,0) (0,l) = 0
    · refine ⟨0,(0,0),Or.inr ⟨by decide,rfl⟩,?_⟩
      intro i l
      rw [if_neg (by decide : (0 : Fin 4) ≠ 2)]
      exact zero i l
    push Not at zero
    obtain ⟨a,d,h⟩ := zero
    refine ⟨1,(0,0),Or.inr ⟨by decide,rfl⟩,?_⟩
    intro i l
    rw [if_neg (by decide : (1 : Fin 4) ≠ 2)]
    have eq := minor (i,1) (1,l) (a,0) (0,d)
    rw [pivot a l, mul_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_right h
  obtain ⟨j,r,hjr,entry⟩ := key
  have diff : m - A = V := by rw [← hAV]; abel
  refine ⟨A,hA,by rw [diff]; exact hV,j,r,hjr,?_⟩
  intro p q
  rw [recov p q j, entry p.1 q.2]

theorem main : H1 → H2 → OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro pick found
  apply (normalized_iff extendSection).mpr
  let I := Fin 4 × Fin 4
  let J := {p : I // p ≠ (0,0)}
  let lift := fun (x : J → ℚ) (p : I) =>
    if h : p = (0,0) then 1 - ∑ q, x q else x ⟨p,h⟩
  let t := fun k : I => Matrix.of fun p q : I =>
    if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1 : ℚ) else 0
  obtain ⟨a,b,h⟩ := found
  let g := fun i => Matrix.vecMulVec (lift (a i)) (lift (b i))
  let S := span ℚ (Set.range g)
  let T := span ℚ (Set.range t)
  let M := S ⊔ T
  let Z : Set (Matrix I I ℚ) :=
    {m | m ∈ M ∧ ∀ i j k l, m i j * m k l = m i l * m k j}
  have dim : finrank ℚ T ≤ 16 := by
    have upper : finrank ℚ T ≤ Fintype.card (Fin 4 × Fin 4) :=
      finrank_range_le_card t
    exact upper.trans (by decide)
  have cover : M ≤ span ℚ Z := by
    apply h.trans
    apply span_mono
    intro m hm
    exact ⟨hm.1,hm.2.1⟩
  have eq : span ℚ Z = M := le_antisymm (span_le.mpr fun _ hz => hz.1) cover
  have hz : 0 ∈ Z := by
    refine ⟨M.zero_mem, ?_⟩
    simp
  obtain ⟨f,hf,gen⟩ := pick _ S T dim Z hz eq
  choose l y hl using fun i => factorMinor (f i) (hf i).2
  refine ⟨lift ∘ a,lift ∘ b,l,gen.trans (sup_le ?_ (span_mono Set.subset_union_left))⟩
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact subset_span (Or.inr ⟨(hf i).1,i,y i,hl i⟩)

/-- Necessity holds with the very same 31 retained pairs. -/
theorem converse (full : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1_H2_R1.H2) : H2 := by
  let I := Fin 4 × Fin 4
  let J := {p : I // p ≠ (0,0)}
  let lift := fun (x : J → ℚ) (p : I) =>
    if h : p = (0,0) then 1 - ∑ q, x q else x ⟨p,h⟩
  let t := fun k : I => Matrix.of fun p q : I =>
    if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1 : ℚ) else 0
  let L : (I → ℚ) → (I → ℚ) →ₗ[ℚ] Matrix I I ℚ := fun x =>
    { toFun := Matrix.vecMulVec x
      map_add' := Matrix.vecMulVec_add x
      map_smul' := fun r y => Matrix.vecMulVec_smul r x y }
  obtain ⟨a,b,l,h⟩ := full
  let g := fun i => Matrix.vecMulVec (lift (a i)) (lift (b i))
  let S := span ℚ (Set.range g)
  let T := span ℚ (Set.range t)
  let M := S ⊔ T
  have cover := (dual_test extendSection g t (fun j => L (lift (l j)))).mpr h
  refine ⟨a,b,cover.trans (span_mono ?_)⟩
  intro m hm
  have inside : m ∈ M := by
    rcases hm with hg | hm
    · exact Submodule.mem_sup_left (subset_span hg)
    · exact hm.1
  have minor : ∀ i j k r, m i j * m k r = m i r * m k j := by
    rcases hm with ⟨i,rfl⟩ | ⟨_,j,y,rfl⟩
    · intro p q u v
      simp only [g,Matrix.vecMulVec_apply]
      ring
    · intro p q u v
      change (lift (l j) p * y q) * (lift (l j) u * y v) =
        (lift (l j) p * y v) * (lift (l j) u * y q)
      ring
  exact ⟨inside,minor,completeBlock S m inside minor⟩

end OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1_H2_R1_H2_R1
