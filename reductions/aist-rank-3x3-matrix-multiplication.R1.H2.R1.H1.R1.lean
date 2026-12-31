import OMAReductions.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1

/-!
# Projective sections for the rational 22-product trace problem

-- Credit: @iKzN
-- Parent: @zxcipo753, https://github.com/lefttosolve2/open-math-agents/pull/285519
-- Related: @pix3l-p33p3r on Brent coordinates, PR #166429, and
-- @rautej1 on projecting dyads modulo the output slices, PR #266437.
-- The 13+9 section construction adapts our 4x4 work to the scaled trace target.

The quotient by the nine output slices leaves at most thirteen generators.
The missing products can be recovered by ordinary linear algebra in nine
sections with fixed left directions. Only 35 input directions are needed.
After a choice of one pivot per direction this leaves 280 rational entries
in [-1,1]. The denominators are unrestricted. H2 is an open search, not
a claim that a 22-term algorithm exists.
-/

namespace OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1

open Finset Matrix

private lemma target_dimension :
    let T := Submodule.span ℚ (Set.range fun k : Fin 3 × Fin 3 =>
      Matrix.of fun p q : Fin 3 × Fin 3 =>
        if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1 : ℚ) else 0)
    Module.finrank ℚ T = 9 := by
  intro T
  let slice := fun k : Fin 3 × Fin 3 => Matrix.of fun p q : Fin 3 × Fin 3 =>
    if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1 : ℚ) else 0
  have ind : LinearIndependent ℚ slice := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw k
    have e := congrArg (fun m : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ =>
      m (k.2,0) (0,k.1)) hw
    simpa [slice, Matrix.sum_apply, Matrix.smul_apply, Prod.ext_iff, mul_ite, eq_comm,
      Fintype.sum_prod_type, ite_and] using e
  exact (finrank_span_eq_card ind).trans (by decide)

private lemma clear_array (f : Fin 22 → Fin 3 × Fin 3 → ℚ) :
    ∃ (d : ℕ) (U : Fin 22 → Matrix (Fin 3) (Fin 3) ℤ),
      0 < d ∧ ∀ r (p : Fin 3 × Fin 3), (U r p.1 p.2 : ℚ) = d * f r p := by
  let x := fun z : Fin 22 × (Fin 3 × Fin 3) => f z.1 z.2
  let d := ∏ z, (x z).den
  let w := fun z => (x z).num * ((d / (x z).den : ℕ) : ℤ)
  refine ⟨d,fun r => Matrix.of fun i j => w (r,i,j),prod_pos fun z _ => (x z).pos,?_⟩
  intro r p
  let z := (r,p)
  have dvd : (x z).den ∣ d := dvd_prod_of_mem (fun l => (x l).den) (mem_univ z)
  have mul : (d / (x z).den : ℕ) * (x z).den = d := Nat.div_mul_cancel dvd
  have eq : ((x z).num : ℚ) = (x z).den * x z := by
    exact (eq_div_iff (Nat.cast_ne_zero.mpr (x z).den_nz)).mp (x z).num_div_den.symm
      |>.symm.trans (mul_comm _ _)
  change ((w z : ℤ) : ℚ) = d * x z
  unfold w
  rw [Int.cast_mul,eq]
  calc
    _ = ((((d / (x z).den) * (x z).den : ℕ) : ℚ)) * x z := by
      rw [Int.cast_natCast,Nat.cast_mul]
      ring
    _ = _ := by rw [mul]

private theorem matrix_product_expansion :
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ) (i k : Fin n),
    (A * B) i k = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      (if p.2 = q.1 ∧ q.2 = k ∧ i = p.1 then (1 : ℤ) else 0) * (A p.1 p.2 * B q.1 q.2) := by
  intro n A B i k
  have reorder (a b c d : Fin n) :
      (b = c ∧ d = k ∧ i = a) ↔ (d = k ∧ c = b ∧ a = i) := by
    constructor
    · rintro ⟨hbc, hdk, hia⟩
      exact ⟨hdk, hbc.symm, hia.symm⟩
    · rintro ⟨hdk, hcb, hai⟩
      exact ⟨hcb.symm, hdk, hai.symm⟩
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [reorder, ite_mul, one_mul, zero_mul, ite_and,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma evaluate (D : ℕ) (U V W : Fin 22 → Matrix (Fin 3) (Fin 3) ℤ)
    (hb : ∀ a b c d e f,
      ∑ r, U r a b * V r c d * W r e f =
        (D : ℤ) * (if b = c ∧ d = e ∧ f = a then 1 else 0))
    (A B C : Matrix (Fin 3) (Fin 3) ℤ) :
    (D : ℤ) * (A * B * C).trace =
      ∑ r, (∑ i, ∑ j, U r i j * A i j) *
        (∑ i, ∑ j, V r i j * B i j) * (∑ i, ∑ j, W r i j * C i j) := by
  let u := fun r => ∑ p : Fin 3 × Fin 3, U r p.1 p.2 * A p.1 p.2
  let v := fun r => ∑ p : Fin 3 × Fin 3, V r p.1 p.2 * B p.1 p.2
  have out (i k : Fin 3) :
      (D : ℤ) * (A * B) i k = ∑ r, W r k i * u r * v r := by
    rw [matrix_product_expansion]
    have pair (r) : W r k i * u r * v r =
        ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
          W r k i * (U r p.1 p.2 * A p.1 p.2) * (V r q.1 q.2 * B q.1 q.2) := by
      unfold u
      conv_lhs => lhs; rw [mul_sum]
      rw [sum_mul]
      unfold v
      exact sum_congr rfl fun p _ => mul_sum _ _ _
    simp only [pair,mul_sum]
    rw [sum_comm (f := fun r (p : Fin 3 × Fin 3) => ∑ q : Fin 3 × Fin 3,
      W r k i * (U r p.1 p.2 * A p.1 p.2) * (V r q.1 q.2 * B q.1 q.2))]
    apply sum_congr rfl
    intro p _
    rw [sum_comm (f := fun r (q : Fin 3 × Fin 3) => W r k i * (U r p.1 p.2 * A p.1 p.2) *
      (V r q.1 q.2 * B q.1 q.2))]
    apply sum_congr rfl
    intro q _
    rw [← mul_assoc,← hb,sum_mul]
    apply sum_congr rfl
    intro r _
    ring
  have tr : (A*B*C).trace = ∑ k, ∑ i, (A*B) i k * C k i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => Matrix.mul_apply
  have expand (r) : (∑ i, ∑ j, U r i j * A i j) *
      (∑ i, ∑ j, V r i j * B i j) * (∑ i, ∑ j, W r i j * C i j) =
      ∑ i, ∑ j, (W r i j * u r * v r) * C i j := by
    simp only [u,v,Fintype.sum_prod_type]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [tr]
  simp_rw [expand]
  rw [sum_comm (f := fun r i => ∑ j, (W r i j * u r * v r) * C i j),mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (f := fun r j => (W r i j * u r * v r) * C i j),mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc,out,sum_mul]

/-- A projective section criterion for any nine-dimensional target. -/
def H1 : Prop :=
  ∀ T : Submodule ℚ (Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ),
    Module.finrank ℚ T = 9 →
    ((∃ u v : Fin 22 → (Fin 3 × Fin 3) → ℚ,
      T ≤ Submodule.span ℚ (Set.range fun i => Matrix.vecMulVec (u i) (v i))) ↔
    (let Dir := {x : (Fin 3 × Fin 3) → ℚ // (∃ p, x p = 1) ∧ ∀ p, |x p| ≤ 1}
     ∃ (a b : Fin 13 → Dir) (l : Fin 9 → Dir),
      let G := Set.range fun i => Matrix.vecMulVec (a i).val (b i).val
      let M := Submodule.span ℚ G ⊔ T
      M ≤ Submodule.span ℚ (G ∪ {m | m ∈ M ∧ ∃ j y, m = Matrix.vecMulVec (l j).val y})))

/-- The outstanding search uses 13 pairs and 9 left directions. Each
direction has a unit pivot and eight entries in the rational unit interval
[-1,1]. For fixed directions the test is just subspace containment. -/
def H2 : Prop :=
    let T := Submodule.span ℚ (Set.range fun k : Fin 3 × Fin 3 =>
      Matrix.of fun p q : Fin 3 × Fin 3 =>
        if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1 : ℚ) else 0)
    let Dir := {x : (Fin 3 × Fin 3) → ℚ // (∃ p, x p = 1) ∧ ∀ p, |x p| ≤ 1}
    ∃ (a b : Fin 13 → Dir) (l : Fin 9 → Dir),
      let G := Set.range fun i => Matrix.vecMulVec (a i).val (b i).val
      let M := Submodule.span ℚ G ⊔ T
      M ≤ Submodule.span ℚ (G ∪ {m | m ∈ M ∧ ∃ j y, m = Matrix.vecMulVec (l j).val y})

theorem main : H1 → H2 → OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1.H1 := by
  intro compress data
  let slice := fun k : Fin 3 × Fin 3 => Matrix.of fun p q : Fin 3 × Fin 3 =>
    if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1 : ℚ) else 0
  let T := Submodule.span ℚ (Set.range slice)
  obtain ⟨u,v,cover⟩ := (compress T target_dimension).mpr data
  have col (k : Fin 3 × Fin 3) : ∃ c : Fin 22 → ℚ,
      ∑ r, c r • Matrix.vecMulVec (u r) (v r) = slice k :=
    (Submodule.mem_span_range_iff_exists_fun ℚ).mp
      (cover (Submodule.subset_span (Set.mem_range_self k)))
  choose c hc using col
  obtain ⟨d,U,hd,hu⟩ := clear_array u
  obtain ⟨e,V,he,hv⟩ := clear_array v
  obtain ⟨f,W,hf,hw⟩ := clear_array (fun r k => c k r)
  refine ⟨d*e*f,U,V,W,by positivity,evaluate _ U V W ?_⟩
  intro a b i j k l
  have eq := congrArg (fun m : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ =>
    m (a,b) (i,j)) (hc (k,l))
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,
    slice,Matrix.of_apply] at eq
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Int.cast_ite,
    Int.cast_one,Int.cast_zero]
  rw [← eq,mul_sum]
  apply sum_congr rfl
  intro r _
  rw [hu r (a,b),hv r (i,j),hw r (k,l)]
  ring

end OMA.R_aist_rank_3x3_matrix_multiplication_R1_H2_R1_H1_R1
