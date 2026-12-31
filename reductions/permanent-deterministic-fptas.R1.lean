import OMAStatements.S_permanent_deterministic_fptas

-- Reduction permanent-deterministic-fptas.R1 of Deterministic FPTAS for the permanent of nonnegative matrices
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_permanent_deterministic_fptas_R1

open OMA.S_permanent_deterministic_fptas (PolyTimeFun encodeRat encodeInstance)
open Equiv

/- The disjoint-copy method and the integer graph construction are motivated by
   Kudria, Luo and Majid, arXiv:2609.10516, Appendices B and D, including their
   references to Linial, Samorodnitsky and Wigderson, Anari and Rezaei, and Valiant.

   A single comparison suffices at each order 4k. Given a matrix of order n with
   permanent Z, take r copies and write a = rn. Add a copies of the all-ones matrix of order two
   and an identity of order a + 4t. This gives order 4(a+t) and permanent 2^a Z^r.
   The comparison at that order tests Z^r against 2^t up to a factor of 2^b.
   All these queries can be prepared in advance. -/

-- One bit on binary matrices with the diagonal matching and at most three
-- ones per row and column. The machine is given neither the gap parameter b
-- nor a precision. Any fixed power saving in the logarithmic error suffices.
def H1 : Prop :=
  ∃ (c q : ℕ) (f : List Bool → List Bool), PolyTimeFun f ∧
    ∀ (N k b : ℕ), N = 4 * k → (c + 1) * k^q ≤ b^(q + 1) →
    ∀ B : Matrix (Fin N) (Fin N) ℚ, ((∀ i j, B i j = 0 ∨ B i j = 1) ∧ ∀ i, B i i = 1 ∧
      ∃ u v w z, ∀ j, (B i j = 0 ∨ j = i ∨ j = u ∨ j = v) ∧
        (B j i = 0 ∨ j = i ∨ j = w ∨ j = z)) →
    (f (encodeInstance N B 0) = [true] → (2 : ℚ)^k ≤ B.permanent) ∧
    (f (encodeInstance N B 0) ≠ [true] → B.permanent ≤ (2 : ℚ)^(k + b))

-- Integer weights can be represented by binary path gadgets, followed by
-- splitting high degrees and permuting a matching to the diagonal. A false
-- flag allows an identity matrix when the support has no perfect matching.
def H2 : Prop :=
  ∃ h : List Bool → List Bool, PolyTimeFun h ∧
    ∀ (l : ℕ) (W : Matrix (Fin l) (Fin l) ℚ), (∀ i j, ∃ u : ℕ, W i j = (u : ℚ)) →
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (s : Bool),
      h (encodeInstance l W 0) = s :: encodeInstance n A 0 ∧
      ((∀ i j, A i j = 0 ∨ A i j = 1) ∧ ∀ i, A i i = 1 ∧
      ∃ u v w z, ∀ j, (A i j = 0 ∨ j = i ∨ j = u ∨ j = v) ∧
        (A j i = 0 ∨ j = i ∨ j = w ∨ j = z)) ∧
      W.permanent = (if s then (1 : ℚ) else 0) * A.permanent

-- Machine implementation of a specified sequence of string operations.
-- Only polynomial time of the two subroutines is assumed. For fixed c and q
-- the scan length and query orders are polynomial in n and unary m. The
-- integer root can be found by bisection using exact power comparisons.
def H3 : Prop :=
  ∀ (c q : ℕ) (f h : List Bool → List Bool), PolyTimeFun f → PolyTimeFun h →
  ∃ g : List Bool → List Bool, PolyTimeFun g ∧
  ∀ (l : ℕ) (V : Matrix (Fin l) (Fin l) ℚ) (m : ℕ), (∀ i j, 0 ≤ V i j) → 2 ≤ m →
    let d := ∏ i, ∏ j, (V i j).den
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (s : Bool),
    h (encodeInstance l ((d : ℚ) • V) 0) = s :: encodeInstance n A 0 →
    let b := (c + 1) * (4 * m * (n + n * n + 1))^q
    let r := 4 * m * b
    let R := fun t : ℕ =>
      let a := r * n
      let X := Matrix.of fun i j : Fin r × Fin n => if i.1 = j.1 then A i.2 j.2 else 0
      let Y := Matrix.of fun i j : Fin a × Fin 2 => if i.1 = j.1 then (1 : ℚ) else 0
      let e : Fin (a + (a * 2 + (a + 4 * t))) ≃
          ((Fin r × Fin n) ⊕ ((Fin a × Fin 2) ⊕ Fin (a + 4 * t))) :=
        finSumFinEquiv.symm.trans (finProdFinEquiv.symm.sumCongr
          (finSumFinEquiv.symm.trans (finProdFinEquiv.symm.sumCongr (Equiv.refl _))))
      let C := (Matrix.fromBlocks X 0 0
        (Matrix.fromBlocks Y 0 0 (1 : Matrix (Fin (a + 4 * t)) _ ℚ))).submatrix e e
      f (encodeInstance _ C 0) = [true]
    let j := Nat.findGreatest R (r * (n * n + 1))
    let p := Nat.nthRoot r ((4 * m)^r * 2^j)
    g (encodeInstance l V m) =
      encodeRat (((if s then 1 else 0) / (d : ℚ)^l) * ((p : ℚ) / (4 * m)))

lemma per_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ A.permanent :=
  Finset.sum_nonneg fun σ _ => Finset.prod_nonneg fun i _ => hA (σ i) i

-- Only permutations preserving every block contribute a nonzero term.
lemma perm_on_blocks {r n : ℕ} (σ : Perm (Fin r × Fin n))
    (h : ∀ x, (σ x).1 = x.1) :
    ∃ f : Fin r → Perm (Fin n), prodCongrRight f = σ := by
  let g : Fin r → Fin n → Fin n := fun i j => (σ (i, j)).2
  have inj (i : Fin r) : Function.Injective (g i) := by
    intro j k hjk
    have eq : σ (i, j) = σ (i, k) := Prod.ext ((h (i, j)).trans (h (i, k)).symm) hjk
    exact congrArg Prod.snd (σ.injective eq)
  refine ⟨fun i => ofBijective (g i) ⟨inj i, Finite.surjective_of_injective (inj i)⟩, ?_⟩
  ext x : 1
  exact Prod.ext (h x).symm rfl

lemma block_prod {r n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (B : Matrix (Fin r × Fin n) (Fin r × Fin n) ℚ)
    (hB : ∀ i j, B i j = if i.1 = j.1 then A i.2 j.2 else 0) :
    B.permanent = A.permanent ^ r := by
  have hi : Function.Injective (fun f : Fin r → Perm (Fin n) => prodCongrRight f) := by
    intro f g hfg
    funext i
    ext j : 1
    exact congrArg (fun e : Perm (Fin r × Fin n) => (e (i, j)).2) hfg
  symm
  calc
    A.permanent ^ r = ∏ _ : Fin r, ∑ σ : Perm (Fin n), ∏ i, A (σ i) i := by
      simp [Matrix.permanent]
    _ = _ := by
      rw [Fintype.prod_sum, Matrix.permanent]
      apply Fintype.sum_of_injective _ hi
      · intro σ hσ
        by_cases hp : ∀ x, (σ x).1 = x.1
        · exact (hσ (perm_on_blocks σ hp)).elim
        obtain ⟨x, hx⟩ := not_forall.mp hp
        exact Finset.prod_eq_zero (Finset.mem_univ x) ((hB _ _).trans (if_neg hx))
      · intro f
        rw [Fintype.prod_prod_type]
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro j _
        exact ((hB (i, f i j) (i, j)).trans (if_pos rfl)).symm

lemma per_reindex {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (B : Matrix β β ℚ) :
    (B.submatrix e e).permanent = B.permanent := by
  unfold Matrix.permanent
  refine Fintype.sum_equiv e.permCongr _ _ fun σ => Fintype.prod_equiv e _ _ fun i => ?_
  simp [Matrix.submatrix, Equiv.permCongr]

lemma pair_perm {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℚ) (B : Matrix β β ℚ) :
    (Matrix.fromBlocks A 0 0 B).permanent = A.permanent * B.permanent := by
  let join : Perm α × Perm β → Perm (α ⊕ β) := fun p => sumCongr p.1 p.2
  have inj : Function.Injective join := by
    intro p q h
    apply Prod.ext
    · apply Equiv.ext
      intro i
      exact Sum.inl_injective (congrArg (fun e : Perm (α ⊕ β) => e (.inl i)) h)
    · apply Equiv.ext
      intro i
      exact Sum.inr_injective (congrArg (fun e : Perm (α ⊕ β) => e (.inr i)) h)
  have hr (σ : Perm (α ⊕ β))
      (nz : (∏ i, Matrix.fromBlocks A 0 0 B (σ i) i) ≠ 0) : σ ∈ Set.range join := by
    have h₁ : ∀ i : α, ∃ j : α, σ (.inl i) = Sum.inl j := by
      intro i
      cases hi : σ (.inl i) with
      | inl j => exact ⟨j, rfl⟩
      | inr j =>
        exfalso
        apply nz
        apply Finset.prod_eq_zero (Finset.mem_univ (.inl i))
        simp [hi]
    have h₂ : ∀ i : β, ∃ j : β, σ (.inr i) = Sum.inr j := by
      intro i
      cases hi : σ (.inr i) with
      | inr j => exact ⟨j, rfl⟩
      | inl j =>
        exfalso
        apply nz
        apply Finset.prod_eq_zero (Finset.mem_univ (.inr i))
        simp [hi]
    choose f hf using h₁
    choose g hg using h₂
    have fi : Function.Injective f := fun i j h =>
      Sum.inl_injective (σ.injective ((hf i).trans ((congrArg Sum.inl h).trans (hf j).symm)))
    have gi : Function.Injective g := fun i j h =>
      Sum.inr_injective (σ.injective ((hg i).trans ((congrArg Sum.inr h).trans (hg j).symm)))
    refine ⟨(ofBijective f ⟨fi, Finite.surjective_of_injective fi⟩,
      ofBijective g ⟨gi, Finite.surjective_of_injective gi⟩), ?_⟩
    apply Equiv.ext
    rintro (i|i)
    · exact (hf i).symm
    · exact (hg i).symm
  symm
  calc
    _ = ∑ p : Perm α × Perm β, (∏ i, A (p.1 i) i) * ∏ j, B (p.2 j) j := by
      simp only [Matrix.permanent, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      unfold Matrix.permanent
      refine Fintype.sum_of_injective _ inj _ _
        (fun σ hs => Classical.byContradiction fun nz => hs (hr σ nz)) ?_
      intro p
      rw [Fintype.prod_sum_type]
      rfl

lemma pair_ones : (Matrix.of fun _ _ : Fin 2 => (1 : ℚ)).permanent = 2 := by
  simp [Matrix.permanent, Fintype.card_perm]

lemma per_bounds {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (ha : ∀ i j, A i j = 0 ∨ A i j = 1) (hd : ∀ i, A i i = 1) :
    1 ≤ A.permanent ∧ A.permanent ≤ 2^(n * n) := by
  have hpos (i j : Fin n) : 0 ≤ A i j := by rcases ha i j with h|h <;> simp [h]
  constructor
  · unfold Matrix.permanent
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun σ : Perm (Fin n) => ∏ i, A (σ i) i)
      (fun σ _ => Finset.prod_nonneg fun i _ => hpos _ _) (Finset.mem_univ 1)
    simpa [hd] using h
  · calc
      _ ≤ ∑ _ : Perm (Fin n), (1 : ℚ) := by
        apply Finset.sum_le_sum
        intro σ _
        have h := Finset.prod_le_prod (s := Finset.univ) (f := fun i => A (σ i) i)
          (g := fun _ => (1 : ℚ)) (fun i _ => hpos _ _) (fun i _ => by
            rcases ha (σ i) i with h|h <;> simp [h])
        simpa using h
      _ = n.factorial := by simp [Fintype.card_perm]
      _ ≤ 2^(n * n) := by
        rw [pow_mul]
        exact_mod_cast (Nat.factorial_le_pow n).trans
          (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)).le n)

lemma sparse_pair {α β : Type} (A : Matrix α α ℚ) (B : Matrix β β ℚ)
    (hA : ((∀ i j, A i j = 0 ∨ A i j = 1) ∧ ∀ i, A i i = 1 ∧
      ∃ u v w z, ∀ j, (A i j = 0 ∨ j = i ∨ j = u ∨ j = v) ∧
        (A j i = 0 ∨ j = i ∨ j = w ∨ j = z)))
    (hB : ((∀ i j, B i j = 0 ∨ B i j = 1) ∧ ∀ i, B i i = 1 ∧
      ∃ u v w z, ∀ j, (B i j = 0 ∨ j = i ∨ j = u ∨ j = v) ∧
        (B j i = 0 ∨ j = i ∨ j = w ∨ j = z))) :
    let C := Matrix.fromBlocks A 0 0 B
    ((∀ i j, C i j = 0 ∨ C i j = 1) ∧ ∀ i, C i i = 1 ∧
      ∃ u v w z, ∀ j, (C i j = 0 ∨ j = i ∨ j = u ∨ j = v) ∧
        (C j i = 0 ∨ j = i ∨ j = w ∨ j = z)) := by
  intro C
  constructor
  · rintro (i|i) (j|j)
    · exact hA.1 i j
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hB.1 i j
  · rintro (i|i)
    · obtain ⟨hd, u, v, w, z, h⟩ := hA.2 i
      refine ⟨hd, .inl u, .inl v, .inl w, .inl z, ?_⟩
      rintro (j|j)
      · simpa [C] using h j
      · simp [C]
    · obtain ⟨hd, u, v, w, z, h⟩ := hB.2 i
      refine ⟨hd, .inr u, .inr v, .inr w, .inr z, ?_⟩
      rintro (j|j)
      · simp [C]
      · simpa [C] using h j

lemma sparse_copies {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ((∀ i j, A i j = 0 ∨ A i j = 1) ∧ ∀ i, A i i = 1 ∧
      ∃ u v w z, ∀ j, (A i j = 0 ∨ j = i ∨ j = u ∨ j = v) ∧
        (A j i = 0 ∨ j = i ∨ j = w ∨ j = z))) :
    let B := Matrix.of fun i j : Fin r × Fin n => if i.1 = j.1 then A i.2 j.2 else 0
    ((∀ i j, B i j = 0 ∨ B i j = 1) ∧ ∀ i, B i i = 1 ∧
      ∃ u v w z, ∀ j, (B i j = 0 ∨ j = i ∨ j = u ∨ j = v) ∧
        (B j i = 0 ∨ j = i ∨ j = w ∨ j = z)) := by
  intro B
  constructor
  · rintro ⟨x, i⟩ ⟨y, j⟩
    by_cases he : x = y
    · simpa [B, he] using hA.1 i j
    · simp [B, he]
  · rintro ⟨x, i⟩
    obtain ⟨hd, u, v, w, z, h⟩ := hA.2 i
    refine ⟨by simp [B, hd], (x, u), (x, v), (x, w), (x, z), ?_⟩
    rintro ⟨y, j⟩
    by_cases he : x = y
    · subst y
      simpa [B] using h j
    · simp [B, he, Ne.symm he]

lemma sparse_equiv {α β : Type} (e : β ≃ α) (A : Matrix α α ℚ)
    (hA : ((∀ i j, A i j = 0 ∨ A i j = 1) ∧ ∀ i, A i i = 1 ∧
      ∃ u v w z, ∀ j, (A i j = 0 ∨ j = i ∨ j = u ∨ j = v) ∧
        (A j i = 0 ∨ j = i ∨ j = w ∨ j = z))) :
    let B := A.submatrix e e
    ((∀ i j, B i j = 0 ∨ B i j = 1) ∧ ∀ i, B i i = 1 ∧
      ∃ u v w z, ∀ j, (B i j = 0 ∨ j = i ∨ j = u ∨ j = v) ∧
        (B j i = 0 ∨ j = i ∨ j = w ∨ j = z)) := by
  intro B
  refine ⟨fun i j => hA.1 _ _, ?_⟩
  intro i
  obtain ⟨hd, u, v, w, z, h⟩ := hA.2 (e i)
  refine ⟨hd, e.symm u, e.symm v, e.symm w, e.symm z, ?_⟩
  intro j
  simpa [B, e.eq_symm_apply] using h (e j)

lemma sparse_id (n : ℕ) :
    let B := (1 : Matrix (Fin n) (Fin n) ℚ)
    ((∀ i j, B i j = 0 ∨ B i j = 1) ∧ ∀ i, B i i = 1 ∧
      ∃ u v w z, ∀ j, (B i j = 0 ∨ j = i ∨ j = u ∨ j = v) ∧
        (B j i = 0 ∨ j = i ∨ j = w ∨ j = z)) := by
  intro B
  constructor
  · intro i j
    by_cases h : i = j <;> simp [B, h]
  · intro i
    refine ⟨by simp [B], i, i, i, i, ?_⟩
    intro j
    by_cases h : i = j <;> simp [B, h, eq_comm]

lemma sparse_two :
    let B := Matrix.of fun _ _ : Fin 2 => (1 : ℚ)
    ((∀ i j, B i j = 0 ∨ B i j = 1) ∧ ∀ i, B i i = 1 ∧
      ∃ u v w z, ∀ j, (B i j = 0 ∨ j = i ∨ j = u ∨ j = v) ∧
        (B j i = 0 ∨ j = i ∨ j = w ∨ j = z)) := by
  intro B
  refine ⟨fun i j => Or.inr rfl, fun i => ⟨rfl, 0, 1, 0, 1, ?_⟩⟩
  intro j
  fin_cases j <;> simp

-- Padding preserves the degree bound and the given diagonal matching.
lemma pad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ((∀ i j, A i j = 0 ∨ A i j = 1) ∧ ∀ i, A i i = 1 ∧
      ∃ u v w z, ∀ j, (A i j = 0 ∨ j = i ∨ j = u ∨ j = v) ∧
        (A j i = 0 ∨ j = i ∨ j = w ∨ j = z))) (r t : ℕ) :
    let a := r * n
    let X := Matrix.of fun i j : Fin r × Fin n => if i.1 = j.1 then A i.2 j.2 else 0
    let Y := Matrix.of fun i j : Fin a × Fin 2 => if i.1 = j.1 then (1 : ℚ) else 0
    let e : Fin (a + (a * 2 + (a + 4 * t))) ≃
        ((Fin r × Fin n) ⊕ ((Fin a × Fin 2) ⊕ Fin (a + 4 * t))) :=
      finSumFinEquiv.symm.trans (finProdFinEquiv.symm.sumCongr
        (finSumFinEquiv.symm.trans (finProdFinEquiv.symm.sumCongr (Equiv.refl _))))
    let C := (Matrix.fromBlocks X 0 0
      (Matrix.fromBlocks Y 0 0 (1 : Matrix (Fin (a + 4 * t)) _ ℚ))).submatrix e e
    ((∀ i j, C i j = 0 ∨ C i j = 1) ∧ ∀ i, C i i = 1 ∧
      ∃ u v w z, ∀ j, (C i j = 0 ∨ j = i ∨ j = u ∨ j = v) ∧
        (C j i = 0 ∨ j = i ∨ j = w ∨ j = z)) ∧ C.permanent = A.permanent ^ r * 2^a := by
  intro a X Y e C
  constructor
  · apply sparse_equiv
    apply sparse_pair
    · exact sparse_copies A hA
    · apply sparse_pair
      · exact sparse_copies (Matrix.of fun _ _ : Fin 2 => (1 : ℚ)) sparse_two
      · exact sparse_id _
  · have hx : X.permanent = A.permanent ^ r := block_prod A X (fun _ _ => rfl)
    have hy : Y.permanent = (2 : ℚ)^a := by
      rw [block_prod (Matrix.of fun _ _ : Fin 2 => (1 : ℚ)) Y (fun _ _ => rfl), pair_ones]
    unfold C
    rw [per_reindex, pair_perm, pair_perm, hx, hy, Matrix.permanent_one, mul_one]

-- Bernoulli bounds the full gap and one extra bit for rounding the exponent.
lemma error_power {m b : ℕ} (hm : 2 ≤ m) (hb : 0 < b) :
    (2 : ℚ)^(1 + b) ≤ (1 + 1 / (2 * (m : ℚ)))^(4 * m * b) := by
  have hm' : 0 < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  have h : (2 : ℚ) ≤ (1 + 1 / (2 * (m : ℚ)))^(2 * m) := by
    apply le_trans _ (one_add_mul_le_pow (by
      have : 0 < 1 / (2 * (m : ℚ)) := by positivity
      linarith) (2 * m))
    push_cast
    field_simp
    norm_num
  have hr : 4 * m * b = 2 * m * (2 * b) := by ring
  rw [hr, pow_mul]
  exact le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2)
    (show 1 + b ≤ 2 * b by omega)) (pow_le_pow_left₀ (by norm_num) h _)

-- Since Z is at least one, a mesh of 1 / (4m) absorbs the integer root error.
lemma recover {m b r j : ℕ} {Z : ℚ} (hm : 2 ≤ m) (hb : 0 < b) (hr : r = 4 * m * b)
    (hz : 1 ≤ Z) (hl : 2^j ≤ Z^r) (hu : Z^r ≤ 2^(j + 1 + b)) :
    let p := Nat.nthRoot r ((4 * m)^r * 2^j)
    (1 - 1 / (m : ℚ)) * Z ≤ (p : ℚ) / (4 * m) ∧ (p : ℚ) / (4 * m) ≤ Z := by
  intro p
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℚ) := by linarith
  have hz0 : 0 ≤ Z := by linarith
  have hr0 : r ≠ 0 := by
    rw [hr]
    have : 0 < m := by omega
    positivity
  have hlo : (p : ℚ)^r ≤ (4 * (m : ℚ))^r * 2^j := by
    exact_mod_cast (show p^r ≤ (4 * m)^r * 2^j from Nat.pow_nthRoot_le_iff.mpr (Or.inl hr0))
  have hhi : (4 * (m : ℚ))^r * 2^j < ((p : ℚ) + 1)^r := by
    exact_mod_cast Nat.lt_pow_nthRoot_add_one hr0 ((4 * m)^r * 2^j)
  have upper : (p : ℚ) ≤ 4 * m * Z := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hr0).mp
    rw [mul_pow]
    exact hlo.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have low : 4 * m * Z ≤ (1 + 1 / (2 * (m : ℚ))) * ((p : ℚ) + 1) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hr0).mp
    rw [mul_pow, mul_pow (1 + 1 / (2 * (m : ℚ)))]
    have ha : (2 : ℚ)^(1 + b) ≤ (1 + 1 / (2 * (m : ℚ)))^r := hr.symm ▸ error_power hm hb
    calc
      _ ≤ (4 * (m : ℚ))^r * 2^(j + 1 + b) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = 2^(1 + b) * ((4 * (m : ℚ))^r * 2^j) := by rw [add_assoc, pow_add]; ring
      _ ≤ _ := mul_le_mul ha hhi.le (by positivity) (by positivity)
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have hsmall : 1 / (2 * (m : ℚ)) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    have he : 1 / (2 * (m : ℚ)) * p ≤ 2 * Z := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have hfix : (1 - 1 / (m : ℚ)) * Z * (4 * m) = 4 * m * Z - 4 * Z := by field_simp
    rw [hfix]
    linarith
  · rw [div_le_iff₀ (by positivity), mul_comm Z]
    exact upper

-- The final test must fail. The last success (or zero) and its successor
-- bracket the power even if answers in the overlap alternate.
lemma bracket {n r b : ℕ} {Z : ℚ} (hr : 0 < r) (hz : 1 ≤ Z) (hu : Z ≤ 2^(n * n))
    (R : ℕ → Prop) [DecidablePred R]
    (h : ∀ t ≤ r * (n * n + 1), (R t → 2^t ≤ Z^r) ∧ (¬ R t → Z^r ≤ 2^(t + b))) :
    let j := Nat.findGreatest R (r * (n * n + 1))
    2^j ≤ Z^r ∧ Z^r ≤ 2^(j + 1 + b) := by
  intro j
  have hlast : Z^r < 2^(r * (n * n + 1)) := by
    have hz0 : 0 ≤ Z := by linarith
    calc
      _ ≤ ((2 : ℚ)^(n * n))^r := pow_le_pow_left₀ hz0 hu r
      _ = (2 : ℚ)^(r * (n * n)) := by rw [← pow_mul, mul_comm (n * n) r]
      _ < _ := pow_lt_pow_right₀ (by norm_num) (by rw [Nat.mul_add, mul_one]; omega)
  have hj : j ≤ r * (n * n + 1) := Nat.findGreatest_le _
  have hlow : 2^j ≤ Z^r := by
    by_cases hj0 : j = 0
    · rw [hj0, pow_zero]
      exact one_le_pow₀ hz
    exact (h j hj).1 (Nat.findGreatest_of_ne_zero rfl hj0)
  have hj' : j + 1 ≤ r * (n * n + 1) := by
    by_contra! hnot
    have he : j = r * (n * n + 1) := by omega
    rw [he] at hlow
    exact hlast.not_ge hlow
  exact ⟨hlow, (h (j + 1) hj').2 (Nat.findGreatest_is_greatest (Nat.lt_succ_self j) hj')⟩

-- One common budget b covers every padded order queried by the scan.
lemma power_budget {c q n m r b t : ℕ} (hb : b = (c + 1) * (4 * m * (n + n * n + 1))^q)
    (hr : r = 4 * m * b) (ht : t ≤ r * (n * n + 1)) :
    (c + 1) * (r * n + t)^q ≤ b^(q + 1) := by
  have he : r * n + t ≤ 4 * m * (n + n * n + 1) * b := by
    calc
      _ ≤ r * n + r * (n * n + 1) := Nat.add_le_add_left ht _
      _ = _ := by rw [hr]; ring
  calc
    _ ≤ (c + 1) * (4 * m * (n + n * n + 1) * b)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he q)
    _ = b^(q + 1) := by rw [mul_pow, ← mul_assoc, ← hb, pow_succ, mul_comm]

lemma clear_rows {l : ℕ} (V : Matrix (Fin l) (Fin l) ℚ) (hV : ∀ i j, 0 ≤ V i j) :
    let d := ∏ i, ∏ j, (V i j).den
    0 < d ∧ ∀ i j, ∃ u : ℕ, ((d : ℚ) • V) i j = (u : ℚ) := by
  intro d
  constructor
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (V i j).den_pos
  intro i j
  have hd : (V i j).den ∣ d :=
    dvd_trans (Finset.dvd_prod_of_mem (fun k => (V i k).den) (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem (fun k => ∏ t, (V k t).den) (Finset.mem_univ i))
  obtain ⟨k, hk⟩ := hd
  refine ⟨k * (V i j).num.natAbs, ?_⟩
  rw [hk, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_natAbs,
    abs_of_nonneg (Rat.num_nonneg.mpr (hV i j)), mul_comm _ (k : ℚ), mul_assoc, Rat.den_mul_eq_num]

lemma recover_scale {l : ℕ} (V : Matrix (Fin l) (Fin l) ℚ) (d : ℕ) (hd : 0 < d)
    {s Z : ℚ} (hs : ((d : ℚ) • V).permanent = s * Z) :
    V.permanent = (s / (d : ℚ)^l) * Z := by
  rw [Matrix.permanent_smul, Fintype.card_fin] at hs
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm]
  exact hs

lemma cancel_pad {a b t : ℕ} {P Z : ℚ} (he : P = Z * 2^a) {x : Prop}
    (hx : (x → 2^(a + t) ≤ P) ∧ (¬ x → P ≤ 2^(a + t + b))) :
    (x → 2^t ≤ Z) ∧ (¬ x → Z ≤ 2^(t + b)) := by
  rw [he, add_assoc, pow_add, pow_add (2 : ℚ) a, mul_comm Z] at hx
  have hpow : (0 : ℚ) < 2^a := by positivity
  exact ⟨fun h => (mul_le_mul_iff_right₀ hpow).mp (hx.1 h),
    fun h => (mul_le_mul_iff_right₀ hpow).mp (hx.2 h)⟩

lemma estimate {c q n m : ℕ} {f : List Bool → List Bool}
    (hf : ∀ (N k b : ℕ), N = 4 * k → (c + 1) * k^q ≤ b^(q + 1) →
    ∀ B : Matrix (Fin N) (Fin N) ℚ, ((∀ i j, B i j = 0 ∨ B i j = 1) ∧ ∀ i, B i i = 1 ∧
      ∃ u v w z, ∀ j, (B i j = 0 ∨ j = i ∨ j = u ∨ j = v) ∧
        (B j i = 0 ∨ j = i ∨ j = w ∨ j = z)) →
    (f (encodeInstance N B 0) = [true] → (2 : ℚ)^k ≤ B.permanent) ∧
    (f (encodeInstance N B 0) ≠ [true] → B.permanent ≤ (2 : ℚ)^(k + b)))
    (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ((∀ i j, A i j = 0 ∨ A i j = 1) ∧ ∀ i, A i i = 1 ∧
      ∃ u v w z, ∀ j, (A i j = 0 ∨ j = i ∨ j = u ∨ j = v) ∧
        (A j i = 0 ∨ j = i ∨ j = w ∨ j = z))) (hm : 2 ≤ m) :
    let b := (c + 1) * (4 * m * (n + n * n + 1))^q
    let r := 4 * m * b
    let R := fun t : ℕ =>
      let a := r * n
      let X := Matrix.of fun i j : Fin r × Fin n => if i.1 = j.1 then A i.2 j.2 else 0
      let Y := Matrix.of fun i j : Fin a × Fin 2 => if i.1 = j.1 then (1 : ℚ) else 0
      let e : Fin (a + (a * 2 + (a + 4 * t))) ≃
          ((Fin r × Fin n) ⊕ ((Fin a × Fin 2) ⊕ Fin (a + 4 * t))) :=
        finSumFinEquiv.symm.trans (finProdFinEquiv.symm.sumCongr
          (finSumFinEquiv.symm.trans (finProdFinEquiv.symm.sumCongr (Equiv.refl _))))
      let C := (Matrix.fromBlocks X 0 0
        (Matrix.fromBlocks Y 0 0 (1 : Matrix (Fin (a + 4 * t)) _ ℚ))).submatrix e e
      f (encodeInstance _ C 0) = [true]
    let j := Nat.findGreatest R (r * (n * n + 1))
    let p := Nat.nthRoot r ((4 * m)^r * 2^j)
    (1 - 1 / (m : ℚ)) * A.permanent ≤ (p : ℚ) / (4 * m) ∧ (p : ℚ) / (4 * m) ≤ A.permanent := by
  intro b r R j p
  have hm0 : 0 < m := by omega
  have hb : 0 < b := by unfold b; positivity
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨hz, hu⟩ := per_bounds A hA.1 (fun i => (hA.2 i).1)
  have h : ∀ t ≤ r * (n * n + 1), (R t → 2^t ≤ A.permanent^r) ∧
      (¬ R t → A.permanent^r ≤ 2^(t + b)) := by
    intro t ht
    have he := pad A hA r t
    have hk : (c + 1) * (r * n + t)^q ≤ b^(q + 1) := power_budget rfl rfl ht
    have hx := hf (r * n + (r * n * 2 + (r * n + 4 * t))) (r * n + t) b (by ring) hk _ he.1
    exact cancel_pad (a := r * n) (b := b) (t := t) he.2 hx
  have hw := bracket hr hz hu R h
  exact recover (j := j) hm hb rfl hz hw.1 hw.2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_permanent_deterministic_fptas.main := by
  rintro ⟨c, q, f, hf, hgap⟩ ⟨h, hh, hencode⟩ hwrap
  obtain ⟨g, hg, hout⟩ := hwrap c q f h hf hh
  refine ⟨g, hg, ?_⟩
  intro l V m hV hm
  let d := ∏ i, ∏ j, (V i j).den
  obtain ⟨hd, hw⟩ := clear_rows V hV
  obtain ⟨n, A, s, he, hA, hs⟩ := hencode l ((d : ℚ) • V) hw
  have heq := hout l V m hV hm n A s he
  have happrox := estimate hgap A hA hm
  let D := (if s then (1 : ℚ) else 0) / (d : ℚ)^l
  have hD : 0 ≤ D := by unfold D; split <;> positivity
  have hv : V.permanent = D * A.permanent := recover_scale V d hd hs
  refine ⟨_, heq, ?_, ?_⟩
  · rw [hv, mul_left_comm]
    exact mul_le_mul_of_nonneg_left happrox.1 hD
  · apply le_trans (mul_le_mul_of_nonneg_left happrox.2 hD)
    rw [← hv]
    exact le_mul_of_one_le_left (per_nonneg hV)
      (le_add_of_nonneg_right (by positivity))

end OMA.R_permanent_deterministic_fptas_R1
