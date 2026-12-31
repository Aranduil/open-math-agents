import OMAStatements.S_fox_trapezoidal_conjecture_alternating_knots

-- Reduction fox-trapezoidal-conjecture-alternating-knots.R1 of Fox trapezoidal conjecture for alternating knots
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_fox_trapezoidal_conjecture_alternating_knots_R1

open Polynomial
open OMA.S_fox_trapezoidal_conjecture_alternating_knots
  (nextSeg IsPlanarDiagram IsAlternatingDiagram alexanderEntry alexanderPoly IsTrapezoidal)

-- Settled classical theorem (Seifert 1934, Torres 1953, Crowell 1959):
-- Palindromicity of the Alexander polynomial of every planar alternating knot diagram (n >= 3).
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (o u : Fin n → Fin (2 * n)) (pos : Fin n → Bool),
    3 ≤ n → IsAlternatingDiagram hn o u pos →
    let P := alexanderPoly o u pos
    ∀ k : ℕ, k ≤ P.natDegree - P.natTrailingDegree →
      P.coeff (P.natTrailingDegree + k) = P.coeff (P.natDegree - k)

-- Settled theorem (Ozsvath-Szabo 2003, Jong 2009):
-- Fox's trapezoidal conjecture for genus-2 alternating knots (Alexander span hi - lo = 4, n >= 5).
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (o u : Fin n → Fin (2 * n)) (pos : Fin n → Bool),
    5 ≤ n → IsAlternatingDiagram hn o u pos →
    let P := alexanderPoly o u pos
    let lo := P.natTrailingDegree
    P.natDegree - lo = 4 →
    (|P.coeff lo| < |P.coeff (lo + 1)| ∧ |P.coeff (lo + 1)| ≤ |P.coeff (lo + 2)|) ∨
    (|P.coeff lo| = |P.coeff (lo + 1)| ∧ |P.coeff (lo + 1)| = |P.coeff (lo + 2)|)

-- Open core (Fox 1962):
-- Half-range left-plateau existence for genus >= 3 alternating knots (even span d >= 6, n >= 7).
def H3 : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (o u : Fin n → Fin (2 * n)) (pos : Fin n → Bool),
    7 ≤ n → IsAlternatingDiagram hn o u pos →
    let P := alexanderPoly o u pos
    let lo := P.natTrailingDegree
    let d := P.natDegree - lo
    6 ≤ d → Even d →
    ∃ m : ℕ, m ≤ d / 2 ∧
      (∀ k : ℕ, k < m → |P.coeff (lo + k)| < |P.coeff (lo + k + 1)|) ∧
      (∀ k : ℕ, m ≤ k → k ≤ d / 2 → |P.coeff (lo + k)| = |P.coeff (lo + m)|)

section Helpers

/-! ### Part 1: Normalization Theorem `|(alexanderPoly o u pos).eval 1| = 1` -/

private def underArc {n : ℕ} (u : Fin n → Fin (2 * n)) (c : Fin n) : Fin n :=
  ⟨(u c).val / 2, by have := (u c).isLt; omega⟩

private lemma underArc_bijective {n : ℕ} {o u : Fin n → Fin (2 * n)}
    (hbij : Function.Bijective (Sum.elim o u)) (hu : ∀ c : Fin n, Odd (u c).val) :
    Function.Bijective (underArc u) := by
  have hinj : Function.Injective (underArc u) := by
    intro c1 c2 h
    have hv : (u c1).val / 2 = (u c2).val / 2 := congrArg Fin.val h
    obtain ⟨k1, hk1⟩ := hu c1
    obtain ⟨k2, hk2⟩ := hu c2
    have heq_val : (u c1).val = (u c2).val := by omega
    have heq_u : u c1 = u c2 := Fin.ext heq_val
    have hsum : Sum.elim o u (Sum.inr c1) = Sum.elim o u (Sum.inr c2) := heq_u
    exact Sum.inr.inj (hbij.1 hsum)
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

private def succFin {n : ℕ} (hn : 1 ≤ n) (x : Fin n) : Fin n :=
  ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩

private lemma succFin_bijective {n : ℕ} (hn : 1 ≤ n) : Function.Bijective (succFin hn) := by
  have hinj : Function.Injective (succFin hn) := by
    intro x y h
    have hv : (x.val + 1) % n = (y.val + 1) % n := congrArg Fin.val h
    apply Fin.ext
    have hx := x.isLt
    have hy := y.isLt
    by_cases hx1 : x.val + 1 < n <;> by_cases hy1 : y.val + 1 < n
    · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hv; omega
    · have hy_eq : y.val + 1 = n := by omega
      rw [Nat.mod_eq_of_lt hx1, hy_eq, Nat.mod_self] at hv; omega
    · have hx_eq : x.val + 1 = n := by omega
      rw [hx_eq, Nat.mod_self, Nat.mod_eq_of_lt hy1] at hv; omega
    · omega
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

private lemma eval_one_alexanderEntry {n : ℕ} (hn : 1 ≤ n) (o u : Fin n → Fin (2 * n))
    (pos : Fin n → Bool) (c a : Fin n) :
    (alexanderEntry o u pos c a).eval 1 =
      (if pos c then (1 : ℤ) else -1) *
        ((if a = underArc u c then (1 : ℤ) else 0) -
         (if a = succFin hn (underArc u c) then (1 : ℤ) else 0)) := by
  unfold alexanderEntry
  have h1 : (a.val = (u c).val / 2) ↔ a = underArc u c := by
    constructor
    · intro h; exact Fin.ext h
    · intro h; exact congrArg Fin.val h
  have h2 : (a.val = ((u c).val / 2 + 1) % n) ↔ a = succFin hn (underArc u c) := by
    constructor
    · intro h; exact Fin.ext h
    · intro h; exact congrArg Fin.val h
  cases pos c <;> simp [h1, h2] <;> split_ifs <;> simp

private lemma det_row_elim_matrix {m : ℕ} (r0 : Fin m) :
    (Matrix.of fun (i j : Fin m) =>
      if i = r0 then (-1 : ℤ) else if i = j then 1 else 0).det = -1 := by
  let E : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of fun i j => if i = r0 then (-1 : ℤ) else if i = j then 1 else 0
  let p : Equiv.Perm (Fin m) := Equiv.swap ⟨0, Fin.pos r0⟩ r0
  let E' : Matrix (Fin m) (Fin m) ℤ := E.submatrix p p
  have hdet_eq : E'.det = E.det := by
    rw [Matrix.det_submatrix_equiv_self]
  have htri : E'.BlockTriangular id := by
    intro i j hij
    change E (p i) (p j) = 0
    have hi0 : i ≠ ⟨0, Fin.pos r0⟩ := by
      intro h
      subst h
      exact Nat.not_lt_zero j.val hij
    have hpi : p i ≠ r0 := by
      intro h
      have h0 : p ⟨0, Fin.pos r0⟩ = r0 := Equiv.swap_apply_left _ _
      exact hi0 (p.injective (h.trans h0.symm))
    have hpij : p i ≠ p j := fun h => ne_of_gt hij (p.injective h)
    simp [E, hpi, hpij]
  have hdet' : E'.det = -1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    rw [Finset.prod_eq_single ⟨0, Fin.pos r0⟩]
    · change E (p ⟨0, Fin.pos r0⟩) (p ⟨0, Fin.pos r0⟩) = -1
      have h0 : p ⟨0, Fin.pos r0⟩ = r0 := Equiv.swap_apply_left _ _
      simp [E, h0]
    · intro i _ hi0
      change E (p i) (p i) = 1
      have hpi : p i ≠ r0 := by
        intro h
        have h0 : p ⟨0, Fin.pos r0⟩ = r0 := Equiv.swap_apply_left _ _
        exact hi0 (p.injective (h.trans h0.symm))
      simp [E, hpi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hdet_eq, hdet']

private lemma alexanderPoly_eval_one {n : ℕ} (hn : 1 ≤ n) {o u : Fin n → Fin (2 * n)}
    {pos : Fin n → Bool}
    (hbij : Function.Bijective (Sum.elim o u)) (hu : ∀ c : Fin n, Odd (u c).val) :
    |(alexanderPoly o u pos).eval 1| = 1 := by
  by_cases hn1 : n = 1
  · subst hn1
    unfold alexanderPoly
    have : IsEmpty (Fin (1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
    have hdet : (Matrix.of fun (r a : Fin (1 - 1)) =>
        alexanderEntry o u pos ⟨r.val + 1, by have := r.isLt; omega⟩
          ⟨a.val + 1, by have := a.isLt; omega⟩).det = 1 := Matrix.det_isEmpty
    rw [hdet]; simp
  have hn2 : 2 ≤ n := by omega
  let σ : Fin n ≃ Fin n := Equiv.ofBijective (underArc u) (underArc_bijective hbij hu)
  let N : Matrix (Fin n) (Fin n) ℤ := fun c a =>
    (if a = σ c then (1 : ℤ) else 0) - (if a = succFin hn (σ c) then (1 : ℤ) else 0)
  let s : Fin (n - 1) → ℤ := fun r =>
    if pos ⟨r.val + 1, by have := r.isLt; omega⟩ then 1 else -1
  let A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
    Matrix.of fun r a => N ⟨r.val + 1, by have := r.isLt; omega⟩ ⟨a.val + 1, by have := a.isLt; omega⟩
  have heval : (alexanderPoly o u pos).eval 1 = (∏ r : Fin (n - 1), s r) * A.det := by
    unfold alexanderPoly
    have hmap := RingHom.map_det (Polynomial.evalRingHom (1 : ℤ))
      (Matrix.of fun (r a : Fin (n - 1)) =>
        alexanderEntry o u pos ⟨r.val + 1, by have := r.isLt; omega⟩
          ⟨a.val + 1, by have := a.isLt; omega⟩)
    change (Polynomial.evalRingHom (1 : ℤ)) _ = _
    rw [hmap]
    have hmat : (Polynomial.evalRingHom (1 : ℤ)).mapMatrix
        (Matrix.of fun (r a : Fin (n - 1)) =>
          alexanderEntry o u pos ⟨r.val + 1, by have := r.isLt; omega⟩
            ⟨a.val + 1, by have := a.isLt; omega⟩) =
        Matrix.diagonal s * A := by
      ext r a
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Polynomial.coe_evalRingHom, Matrix.diagonal_mul, A, N, s]
      exact eval_one_alexanderEntry hn o u pos _ _
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  have hs_abs : |∏ r : Fin (n - 1), s r| = 1 := by
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro r _
    dsimp only [s]
    split_ifs <;> norm_num
  rw [heval, abs_mul, hs_abs, one_mul]
  -- Prove |A.det| = 1
  have hcol_zero : ∀ a : Fin n, ∑ c : Fin n, N c a = 0 := by
    intro a
    simp only [N, Finset.sum_sub_distrib]
    have hsum1 : (∑ c : Fin n, if a = σ c then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single (σ.symm a)]
      · simp
      · intro c _ hc
        rw [if_neg]
        intro h
        exact hc (by rw [← σ.symm_apply_apply c, ← h])
      · intro h; exact absurd (Finset.mem_univ _) h
    let τ_succ : Fin n ≃ Fin n := Equiv.ofBijective (succFin hn) (succFin_bijective hn)
    have hsum2 : (∑ c : Fin n, if a = succFin hn (σ c) then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single (σ.symm (τ_succ.symm a))]
      · change (if a = τ_succ (σ (σ.symm (τ_succ.symm a))) then (1 : ℤ) else 0) = 1
        simp
      · intro c _ hc
        rw [if_neg]
        intro h
        have h' : a = τ_succ (σ c) := h
        apply hc
        rw [h', τ_succ.symm_apply_apply, σ.symm_apply_apply]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, hsum2, sub_self]
  -- Define row-index map from Fin (n - 1) into Fin n missing c0 = σ.symm 0
  let z : Fin n := ⟨0, by omega⟩
  let c0 : Fin n := σ.symm z
  -- The upper-triangular target matrix U (indexed by Fin (n - 1))
  let U : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
    Matrix.of fun x a => N (σ.symm ⟨x.val + 1, by have := x.isLt; omega⟩)
      ⟨a.val + 1, by have := a.isLt; omega⟩
  have hU_det : U.det = 1 := by
    have htri : U.BlockTriangular id := by
      intro x a hax
      change N (σ.symm ⟨x.val + 1, by have := x.isLt; omega⟩) ⟨a.val + 1, by have := a.isLt; omega⟩ = 0
      dsimp only [N]
      rw [σ.apply_symm_apply]
      have hax' : a.val < x.val := hax
      have hne1 : (⟨a.val + 1, by have := a.isLt; omega⟩ : Fin n) ≠ ⟨x.val + 1, by have := x.isLt; omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : (⟨a.val + 1, by have := a.isLt; omega⟩ : Fin n) ≠
          succFin hn ⟨x.val + 1, by have := x.isLt; omega⟩ := by
        intro h
        have hv : a.val + 1 = (x.val + 1 + 1) % n := congrArg Fin.val h
        have hx := x.isLt
        have ha := a.isLt
        by_cases hlt : x.val + 2 < n
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show x.val + 1 + 1 = n by omega, Nat.mod_self] at hv; omega
      rw [if_neg hne1, if_neg hne2, sub_self]
    rw [Matrix.det_of_isUpperTriangular htri]
    apply Finset.prod_eq_one
    intro x _
    change N (σ.symm ⟨x.val + 1, by have := x.isLt; omega⟩) ⟨x.val + 1, by have := x.isLt; omega⟩ = 1
    dsimp only [N]
    rw [σ.apply_symm_apply, if_pos rfl]
    have hne : (⟨x.val + 1, by have := x.isLt; omega⟩ : Fin n) ≠
        succFin hn ⟨x.val + 1, by have := x.isLt; omega⟩ := by
      intro h
      have hv : x.val + 1 = (x.val + 1 + 1) % n := congrArg Fin.val h
      have hx := x.isLt
      by_cases hlt : x.val + 2 < n
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have heq : x.val + 2 = n := by omega
        rw [show x.val + 1 + 1 = n by omega, Nat.mod_self] at hv; omega
    rw [if_neg hne, sub_zero]
  by_cases hc0 : c0 = z
  · -- c0 = 0: rows of A are already a permutation of rows of U
    have hne0 : ∀ x : Fin (n - 1), (σ.symm ⟨x.val + 1, by have := x.isLt; omega⟩).val ≠ 0 := by
      intro x h0
      have heq : σ.symm ⟨x.val + 1, by have := x.isLt; omega⟩ = c0 := by
        rw [hc0]; exact Fin.ext h0
      have := σ.symm.injective heq
      have := congrArg Fin.val this
      dsimp only [z] at this
      omega
    let f : Fin (n - 1) → Fin (n - 1) := fun x =>
      ⟨(σ.symm ⟨x.val + 1, by have := x.isLt; omega⟩).val - 1, by
        have hlt := (σ.symm ⟨x.val + 1, by have := x.isLt; omega⟩).isLt
        have hpos := hne0 x
        omega⟩
    have hf_inj : Function.Injective f := by
      intro x1 x2 h
      have hv : (σ.symm ⟨x1.val + 1, by have := x1.isLt; omega⟩).val - 1 =
          (σ.symm ⟨x2.val + 1, by have := x2.isLt; omega⟩).val - 1 := congrArg Fin.val h
      have h1 := hne0 x1
      have h2 := hne0 x2
      have hval : (σ.symm ⟨x1.val + 1, by have := x1.isLt; omega⟩).val =
          (σ.symm ⟨x2.val + 1, by have := x2.isLt; omega⟩).val := by omega
      have hfin := σ.symm.injective (Fin.ext hval)
      have hfin' := congrArg Fin.val hfin
      dsimp at hfin'
      exact Fin.ext (by omega)
    let p : Equiv.Perm (Fin (n - 1)) := Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
    have hUA : U = A.submatrix p id := by
      ext x a
      change N (σ.symm ⟨x.val + 1, _⟩) _ = N ⟨(f x).val + 1, _⟩ _
      have hpos := hne0 x
      congr 1
      apply Fin.ext
      dsimp only [f]
      omega
    rw [hUA, Matrix.det_permute] at hU_det
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hp | hp
    · simp only [hp, Units.val_one, Int.cast_one, one_mul] at hU_det
      rw [hU_det]; norm_num
    · simp only [hp, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hU_det
      have hA : A.det = -1 := by omega
      rw [hA]; norm_num
  · -- c0 ≠ 0: apply row-elimination matrix E at r0 = c0 - 1
    have hc0_pos : 0 < c0.val := by
      have : c0.val ≠ 0 := fun h => hc0 (Fin.ext h)
      omega
    let r0 : Fin (n - 1) := ⟨c0.val - 1, by have := c0.isLt; omega⟩
    let E : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
      Matrix.of fun i j => if i = r0 then (-1 : ℤ) else if i = j then 1 else 0
    have hEA_entry : ∀ r a : Fin (n - 1),
        (E * A) r a =
          if r = r0 then N z ⟨a.val + 1, by have := a.isLt; omega⟩
          else N ⟨r.val + 1, by have := r.isLt; omega⟩ ⟨a.val + 1, by have := a.isLt; omega⟩ := by
      intro r a
      rw [Matrix.mul_apply]
      by_cases hrr0 : r = r0
      · subst hrr0
        simp only [E, Matrix.of_apply, ↓reduceIte, neg_one_mul, Finset.sum_neg_distrib]
        have htot := hcol_zero ⟨a.val + 1, by have := a.isLt; omega⟩
        have hsplit : ∑ c : Fin n, N c ⟨a.val + 1, by have := a.isLt; omega⟩ =
            N z ⟨a.val + 1, by have := a.isLt; omega⟩ +
              ∑ k : Fin (n - 1), A k a := by
          have hfin : (Finset.univ : Finset (Fin n)) =
              insert z (Finset.univ.image fun k : Fin (n - 1) => (⟨k.val + 1, by have := k.isLt; omega⟩ : Fin n)) := by
            ext c
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
            by_cases hc : c.val = 0
            · left; exact Fin.ext hc
            · right; exact ⟨⟨c.val - 1, by have := c.isLt; omega⟩, Fin.ext (by dsimp; omega)⟩
          rw [hfin, Finset.sum_insert]
          · congr 1
            rw [Finset.sum_image]
            · rfl
            · intro k1 _ k2 _ hk
              have hk' := congrArg Fin.val hk
              dsimp at hk'
              exact Fin.ext (by omega)
          · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            intro k hk
            have := congrArg Fin.val hk
            dsimp only [z] at this
            omega
        rw [hsplit] at htot
        linarith
      · simp only [E, Matrix.of_apply, if_neg hrr0]
        rw [Finset.sum_eq_single r]
        · simp [A]
        · intro k _ hkr; simp [Ne.symm hkr]
        · intro h; exact absurd (Finset.mem_univ _) h
    -- Map each x : Fin (n - 1) to the row of E * A holding N (σ.symm (x + 1))
    let f : Fin (n - 1) → Fin (n - 1) := fun x =>
      let c := σ.symm ⟨x.val + 1, by have := x.isLt; omega⟩
      if c = z then r0 else ⟨c.val - 1, by have := c.isLt; omega⟩
    have hnec0 : ∀ x : Fin (n - 1), σ.symm ⟨x.val + 1, by have := x.isLt; omega⟩ ≠ c0 := by
      intro x h
      have := σ.symm.injective h
      have := congrArg Fin.val this
      dsimp only [z] at this
      omega
    have hf_inj : Function.Injective f := by
      intro x1 x2 h
      dsimp only [f] at h
      set c1 := σ.symm ⟨x1.val + 1, by have := x1.isLt; omega⟩
      set c2 := σ.symm ⟨x2.val + 1, by have := x2.isLt; omega⟩
      have h1 : c1 ≠ c0 := hnec0 x1
      have h2 : c2 ≠ c0 := hnec0 x2
      by_cases hz1 : c1 = z <;> by_cases hz2 : c2 = z
      · have heq : c1 = c2 := hz1.trans hz2.symm
        have hfin := σ.symm.injective heq
        have hfin' := congrArg Fin.val hfin
        dsimp at hfin'
        exact Fin.ext (by omega)
      · rw [if_pos hz1, if_neg hz2] at h
        have hv : c0.val - 1 = c2.val - 1 := congrArg Fin.val h
        have hc2_pos : 0 < c2.val := by
          have : c2.val ≠ 0 := fun h0 => hz2 (Fin.ext h0)
          omega
        exact absurd (Fin.ext (by omega) : c2 = c0) h2
      · rw [if_neg hz1, if_pos hz2] at h
        have hv : c1.val - 1 = c0.val - 1 := congrArg Fin.val h
        have hc1_pos : 0 < c1.val := by
          have : c1.val ≠ 0 := fun h0 => hz1 (Fin.ext h0)
          omega
        exact absurd (Fin.ext (by omega) : c1 = c0) h1
      · rw [if_neg hz1, if_neg hz2] at h
        have hv : c1.val - 1 = c2.val - 1 := congrArg Fin.val h
        have hc1_pos : 0 < c1.val := by
          have : c1.val ≠ 0 := fun h0 => hz1 (Fin.ext h0)
          omega
        have hc2_pos : 0 < c2.val := by
          have : c2.val ≠ 0 := fun h0 => hz2 (Fin.ext h0)
          omega
        have heq : c1 = c2 := Fin.ext (by omega)
        have hfin := σ.symm.injective heq
        have hfin' := congrArg Fin.val hfin
        dsimp at hfin'
        exact Fin.ext (by omega)
    let p : Equiv.Perm (Fin (n - 1)) :=
      Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
    have hUEA : U = (E * A).submatrix p id := by
      ext x a
      change N (σ.symm ⟨x.val + 1, _⟩) _ = (E * A) (f x) a
      rw [hEA_entry]
      set c := σ.symm ⟨x.val + 1, by have := x.isLt; omega⟩
      have hne : c ≠ c0 := hnec0 x
      by_cases hcz : c = z
      · have hfx : f x = r0 := by simp [f, c, hcz]
        rw [if_pos hfx, hcz]
      · have hfx_val : (f x).val = c.val - 1 := by simp [f, c, hcz]
        have hfx_ne : f x ≠ r0 := by
          intro h
          have hv : c.val - 1 = c0.val - 1 := by rw [← hfx_val, h]
          have hc_pos : 0 < c.val := by
            have : c.val ≠ 0 := fun h0 => hcz (Fin.ext h0)
            omega
          exact hne (Fin.ext (by omega))
        rw [if_neg hfx_ne]
        congr 1
        apply Fin.ext
        have hc_pos : 0 < c.val := by
          have : c.val ≠ 0 := fun h0 => hcz (Fin.ext h0)
          omega
        change c.val = (f x).val + 1
        omega
    rw [hUEA, Matrix.det_permute, Matrix.det_mul, det_row_elim_matrix r0] at hU_det
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hp | hp
    · simp only [hp, Units.val_one, Int.cast_one, one_mul, neg_one_mul] at hU_det
      have hA : A.det = -1 := by omega
      rw [hA]; norm_num
    · simp only [hp, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_one_mul, neg_neg] at hU_det
      rw [hU_det]; norm_num

private lemma alexanderPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) {o u : Fin n → Fin (2 * n)}
    {pos : Fin n → Bool}
    (hbij : Function.Bijective (Sum.elim o u)) (hu : ∀ c : Fin n, Odd (u c).val) :
    alexanderPoly o u pos ≠ 0 := by
  intro h0
  have h1 := alexanderPoly_eval_one hn (pos := pos) hbij hu
  rw [h0] at h1
  simp at h1

private lemma eval_one_sub_eval_neg_one_even (P : Polynomial ℤ) :
    Even (P.eval 1 - P.eval (-1)) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add]
    have hrew : p.eval 1 + q.eval 1 - (p.eval (-1) + q.eval (-1)) =
        (p.eval 1 - p.eval (-1)) + (q.eval 1 - q.eval (-1)) := by ring
    rw [hrew]
    exact ihp.add ihq
  | monomial k a =>
    simp only [Polynomial.eval_monomial, one_pow, mul_one]
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one, sub_self]
      exact ⟨0, rfl⟩
    · rw [hm, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, mul_neg_one, sub_neg_eq_add]
      exact ⟨a, rfl⟩

private lemma alexanderPoly_eval_neg_one_odd {n : ℕ} (hn : 1 ≤ n) {o u : Fin n → Fin (2 * n)}
    {pos : Fin n → Bool}
    (hbij : Function.Bijective (Sum.elim o u)) (hu : ∀ c : Fin n, Odd (u c).val) :
    Odd ((alexanderPoly o u pos).eval (-1)) := by
  have h1 := alexanderPoly_eval_one hn (pos := pos) hbij hu
  obtain ⟨k, hk⟩ := eval_one_sub_eval_neg_one_even (alexanderPoly o u pos)
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h1 with hpos | hneg
  · exact ⟨-k, by linarith⟩
  · exact ⟨-k - 1, by linarith⟩

/-! ### Part 2: Degree Bound `natDegree (alexanderPoly o u pos) ≤ n - 1` -/

private lemma alexanderEntry_natDegree_le_one {n : ℕ} (o u : Fin n → Fin (2 * n))
    (pos : Fin n → Bool) (c a : Fin n) :
    (alexanderEntry o u pos c a).natDegree ≤ 1 := by
  unfold alexanderEntry
  have h1X : ((1 : Polynomial ℤ) - X).natDegree ≤ 1 := by
    calc ((1 : Polynomial ℤ) - X).natDegree
        ≤ max (1 : Polynomial ℤ).natDegree (X : Polynomial ℤ).natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ 1 := by simp
  have hterm1 : (if a.val = (o c).val / 2 then (1 - X : Polynomial ℤ) else 0).natDegree ≤ 1 := by
    split_ifs <;> [exact h1X; simp]
  have hterm2 : (if pos c then
      (if a.val = (u c).val / 2 then (X : Polynomial ℤ) else 0) +
      (if a.val = ((u c).val / 2 + 1) % n then (-1 : Polynomial ℤ) else 0)
    else
      (if a.val = (u c).val / 2 then (-1 : Polynomial ℤ) else 0) +
      (if a.val = ((u c).val / 2 + 1) % n then (X : Polynomial ℤ) else 0)).natDegree ≤ 1 := by
    cases pos c <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · split_ifs <;> simp
      · split_ifs <;> simp
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · split_ifs <;> simp
      · split_ifs <;> simp
  exact le_trans (Polynomial.natDegree_add_le _ _) (max_le hterm1 hterm2)

private lemma alexanderPoly_natDegree_le {n : ℕ} (o u : Fin n → Fin (2 * n))
    (pos : Fin n → Bool) :
    (alexanderPoly o u pos).natDegree ≤ n - 1 := by
  unfold alexanderPoly
  rw [Matrix.det_apply]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  let Q : Polynomial ℤ := ∏ i : Fin (n - 1),
      alexanderEntry o u pos ⟨(σ i).val + 1, by have := (σ i).isLt; omega⟩
        ⟨i.val + 1, by have := i.isLt; omega⟩
  change ((Equiv.Perm.sign σ : ℤ) • Q).natDegree ≤ n - 1
  have hsmul : ((Equiv.Perm.sign σ : ℤ) • Q).natDegree ≤ Q.natDegree := by
    rw [zsmul_eq_mul]
    calc _ ≤ ((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ).natDegree + Q.natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ 0 + Q.natDegree := by
            have hc : (((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ)).natDegree = 0 :=
              Polynomial.natDegree_intCast _
            omega
      _ = Q.natDegree := zero_add _
  refine le_trans hsmul ?_
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc (∑ i : Fin (n - 1), (alexanderEntry o u pos _ _).natDegree)
      ≤ ∑ _i : Fin (n - 1), 1 := Finset.sum_le_sum (fun i _ => alexanderEntry_natDegree_le_one o u pos _ _)
    _ = n - 1 := by simp

/-! ### Part 3: Unconditional Small-Crossing Discharge (`n = 1` and `n = 2`) -/

private lemma isTrapezoidal_monomial (k : ℕ) (c : ℤ) (hc : c ≠ 0) :
    IsTrapezoidal (C c * X ^ k) := by
  refine ⟨k, k, k, k, ?_, ?_, ?_, ?_, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_⟩
  · intro i hi; rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  · intro i hi; rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]; exact hc
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]; exact hc
  · intro i _ h; omega
  · intro i h1 h2
    have hik : i = k := by omega
    subst hik
    rfl
  · intro i _ h; omega

private lemma isTrapezoidal_of_le_two {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 2)
    (o u : Fin n → Fin (2 * n)) (pos : Fin n → Bool) :
    IsTrapezoidal (alexanderPoly o u pos) := by
  by_cases hn1 : n = 1
  · subst hn1
    unfold alexanderPoly
    have : IsEmpty (Fin (1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
    have hdet : (Matrix.of fun (r a : Fin (1 - 1)) =>
        alexanderEntry o u pos ⟨r.val + 1, by have := r.isLt; omega⟩
          ⟨a.val + 1, by have := a.isLt; omega⟩).det = 1 := Matrix.det_isEmpty
    rw [hdet]
    simpa using isTrapezoidal_monomial 0 1 one_ne_zero
  · have hneq2 : n = 2 := by omega
    subst hneq2
    unfold alexanderPoly
    have hdet : (Matrix.of fun (r a : Fin (2 - 1)) =>
        alexanderEntry o u pos ⟨r.val + 1, by have := r.isLt; omega⟩
          ⟨a.val + 1, by have := a.isLt; omega⟩).det =
        alexanderEntry o u pos ⟨1, by omega⟩ ⟨1, by omega⟩ := Matrix.det_fin_one _
    rw [hdet]
    unfold alexanderEntry
    have hi : (o ⟨1, by omega⟩).val / 2 = 0 ∨ (o ⟨1, by omega⟩).val / 2 = 1 := by
      have := (o ⟨1, by omega⟩).isLt; omega
    have hj : (u ⟨1, by omega⟩).val / 2 = 0 ∨ (u ⟨1, by omega⟩).val / 2 = 1 := by
      have := (u ⟨1, by omega⟩).isLt; omega
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> cases pos ⟨1, by omega⟩ <;>
      simp only [hi, hj, Bool.false_eq_true, ↓reduceIte, Nat.mod_self, zero_add]
    · -- i=0, j=0, k=1, pos=false: X
      have h1 : (1 : ℕ) = 0 ↔ False := by decide
      simp only [h1, ↓reduceIte, zero_add]
      simpa using isTrapezoidal_monomial 1 1 one_ne_zero
    · -- i=0, j=0, k=1, pos=true: -1
      have h1 : (1 : ℕ) = 0 ↔ False := by decide
      simp only [h1, ↓reduceIte, zero_add]
      simpa using isTrapezoidal_monomial 0 (-1) (by decide)
    · -- i=0, j=1, k=0, pos=false: -1
      have h1 : (1 : ℕ) = 0 ↔ False := by decide
      simp only [h1, ↓reduceIte, zero_add, add_zero]
      simpa using isTrapezoidal_monomial 0 (-1) (by decide)
    · -- i=0, j=1, k=0, pos=true: X
      have h1 : (1 : ℕ) = 0 ↔ False := by decide
      simp only [h1, ↓reduceIte, zero_add, add_zero]
      simpa using isTrapezoidal_monomial 1 1 one_ne_zero
    · -- i=1, j=0, k=1, pos=false: (1 - X) + X = 1
      have h1 : (1 : ℕ) = 0 ↔ False := by decide
      simp only [h1, ↓reduceIte, zero_add]
      have hrew : (1 - X : Polynomial ℤ) + X = C 1 * X ^ 0 := by simp
      rw [hrew]
      exact isTrapezoidal_monomial 0 1 one_ne_zero
    · -- i=1, j=0, k=1, pos=true: (1 - X) + (-1) = -X
      have h1 : (1 : ℕ) = 0 ↔ False := by decide
      simp only [h1, ↓reduceIte, zero_add]
      have hrew : (1 - X : Polynomial ℤ) + (-1) = C (-1) * X ^ 1 := by simp; ring
      rw [hrew]
      exact isTrapezoidal_monomial 1 (-1) (by decide)
    · -- i=1, j=1, k=0, pos=false: (1 - X) + (-1) = -X
      have h1 : (1 : ℕ) = 0 ↔ False := by decide
      simp only [h1, ↓reduceIte, add_zero]
      have hrew : (1 - X : Polynomial ℤ) + (-1) = C (-1) * X ^ 1 := by simp; ring
      rw [hrew]
      exact isTrapezoidal_monomial 1 (-1) (by decide)
    · -- i=1, j=1, k=0, pos=true: (1 - X) + X = 1
      have h1 : (1 : ℕ) = 0 ↔ False := by decide
      simp only [h1, ↓reduceIte, add_zero]
      have hrew : (1 - X : Polynomial ℤ) + X = C 1 * X ^ 0 := by simp
      rw [hrew]
      exact isTrapezoidal_monomial 0 1 one_ne_zero

/-! ### Part 4: Palindromicity, Even Span, Genus-1 Discharge, and Half-Range Reduction -/

private lemma eval_one_eq_sum_span {P : Polynomial ℤ} (_hP : P ≠ 0) :
    P.eval 1 = ∑ k ∈ Finset.range (P.natDegree - P.natTrailingDegree + 1),
      P.coeff (P.natTrailingDegree + k) := by
  have hle : P.natTrailingDegree ≤ P.natDegree := Polynomial.natTrailingDegree_le_natDegree P
  rw [Polynomial.eval_eq_sum_range]
  simp only [one_pow, mul_one]
  have hsplit : ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i =
      ∑ i ∈ Finset.range P.natTrailingDegree, P.coeff i +
      ∑ k ∈ Finset.range (P.natDegree - P.natTrailingDegree + 1), P.coeff (P.natTrailingDegree + k) := by
    rw [show P.natDegree + 1 = P.natTrailingDegree + (P.natDegree - P.natTrailingDegree + 1) by omega,
        Finset.sum_range_add]
  rw [hsplit]
  have hzero : ∑ i ∈ Finset.range P.natTrailingDegree, P.coeff i = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (Finset.mem_range.mp hi)
  rw [hzero, zero_add]

private lemma even_span_of_palindromic_eval_one {P : Polynomial ℤ}
    (hP : P ≠ 0) (heval1 : |P.eval 1| = 1)
    (hpal : ∀ k : ℕ, k ≤ P.natDegree - P.natTrailingDegree →
      P.coeff (P.natTrailingDegree + k) = P.coeff (P.natDegree - k)) :
    Even (P.natDegree - P.natTrailingDegree) := by
  have hle : P.natTrailingDegree ≤ P.natDegree := Polynomial.natTrailingDegree_le_natDegree P
  rcases Nat.even_or_odd (P.natDegree - P.natTrailingDegree) with hev | ⟨m, hm⟩
  · exact hev
  · exfalso
    have hev_eval : Even (P.eval 1) := by
      rw [eval_one_eq_sum_span hP, hm]
      have hlen : 2 * m + 1 + 1 = (m + 1) + (m + 1) := by omega
      rw [hlen, Finset.sum_range_add]
      have hsym : ∑ x ∈ Finset.range (m + 1), P.coeff (P.natTrailingDegree + (m + 1 + x)) =
          ∑ k ∈ Finset.range (m + 1), P.coeff (P.natTrailingDegree + k) := by
        refine Finset.sum_bij (fun x _ => m - x) ?_ ?_ ?_ ?_
        · intro x hx
          have := Finset.mem_range.mp hx
          exact Finset.mem_range.mpr (by omega)
        · intro x1 hx1 x2 hx2 h
          have := Finset.mem_range.mp hx1
          have := Finset.mem_range.mp hx2
          omega
        · intro k hk
          have := Finset.mem_range.mp hk
          exact ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro x hx
          have hx' := Finset.mem_range.mp hx
          have hp := hpal (m - x) (by omega)
          rw [hp]
          congr 1
          omega
      rw [hsym]
      exact ⟨∑ k ∈ Finset.range (m + 1), P.coeff (P.natTrailingDegree + k), rfl⟩
    obtain ⟨t, ht⟩ := hev_eval
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp heval1 with hpos | hneg <;> omega

private lemma isTrapezoidal_of_palindromic_half {P : Polynomial ℤ}
    (hP : P ≠ 0)
    (hpal : ∀ k : ℕ, k ≤ P.natDegree - P.natTrailingDegree →
      P.coeff (P.natTrailingDegree + k) = P.coeff (P.natDegree - k))
    (heven : Even (P.natDegree - P.natTrailingDegree))
    {m : ℕ} (hm : m ≤ (P.natDegree - P.natTrailingDegree) / 2)
    (hinc : ∀ k : ℕ, k < m →
      |P.coeff (P.natTrailingDegree + k)| < |P.coeff (P.natTrailingDegree + k + 1)|)
    (hconst : ∀ k : ℕ, m ≤ k → k ≤ (P.natDegree - P.natTrailingDegree) / 2 →
      |P.coeff (P.natTrailingDegree + k)| = |P.coeff (P.natTrailingDegree + m)|) :
    IsTrapezoidal P := by
  set lo := P.natTrailingDegree
  set hi := P.natDegree
  have hle : lo ≤ hi := Polynomial.natTrailingDegree_le_natDegree P
  obtain ⟨g, hg⟩ := heven
  have hg_div : (hi - lo) / 2 = g := by omega
  have hmg : m ≤ g := by omega
  refine ⟨lo, hi, lo + m, hi - m, ?_, ?_, ?_, ?_, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro i hi_lt
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi_lt
  · intro i hi_gt
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hi_gt
  · change P.trailingCoeff ≠ 0
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP
  · rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  · intro i hlo hlt
    have hk := hinc (i - lo) (by omega)
    rwa [show lo + (i - lo) = i by omega] at hk
  · intro i h1 h2
    by_cases hleft : i ≤ lo + g
    · have hk := hconst (i - lo) (by omega) (by omega)
      rwa [show lo + (i - lo) = i by omega] at hk
    · have hp := hpal (hi - i) (by omega)
      rw [show hi - (hi - i) = i by omega] at hp
      rw [← hp]
      exact hconst (hi - i) (by omega) (by omega)
  · intro i h1 h2
    have hk := hinc (hi - (i + 1)) (by omega)
    have hp1 := hpal (hi - (i + 1)) (by omega)
    have hp2 := hpal (hi - (i + 1) + 1) (by omega)
    rw [show hi - (hi - (i + 1)) = i + 1 by omega] at hp1
    rw [show hi - (hi - (i + 1) + 1) = i by omega] at hp2
    rw [← hp1, ← hp2]
    rwa [show lo + (hi - (i + 1)) + 1 = lo + (hi - (i + 1) + 1) by omega] at hk

private lemma isTrapezoidal_of_palindromic_span_le_two {P : Polynomial ℤ}
    (hP : P ≠ 0) (heval1 : |P.eval 1| = 1)
    (hpal : ∀ k : ℕ, k ≤ P.natDegree - P.natTrailingDegree →
      P.coeff (P.natTrailingDegree + k) = P.coeff (P.natDegree - k))
    (hspan : P.natDegree - P.natTrailingDegree ≤ 2) :
    IsTrapezoidal P := by
  have heven := even_span_of_palindromic_eval_one hP heval1 hpal
  have hle : P.natTrailingDegree ≤ P.natDegree := Polynomial.natTrailingDegree_le_natDegree P
  by_cases h0 : P.natDegree - P.natTrailingDegree = 0
  · refine isTrapezoidal_of_palindromic_half hP hpal heven (m := 0) (by omega) ?_ ?_
    · intro k hk; omega
    · intro k _ hk
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
  · have h2 : P.natDegree - P.natTrailingDegree = 2 := by
      obtain ⟨g, hg⟩ := heven; omega
    have hsum : P.eval 1 = 2 * P.coeff P.natTrailingDegree + P.coeff (P.natTrailingDegree + 1) := by
      rw [eval_one_eq_sum_span hP, h2]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      have hp2 := hpal 0 (by omega)
      rw [add_zero, Nat.sub_zero] at hp2
      rw [show P.natTrailingDegree + 2 = P.natDegree by omega, ← hp2]
      simp only [add_zero]
      ring
    have ha0_ne : P.coeff P.natTrailingDegree ≠ 0 := by
      change P.trailingCoeff ≠ 0
      exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP
    have ha1_ge : |P.coeff P.natTrailingDegree| ≤ |P.coeff (P.natTrailingDegree + 1)| := by
      rw [hsum] at heval1
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp heval1 with hpos | hneg <;>
        rcases le_or_gt 0 (P.coeff P.natTrailingDegree) with hge | hlt
      · have h1 : P.coeff (P.natTrailingDegree + 1) = 1 - 2 * P.coeff P.natTrailingDegree := by omega
        rw [h1, abs_of_nonneg hge, abs_of_nonpos (by omega)]; omega
      · have h1 : P.coeff (P.natTrailingDegree + 1) = 1 - 2 * P.coeff P.natTrailingDegree := by omega
        rw [h1, abs_of_neg hlt, abs_of_nonneg (by omega)]; omega
      · have h1 : P.coeff (P.natTrailingDegree + 1) = -1 - 2 * P.coeff P.natTrailingDegree := by omega
        rw [h1, abs_of_nonneg hge, abs_of_nonpos (by omega)]; omega
      · have h1 : P.coeff (P.natTrailingDegree + 1) = -1 - 2 * P.coeff P.natTrailingDegree := by omega
        rw [h1, abs_of_neg hlt, abs_of_nonneg (by omega)]; omega
    by_cases heq : |P.coeff P.natTrailingDegree| = |P.coeff (P.natTrailingDegree + 1)|
    · refine isTrapezoidal_of_palindromic_half hP hpal heven (m := 0) (by omega) ?_ ?_
      · intro k hk; omega
      · intro k _ hk
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · rfl
        · simpa using heq.symm
    · have hlt : |P.coeff P.natTrailingDegree| < |P.coeff (P.natTrailingDegree + 1)| := by omega
      refine isTrapezoidal_of_palindromic_half hP hpal heven (m := 1) (by omega) ?_ ?_
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        simpa using hlt
      · intro k h1 h2'
        have hk1 : k = 1 := by omega
        subst hk1
        rfl

private lemma isTrapezoidal_of_genus_two {P : Polynomial ℤ}
    (hP : P ≠ 0)
    (hpal : ∀ k : ℕ, k ≤ P.natDegree - P.natTrailingDegree →
      P.coeff (P.natTrailingDegree + k) = P.coeff (P.natDegree - k))
    (hspan : P.natDegree - P.natTrailingDegree = 4)
    (hg2 : (|P.coeff P.natTrailingDegree| < |P.coeff (P.natTrailingDegree + 1)| ∧
            |P.coeff (P.natTrailingDegree + 1)| ≤ |P.coeff (P.natTrailingDegree + 2)|) ∨
           (|P.coeff P.natTrailingDegree| = |P.coeff (P.natTrailingDegree + 1)| ∧
            |P.coeff (P.natTrailingDegree + 1)| = |P.coeff (P.natTrailingDegree + 2)|)) :
    IsTrapezoidal P := by
  have heven : Even (P.natDegree - P.natTrailingDegree) := ⟨2, by omega⟩
  rcases hg2 with ⟨h01, h12⟩ | ⟨h01, h12⟩
  · by_cases h12_eq : |P.coeff (P.natTrailingDegree + 1)| = |P.coeff (P.natTrailingDegree + 2)|
    · refine isTrapezoidal_of_palindromic_half hP hpal heven (m := 1) (by omega) ?_ ?_
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        simpa using h01
      · intro k h1 h2
        have hk12 : k = 1 ∨ k = 2 := by omega
        rcases hk12 with rfl | rfl
        · rfl
        · exact h12_eq.symm
    · have h12_lt : |P.coeff (P.natTrailingDegree + 1)| < |P.coeff (P.natTrailingDegree + 2)| := by omega
      refine isTrapezoidal_of_palindromic_half hP hpal heven (m := 2) (by omega) ?_ ?_
      · intro k hk
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · simpa using h01
        · simpa [add_assoc] using h12_lt
      · intro k h1 h2
        have hk2 : k = 2 := by omega
        subst hk2
        rfl
  · refine isTrapezoidal_of_palindromic_half hP hpal heven (m := 0) (by omega) ?_ ?_
    · intro k hk; omega
    · intro k _ h2
      have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk012 with rfl | rfl | rfl
      · rfl
      · simpa using h01.symm
      · simpa using (h01.trans h12).symm

end Helpers

theorem main : H1 → H2 → H3 → type_of% @OMA.S_fox_trapezoidal_conjecture_alternating_knots.main := by
  intro h1 h2 h3 n hn o u pos hdiag
  by_cases hn2 : n ≤ 2
  · exact isTrapezoidal_of_le_two hn hn2 o u pos
  have hn3 : 3 ≤ n := by omega
  have hP : alexanderPoly o u pos ≠ 0 := alexanderPoly_ne_zero hn hdiag.1 hdiag.2.2.1
  have heval1 : |(alexanderPoly o u pos).eval 1| = 1 := alexanderPoly_eval_one hn hdiag.1 hdiag.2.2.1
  have hdeg : (alexanderPoly o u pos).natDegree ≤ n - 1 := alexanderPoly_natDegree_le o u pos
  have hpal := h1 n hn o u pos hn3 hdiag
  have heven := even_span_of_palindromic_eval_one hP heval1 hpal
  set P := alexanderPoly o u pos
  set d := P.natDegree - P.natTrailingDegree
  by_cases hd2 : d ≤ 2
  · exact isTrapezoidal_of_palindromic_span_le_two hP heval1 hpal hd2
  by_cases hd4 : d = 4
  · have hn5 : 5 ≤ n := by omega
    exact isTrapezoidal_of_genus_two hP hpal hd4 (h2 n hn o u pos hn5 hdiag hd4)
  · have hd6 : 6 ≤ d := by
      obtain ⟨g, hg⟩ := heven
      omega
    have hn7 : 7 ≤ n := by omega
    obtain ⟨m, hm, hinc, hconst⟩ := h3 n hn o u pos hn7 hdiag hd6 heven
    exact isTrapezoidal_of_palindromic_half hP hpal heven hm hinc hconst

end OMA.R_fox_trapezoidal_conjecture_alternating_knots_R1
