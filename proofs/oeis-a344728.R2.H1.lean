import OMAReductions.R_oeis_a344728_R2


/-!
# Tree quiver Euler forms, BGP sink reflections, and Coxeter automorphism `τ`

For any finite loop-free quiver `Q` on `Fin n` represented by its antisymmetric
arrow predicate `arr : Fin n → Fin n → Bool` (with `arr i j = true` meaning an
arrow `i → j`), the twice-Euler bilinear form on `ℤ^n` is:
  `bilin Q x y = 2 * ∑ i, x i * y i - 2 * ∑ i, ∑ j, (if arr i j then x i * y j else 0)`.

When `k` is a sink of `Q` (`∀ j, arr k j = false`), the simple reflection
`s_k` preserves the bilinear form identically:
  `bilin (flipAt k Q) (reflVec Q k x) (reflVec Q k y) = bilin Q x y`.
-/

namespace TreeQuiver

/-- A finite simple oriented graph (quiver without loops or multiple edges). -/
structure FinQuiver (n : ℕ) where
  arr : Fin n → Fin n → Bool
  loopless : ∀ i, arr i i = false
  antisym : ∀ i j, arr i j = true → arr j i = false

/-- Reverse all arrows incident to vertex `k`. -/
def flipAt {n : ℕ} (k : Fin n) (Q : FinQuiver n) : FinQuiver n where
  arr i j := if i = k ∨ j = k then Q.arr j i else Q.arr i j
  loopless i := by
    by_cases h : i = k <;> simp [h, Q.loopless]
  antisym i j h := by
    by_cases hik : i = k ∨ j = k
    · have hjk : j = k ∨ i = k := hik.symm
      simp only [hik, hjk, ↓reduceIte] at h ⊢
      exact Q.antisym j i h
    · have hjk : ¬(j = k ∨ i = k) := fun hc => hik hc.symm
      simp only [hik, hjk, ↓reduceIte] at h ⊢
      exact Q.antisym i j h

lemma flipAt_invol {n : ℕ} (k : Fin n) (Q : FinQuiver n) :
    flipAt k (flipAt k Q) = Q := by
  cases Q with | mk arr ll as =>
  simp only [flipAt, FinQuiver.mk.injEq]
  funext i j
  by_cases h : i = k ∨ j = k
  · have h' : j = k ∨ i = k := h.symm
    simp [h, h']
  · have h' : ¬(j = k ∨ i = k) := fun hc => h hc.symm
    simp [h]

def isSink {n : ℕ} (Q : FinQuiver n) (k : Fin n) : Prop :=
  ∀ j, Q.arr k j = false

def isSource {n : ℕ} (Q : FinQuiver n) (k : Fin n) : Prop :=
  ∀ i, Q.arr i k = false

lemma isSource_flipAt_of_isSink {n : ℕ} (Q : FinQuiver n) (k : Fin n)
    (hk : isSink Q k) : isSource (flipAt k Q) k := by
  intro i
  simp [flipAt, hk i]

lemma isSink_flipAt_of_isSource {n : ℕ} (Q : FinQuiver n) (k : Fin n)
    (hk : isSource Q k) : isSink (flipAt k Q) k := by
  intro j
  simp [flipAt, hk j]

/-- Twice the Euler matrix entry `E_Q(e_i, e_j)`. -/
def eulMat {n : ℕ} (Q : FinQuiver n) (i j : Fin n) : ℤ :=
  if i = j then 2 else if Q.arr i j then -2 else 0

/-- Twice the Euler bilinear form on `Fin n → ℤ`. -/
def bilin {n : ℕ} (Q : FinQuiver n) (x y : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * y j * eulMat Q i j

/-- Standard basis vector `e_i`. -/
def stdBasis {n : ℕ} (i : Fin n) : Fin n → ℤ :=
  fun j => if j = i then 1 else 0

lemma bilin_stdBasis {n : ℕ} (Q : FinQuiver n) (i j : Fin n) :
    bilin Q (stdBasis i) (stdBasis j) = eulMat Q i j := by
  simp [bilin, stdBasis]

/-- Symmetrized Cartan matrix entry `⟨e_i, e_j⟩ + ⟨e_j, e_i⟩`. -/
def cartan {n : ℕ} (Q : FinQuiver n) (i j : Fin n) : ℤ :=
  eulMat Q i j + eulMat Q j i

lemma cartan_flipAt {n : ℕ} (k : Fin n) (Q : FinQuiver n) (i j : Fin n) :
    cartan (flipAt k Q) i j = cartan Q i j := by
  simp only [cartan, eulMat, flipAt]
  by_cases h : i = k ∨ j = k
  · have h' : j = k ∨ i = k := h.symm
    simp only [h, h', ↓reduceIte]
    omega
  · have h' : ¬(j = k ∨ i = k) := fun hc => h hc.symm
    simp [h, h']

/-- Simple reflection `s_k` on vectors, using the underlying graph of `Q`. -/
def reflVec {n : ℕ} (Q : FinQuiver n) (k : Fin n) (x : Fin n → ℤ) : Fin n → ℤ :=
  fun i => if i = k then -x k + ∑ j : Fin n, (if Q.arr j k ∨ Q.arr k j then x j else 0) else x i

lemma reflVec_eq_flipAt {n : ℕ} (Q : FinQuiver n) (k : Fin n) (x : Fin n → ℤ) :
    reflVec (flipAt k Q) k x = reflVec Q k x := by
  funext i
  simp only [reflVec, flipAt]
  split_ifs with h
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases h' : Q.arr k j = true ∨ Q.arr j k = true <;> simp [or_comm] at h' ⊢
  · rfl

end TreeQuiver

namespace TreeQuiver

lemma reflVec_invol {n : ℕ} (Q : FinQuiver n) (k : Fin n) (x : Fin n → ℤ) :
    reflVec Q k (reflVec Q k x) = x := by
  funext i
  simp only [reflVec]
  by_cases hi : i = k
  · subst hi
    simp only [↓reduceIte]
    have hsum :
        (∑ j : Fin n, if Q.arr j i = true ∨ Q.arr i j = true
          then (if j = i then -x i + ∑ m, if Q.arr m i = true ∨ Q.arr i m = true then x m else 0
                else x j)
          else 0) =
        ∑ j : Fin n, if Q.arr j i = true ∨ Q.arr i j = true then x j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = i
      · subst hji; simp [Q.loopless]
      · simp [hji]
    rw [hsum]
    ring
  · simp [hi]

/-- Inner product with `stdBasis k` under the symmetrized Cartan form. -/
def symBilin {n : ℕ} (Q : FinQuiver n) (x y : Fin n → ℤ) : ℤ :=
  bilin Q x y + bilin Q y x

lemma reflVec_eq_sub {n : ℕ} (Q : FinQuiver n) (k : Fin n) (x : Fin n → ℤ) :
    reflVec Q k x = fun i => x i - (if i = k then (2 * x k - ∑ j : Fin n,
      (if Q.arr j k ∨ Q.arr k j then x j else 0)) else 0) := by
  funext i
  simp only [reflVec]
  split_ifs with h
  · subst h; ring
  · ring

lemma bilin_stdBasis_right {n : ℕ} (Q : FinQuiver n) (x : Fin n → ℤ) (k : Fin n) :
    bilin Q x (stdBasis k) = ∑ i : Fin n, x i * eulMat Q i k := by
  simp [bilin, stdBasis]

lemma bilin_stdBasis_left {n : ℕ} (Q : FinQuiver n) (k : Fin n) (y : Fin n → ℤ) :
    bilin Q (stdBasis k) y = ∑ j : Fin n, y j * eulMat Q k j := by
  simp [bilin, stdBasis]

lemma bilin_sink_left {n : ℕ} (Q : FinQuiver n) (k : Fin n) (hk : isSink Q k)
    (y : Fin n → ℤ) :
    bilin Q (stdBasis k) y = 2 * y k := by
  rw [bilin_stdBasis_left]
  have h : ∀ j : Fin n, y j * eulMat Q k j = if j = k then 2 * y k else 0 := by
    intro j
    by_cases hj : j = k
    · subst hj; simp [eulMat]; ring
    · simp [eulMat, hj, Ne.symm hj, hk j]
  simp [h]

lemma bilin_sink_right {n : ℕ} (Q : FinQuiver n) (k : Fin n) (hk : isSink Q k)
    (x : Fin n → ℤ) :
    bilin Q x (stdBasis k) = 2 * x k - 2 * ∑ i : Fin n, (if Q.arr i k then x i else 0) := by
  rw [bilin_stdBasis_right]
  have h : ∀ i : Fin n, x i * eulMat Q i k =
      (if i = k then 2 * x k else 0) - 2 * (if Q.arr i k then x i else 0) := by
    intro i
    by_cases hi : i = k
    · subst hi; simp [eulMat, Q.loopless]; ring
    · by_cases ha : Q.arr i k = true
      · simp [eulMat, hi, ha]; ring
      · simp [eulMat, hi, ha]
  simp [h, Finset.sum_sub_distrib, Finset.mul_sum]

lemma bilin_flipAt_sink {n : ℕ} (Q : FinQuiver n) (k : Fin n) (hk : isSink Q k)
    (x y : Fin n → ℤ) :
    bilin (flipAt k Q) (reflVec Q k x) (reflVec Q k y) = bilin Q x y := by
  set x' := reflVec Q k x
  set y' := reflVec Q k y
  set Sx : ℤ := ∑ i ∈ Finset.univ.erase k, x i * eulMat Q i k
  set Sy : ℤ := ∑ j ∈ Finset.univ.erase k, y j * eulMat Q j k
  have hx_k : 2 * x' k = -2 * x k - Sx := by
    have hsum : Sx = -2 * ∑ i : Fin n, (if Q.arr i k then x i else 0) := by
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k)]
      have h0 : (if Q.arr k k then x k else 0) = 0 := by simp [Q.loopless]
      rw [h0, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ k := Finset.ne_of_mem_erase hi
      by_cases ha : Q.arr i k = true
      · simp [eulMat, hne, ha]; ring
      · simp [eulMat, hne, ha]
    simp only [x', reflVec, ↓reduceIte]
    have hsum2 : (∑ j : Fin n, if Q.arr j k = true ∨ Q.arr k j = true then x j else 0) =
        ∑ j : Fin n, if Q.arr j k = true then x j else 0 := by
      apply Finset.sum_congr rfl; intro j _; simp [hk j]
    rw [hsum2]; omega
  have hy_k : 2 * y' k = -2 * y k - Sy := by
    have hsum : Sy = -2 * ∑ j : Fin n, (if Q.arr j k then y j else 0) := by
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k)]
      have h0 : (if Q.arr k k then y k else 0) = 0 := by simp [Q.loopless]
      rw [h0, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hne : j ≠ k := Finset.ne_of_mem_erase hj
      by_cases ha : Q.arr j k = true
      · simp [eulMat, hne, ha]; ring
      · simp [eulMat, hne, ha]
    simp only [y', reflVec, ↓reduceIte]
    have hsum2 : (∑ j : Fin n, if Q.arr j k = true ∨ Q.arr k j = true then y j else 0) =
        ∑ j : Fin n, if Q.arr j k = true then y j else 0 := by
      apply Finset.sum_congr rfl; intro j _; simp [hk j]
    rw [hsum2]; omega
  have split_sum (f : Fin n → Fin n → ℤ) :
      ∑ i : Fin n, ∑ j : Fin n, f i j =
        f k k + (∑ j ∈ Finset.univ.erase k, f k j) +
        (∑ i ∈ Finset.univ.erase k, f i k) +
        ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, f i j := by
    have h1 : ∀ i, ∑ j : Fin n, f i j = f i k + ∑ j ∈ Finset.univ.erase k, f i j := by
      intro i; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    simp_rw [h1]
    rw [Finset.sum_add_distrib]
    rw [← Finset.add_sum_erase Finset.univ (fun i => f i k) (Finset.mem_univ k)]
    rw [← Finset.add_sum_erase Finset.univ (fun i => ∑ j ∈ Finset.univ.erase k, f i j) (Finset.mem_univ k)]
    ring
  have hLHS : bilin (flipAt k Q) x' y' =
      2 * x' k * y' k + x' k * Sy +
      ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, x i * y j * eulMat Q i j := by
    simp only [bilin]
    rw [split_sum]
    have hkk : x' k * y' k * eulMat (flipAt k Q) k k = 2 * x' k * y' k := by
      simp [eulMat]; ring
    have hrow : ∑ j ∈ Finset.univ.erase k, x' k * y' j * eulMat (flipAt k Q) k j = x' k * Sy := by
      simp only [Sy, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hne : j ≠ k := Finset.ne_of_mem_erase hj
      simp only [y', reflVec, hne, ↓reduceIte, eulMat, flipAt, Ne.symm hne, true_or]
      ring
    have hcol : ∑ i ∈ Finset.univ.erase k, x' i * y' k * eulMat (flipAt k Q) i k = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i ≠ k := Finset.ne_of_mem_erase hi
      simp [eulMat, flipAt, hne, hk i]
    have hrest : ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
          x' i * y' j * eulMat (flipAt k Q) i j =
        ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, x i * y j * eulMat Q i j := by
      apply Finset.sum_congr rfl
      intro i hi
      have hni : i ≠ k := Finset.ne_of_mem_erase hi
      apply Finset.sum_congr rfl
      intro j hj
      have hnj : j ≠ k := Finset.ne_of_mem_erase hj
      simp [x', y', reflVec, eulMat, flipAt, hni, hnj]
    rw [hkk, hrow, hcol, hrest]; ring
  have hRHS : bilin Q x y =
      2 * x k * y k + y k * Sx +
      ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, x i * y j * eulMat Q i j := by
    simp only [bilin]
    rw [split_sum]
    have hkk : x k * y k * eulMat Q k k = 2 * x k * y k := by simp [eulMat]; ring
    have hrow : ∑ j ∈ Finset.univ.erase k, x k * y j * eulMat Q k j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hne : j ≠ k := Finset.ne_of_mem_erase hj
      simp [eulMat, Ne.symm hne, hk j]
    have hcol : ∑ i ∈ Finset.univ.erase k, x i * y k * eulMat Q i k = y k * Sx := by
      simp only [Sx, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hkk, hrow, hcol]; ring
  rw [hLHS, hRHS]
  have hdiff : 2 * (2 * x' k * y' k + x' k * Sy - (2 * x k * y k + y k * Sx)) = 0 := by
    linear_combination (2 * y' k + Sy) * hx_k + (-2 * x k - Sx) * hy_k
  omega

end TreeQuiver


/-!
# Polynomial uniqueness from value at 1 and derivative

For rational polynomials `p, q : ℚ[X]`, if `p.eval 1 = q.eval 1` and
`p.derivative = q.derivative`, then `p = q`.
This is the ODE uniqueness step showing `chamberPoly` and `activePoly`
are orientation-independent once their values at `1` and their derivatives agree.
-/

namespace PolyODE

open Polynomial

lemma eq_of_derivative_eq_of_eval_eq {p q : ℚ[X]} {x : ℚ}
    (hd : p.derivative = q.derivative) (hx : p.eval x = q.eval x) : p = q := by
  have hsub : (p - q).derivative = 0 := by
    rw [derivative_sub, hd, sub_self]
  have hconst : p - q = C ((p - q).coeff 0) :=
    Polynomial.eq_C_of_derivative_eq_zero hsub
  have hev : (p - q).eval x = 0 := by
    rw [eval_sub, hx, sub_self]
  have hcoeff : (p - q).coeff 0 = 0 := by
    rw [hconst, eval_C] at hev
    exact hev
  have hzero : p - q = 0 := by rw [hconst, hcoeff, C_0]
  exact sub_eq_zero.mp hzero

lemma eq_of_derivative_eq_of_eval_one_eq {p q : ℚ[X]}
    (hd : p.derivative = q.derivative) (h1 : p.eval 1 = q.eval 1) : p = q :=
  eq_of_derivative_eq_of_eval_eq hd h1

/-- If `p = q`, then their values and derivatives at `0` agree. -/
lemma eval_zero_and_deriv_zero_eq {p q : ℚ[X]} (h : p = q) :
    p.eval 0 = q.eval 0 ∧ p.derivative.eval 0 = q.derivative.eval 0 := by
  subst h; exact ⟨rfl, rfl⟩

end PolyODE


/-!
# Generic `System` isomorphism, ear-count invariance, and vertex-deletion ODEs

Uses `structure Sys (V : Type)` with explicit `[Fintype V]` parameters and `classical`,
so there are zero instance declarations and zero `Decidable` synthesis issues.
-/

namespace SysIso

open Polynomial
open scoped Classical

structure Sys (V : Type) where
  rel : V → V → Prop
  mark : V → Prop

section Defs
variable {V : Type} [Fintype V]

def Sys.clique (G : Sys V) (C : Finset V) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, G.rel a b

noncomputable def Sys.linkSet (G : Sys V) (C : Finset V) : Finset V := by
  classical exact Finset.univ.filter (fun a => a ∉ C ∧ ∀ b ∈ C, G.rel b a)

noncomputable def Sys.cutSet (G : Sys V) (C : Finset V) (a : V) : Finset V := by
  classical exact (G.linkSet C).filter (fun b => b ≠ a ∧ G.rel a b)

def Sys.connOn (G : Sys V) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S,
    Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ ¬G.rel x y) a b

def Sys.pathOn (G : Sys V) (S : Finset V) (k : ℕ) : Prop :=
  G.connOn S ∧ 2 * S.card = k * (k + 3)

def Sys.flat (G : Sys V) (r k : ℕ) (F : Finset V) : Prop :=
  F.card + k = r ∧ G.clique F ∧ G.pathOn (G.linkSet F) k

def Sys.cluster (G : Sys V) (r : ℕ) (F : Finset V) : Prop :=
  F.card = r ∧ G.clique F

def Sys.earOn (G : Sys V) (F : Finset V) (k : ℕ) (a : V) : Prop :=
  a ∈ G.linkSet F ∧ G.pathOn (G.cutSet F a) (k - 1)

noncomputable def Sys.markCount (G : Sys V) (F : Finset V) : ℕ := by
  classical exact (F.filter G.mark).card

noncomputable def Sys.chamberPoly (G : Sys V) (r : ℕ) : ℚ[X] := by
  classical exact ∑ F ∈ Finset.univ.filter (G.cluster r), X ^ G.markCount F

noncomputable def Sys.markedEars (G : Sys V) (F : Finset V) (k : ℕ) : ℕ := by
  classical exact (Finset.univ.filter (fun a => G.mark a ∧ G.earOn F k a)).card

noncomputable def Sys.activePoly (G : Sys V) (r k : ℕ) : ℚ[X] := by
  classical
  exact ∑ F ∈ Finset.univ.filter (G.flat r k),
    C (2 - (G.markedEars F k : ℚ)) * X ^ G.markCount F

noncomputable def Sys.linkOne (G : Sys V) (a : V) : Sys {x : V // x ≠ a ∧ G.rel a x} where
  rel x y := G.rel x.val y.val
  mark x := G.mark x.val

/-- Graph isomorphism between two `Sys` (ignoring `mark`). -/
structure RelEquiv {V₁ V₂ : Type} (G₁ : Sys V₁) (G₂ : Sys V₂) where
  equiv : V₁ ≃ V₂
  map_rel : ∀ a b, G₂.rel (equiv a) (equiv b) ↔ G₁.rel a b

end Defs

section IsoLemmas
variable {V₁ V₂ : Type} {G₁ : Sys V₁} {G₂ : Sys V₂}

lemma RelEquiv.map_clique [Fintype V₁] [Fintype V₂] (e : RelEquiv G₁ G₂) (F : Finset V₁) :
    G₂.clique (F.map e.equiv.toEmbedding) ↔ G₁.clique F := by
  simp only [Sys.clique, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro h a ha b hb
    exact (e.map_rel a b).mp (h (e.equiv a) ⟨a, ha, rfl⟩ (e.equiv b) ⟨b, hb, rfl⟩)
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (e.map_rel a b).mpr (h a ha b hb)

variable [Fintype V₁] [Fintype V₂]

lemma RelEquiv.map_linkSet (e : RelEquiv G₁ G₂) (F : Finset V₁) :
    G₂.linkSet (F.map e.equiv.toEmbedding) = (G₁.linkSet F).map e.equiv.toEmbedding := by
  classical
  ext y
  simp only [Sys.linkSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨hy, hrel⟩
    refine ⟨e.equiv.symm y, ⟨?_, ?_⟩, e.equiv.apply_symm_apply y⟩
    · intro hm; exact hy ⟨e.equiv.symm y, hm, e.equiv.apply_symm_apply y⟩
    · intro b hb
      have := hrel (e.equiv b) ⟨b, hb, rfl⟩
      rwa [← e.equiv.apply_symm_apply y, e.map_rel] at this
  · rintro ⟨x, ⟨hx, hrel⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨b, hb, heq⟩; exact hx ((e.equiv.injective heq) ▸ hb)
    · rintro _ ⟨b, hb, rfl⟩; exact (e.map_rel b x).mpr (hrel b hb)

lemma RelEquiv.map_cutSet (e : RelEquiv G₁ G₂) (F : Finset V₁) (a : V₁) :
    G₂.cutSet (F.map e.equiv.toEmbedding) (e.equiv a) =
      (G₁.cutSet F a).map e.equiv.toEmbedding := by
  classical
  ext y
  simp only [Sys.cutSet, Finset.mem_filter, e.map_linkSet, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hne, hrel⟩
    exact ⟨x, ⟨hx, fun he => hne (congrArg e.equiv he), (e.map_rel a x).mp hrel⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hne, hrel⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, fun he => hne (e.equiv.injective he), (e.map_rel a x).mpr hrel⟩

lemma RelEquiv.map_connOn (e : RelEquiv G₁ G₂) (S : Finset V₁) :
    G₂.connOn (S.map e.equiv.toEmbedding) ↔ G₁.connOn S := by
  have fwd : ∀ {A B : Type} [Fintype A] [Fintype B] {GA : Sys A} {GB : Sys B}
      (f : RelEquiv GA GB) (T : Finset A), GA.connOn T → GB.connOn (T.map f.equiv.toEmbedding) := by
    intro A B _ _ GA GB f T hT _ ha _ hb
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha; obtain ⟨b, hb, rfl⟩ := hb
    have hr := hT a ha b hb
    induction hr with
    | refl => exact .refl
    | @tail u v _ huv ih =>
      exact Relation.ReflTransGen.tail (ih huv.1)
        ⟨Finset.mem_map.mpr ⟨u, huv.1, rfl⟩,
         Finset.mem_map.mpr ⟨v, huv.2.1, rfl⟩,
         mt (f.map_rel u v).mp huv.2.2⟩
  constructor
  · intro h
    let e_inv : RelEquiv G₂ G₁ :=
      { equiv := e.equiv.symm
        map_rel := fun a b => by rw [← e.map_rel (e.equiv.symm a) (e.equiv.symm b)]; simp }
    have hmap : (S.map e.equiv.toEmbedding).map e_inv.equiv.toEmbedding = S := by
      ext x; simp [e_inv]
    rw [← hmap]; exact fwd e_inv _ h
  · exact fwd e S

lemma RelEquiv.map_pathOn (e : RelEquiv G₁ G₂) (S : Finset V₁) (k : ℕ) :
    G₂.pathOn (S.map e.equiv.toEmbedding) k ↔ G₁.pathOn S k := by
  simp [Sys.pathOn, e.map_connOn, Finset.card_map]

lemma RelEquiv.map_flat (e : RelEquiv G₁ G₂) (r k : ℕ) (F : Finset V₁) :
    G₂.flat r k (F.map e.equiv.toEmbedding) ↔ G₁.flat r k F := by
  simp [Sys.flat, Finset.card_map, e.map_clique, e.map_linkSet, e.map_pathOn]

lemma RelEquiv.map_cluster (e : RelEquiv G₁ G₂) (r : ℕ) (F : Finset V₁) :
    G₂.cluster r (F.map e.equiv.toEmbedding) ↔ G₁.cluster r F := by
  simp [Sys.cluster, Finset.card_map, e.map_clique]

lemma RelEquiv.map_earOn (e : RelEquiv G₁ G₂) (F : Finset V₁) (k : ℕ) (a : V₁) :
    G₂.earOn (F.map e.equiv.toEmbedding) k (e.equiv a) ↔ G₁.earOn F k a := by
  simp [Sys.earOn, e.map_linkSet, e.map_cutSet, e.map_pathOn]

end IsoLemmas

end SysIso

namespace SysIso

open Polynomial
open scoped Classical

section Counts
variable {V V₁ V₂ : Type} [Fintype V] [Fintype V₁] [Fintype V₂]
variable {G : Sys V} {G₁ : Sys V₁} {G₂ : Sys V₂}

lemma sum_markedEars (G : Sys V) (r k : ℕ) :
    ∑ F ∈ Finset.univ.filter (G.flat r k), G.markedEars F k =
    ∑ a ∈ Finset.univ.filter G.mark,
      (Finset.univ.filter (fun F => G.flat r k F ∧ G.earOn F k a)).card := by
  simp only [Sys.markedEars, Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : G.mark a
  · simp only [ha, true_and, ↓reduceIte, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro F _
    by_cases hF : G.flat r k F <;> simp [hF]
  · simp [ha]

lemma RelEquiv.earCount_eq (e : RelEquiv G₁ G₂) (r k : ℕ) (a : V₁) :
    (Finset.univ.filter (fun F => G₂.flat r k F ∧ G₂.earOn F k (e.equiv a))).card =
    (Finset.univ.filter (fun F => G₁.flat r k F ∧ G₁.earOn F k a)).card := by
  apply Finset.card_bij (fun F _ => F.map e.equiv.symm.toEmbedding)
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
    have hmap : (F.map e.equiv.symm.toEmbedding).map e.equiv.toEmbedding = F := by ext x; simp
    exact ⟨(e.map_flat r k _).mp (by rw [hmap]; exact hF.1),
           (e.map_earOn _ k a).mp (by rw [hmap]; exact hF.2)⟩
  · intro F₁ _ F₂ _ h
    ext x; have := Finset.ext_iff.mp h (e.equiv.symm x); simpa using this
  · intro F hF
    refine ⟨F.map e.equiv.toEmbedding, ?_, by ext x; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
    exact ⟨(e.map_flat r k F).mpr hF.1, (e.map_earOn F k a).mpr hF.2⟩

lemma RelEquiv.chamberPoly_eval_one (e : RelEquiv G₁ G₂) (r : ℕ) :
    (G₁.chamberPoly r).eval 1 = (G₂.chamberPoly r).eval 1 := by
  simp only [Sys.chamberPoly, eval_finsetSum, eval_pow, eval_X, one_pow,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  apply Finset.card_bij (fun F _ => F.map e.equiv.toEmbedding)
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
    exact (e.map_cluster r F).mpr hF
  · intro F₁ _ F₂ _ h
    ext x; have := Finset.ext_iff.mp h (e.equiv x); simpa using this
  · intro F hF
    refine ⟨F.map e.equiv.symm.toEmbedding, ?_, by ext x; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
    have hmap : (F.map e.equiv.symm.toEmbedding).map e.equiv.toEmbedding = F := by ext x; simp
    exact (e.map_cluster r _).mp (by rw [hmap]; exact hF)

lemma RelEquiv.flatCount_eq (e : RelEquiv G₁ G₂) (r k : ℕ) :
    (Finset.univ.filter (G₁.flat r k)).card =
    (Finset.univ.filter (G₂.flat r k)).card := by
  apply Finset.card_bij (fun F _ => F.map e.equiv.toEmbedding)
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
    exact (e.map_flat r k F).mpr hF
  · intro F₁ _ F₂ _ h
    ext x; have := Finset.ext_iff.mp h (e.equiv x); simpa using this
  · intro F hF
    refine ⟨F.map e.equiv.symm.toEmbedding, ?_, by ext x; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
    have hmap : (F.map e.equiv.symm.toEmbedding).map e.equiv.toEmbedding = F := by ext x; simp
    exact (e.map_flat r k _).mp (by rw [hmap]; exact hF)

/-- **Crown Jewel**: If `e : RelEquiv G₁ G₂` swaps `mark₁` to `(mark₂ \ {p}) ∪ {q}`
    and `τ : RelEquiv G₂ G₂` maps `p ↦ q`, then `(G₁.activePoly r k).eval 1 = (G₂.activePoly r k).eval 1`! -/
lemma RelEquiv.activePoly_eval_one_of_swap
    (e : RelEquiv G₁ G₂) (τ : RelEquiv G₂ G₂) (p q : V₂)
    (hp : G₂.mark p) (hq : ¬G₂.mark q) (hτ : τ.equiv p = q)
    (hmark : ∀ x : V₁, G₁.mark x ↔
      if e.equiv x = q then True else if e.equiv x = p then False else G₂.mark (e.equiv x))
    (r k : ℕ) :
    (G₁.activePoly r k).eval 1 = (G₂.activePoly r k).eval 1 := by
  classical
  have heval : ∀ {W : Type} [Fintype W] (H : Sys W),
      (H.activePoly r k).eval 1 =
        2 * ((Finset.univ.filter (H.flat r k)).card : ℚ) -
        ((∑ F ∈ Finset.univ.filter (H.flat r k), H.markedEars F k : ℕ) : ℚ) := by
    intro W _ H
    simp only [Sys.activePoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      one_pow, mul_one, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
    ring
  rw [heval G₁, heval G₂, e.flatCount_eq r k]
  congr 2
  rw [sum_markedEars G₁ r k, sum_markedEars G₂ r k]
  have h1 :
      ∑ a ∈ Finset.univ.filter G₁.mark,
        (Finset.univ.filter (fun F => G₁.flat r k F ∧ G₁.earOn F k a)).card =
      ∑ b ∈ (Finset.univ.filter G₁.mark).map e.equiv.toEmbedding,
        (Finset.univ.filter (fun F => G₂.flat r k F ∧ G₂.earOn F k b)).card := by
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl; intro a _
    exact (e.earCount_eq r k a).symm
  rw [h1]
  have hset : (Finset.univ.filter G₁.mark).map e.equiv.toEmbedding =
      insert q ((Finset.univ.filter G₂.mark).erase p) := by
    ext b
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hm := (hmark a).mp ha
      by_cases hbq : e.equiv a = q
      · exact Or.inl hbq
      · by_cases hbp : e.equiv a = p
        · exfalso; have hpq : p ≠ q := fun e => hq (e ▸ hp)
          rw [hbp, if_neg hpq, if_pos rfl] at hm; exact hm
        · exact Or.inr ⟨hbp, by simpa [hbq, hbp] using hm⟩
    · intro hb
      refine ⟨e.equiv.symm b, ?_, e.equiv.apply_symm_apply b⟩
      rw [hmark, e.equiv.apply_symm_apply]
      rcases hb with rfl | ⟨hbp, hbm⟩
      · simp
      · have hbq : b ≠ q := fun he => hq (he ▸ hbm)
        simp [hbq, hbp, hbm]
  rw [hset, Finset.sum_insert (by simp [hq])]
  have hτ_eq :
      (Finset.univ.filter (fun F => G₂.flat r k F ∧ G₂.earOn F k q)).card =
      (Finset.univ.filter (fun F => G₂.flat r k F ∧ G₂.earOn F k p)).card := by
    rw [← hτ]; exact τ.earCount_eq r k p
  rw [hτ_eq]
  exact Finset.add_sum_erase (Finset.univ.filter G₂.mark)
    (fun a => (Finset.univ.filter (fun F => G₂.flat r k F ∧ G₂.earOn F k a)).card)
    (by simp [hp])

end Counts

end SysIso

namespace SysIso

open Polynomial
open scoped Classical

section Deriv
variable {V : Type} [Fintype V]

lemma Sys.derivative_chamberPoly (G : Sys V) (r : ℕ) (hr : 0 < r)
    (hrefl : ∀ a, G.rel a a) (hsym : ∀ a b, G.rel a b → G.rel b a) :
    (G.chamberPoly r).derivative =
      ∑ a ∈ Finset.univ.filter G.mark, (G.linkOne a).chamberPoly (r - 1) := by
  classical
  have deriv_pow (m : ℕ) : ((X : ℚ[X]) ^ m).derivative = C (m : ℚ) * X ^ (m - 1) := by
    simp [derivative_X_pow]
  rw [Sys.chamberPoly, derivative_sum]
  simp_rw [deriv_pow]
  have hcast : ∀ F ∈ Finset.univ.filter (G.cluster r),
      C (G.markCount F : ℚ) * X ^ (G.markCount F - 1) =
      ∑ a ∈ F.filter G.mark, (X : ℚ[X]) ^ (G.markCount F - 1) := by
    intro F _; simp [Sys.markCount, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hcast]
  have hswap :
      ∑ F ∈ Finset.univ.filter (G.cluster r), ∑ a ∈ F.filter G.mark, (X : ℚ[X]) ^ (G.markCount F - 1) =
      ∑ a ∈ Finset.univ.filter G.mark,
        ∑ F ∈ (Finset.univ.filter (G.cluster r)).filter (fun F => a ∈ F),
          (X : ℚ[X]) ^ (G.markCount F - 1) := by
    have h1 : ∀ F, ∑ a ∈ F.filter G.mark, (X : ℚ[X]) ^ (G.markCount F - 1) =
        ∑ a ∈ Finset.univ.filter G.mark, if a ∈ F then (X : ℚ[X]) ^ (G.markCount F - 1) else 0 := by
      intro F; rw [← Finset.sum_filter]; congr 1; ext a; simp [and_comm]
    simp_rw [h1]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _; rw [← Finset.sum_filter]
  rw [hswap]
  apply Finset.sum_congr rfl; intro a ha
  have hma : G.mark a := (Finset.mem_filter.mp ha).2
  rw [Sys.chamberPoly]
  apply Finset.sum_bij (fun F _ => Finset.univ.filter (fun x : {y : V // y ≠ a ∧ G.rel a y} => x.val ∈ F))
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
    obtain ⟨⟨hcard, hcliq⟩, haF⟩ := hF
    refine ⟨?_, fun x hx y hy => hcliq x.val (by simpa using hx) y.val (by simpa using hy)⟩
    have hbij : (Finset.univ.filter (fun x : {y : V // y ≠ a ∧ G.rel a y} => x.val ∈ F)).card =
        (F.erase a).card := by
      apply Finset.card_bij (fun x _ => x.val)
      · intro x hx; exact Finset.mem_erase.mpr ⟨x.property.1, by simpa using hx⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro y hy
        exact ⟨⟨y, (Finset.mem_erase.mp hy).1, hcliq a haF y (Finset.mem_erase.mp hy).2⟩,
          by simp [(Finset.mem_erase.mp hy).2], rfl⟩
    rw [hbij, Finset.card_erase_of_mem haF, hcard]
  · intro F₁ hF₁ F₂ hF₂ heq
    have ha₁ : a ∈ F₁ := (Finset.mem_filter.mp hF₁).2
    have ha₂ : a ∈ F₂ := (Finset.mem_filter.mp hF₂).2
    have hc₁ : G.clique F₁ := ((Finset.mem_filter.mp (Finset.mem_filter.mp hF₁).1).2).2
    have hc₂ : G.clique F₂ := ((Finset.mem_filter.mp (Finset.mem_filter.mp hF₂).1).2).2
    ext y
    by_cases hya : y = a
    · subst hya; exact ⟨fun _ => ha₂, fun _ => ha₁⟩
    · exact ⟨fun hy => by simpa [hy] using Finset.ext_iff.mp heq ⟨y, hya, hc₁ a ha₁ y hy⟩,
             fun hy => by simpa [hy] using Finset.ext_iff.mp heq ⟨y, hya, hc₂ a ha₂ y hy⟩⟩
  · intro F' hF'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF'
    obtain ⟨hcard', hcliq'⟩ := hF'
    let F := insert a (F'.map ⟨Subtype.val, Subtype.val_injective⟩)
    have ha_not : a ∉ F'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro ⟨x, _, hxa⟩; exact x.property.1 hxa
    refine ⟨F, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self a _⟩
      · rw [Finset.card_insert_of_notMem ha_not, Finset.card_map, hcard']; omega
      · intro x hx y hy
        simp only [F, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
        rcases hx with rfl | ⟨x', hx', rfl⟩
        · rcases hy with rfl | ⟨y', _, rfl⟩
          · exact hrefl _
          · exact y'.property.2
        · rcases hy with rfl | ⟨y', hy', rfl⟩
          · exact hsym _ _ x'.property.2
          · exact hcliq' x' hx' y' hy'
    · ext x
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, Function.Embedding.coeFn_mk, x.property.1, false_or]
      exact ⟨fun ⟨y, hy, he⟩ => (Subtype.ext he) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  · intro F hF
    have haF : a ∈ F := (Finset.mem_filter.mp hF).2
    have hc : G.clique F := ((Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).2).2
    congr 1; simp only [Sys.markCount]
    have hbij : ((Finset.univ.filter (fun x : {y : V // y ≠ a ∧ G.rel a y} => x.val ∈ F)).filter
        (G.linkOne a).mark).card = ((F.filter G.mark).erase a).card := by
      apply Finset.card_bij (fun x _ => x.val)
      · intro x hx
        have hx1 := Finset.mem_filter.mp hx
        have hx2 := Finset.mem_filter.mp hx1.1
        exact Finset.mem_erase.mpr ⟨x.property.1, Finset.mem_filter.mpr ⟨hx2.2, hx1.2⟩⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro y hy
        have hne := (Finset.mem_erase.mp hy).1
        have hyM := Finset.mem_filter.mp (Finset.mem_erase.mp hy).2
        exact ⟨⟨y, hne, hc a haF y hyM.1⟩, by simp [Sys.linkOne, hyM.1, hyM.2], rfl⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨haF, hma⟩)]

omit [Fintype V] in
private lemma linkOne_connOn_iff (G : Sys V) (a : V)
    (S : Finset {y : V // y ≠ a ∧ G.rel a y}) :
    (G.linkOne a).connOn S ↔ G.connOn (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  constructor
  · intro h x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    clear hx hy
    have hr := h x' hx' y' hy'
    induction hr with
    | refl => exact .refl
    | @tail u v _ huv ih =>
      exact Relation.ReflTransGen.tail (ih huv.1)
        ⟨Finset.mem_map.mpr ⟨u, huv.1, rfl⟩,
         Finset.mem_map.mpr ⟨v, huv.2.1, rfl⟩, huv.2.2⟩
  · intro h x hx y hy
    have hr := h x.val (Finset.mem_map.mpr ⟨x, hx, rfl⟩) y.val (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
    generalize hxv : x.val = xv at hr
    generalize hyv : y.val = yv at hr
    induction hr generalizing x y with
    | refl =>
      have : x = y := Subtype.ext (hxv.trans hyv.symm)
      subst this; exact .refl
    | @tail u v _ huv ih =>
      obtain ⟨u', hu', hu_eq⟩ := Finset.mem_map.mp huv.1
      obtain ⟨v', hv', hv_eq⟩ := Finset.mem_map.mp huv.2.1
      dsimp only [Function.Embedding.coeFn_mk] at hu_eq hv_eq
      have hv_y : v' = y := Subtype.ext (hv_eq.trans hyv.symm)
      subst hv_y
      exact Relation.ReflTransGen.tail (ih x hx u' hu' hxv hu_eq)
        ⟨hu', hv', by dsimp only [Sys.linkOne]; rw [hu_eq, hv_eq]; exact huv.2.2⟩

omit [Fintype V] in
private lemma linkOne_pathOn_iff (G : Sys V) (a : V)
    (S : Finset {y : V // y ≠ a ∧ G.rel a y}) (m : ℕ) :
    (G.linkOne a).pathOn S m ↔ G.pathOn (S.map ⟨Subtype.val, Subtype.val_injective⟩) m := by
  simp [Sys.pathOn, linkOne_connOn_iff, Finset.card_map]

private lemma linkOne_linkSet_map (G : Sys V) (a : V)
    (F' : Finset {y : V // y ≠ a ∧ G.rel a y}) :
    ((G.linkOne a).linkSet F').map ⟨Subtype.val, Subtype.val_injective⟩ =
      G.linkSet (insert a (F'.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  classical
  ext z
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Sys.linkSet,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨⟨z, hza, hraz⟩, ⟨hzF', hrel⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro (he | ⟨w, hw, hwz⟩)
      · exact hza he
      · exact hzF' ((Subtype.ext hwz) ▸ hw)
    · rintro b (rfl | ⟨w, hw, rfl⟩)
      · exact hraz
      · exact hrel w hw
  · rintro ⟨hzF, hrel⟩
    have hza : z ≠ a := fun h => hzF (Or.inl h)
    have hraz : G.rel a z := hrel a (Or.inl rfl)
    refine ⟨⟨z, hza, hraz⟩, ⟨?_, ?_⟩, rfl⟩
    · intro hm; exact hzF (Or.inr ⟨⟨z, hza, hraz⟩, hm, rfl⟩)
    · intro w hw; exact hrel w.val (Or.inr ⟨w, hw, rfl⟩)

private lemma linkOne_cutSet_map (G : Sys V) (a : V)
    (F' : Finset {y : V // y ≠ a ∧ G.rel a y})
    (x : {y : V // y ≠ a ∧ G.rel a y}) :
    ((G.linkOne a).cutSet F' x).map ⟨Subtype.val, Subtype.val_injective⟩ =
      G.cutSet (insert a (F'.map ⟨Subtype.val, Subtype.val_injective⟩)) x.val := by
  classical
  ext z
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Sys.cutSet,
    Finset.mem_filter, ← linkOne_linkSet_map]
  constructor
  · rintro ⟨w, ⟨hwL, hwx, hrel⟩, rfl⟩
    exact ⟨⟨w, hwL, rfl⟩, fun he => hwx (Subtype.ext he), hrel⟩
  · rintro ⟨⟨w, hwL, rfl⟩, hne, hrel⟩
    exact ⟨w, ⟨hwL, fun he => hne (congrArg Subtype.val he), hrel⟩, rfl⟩

private lemma linkOne_markedEars_eq (G : Sys V) (a : V) (k : ℕ)
    (F' : Finset {y : V // y ≠ a ∧ G.rel a y}) :
    (G.linkOne a).markedEars F' k =
      G.markedEars (insert a (F'.map ⟨Subtype.val, Subtype.val_injective⟩)) k := by
  classical
  set F := insert a (F'.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hL : (G.linkOne a).markedEars F' k =
      (Finset.univ.filter (fun x : {y : V // y ≠ a ∧ G.rel a y} =>
        (G.linkOne a).mark x ∧ (G.linkOne a).earOn F' k x)).card := rfl
  have hR : G.markedEars F k =
      (Finset.univ.filter (fun z : V => G.mark z ∧ G.earOn F k z)).card := rfl
  rw [hL, hR]
  apply Finset.card_bij (fun x _ => x.val)
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, hx.2.1, ?_, ?_⟩
    · rw [← linkOne_linkSet_map]; exact Finset.mem_map.mpr ⟨x, hx.2.2.1, rfl⟩
    · rw [← linkOne_cutSet_map]; exact (linkOne_pathOn_iff G a _ _).mp hx.2.2.2
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro z hz
    rw [Finset.mem_filter] at hz
    have hzL : z ∈ ((G.linkOne a).linkSet F').map ⟨Subtype.val, Subtype.val_injective⟩ := by
      rw [linkOne_linkSet_map]; exact hz.2.2.1
    obtain ⟨x, hxL, rfl⟩ := Finset.mem_map.mp hzL
    refine ⟨x, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hz.2.1, hxL,
      (linkOne_pathOn_iff G a _ _).mpr (by rw [linkOne_cutSet_map]; exact hz.2.2.2)⟩

lemma Sys.derivative_activePoly (G : Sys V) (r k : ℕ) (hr : 0 < r)
    (hrefl : ∀ a, G.rel a a) (hsym : ∀ a b, G.rel a b → G.rel b a) :
    (G.activePoly r k).derivative =
      ∑ a ∈ Finset.univ.filter G.mark, (G.linkOne a).activePoly (r - 1) k := by
  classical
  have deriv_term (w : ℚ) (m : ℕ) :
      (C w * (X : ℚ[X]) ^ m).derivative = C w * C (m : ℚ) * X ^ (m - 1) := by
    rw [derivative_mul, derivative_C, zero_mul, zero_add, mul_assoc]
    simp [derivative_X_pow]
  rw [Sys.activePoly, derivative_sum]
  simp_rw [deriv_term]
  have hcast : ∀ F ∈ Finset.univ.filter (G.flat r k),
      C (2 - (G.markedEars F k : ℚ)) * C (G.markCount F : ℚ) * X ^ (G.markCount F - 1) =
      ∑ a ∈ F.filter G.mark, C (2 - (G.markedEars F k : ℚ)) * (X : ℚ[X]) ^ (G.markCount F - 1) := by
    intro F _
    simp only [Sys.markCount, Finset.sum_const, nsmul_eq_mul, C_eq_natCast]
    ring
  rw [Finset.sum_congr rfl hcast]
  have hswap :
      ∑ F ∈ Finset.univ.filter (G.flat r k),
        ∑ a ∈ F.filter G.mark, C (2 - (G.markedEars F k : ℚ)) * (X : ℚ[X]) ^ (G.markCount F - 1) =
      ∑ a ∈ Finset.univ.filter G.mark,
        ∑ F ∈ (Finset.univ.filter (G.flat r k)).filter (fun F => a ∈ F),
          C (2 - (G.markedEars F k : ℚ)) * (X : ℚ[X]) ^ (G.markCount F - 1) := by
    have h1 : ∀ F,
        ∑ a ∈ F.filter G.mark, C (2 - (G.markedEars F k : ℚ)) * (X : ℚ[X]) ^ (G.markCount F - 1) =
        ∑ a ∈ Finset.univ.filter G.mark,
          if a ∈ F then C (2 - (G.markedEars F k : ℚ)) * (X : ℚ[X]) ^ (G.markCount F - 1) else 0 := by
      intro F; rw [← Finset.sum_filter]; congr 1; ext a; simp [and_comm]
    simp_rw [h1]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _; rw [← Finset.sum_filter]
  rw [hswap]
  apply Finset.sum_congr rfl; intro a ha
  have hma : G.mark a := (Finset.mem_filter.mp ha).2
  rw [Sys.activePoly]
  apply Finset.sum_bij (fun F _ => Finset.univ.filter (fun x : {y : V // y ≠ a ∧ G.rel a y} => x.val ∈ F))
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
    obtain ⟨⟨hcard, hcliq, hpath⟩, haF⟩ := hF
    set F' := Finset.univ.filter (fun x : {y : V // y ≠ a ∧ G.rel a y} => x.val ∈ F)
    have hF_eq : insert a (F'.map ⟨Subtype.val, Subtype.val_injective⟩) = F := by
      ext y
      simp only [F', Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact haF
        · exact hx
      · intro hy
        by_cases hya : y = a
        · exact Or.inl hya
        · exact Or.inr ⟨⟨y, hya, hcliq a haF y hy⟩, hy, rfl⟩
    have ha_not : a ∉ F'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro ⟨x, _, hxa⟩; exact x.property.1 hxa
    have hcard' : F'.card + 1 = F.card := by
      rw [← hF_eq, Finset.card_insert_of_notMem ha_not, Finset.card_map]
    refine ⟨by omega, fun x hx y hy => hcliq x.val (by simpa [F'] using hx) y.val (by simpa [F'] using hy), ?_⟩
    rw [linkOne_pathOn_iff, linkOne_linkSet_map, hF_eq]
    exact hpath
  · intro F₁ hF₁ F₂ hF₂ heq
    have ha₁ : a ∈ F₁ := (Finset.mem_filter.mp hF₁).2
    have ha₂ : a ∈ F₂ := (Finset.mem_filter.mp hF₂).2
    have hc₁ : G.clique F₁ := ((Finset.mem_filter.mp (Finset.mem_filter.mp hF₁).1).2).2.1
    have hc₂ : G.clique F₂ := ((Finset.mem_filter.mp (Finset.mem_filter.mp hF₂).1).2).2.1
    ext y
    by_cases hya : y = a
    · subst hya; exact ⟨fun _ => ha₂, fun _ => ha₁⟩
    · exact ⟨fun hy => by simpa [hy] using Finset.ext_iff.mp heq ⟨y, hya, hc₁ a ha₁ y hy⟩,
             fun hy => by simpa [hy] using Finset.ext_iff.mp heq ⟨y, hya, hc₂ a ha₂ y hy⟩⟩
  · intro F' hF'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF'
    obtain ⟨hcard', hcliq', hpath'⟩ := hF'
    let F := insert a (F'.map ⟨Subtype.val, Subtype.val_injective⟩)
    have ha_not : a ∉ F'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro ⟨x, _, hxa⟩; exact x.property.1 hxa
    refine ⟨F, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_, ?_⟩, Finset.mem_insert_self a _⟩
      · rw [Finset.card_insert_of_notMem ha_not, Finset.card_map]; omega
      · intro x hx y hy
        simp only [F, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
        rcases hx with rfl | ⟨x', hx', rfl⟩
        · rcases hy with rfl | ⟨y', _, rfl⟩
          · exact hrefl _
          · exact y'.property.2
        · rcases hy with rfl | ⟨y', hy', rfl⟩
          · exact hsym _ _ x'.property.2
          · exact hcliq' x' hx' y' hy'
      · have hp := (linkOne_pathOn_iff G a ((G.linkOne a).linkSet F') k).mp hpath'
        rwa [linkOne_linkSet_map] at hp
    · ext x
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, Function.Embedding.coeFn_mk, x.property.1, false_or]
      exact ⟨fun ⟨y, hy, he⟩ => (Subtype.ext he) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  · intro F hF
    have haF : a ∈ F := (Finset.mem_filter.mp hF).2
    have hc : G.clique F := ((Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).2).2.1
    set F' := Finset.univ.filter (fun x : {y : V // y ≠ a ∧ G.rel a y} => x.val ∈ F)
    have hF_eq : insert a (F'.map ⟨Subtype.val, Subtype.val_injective⟩) = F := by
      ext y
      simp only [F', Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coeFn_mk]
      exact ⟨fun h => h.elim (fun e => e ▸ haF) (fun ⟨_, hx, e⟩ => e ▸ hx),
             fun hy => if hya : y = a then Or.inl hya else Or.inr ⟨⟨y, hya, hc a haF y hy⟩, hy, rfl⟩⟩
    rw [linkOne_markedEars_eq G a k F', hF_eq]
    congr 1; simp only [Sys.markCount]
    have hbij : (F'.filter (G.linkOne a).mark).card = ((F.filter G.mark).erase a).card := by
      apply Finset.card_bij (fun x _ => x.val)
      · intro x hx
        have hx1 := Finset.mem_filter.mp hx
        have hx2 := Finset.mem_filter.mp hx1.1
        exact Finset.mem_erase.mpr ⟨x.property.1, Finset.mem_filter.mpr ⟨hx2.2, hx1.2⟩⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro y hy
        have hne := (Finset.mem_erase.mp hy).1
        have hyM := Finset.mem_filter.mp (Finset.mem_erase.mp hy).2
        exact ⟨⟨y, hne, hc a haF y hyM.1⟩, by simp [F', Sys.linkOne, hyM.1, hyM.2], rfl⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨haF, hma⟩)]

end Deriv

end SysIso


/-!
# Bridge between `TypeDTilting.Cross.eul` and simple-root quiver Euler forms

Uses `sSign f o k` to decouple orientation signs from case splits so every proof
closes instantaneously by `ring` / `omega`!
-/

namespace TypeDBridge

def sign' (b : Bool) : ℤ := if b then 1 else -1
def alpha' (o : ℕ → Bool) (i : ℕ) : ℤ := -sign' (o i)
def isolated' (f l : ℕ) (o : ℕ → Bool) : ℕ := if o f = o l then l else f
def edgeSign' (f l : ℕ) (o : ℕ → Bool) (i : ℕ) : ℤ := if i < f then alpha' o i else alpha' o l
def entry' (f l : ℕ) (o : ℕ → Bool) (i j : ℕ) : ℤ :=
  if i = j then 1
  else if i = isolated' f l o ∨ j = isolated' f l o then 0
  else if i < j then -(edgeSign' f l o j) else edgeSign' f l o i

def D' (f : ℕ) (o : ℕ → Bool) (i j : Fin (f + 2)) : ℤ := entry' f (f + 1) o i.val j.val

def formVec {f : ℕ} (o : ℕ → Bool) (u v : Fin (f + 2) → ℤ) : ℤ :=
  ∑ i : Fin (f + 2), ∑ j : Fin (f + 2), u i * v j * D' f o i j

def typeDQArr (f : ℕ) (o : ℕ → Bool) (i j : Fin (f + 2)) : Bool :=
  if j.val + 1 = i.val ∧ i.val < f then o i.val
  else if i.val + 1 = j.val ∧ j.val < f then !o j.val
  else if i.val = f ∧ j.val + 1 = f then o (f + 1)
  else if i.val + 1 = f ∧ j.val = f then !o (f + 1)
  else if i.val = f + 1 ∧ j.val + 1 = f then o f
  else if i.val + 1 = f ∧ j.val = f + 1 then !o f
  else false

def eulMatD (f : ℕ) (o : ℕ → Bool) (i j : Fin (f + 2)) : ℤ :=
  if i = j then 2 else if typeDQArr f o i j then -2 else 0

def simpleOrtho (f : ℕ) (i : Fin (f + 2)) (k : Fin (f + 2)) : ℤ :=
  if i.val < f then
    if k.val = i.val then 1 else if k.val = i.val + 1 then -1 else 0
  else if i.val = f then
    if k.val = f then 1 else if k.val = f + 1 then 1 else 0
  else
    if k.val = f then 1 else if k.val = f + 1 then -1 else 0

/-- Uniform sign function: `sign' (o k)` for `k < f`, `sign' (o (f+1))` for `k ≥ f`. -/
def sSign (f : ℕ) (o : ℕ → Bool) (k : ℕ) : ℤ :=
  if k < f then sign' (o k) else sign' (o (f + 1))

/-- For any `i, j ≤ f` (when `o f = o (f+1)`) or `i, j ∈ [0, f) ∪ {f+1}` (otherwise),
    `entry' f (f+1) o i j` equals `if i = j then 1 else if i < j then sSign j else -sSign i`. -/
lemma entry'_eq_of_not_iso (f : ℕ) (o : ℕ → Bool) (i j : ℕ)
    (hi : i ≠ isolated' f (f + 1) o) (hj : j ≠ isolated' f (f + 1) o) :
    entry' f (f + 1) o i j =
      if i = j then 1 else if i < j then sSign f o j else -sSign f o i := by
  simp only [entry', hi, hj, or_self, ↓reduceIte, edgeSign', alpha', sSign]
  split_ifs <;> ring

lemma entry'_of_iso_left (f : ℕ) (o : ℕ → Bool) (i j : ℕ)
    (hi : i = isolated' f (f + 1) o) :
    entry' f (f + 1) o i j = if i = j then 1 else 0 := by
  simp [entry', hi]

lemma entry'_of_iso_right (f : ℕ) (o : ℕ → Bool) (i j : ℕ)
    (hj : j = isolated' f (f + 1) o) :
    entry' f (f + 1) o i j = if i = j then 1 else 0 := by
  simp [entry', hj]

/-- Core algebraic identity: for ANY function `s : ℕ → ℤ` and ANY `i, j : ℕ`,
    the 4-term difference of `M a b := if a = b then 1 else if a < b then s b else -s a`
    is `2` on diagonal, `-1 - s i` on `j + 1 = i`, `-1 + s j` on `i + 1 = j`, and `0` elsewhere! -/
def M_fun (s : ℕ → ℤ) (a b : ℕ) : ℤ :=
  if a = b then 1 else if a < b then s b else -s a

lemma M_diff (s : ℕ → ℤ) (i j : ℕ) :
    M_fun s i j - M_fun s i (j + 1) - M_fun s (i + 1) j + M_fun s (i + 1) (j + 1) =
      if i = j then 2
      else if j + 1 = i then -1 - s i
      else if i + 1 = j then -1 + s j
      else 0 := by
  by_cases h1 : i = j
  · subst h1
    simp only [M_fun, ↓reduceIte, show i ≠ i + 1 by omega, show i + 1 ≠ i by omega,
      show i < i + 1 by omega, show ¬(i + 1 < i) by omega]
    ring
  · by_cases h2 : j + 1 = i
    · subst h2
      simp only [M_fun, ↓reduceIte, show j + 1 ≠ j by omega, show ¬(j + 1 < j) by omega,
        show j + 1 + 1 ≠ j by omega, show ¬(j + 1 + 1 < j) by omega,
        show j + 1 + 1 ≠ j + 1 by omega, show ¬(j + 1 + 1 < j + 1) by omega]
      ring
    · by_cases h3 : i + 1 = j
      · subst h3
        simp only [M_fun, ↓reduceIte, show i ≠ i + 1 by omega, show i < i + 1 by omega,
          show i ≠ i + 1 + 1 by omega, show i < i + 1 + 1 by omega,
          show i + 1 ≠ i + 1 + 1 by omega, show i + 1 < i + 1 + 1 by omega,
          show ¬(i + 1 + 1 = i) by omega]
        ring
      · by_cases hlt : i < j
        · simp only [M_fun, h1, h2, h3, hlt, ↓reduceIte,
            show i ≠ j + 1 by omega, show i < j + 1 by omega,
            show i + 1 < j by omega,
            show i + 1 ≠ j + 1 by omega, show i + 1 < j + 1 by omega]
          ring
        · have hgt : j < i := by omega
          simp only [M_fun, h1, h2, h3, hlt, ↓reduceIte,
            show ¬(i = j + 1) by omega, show ¬(i < j + 1) by omega,
            show ¬(i + 1 < j) by omega,
            show ¬(i + 1 = j + 1) by omega, show ¬(i + 1 < j + 1) by omega]
          ring

lemma D'_pair_sum (f : ℕ) (o : ℕ → Bool) (a b c d : Fin (f + 2)) (sb sd : ℤ) :
    formVec o (fun k => (if k = a then 1 else 0) + (if k = b then sb else 0))
              (fun k => (if k = c then 1 else 0) + (if k = d then sd else 0)) =
      D' f o a c + sd * D' f o a d + sb * D' f o b c + sb * sd * D' f o b d := by
  simp only [formVec, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

end TypeDBridge

namespace TypeDBridge

private lemma entry'_eq_M_sub_iso (f : ℕ) (o : ℕ → Bool) (a b : ℕ) :
    entry' f (f + 1) o a b =
      if a = isolated' f (f + 1) o ∨ b = isolated' f (f + 1) o then
        if a = b then 1 else 0
      else M_fun (sSign f o) a b := by
  by_cases h : a = isolated' f (f + 1) o ∨ b = isolated' f (f + 1) o
  · simp [entry', h]
  · rw [if_neg h]
    rcases not_or.mp h with ⟨ha, hb⟩
    exact entry'_eq_of_not_iso f o a b ha hb

private lemma entry'_stem_eq_M (f : ℕ) (o : ℕ → Bool) (i j : ℕ) (hi : i < f) (hj : j < f) :
    entry' f (f + 1) o i j - entry' f (f + 1) o i (j + 1) -
      entry' f (f + 1) o (i + 1) j + entry' f (f + 1) o (i + 1) (j + 1) =
    if i = j then 2
    else if j + 1 = i then -1 - sign' (o i)
    else if i + 1 = j then -1 + sign' (o j)
    else 0 := by
  have h1 : entry' f (f + 1) o i j = M_fun (sSign f o) i j := by
    apply entry'_eq_of_not_iso <;> simp only [isolated'] <;> split_ifs <;> omega
  by_cases hof : o f = o (f + 1)
  · have hiso : isolated' f (f + 1) o = f + 1 := by simp [isolated', hof]
    have h2 : entry' f (f + 1) o i (j + 1) = M_fun (sSign f o) i (j + 1) := by
      apply entry'_eq_of_not_iso <;> rw [hiso] <;> omega
    have h3 : entry' f (f + 1) o (i + 1) j = M_fun (sSign f o) (i + 1) j := by
      apply entry'_eq_of_not_iso <;> rw [hiso] <;> omega
    have h4 : entry' f (f + 1) o (i + 1) (j + 1) = M_fun (sSign f o) (i + 1) (j + 1) := by
      apply entry'_eq_of_not_iso <;> rw [hiso] <;> omega
    rw [h1, h2, h3, h4, M_diff (sSign f o) i j]
    simp only [sSign, hi, hj, ↓reduceIte]
  · have hiso : isolated' f (f + 1) o = f := by simp [isolated', hof]
    have h2 : entry' f (f + 1) o i (j + 1) = if j + 1 = f then 0 else M_fun (sSign f o) i (j + 1) := by
      by_cases h : j + 1 = f
      · rw [if_pos h, entry'_of_iso_right f o i (j + 1) (h.trans hiso.symm)]; omega
      · rw [if_neg h]; apply entry'_eq_of_not_iso <;> rw [hiso] <;> omega
    have h3 : entry' f (f + 1) o (i + 1) j = if i + 1 = f then 0 else M_fun (sSign f o) (i + 1) j := by
      by_cases h : i + 1 = f
      · rw [if_pos h, entry'_of_iso_left f o (i + 1) j (h.trans hiso.symm)]; omega
      · rw [if_neg h]; apply entry'_eq_of_not_iso <;> rw [hiso] <;> omega
    have h4 : entry' f (f + 1) o (i + 1) (j + 1) =
        if i + 1 = f ∨ j + 1 = f then if i = j then 1 else 0 else M_fun (sSign f o) (i + 1) (j + 1) := by
      have hm := entry'_eq_M_sub_iso f o (i + 1) (j + 1)
      rw [hm, hiso]
      simp only [Nat.add_right_cancel_iff]
    rw [h1, h2, h3, h4]
    by_cases hif : i + 1 = f <;> by_cases hjf : j + 1 = f
    · have hij : i = j := by omega
      subst hij
      simp [M_fun, hif]
    · rw [if_neg hjf, if_pos hif, if_pos (Or.inl hif), if_neg (by omega : ¬(i = j))]
      by_cases hji : j + 1 = i
      · rw [if_neg (by omega : ¬(i = j)), if_pos hji]
        dsimp only [M_fun, sSign]
        split_ifs <;> omega
      · rw [if_neg (by omega : ¬(i = j)), if_neg hji, if_neg (by omega : ¬(i + 1 = j))]
        dsimp only [M_fun, sSign]
        split_ifs <;> omega
    · rw [if_pos hjf, if_neg hif, if_pos (Or.inr hjf), if_neg (by omega : ¬(i = j))]
      by_cases hij : i + 1 = j
      · rw [if_neg (by omega : ¬(i = j)), if_neg (by omega : ¬(j + 1 = i)), if_pos hij]
        dsimp only [M_fun, sSign]
        split_ifs <;> omega
      · rw [if_neg (by omega : ¬(i = j)), if_neg (by omega : ¬(j + 1 = i)), if_neg hij]
        dsimp only [M_fun, sSign]
        split_ifs <;> omega
    · simp only [hif, hjf, or_self, ↓reduceIte]
      rw [M_diff (sSign f o) i j]
      simp only [sSign, hi, hj, ↓reduceIte]

private lemma D'_self (f : ℕ) (o : ℕ → Bool) (a : Fin (f + 2)) :
    D' f o a a = 1 := by
  simp [D', entry']

private lemma D'_fork_diff (f : ℕ) (o : ℕ → Bool) :
    D' f o ⟨f, by omega⟩ ⟨f + 1, by omega⟩ = 0 ∧
    D' f o ⟨f + 1, by omega⟩ ⟨f, by omega⟩ = 0 := by
  dsimp only [D', entry', isolated']
  split_ifs <;> omega

private lemma D'_stem_fork (f : ℕ) (hf : 0 < f) (o : ℕ → Bool) :
    D' f o ⟨f - 1, by omega⟩ ⟨f, by omega⟩ =
      (if o f = o (f + 1) then sign' (o (f + 1)) else 0) ∧
    D' f o ⟨f - 1, by omega⟩ ⟨f + 1, by omega⟩ =
      (if o f = o (f + 1) then 0 else sign' (o (f + 1))) ∧
    D' f o ⟨f, by omega⟩ ⟨f - 1, by omega⟩ =
      (if o f = o (f + 1) then -sign' (o (f + 1)) else 0) ∧
    D' f o ⟨f + 1, by omega⟩ ⟨f - 1, by omega⟩ =
      (if o f = o (f + 1) then 0 else -sign' (o (f + 1))) := by
  dsimp only [D', entry', isolated', edgeSign', alpha']
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (split_ifs <;> omega)

lemma D'_pair (f : ℕ) (o : ℕ → Bool) (i j : Fin (f + 2)) :
    formVec o (simpleOrtho f i) (simpleOrtho f j) = eulMatD f o i j := by
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  have hsimp_eq : ∀ (r : Fin (f + 2)),
      simpleOrtho f r =
        if hr : r.val < f then
          fun k => (if k = r then 1 else 0) + (if k = ⟨r.val + 1, by omega⟩ then (-1 : ℤ) else 0)
        else if r.val = f then
          fun k => (if k = ⟨f, by omega⟩ then 1 else 0) + (if k = ⟨f + 1, by omega⟩ then (1 : ℤ) else 0)
        else
          fun k => (if k = ⟨f, by omega⟩ then 1 else 0) + (if k = ⟨f + 1, by omega⟩ then (-1 : ℤ) else 0) := by
    intro r; funext k
    have hk_lt := k.isLt
    have hr_lt := r.isLt
    by_cases h1 : r.val < f
    · rw [dif_pos h1]; dsimp only [simpleOrtho]; rw [if_pos h1]; simp only [Fin.ext_iff]; split_ifs <;> omega
    · rw [dif_neg h1]
      by_cases h2 : r.val = f
      · rw [if_pos h2]; dsimp only [simpleOrtho]; rw [if_neg h1, if_pos h2]; simp only [Fin.ext_iff]; split_ifs <;> omega
      · rw [if_neg h2]; dsimp only [simpleOrtho]; rw [if_neg h1, if_neg h2]; simp only [Fin.ext_iff]; split_ifs <;> omega
  rw [hsimp_eq i, hsimp_eq j]
  have hs_val : ∀ b : Bool, (-1 - sign' b = if b then -2 else 0) ∧ (-1 + sign' b = if !b then -2 else 0) := by
    intro b; cases b <;> simp [sign']
  by_cases hi1 : i.val < f <;> by_cases hj1 : j.val < f
  · simp only [hi1, hj1, ↓reduceDIte]
    rw [D'_pair_sum]
    dsimp only [D', eulMatD, typeDQArr]
    simp only [Fin.ext_iff, neg_one_mul, mul_neg, mul_one, one_mul, neg_neg]
    have h := entry'_stem_eq_M f o i.val j.val hi1 hj1
    have hring : entry' f (f + 1) o i.val j.val + -entry' f (f + 1) o i.val (j.val + 1) +
        -entry' f (f + 1) o (i.val + 1) j.val + entry' f (f + 1) o (i.val + 1) (j.val + 1) =
        entry' f (f + 1) o i.val j.val - entry' f (f + 1) o i.val (j.val + 1) -
        entry' f (f + 1) o (i.val + 1) j.val + entry' f (f + 1) o (i.val + 1) (j.val + 1) := by ring
    rw [hring, h]
    by_cases he : i.val = j.val
    · simp [he]
    · by_cases hji : j.val + 1 = i.val
      · simp [he, hji, hi1, (hs_val (o i.val)).1]
      · by_cases hij : i.val + 1 = j.val
        · simp [he, hji, hij, hj1, (hs_val (o j.val)).2]
        · have h1 : i.val ≠ f := by omega
          have h2 : j.val ≠ f := by omega
          have h3 : i.val ≠ f + 1 := by omega
          have h4 : j.val ≠ f + 1 := by omega
          simp [he, hji, hij, h1, h2, h3, h4]
  · rw [dif_pos hi1, dif_neg hj1]
    have hstem_far : i.val + 1 < f → ∀ c : Fin (f + 2), f ≤ c.val →
        D' f o i c = D' f o ⟨i.val + 1, by omega⟩ c := by
      intro hif2 c hc
      dsimp only [D', entry', isolated']
      have h1 : i.val ≠ c.val := by omega
      have h2 : i.val + 1 ≠ c.val := by omega
      have h3 : i.val < c.val := by omega
      have h4 : i.val + 1 < c.val := by omega
      have h5 : i.val ≠ (if o f = o (f + 1) then f + 1 else f) := by split_ifs <;> omega
      have h6 : i.val + 1 ≠ (if o f = o (f + 1) then f + 1 else f) := by split_ifs <;> omega
      simp [h1, h2, h3, h4, h5, h6]
    by_cases hif : i.val + 1 = f
    · have hf_pos : 0 < f := by omega
      have hi_eq : i = ⟨f - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hi1_eq : (⟨i.val + 1, by omega⟩ : Fin (f + 2)) = ⟨f, by omega⟩ := Fin.ext hif
      obtain ⟨hs1, hs2, _, _⟩ := D'_stem_fork f hf_pos o
      obtain ⟨hfd1, _⟩ := D'_fork_diff f o
      have hd1 : D' f o i ⟨f, by omega⟩ = D' f o ⟨f - 1, by omega⟩ ⟨f, by omega⟩ :=
        congrFun (congrArg (D' f o) hi_eq) _
      have hd2 : D' f o i ⟨f + 1, by omega⟩ = D' f o ⟨f - 1, by omega⟩ ⟨f + 1, by omega⟩ :=
        congrFun (congrArg (D' f o) hi_eq) _
      by_cases hj2 : j.val = f
      · rw [if_pos hj2, D'_pair_sum, hi1_eq, hd1, hd2, hs1, hs2, D'_self, hfd1]
        have hne : i ≠ j := fun e => by have := congrArg Fin.val e; omega
        have ha : typeDQArr f o i j = !o (f + 1) := by
          dsimp only [typeDQArr]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨hif, hj2⟩]
        dsimp only [eulMatD, sign']; rw [if_neg hne, ha]
        cases o f <;> cases o (f + 1) <;> decide
      · have hjl : j.val = f + 1 := by omega
        rw [if_neg hj2, D'_pair_sum, hi1_eq, hd1, hd2, hs1, hs2, D'_self, hfd1]
        have hne : i ≠ j := fun e => by have := congrArg Fin.val e; omega
        have ha : typeDQArr f o i j = !o f := by
          dsimp only [typeDQArr]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_pos ⟨hif, hjl⟩]
        dsimp only [eulMatD, sign']; rw [if_neg hne, ha]
        cases o f <;> cases o (f + 1) <;> decide
    · have hif2 : i.val + 1 < f := by omega
      by_cases hj2 : j.val = f
      · rw [if_pos hj2, D'_pair_sum,
            hstem_far hif2 ⟨f, by omega⟩ (show f ≤ f by omega),
            hstem_far hif2 ⟨f + 1, by omega⟩ (show f ≤ f + 1 by omega)]
        have : eulMatD f o i j = 0 := by
          dsimp only [eulMatD, typeDQArr]
          simp only [Fin.ext_iff]
          split_ifs <;> first | rfl | omega
        rw [this]; ring
      · have hjl : j.val = f + 1 := by omega
        rw [if_neg hj2, D'_pair_sum,
            hstem_far hif2 ⟨f, by omega⟩ (show f ≤ f by omega),
            hstem_far hif2 ⟨f + 1, by omega⟩ (show f ≤ f + 1 by omega)]
        have : eulMatD f o i j = 0 := by
          dsimp only [eulMatD, typeDQArr]
          simp only [Fin.ext_iff]
          split_ifs <;> first | rfl | omega
        rw [this]; ring
  · rw [dif_neg hi1, dif_pos hj1]
    have hstem_far : j.val + 1 < f → ∀ a : Fin (f + 2), f ≤ a.val →
        D' f o a j = D' f o a ⟨j.val + 1, by omega⟩ := by
      intro hjf2 a ha
      dsimp only [D', entry', isolated']
      have h1 : a.val ≠ j.val := by omega
      have h2 : a.val ≠ j.val + 1 := by omega
      have h3 : ¬(a.val < j.val) := by omega
      have h4 : ¬(a.val < j.val + 1) := by omega
      have h5 : j.val ≠ (if o f = o (f + 1) then f + 1 else f) := by split_ifs <;> omega
      have h6 : j.val + 1 ≠ (if o f = o (f + 1) then f + 1 else f) := by split_ifs <;> omega
      simp [h1, h2, h3, h4, h5, h6]
    by_cases hjf : j.val + 1 = f
    · have hf_pos : 0 < f := by omega
      have hj_eq : j = ⟨f - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hj1_eq : (⟨j.val + 1, by omega⟩ : Fin (f + 2)) = ⟨f, by omega⟩ := Fin.ext hjf
      obtain ⟨_, _, hs3, hs4⟩ := D'_stem_fork f hf_pos o
      obtain ⟨_, hfd2⟩ := D'_fork_diff f o
      have hd3 : D' f o ⟨f, by omega⟩ j = D' f o ⟨f, by omega⟩ ⟨f - 1, by omega⟩ :=
        congrArg (D' f o ⟨f, by omega⟩) hj_eq
      have hd4 : D' f o ⟨f + 1, by omega⟩ j = D' f o ⟨f + 1, by omega⟩ ⟨f - 1, by omega⟩ :=
        congrArg (D' f o ⟨f + 1, by omega⟩) hj_eq
      by_cases hi2 : i.val = f
      · rw [if_pos hi2, D'_pair_sum, hj1_eq, hd3, hd4, hs3, hs4, D'_self, hfd2]
        have hne : i ≠ j := fun e => by have := congrArg Fin.val e; omega
        have ha : typeDQArr f o i j = o (f + 1) := by
          dsimp only [typeDQArr]
          rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hi2, hjf⟩]
        dsimp only [eulMatD, sign']; rw [if_neg hne, ha]
        cases o f <;> cases o (f + 1) <;> decide
      · have hil : i.val = f + 1 := by omega
        rw [if_neg hi2, D'_pair_sum, hj1_eq, hd3, hd4, hs3, hs4, D'_self, hfd2]
        have hne : i ≠ j := fun e => by have := congrArg Fin.val e; omega
        have ha : typeDQArr f o i j = o f := by
          dsimp only [typeDQArr]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_pos ⟨hil, hjf⟩]
        dsimp only [eulMatD, sign']; rw [if_neg hne, ha]
        cases o f <;> cases o (f + 1) <;> decide
    · have hjf2 : j.val + 1 < f := by omega
      by_cases hi2 : i.val = f
      · rw [if_pos hi2, D'_pair_sum,
            hstem_far hjf2 ⟨f, by omega⟩ (show f ≤ f by omega),
            hstem_far hjf2 ⟨f + 1, by omega⟩ (show f ≤ f + 1 by omega)]
        have : eulMatD f o i j = 0 := by
          dsimp only [eulMatD, typeDQArr]
          simp only [Fin.ext_iff]
          split_ifs <;> first | rfl | omega
        rw [this]; ring
      · have hil : i.val = f + 1 := by omega
        rw [if_neg hi2, D'_pair_sum,
            hstem_far hjf2 ⟨f, by omega⟩ (show f ≤ f by omega),
            hstem_far hjf2 ⟨f + 1, by omega⟩ (show f ≤ f + 1 by omega)]
        have : eulMatD f o i j = 0 := by
          dsimp only [eulMatD, typeDQArr]
          simp only [Fin.ext_iff]
          split_ifs <;> first | rfl | omega
        rw [this]; ring
  · rw [dif_neg hi1, dif_neg hj1]
    obtain ⟨hfd1, hfd2⟩ := D'_fork_diff f o
    by_cases hi2 : i.val = f <;> by_cases hj2 : j.val = f
    · have hij : i = j := Fin.ext (hi2.trans hj2.symm)
      rw [if_pos hi2, if_pos hj2, D'_pair_sum, D'_self, D'_self, hfd1, hfd2]
      dsimp only [eulMatD]; rw [if_pos hij]; norm_num
    · have hjl : j.val = f + 1 := by omega
      have hne : i ≠ j := fun e => by have := congrArg Fin.val e; omega
      rw [if_pos hi2, if_neg hj2, D'_pair_sum, D'_self, D'_self, hfd1, hfd2]
      have ha0 : typeDQArr f o i j = false := by
        dsimp only [typeDQArr]; split_ifs <;> first | rfl | omega
      dsimp only [eulMatD]; rw [if_neg hne, ha0]; norm_num
    · have hil : i.val = f + 1 := by omega
      have hne : i ≠ j := fun e => by have := congrArg Fin.val e; omega
      rw [if_neg hi2, if_pos hj2, D'_pair_sum, D'_self, D'_self, hfd1, hfd2]
      have ha0 : typeDQArr f o i j = false := by
        dsimp only [typeDQArr]; split_ifs <;> first | rfl | omega
      dsimp only [eulMatD]; rw [if_neg hne, ha0]; norm_num
    · have hil : i.val = f + 1 := by omega
      have hjl : j.val = f + 1 := by omega
      have hij : i = j := Fin.ext (hil.trans hjl.symm)
      rw [if_neg hi2, if_neg hj2, D'_pair_sum, D'_self, D'_self, hfd1, hfd2]
      dsimp only [eulMatD]; rw [if_pos hij]; norm_num

end TypeDBridge


/-!
# Explicit positive roots and simple reflections for types `A_n` and `D_{f+2}`

For type `A_n` (`n : ℕ`):
  - Positive roots are pairs `(a, b) : Fin (n+1) × Fin (n+1)` with `a < b`,
    representing `α_a + ⋯ + α_{b-1} = e_a - e_b`.
  - Simple root `k : Fin n` is `(k, k+1)`.
  - Reflection `s_k` swaps `k ↔ k+1` in `{0, ..., n}`.

For type `D_{f+2}` (`f > 0`):
  - Positive roots are triples `(a, b, negB)` with `a < b : Fin (f+2)` representing `e_a ± e_b`.
  - Simple roots:
    - `k < f`: `(k, k+1, true)` (`e_k - e_{k+1}`)
    - `k = f`: `(f, f+1, false)` (`e_f + e_{f+1}`)
    - `k = f+1`: `(f, f+1, true)` (`e_f - e_{f+1}`)
  - Reflection `s_k` swaps `k ↔ k+1` (for `k < f` or `k = f+1`), or swaps `f ↔ f+1` and flips
    the sign of the `f`/`f+1` coordinate (for `k = f`).
-/

namespace PosRoots

/-- Positive roots of type `A_n`. -/
abbrev RootA (n : ℕ) := {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}

def simpleA (n : ℕ) (k : Fin n) : RootA n :=
  ⟨(⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩), by simp [Fin.lt_def]⟩

def vecA {n : ℕ} (r : RootA n) (i : Fin n) : ℤ :=
  if r.val.1.val ≤ i.val ∧ i.val < r.val.2.val then 1 else 0

lemma vecA_simpleA {n : ℕ} (k i : Fin n) :
    vecA (simpleA n k) i = if i = k then 1 else 0 := by
  simp only [vecA, simpleA, Fin.ext_iff]
  split_ifs <;> omega

def swapAdj {m : ℕ} (k : ℕ) (x : Fin m) : Fin m :=
  if h1 : x.val = k then
    if h2 : k + 1 < m then ⟨k + 1, h2⟩ else x
  else if h3 : x.val = k + 1 then ⟨k, by omega⟩
  else x

lemma swapAdj_val {m : ℕ} (k : ℕ) (hk : k + 1 < m) (x : Fin m) :
    (swapAdj k x).val = if x.val = k then k + 1 else if x.val = k + 1 then k else x.val := by
  simp only [swapAdj, hk, ↓reduceDIte]
  split_ifs <;> rfl

/-- Action of simple reflection `s_k` on `RootA n \ {simpleA n k}`. -/
def reflRootA {n : ℕ} (k : Fin n) (r : RootA n) : RootA n :=
  let a := swapAdj k.val r.val.1
  let b := swapAdj k.val r.val.2
  if h : a < b then ⟨(a, b), h⟩ else r

lemma reflRootA_invol {n : ℕ} (k : Fin n) (r : RootA n) (hne : r ≠ simpleA n k) :
    reflRootA k (reflRootA k r) = r := by
  have hk1 : k.val + 1 < n + 1 := by omega
  have hswap : ∀ x : Fin (n + 1), swapAdj k.val (swapAdj k.val x) = x := by
    intro x; apply Fin.ext
    rw [swapAdj_val _ hk1, swapAdj_val _ hk1]
    split_ifs <;> omega
  have hlt : swapAdj k.val r.val.1 < swapAdj k.val r.val.2 := by
    have h1 : r.val.1.val < r.val.2.val := r.property
    have hne' : ¬(r.val.1.val = k.val ∧ r.val.2.val = k.val + 1) := by
      intro ⟨ha, hb⟩
      apply hne; apply Subtype.ext; exact Prod.ext (Fin.ext ha) (Fin.ext hb)
    change (swapAdj k.val r.val.1).val < (swapAdj k.val r.val.2).val
    rw [swapAdj_val _ hk1, swapAdj_val _ hk1]
    split_ifs <;> omega
  simp only [reflRootA, hlt, ↓reduceDIte]
  have hlt2 : swapAdj k.val (swapAdj k.val r.val.1) < swapAdj k.val (swapAdj k.val r.val.2) := by
    rw [hswap, hswap]; exact r.property
  rw [dif_pos hlt2]
  apply Subtype.ext; apply Prod.ext <;> exact hswap _

/-- Arrow predicate for a path quiver `A_n` with orientation `o : Fin n → Bool`.
    For `k + 1 < n`, `o (k+1) = true` gives `k + 1 → k`, `false` gives `k → k + 1`. -/
def pathArr (n : ℕ) (o : Fin n → Bool) (i j : Fin n) : Bool :=
  if j.val + 1 = i.val then o i
  else if i.val + 1 = j.val then !o j
  else false

/-- Key check: `reflRootA` matches `TreeQuiver.reflVec` on `vecA`. -/
lemma vecA_reflRootA {n : ℕ} (o : Fin n → Bool) (k : Fin n) (r : RootA n)
    (hne : r ≠ simpleA n k) (i : Fin n) :
    vecA (reflRootA k r) i =
      if i = k then -(vecA r k) + ∑ j : Fin n,
        (if pathArr n o j k ∨ pathArr n o k j then vecA r j else 0)
      else vecA r i := by
  have hne' : ¬(r.val.1.val = k.val ∧ r.val.2.val = k.val + 1) := by
    intro ⟨ha, hb⟩
    apply hne; apply Subtype.ext; exact Prod.ext (Fin.ext ha) (Fin.ext hb)
  have hlt_r : r.val.1.val < r.val.2.val := r.property
  have hk1 : k.val + 1 < n + 1 := by omega
  have hlt : swapAdj k.val r.val.1 < swapAdj k.val r.val.2 := by
    change (swapAdj k.val r.val.1).val < (swapAdj k.val r.val.2).val
    rw [swapAdj_val _ hk1, swapAdj_val _ hk1]; split_ifs <;> omega
  simp only [reflRootA, hlt, ↓reduceDIte]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    have hnb : ∀ j : Fin n,
        (pathArr n o j i = true ∨ pathArr n o i j = true) ↔
          (j.val + 1 = i.val ∨ i.val + 1 = j.val) := by
      intro j
      simp only [pathArr]
      by_cases h1 : j.val + 1 = i.val
      · simp only [h1, show ¬(i.val + 1 = j.val) by omega, ↓reduceIte, true_or, iff_true]
        cases o i <;> simp
      · by_cases h2 : i.val + 1 = j.val
        · simp only [h1, h2, ↓reduceIte, or_true, iff_true]
          cases o j <;> simp
        · simp [h1, h2]
    have hsum :
        (∑ j : Fin n, if pathArr n o j i = true ∨ pathArr n o i j = true then vecA r j else 0) =
        (if h : 0 < i.val then vecA r ⟨i.val - 1, by omega⟩ else 0) +
        (if h : i.val + 1 < n then vecA r ⟨i.val + 1, h⟩ else 0) := by
      have hcongr :
          (∑ j : Fin n, if pathArr n o j i = true ∨ pathArr n o i j = true then vecA r j else 0) =
          (∑ j : Fin n, if j.val + 1 = i.val then vecA r j else 0) +
          (∑ j : Fin n, if i.val + 1 = j.val then vecA r j else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [if_congr (hnb j) rfl rfl]
        by_cases h1 : j.val + 1 = i.val
        · have h2 : ¬(i.val + 1 = j.val) := by omega
          simp [h1, h2]
        · by_cases h2 : i.val + 1 = j.val <;> simp [h1, h2]
      rw [hcongr]
      congr 1
      · by_cases h0 : 0 < i.val
        · simp only [h0, ↓reduceDIte]
          have he : ∀ j : Fin n, (j.val + 1 = i.val) ↔ (j = ⟨i.val - 1, by omega⟩) := by
            intro j; simp [Fin.ext_iff]; omega
          simp [he]
        · simp only [h0, ↓reduceDIte]
          apply Finset.sum_eq_zero; intro j _; split_ifs <;> omega
      · by_cases h1 : i.val + 1 < n
        · simp only [h1, ↓reduceDIte]
          have he : ∀ j : Fin n, (i.val + 1 = j.val) ↔ (j = ⟨i.val + 1, h1⟩) := by
            intro j; simp [Fin.ext_iff]; omega
          simp [he]
        · simp only [h1, ↓reduceDIte]
          apply Finset.sum_eq_zero; intro j _; split_ifs <;> omega
    rw [hsum]
    simp only [vecA, swapAdj_val _ hk1]
    split_ifs <;> omega
  · simp only [hik, ↓reduceIte, vecA, swapAdj_val _ hk1]
    have hne_ik : i.val ≠ k.val := fun e => hik (Fin.ext e)
    split_ifs <;> omega

end PosRoots

namespace PosRoots

/-- Positive roots of type `D_{f+2}`: `(a, b, negB)` with `a < b : Fin (f+2)`. -/
structure RootD' (f : ℕ) where
  a : Fin (f + 2)
  b : Fin (f + 2)
  lt : a < b
  negB : Bool
  deriving DecidableEq

lemma RootD'.ext_iff {f : ℕ} {r₁ r₂ : RootD' f} :
    r₁ = r₂ ↔ r₁.a = r₂.a ∧ r₁.b = r₂.b ∧ r₁.negB = r₂.negB := by
  rcases r₁ with ⟨a1, b1, _, n1⟩
  rcases r₂ with ⟨a2, b2, _, n2⟩
  dsimp only
  exact ⟨fun h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩,
         fun ⟨h1, h2, h3⟩ => by subst h1; subst h2; subst h3; rfl⟩

/-- Simple root `k` of `D_{f+2}`. -/
def simpleD (f : ℕ) (k : Fin (f + 2)) : RootD' f :=
  if h : k.val < f then
    ⟨⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩, by simp [Fin.lt_def], true⟩
  else if k.val = f then
    ⟨⟨f, by omega⟩, ⟨f + 1, by omega⟩, by simp [Fin.lt_def], false⟩
  else
    ⟨⟨f, by omega⟩, ⟨f + 1, by omega⟩, by simp [Fin.lt_def], true⟩

/-- Coordinate of `r` in the simple-root basis of `D_{f+2}`. -/
def vecD {f : ℕ} (r : RootD' f) (i : Fin (f + 2)) : ℤ :=
  if r.b.val ≤ f then
    if r.negB then
      if r.a.val ≤ i.val ∧ i.val < r.b.val then 1 else 0
    else
      if i.val < r.a.val then 0
      else if i.val < r.b.val then 1
      else if i.val < f then 2
      else 1
  else
    if i.val < r.a.val then 0
    else if i.val < f then 1
    else if r.negB then
      if i.val = f + 1 then 1 else 0
    else
      if i.val = f then 1 else 0

lemma vecD_flat {f : ℕ} (r : RootD' f) (i : Fin (f + 2)) :
    vecD r i =
      if r.b.val ≤ f then
        if r.negB then
          if r.a.val ≤ i.val ∧ i.val < r.b.val then 1 else 0
        else
          (if r.a.val ≤ i.val then 1 else 0) + (if r.b.val ≤ i.val ∧ i.val < f then 1 else 0)
      else if r.negB then
        if r.a.val ≤ i.val ∧ i.val < f then 1 else if i.val = f + 1 then 1 else 0
      else
        if r.a.val ≤ i.val ∧ i.val ≤ f then 1 else 0 := by
  have hi := i.isLt
  have ha := r.a.isLt
  have hb := r.b.isLt
  have hlt : r.a.val < r.b.val := r.lt
  dsimp only [vecD]
  by_cases hbf : r.b.val ≤ f <;> cases r.negB
  · rw [if_pos hbf, if_pos hbf, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; split_ifs <;> omega
  · rw [if_pos hbf, if_pos hbf, if_pos rfl, if_pos rfl]
  · rw [if_neg hbf, if_neg hbf, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; split_ifs <;> omega
  · rw [if_neg hbf, if_neg hbf, if_pos rfl, if_pos rfl]; split_ifs <;> omega

lemma vecD_simpleD {f : ℕ} (k i : Fin (f + 2)) :
    vecD (simpleD f k) i = if i = k then 1 else 0 := by
  have hi := i.isLt
  have hk := k.isLt
  simp only [Fin.ext_iff]
  by_cases h1 : k.val < f
  · dsimp only [simpleD, vecD]; rw [dif_pos h1]; dsimp; split_ifs <;> omega
  · by_cases h2 : k.val = f
    · dsimp only [simpleD, vecD]; rw [dif_neg h1, if_pos h2]; dsimp; split_ifs <;> omega
    · dsimp only [simpleD, vecD]; rw [dif_neg h1, if_neg h2]; dsimp; split_ifs <;> omega

/-- Action of simple reflection `s_k` on `RootD' f \ {simpleD f k}`. -/
def reflRootD {f : ℕ} (k : Fin (f + 2)) (r : RootD' f) : RootD' f :=
  if k.val < f then
    let a := swapAdj k.val r.a
    let b := swapAdj k.val r.b
    if h : a < b then ⟨a, b, h, r.negB⟩ else r
  else if k.val = f then
    let a := swapAdj f r.a
    let b := swapAdj f r.b
    if h : a < b then
      let negB' := if r.b.val ≥ f ∧ r.a.val < f then !r.negB else r.negB
      ⟨a, b, h, negB'⟩
    else r
  else
    let a := swapAdj f r.a
    let b := swapAdj f r.b
    if h : a < b then ⟨a, b, h, r.negB⟩ else r

lemma reflRootD_invol {f : ℕ} (k : Fin (f + 2)) (r : RootD' f) (hne : r ≠ simpleD f k) :
    reflRootD k (reflRootD k r) = r := by
  have hswap : ∀ (m : ℕ) (hm : m + 1 < f + 2) (x : Fin (f + 2)), swapAdj m (swapAdj m x) = x := by
    intro m hm x; apply Fin.ext; rw [swapAdj_val m hm, swapAdj_val m hm]; split_ifs <;> omega
  have hlt_r : r.a.val < r.b.val := r.lt
  by_cases hk1 : k.val < f
  · have hkm : k.val + 1 < f + 2 := by omega
    have hne' : ¬(r.a.val = k.val ∧ r.b.val = k.val + 1 ∧ r.negB = true) := by
      intro ⟨ha, hb, hn⟩
      apply hne; rw [RootD'.ext_iff]
      dsimp only [simpleD]; rw [dif_pos hk1]
      exact ⟨Fin.ext ha, Fin.ext hb, hn⟩
    by_cases hpair : r.a.val = k.val ∧ r.b.val = k.val + 1
    · have hnot : ¬(swapAdj k.val r.a < swapAdj k.val r.b) := by
        change ¬((swapAdj k.val r.a).val < (swapAdj k.val r.b).val)
        rw [swapAdj_val k.val hkm, swapAdj_val k.val hkm]; split_ifs <;> omega
      simp [reflRootD, hk1, hnot]
    · have hlt : swapAdj k.val r.a < swapAdj k.val r.b := by
        change (swapAdj k.val r.a).val < (swapAdj k.val r.b).val
        rw [swapAdj_val k.val hkm, swapAdj_val k.val hkm]; split_ifs <;> omega
      have hlt2 : swapAdj k.val (swapAdj k.val r.a) < swapAdj k.val (swapAdj k.val r.b) := by
        rw [hswap k.val hkm, hswap k.val hkm]; exact r.lt
      simp only [reflRootD, hk1, ↓reduceIte, hlt, ↓reduceDIte, hlt2]
      cases r; congr 1 <;> exact hswap k.val hkm _
  · have hfm : f + 1 < f + 2 := by omega
    by_cases hk2 : k.val = f
    · by_cases hpair : r.a.val = f ∧ r.b.val = f + 1
      · have hnot : ¬(swapAdj f r.a < swapAdj f r.b) := by
          change ¬((swapAdj f r.a).val < (swapAdj f r.b).val)
          rw [swapAdj_val f hfm, swapAdj_val f hfm]; split_ifs <;> omega
        have h1 : reflRootD k r = r := by
          dsimp only [reflRootD]; rw [if_neg hk1, if_pos hk2, dif_neg hnot]
        rw [h1, h1]
      · have hlt : swapAdj f r.a < swapAdj f r.b := by
          change (swapAdj f r.a).val < (swapAdj f r.b).val
          rw [swapAdj_val f hfm, swapAdj_val f hfm]; split_ifs <;> omega
        have hlt2 : swapAdj f (swapAdj f r.a) < swapAdj f (swapAdj f r.b) := by
          rw [hswap f hfm, hswap f hfm]; exact r.lt
        have hcond : ((swapAdj f r.b).val ≥ f ∧ (swapAdj f r.a).val < f) ↔
            (r.b.val ≥ f ∧ r.a.val < f) := by
          rw [swapAdj_val f hfm, swapAdj_val f hfm]; split_ifs <;> omega
        have h1 : reflRootD k r =
            ⟨swapAdj f r.a, swapAdj f r.b, hlt,
             if r.b.val ≥ f ∧ r.a.val < f then !r.negB else r.negB⟩ := by
          dsimp only [reflRootD]; rw [if_neg hk1, if_pos hk2, dif_pos hlt]
        rw [h1]
        dsimp only [reflRootD]
        rw [if_neg hk1, if_pos hk2, dif_pos hlt2]
        simp only [hcond]
        rcases r with ⟨ra, rb, rlt, rnb⟩
        congr 1
        · exact hswap f hfm ra
        · exact hswap f hfm rb
        · by_cases hc : rb.val ≥ f ∧ ra.val < f <;> simp [hc]
    · by_cases hpair : r.a.val = f ∧ r.b.val = f + 1
      · have hnot : ¬(swapAdj f r.a < swapAdj f r.b) := by
          change ¬((swapAdj f r.a).val < (swapAdj f r.b).val)
          rw [swapAdj_val f hfm, swapAdj_val f hfm]; split_ifs <;> omega
        have h1 : reflRootD k r = r := by
          dsimp only [reflRootD]; rw [if_neg hk1, if_neg hk2, dif_neg hnot]
        rw [h1, h1]
      · have hlt : swapAdj f r.a < swapAdj f r.b := by
          change (swapAdj f r.a).val < (swapAdj f r.b).val
          rw [swapAdj_val f hfm, swapAdj_val f hfm]; split_ifs <;> omega
        have hlt2 : swapAdj f (swapAdj f r.a) < swapAdj f (swapAdj f r.b) := by
          rw [hswap f hfm, hswap f hfm]; exact r.lt
        have h1 : reflRootD k r = ⟨swapAdj f r.a, swapAdj f r.b, hlt, r.negB⟩ := by
          dsimp only [reflRootD]; rw [if_neg hk1, if_neg hk2, dif_pos hlt]
        rw [h1]
        dsimp only [reflRootD]
        rw [if_neg hk1, if_neg hk2, dif_pos hlt2]
        rcases r with ⟨ra, rb, rlt, rnb⟩
        congr 1
        · exact hswap f hfm ra
        · exact hswap f hfm rb

lemma reflRootD_simpleD_self {f : ℕ} (k : Fin (f + 2)) :
    reflRootD k (simpleD f k) = simpleD f k := by
  have hfm : f + 1 < f + 2 := by omega
  by_cases hk1 : k.val < f
  · have ha : (simpleD f k).a.val = k.val := by dsimp only [simpleD]; rw [dif_pos hk1]
    have hb : (simpleD f k).b.val = k.val + 1 := by dsimp only [simpleD]; rw [dif_pos hk1]
    have hnot : ¬(swapAdj k.val (simpleD f k).a < swapAdj k.val (simpleD f k).b) := by
      change ¬((swapAdj k.val _).val < (swapAdj k.val _).val)
      rw [swapAdj_val k.val (by omega), swapAdj_val k.val (by omega), ha, hb]
      split_ifs <;> omega
    dsimp only [reflRootD]; rw [if_pos hk1, dif_neg hnot]
  · have hab : (simpleD f k).a.val = f ∧ (simpleD f k).b.val = f + 1 := by
      dsimp only [simpleD]; rw [dif_neg hk1]
      by_cases hk2 : k.val = f <;> [rw [if_pos hk2]; rw [if_neg hk2]] <;> exact ⟨rfl, rfl⟩
    have hnot : ¬(swapAdj f (simpleD f k).a < swapAdj f (simpleD f k).b) := by
      change ¬((swapAdj f _).val < (swapAdj f _).val)
      rw [swapAdj_val f hfm, swapAdj_val f hfm, hab.1, hab.2]
      split_ifs <;> omega
    dsimp only [reflRootD]; rw [if_neg hk1]
    by_cases hk2 : k.val = f
    · rw [if_pos hk2, dif_neg hnot]
    · rw [if_neg hk2, dif_neg hnot]

end PosRoots

namespace PosRoots

/-- Arrow predicate of the `D_{f+2}` quiver corresponding to `o`. -/
def typeDQArr (f : ℕ) (o : ℕ → Bool) (i j : Fin (f + 2)) : Bool :=
  if j.val + 1 = i.val ∧ i.val < f then o i.val
  else if i.val + 1 = j.val ∧ j.val < f then !o j.val
  else if i.val = f ∧ j.val + 1 = f then o (f + 1)
  else if i.val + 1 = f ∧ j.val = f then !o (f + 1)
  else if i.val = f + 1 ∧ j.val + 1 = f then o f
  else if i.val + 1 = f ∧ j.val = f + 1 then !o f
  else false

/-- Neighbor characterization in `typeDQArr` (independent of `o`). -/
lemma typeDQArr_adj {f : ℕ} (o : ℕ → Bool) (i j : Fin (f + 2)) :
    (typeDQArr f o j i = true ∨ typeDQArr f o i j = true) ↔
      (if i.val < f then
        j.val + 1 = i.val ∨
        (i.val + 1 < f ∧ j.val = i.val + 1) ∨
        (i.val + 1 = f ∧ (j.val = f ∨ j.val = f + 1))
      else
        j.val + 1 = f) := by
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  constructor
  · intro h
    rcases h with h | h <;> (dsimp only [typeDQArr] at h; split_ifs at h <;> (try simp at h) <;> (split_ifs <;> omega))
  · intro h
    by_cases hi1 : i.val < f
    · rw [if_pos hi1] at h
      rcases h with h1 | ⟨h2a, h2b⟩ | ⟨h3a, hjf | hjl⟩
      · cases hb : o i.val
        · left; dsimp only [typeDQArr]; rw [if_neg (by omega), if_pos ⟨h1, hi1⟩]; simp [hb]
        · right; dsimp only [typeDQArr]; rw [if_pos ⟨h1, hi1⟩]; exact hb
      · have hj_lt_f : j.val < f := by omega
        cases hb : o j.val
        · right; dsimp only [typeDQArr]; rw [if_neg (by omega), if_pos ⟨by omega, hj_lt_f⟩]; simp [hb]
        · left; dsimp only [typeDQArr]; rw [if_pos ⟨by omega, hj_lt_f⟩]; exact hb
      · cases hb : o (f + 1)
        · right; dsimp only [typeDQArr]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h3a, hjf⟩]; simp [hb]
        · left; dsimp only [typeDQArr]
          rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hjf, h3a⟩]; exact hb
      · cases hb : o f
        · right; dsimp only [typeDQArr]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_pos ⟨h3a, hjl⟩]; simp [hb]
        · left; dsimp only [typeDQArr]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_pos ⟨hjl, h3a⟩]; exact hb
    · rw [if_neg hi1] at h
      by_cases hif : i.val = f
      · cases hb : o (f + 1)
        · left; dsimp only [typeDQArr]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h, hif⟩]; simp [hb]
        · right; dsimp only [typeDQArr]
          rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hif, h⟩]; exact hb
      · have hil : i.val = f + 1 := by omega
        cases hb : o f
        · left; dsimp only [typeDQArr]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_pos ⟨h, hil⟩]; simp [hb]
        · right; dsimp only [typeDQArr]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_pos ⟨hil, h⟩]; exact hb

private lemma vecD_mk_flat {f : ℕ} (a b : Fin (f + 2)) (hlt : a < b) (nb : Bool) (i : Fin (f + 2)) :
    vecD ⟨a, b, hlt, nb⟩ i =
      if b.val ≤ f then
        if nb then
          if a.val ≤ i.val ∧ i.val < b.val then 1 else 0
        else
          (if a.val ≤ i.val then 1 else 0) + (if b.val ≤ i.val ∧ i.val < f then 1 else 0)
      else if nb then
        if a.val ≤ i.val ∧ i.val < f then 1 else if i.val = f + 1 then 1 else 0
      else
        if a.val ≤ i.val ∧ i.val ≤ f then 1 else 0 :=
  vecD_flat ⟨a, b, hlt, nb⟩ i

private lemma swapAdj_spec {f : ℕ} (m : ℕ) (hm : m + 1 < f + 2) (x : Fin (f + 2)) :
    ((swapAdj m x).val = m + 1 ∧ x.val = m) ∨
    ((swapAdj m x).val = m ∧ x.val = m + 1) ∨
    ((swapAdj m x).val = x.val ∧ x.val ≠ m ∧ x.val ≠ m + 1) := by
  rw [swapAdj_val m hm]
  by_cases h1 : x.val = m
  · left; rw [if_pos h1]; exact ⟨rfl, h1⟩
  · by_cases h2 : x.val = m + 1
    · right; left; rw [if_neg h1, if_pos h2]; exact ⟨rfl, h2⟩
    · right; right; rw [if_neg h1, if_neg h2]; exact ⟨rfl, h1, h2⟩

private lemma vecD_reflRootD_off {f : ℕ} (k : Fin (f + 2)) (r : RootD' f)
    (i : Fin (f + 2)) (hik : i ≠ k) :
    vecD (reflRootD k r) i = vecD r i := by
  have hi_lt := i.isLt
  have hk_lt := k.isLt
  have ha_lt := r.a.isLt
  have hb_lt := r.b.isLt
  have hlt_r : r.a.val < r.b.val := r.lt
  have hne_ik : i.val ≠ k.val := fun e => hik (Fin.ext e)
  have hlt_iff (m : ℕ) (hm : m + 1 < f + 2) :
      (swapAdj m r.a < swapAdj m r.b) ↔ ¬(r.a.val = m ∧ r.b.val = m + 1) := by
    change (swapAdj m r.a).val < (swapAdj m r.b).val ↔ _
    rw [swapAdj_val m hm, swapAdj_val m hm]; split_ifs <;> omega
  by_cases hk1 : k.val < f
  · have hm : k.val + 1 < f + 2 := by omega
    by_cases hlt : swapAdj k.val r.a < swapAdj k.val r.b
    · have hnp := (hlt_iff k.val hm).mp hlt
      have hrw : reflRootD k r = ⟨swapAdj k.val r.a, swapAdj k.val r.b, hlt, r.negB⟩ := by
        dsimp only [reflRootD]; rw [if_pos hk1, dif_pos hlt]
      rw [hrw, vecD_mk_flat, vecD_flat]
      have ha_le : ((swapAdj k.val r.a).val ≤ i.val) ↔ (r.a.val ≤ i.val) := by
        rw [swapAdj_val k.val hm]; split_ifs <;> omega
      have hb_le : ((swapAdj k.val r.b).val ≤ i.val) ↔ (r.b.val ≤ i.val) := by
        rw [swapAdj_val k.val hm]; split_ifs <;> omega
      have hb_gt : (i.val < (swapAdj k.val r.b).val) ↔ (i.val < r.b.val) := by
        rw [swapAdj_val k.val hm]; split_ifs <;> omega
      have hb_f : ((swapAdj k.val r.b).val ≤ f) ↔ (r.b.val ≤ f) := by
        rw [swapAdj_val k.val hm]; split_ifs <;> omega
      simp only [ha_le, hb_le, hb_gt, hb_f]
    · have hrw : reflRootD k r = r := by dsimp only [reflRootD]; rw [if_pos hk1, dif_neg hlt]
      rw [hrw]
  · have hm : f + 1 < f + 2 := by omega
    have ha_same : (swapAdj f r.a < swapAdj f r.b) → (swapAdj f r.a).val = r.a.val := by
      intro hlt; have := (hlt_iff f hm).mp hlt
      rw [swapAdj_val f hm]; split_ifs <;> omega
    by_cases hk2 : k.val = f
    · have hif1 : i.val < f ∨ i.val = f + 1 := by omega
      by_cases hlt : swapAdj f r.a < swapAdj f r.b
      · have hnp := (hlt_iff f hm).mp hlt
        have hsa := ha_same hlt
        have hrw : reflRootD k r =
            ⟨swapAdj f r.a, swapAdj f r.b, hlt,
             if r.b.val ≥ f ∧ r.a.val < f then !r.negB else r.negB⟩ := by
          dsimp only [reflRootD]; rw [if_neg hk1, if_pos hk2, dif_pos hlt]
        rw [hrw]
        rcases swapAdj_spec f hm r.b with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2, hb3⟩
        · have hc : r.b.val ≥ f ∧ r.a.val < f := by omega
          rw [if_pos hc, vecD_mk_flat, vecD_flat, hsa, hb1, hb2,
              if_neg (by omega : ¬(f + 1 ≤ f)), if_pos (le_refl f)]
          cases r.negB <;> (simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, eq_self, ite_true, ite_false]; split_ifs <;> omega)
        · have hc : r.b.val ≥ f ∧ r.a.val < f := by omega
          rw [if_pos hc, vecD_mk_flat, vecD_flat, hsa, hb1, hb2,
              if_pos (le_refl f), if_neg (by omega : ¬(f + 1 ≤ f))]
          cases r.negB <;> (simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, eq_self, ite_true, ite_false]; split_ifs <;> omega)
        · have hc : ¬(r.b.val ≥ f ∧ r.a.val < f) := by omega
          rw [if_neg hc, vecD_mk_flat, vecD_flat, hsa, hb1]
      · have hrw : reflRootD k r = r := by
          dsimp only [reflRootD]; rw [if_neg hk1, if_pos hk2, dif_neg hlt]
        rw [hrw]
    · have hk3 : k.val = f + 1 := by omega
      by_cases hlt : swapAdj f r.a < swapAdj f r.b
      · have hnp := (hlt_iff f hm).mp hlt
        have hsa := ha_same hlt
        have hrw : reflRootD k r = ⟨swapAdj f r.a, swapAdj f r.b, hlt, r.negB⟩ := by
          dsimp only [reflRootD]; rw [if_neg hk1, if_neg hk2, dif_pos hlt]
        rw [hrw, vecD_mk_flat, vecD_flat, hsa]
        rcases swapAdj_spec f hm r.b with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2, hb3⟩
        · rw [hb1, hb2, if_neg (by omega : ¬(f + 1 ≤ f)), if_pos (le_refl f)]
          cases r.negB <;> (simp only [Bool.false_eq_true, eq_self, ite_true, ite_false]; split_ifs <;> omega)
        · rw [hb1, hb2, if_pos (le_refl f), if_neg (by omega : ¬(f + 1 ≤ f))]
          cases r.negB <;> (simp only [Bool.false_eq_true, eq_self, ite_true, ite_false]; split_ifs <;> omega)
        · rw [hb1]
      · have hrw : reflRootD k r = r := by
          dsimp only [reflRootD]; rw [if_neg hk1, if_neg hk2, dif_neg hlt]
        rw [hrw]

private lemma vecD_reflRootD_diag_fork {f : ℕ} (hf : 0 < f) (k : Fin (f + 2))
    (hk1 : ¬(k.val < f)) (r : RootD' f) (hne : r ≠ simpleD f k) :
    vecD (reflRootD k r) k = - vecD r k + vecD r ⟨f - 1, by omega⟩ := by
  have hk_lt := k.isLt
  have ha_lt := r.a.isLt
  have hb_lt := r.b.isLt
  have hlt_r : r.a.val < r.b.val := r.lt
  have hm : f + 1 < f + 2 := by omega
  have hlt_iff : (swapAdj f r.a < swapAdj f r.b) ↔ ¬(r.a.val = f ∧ r.b.val = f + 1) := by
    change (swapAdj f r.a).val < (swapAdj f r.b).val ↔ _
    rw [swapAdj_val f hm, swapAdj_val f hm]; split_ifs <;> omega
  have ha_same : (swapAdj f r.a < swapAdj f r.b) → (swapAdj f r.a).val = r.a.val := by
    intro hlt; have := hlt_iff.mp hlt; rw [swapAdj_val f hm]; split_ifs <;> omega
  by_cases hk2 : k.val = f
  · have hne2 : ¬(r.a.val = f ∧ r.b.val = f + 1 ∧ r.negB = false) := by
      intro ⟨ha, hb, hn⟩
      apply hne; rw [RootD'.ext_iff]; dsimp only [simpleD]; rw [dif_neg hk1, if_pos hk2]
      exact ⟨Fin.ext ha, Fin.ext hb, hn⟩
    by_cases hlt : swapAdj f r.a < swapAdj f r.b
    · have hnp := hlt_iff.mp hlt
      have hsa := ha_same hlt
      have hrw : reflRootD k r =
          ⟨swapAdj f r.a, swapAdj f r.b, hlt,
           if r.b.val ≥ f ∧ r.a.val < f then !r.negB else r.negB⟩ := by
        dsimp only [reflRootD]; rw [if_neg hk1, if_pos hk2, dif_pos hlt]
      rw [hrw]
      have hra_lt_sw : (swapAdj f r.a).val < (swapAdj f r.b).val := hlt
      rcases swapAdj_spec f hm r.b with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2, hb3⟩
      · have hc : r.b.val ≥ f ∧ r.a.val < f := by omega
        rw [if_pos hc, vecD_mk_flat, vecD_flat, vecD_flat, hsa, hb1, hb2]
        dsimp only
        rw [if_neg (by omega : ¬(f + 1 ≤ f)), if_pos (le_refl f)]
        cases r.negB
        · simp only [hk2, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; split_ifs <;> omega
        · simp only [hk2, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]; split_ifs <;> omega
      · have hc : r.b.val ≥ f ∧ r.a.val < f := by omega
        rw [if_pos hc, vecD_mk_flat, vecD_flat, vecD_flat, hsa, hb1, hb2]
        dsimp only
        rw [if_pos (le_refl f), if_neg (by omega : ¬(f + 1 ≤ f))]
        cases r.negB
        · simp only [hk2, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; split_ifs <;> omega
        · simp only [hk2, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]; split_ifs <;> omega
      · have hc : ¬(r.b.val ≥ f ∧ r.a.val < f) := by omega
        have hbf : r.b.val ≤ f := by omega
        rw [if_neg hc, vecD_mk_flat, vecD_flat, vecD_flat, hsa, hb1]
        dsimp only
        rw [if_pos hbf]
        cases r.negB
        · simp only [hk2, Bool.false_eq_true, ite_false]; split_ifs <;> omega
        · simp only [hk2, ite_true]; split_ifs <;> omega
    · have hp : r.a.val = f ∧ r.b.val = f + 1 := by have := hlt_iff.not.mp hlt; omega
      have hnb : r.negB = true := by
        cases h : r.negB
        · exfalso; exact hne2 ⟨hp.1, hp.2, h⟩
        · rfl
      have hrw : reflRootD k r = r := by dsimp only [reflRootD]; rw [if_neg hk1, if_pos hk2, dif_neg hlt]
      rw [hrw, vecD_flat, vecD_flat]; dsimp only; simp only [hp.1, hp.2, hnb, hk2, ite_true]
      rw [if_neg (by omega : ¬(f + 1 ≤ f))]; split_ifs <;> omega
  · have hk3 : k.val = f + 1 := by omega
    have hne3 : ¬(r.a.val = f ∧ r.b.val = f + 1 ∧ r.negB = true) := by
      intro ⟨ha, hb, hn⟩
      apply hne; rw [RootD'.ext_iff]; dsimp only [simpleD]; rw [dif_neg hk1, if_neg hk2]
      exact ⟨Fin.ext ha, Fin.ext hb, hn⟩
    by_cases hlt : swapAdj f r.a < swapAdj f r.b
    · have hnp := hlt_iff.mp hlt
      have hsa := ha_same hlt
      have hrw : reflRootD k r = ⟨swapAdj f r.a, swapAdj f r.b, hlt, r.negB⟩ := by
        dsimp only [reflRootD]; rw [if_neg hk1, if_neg hk2, dif_pos hlt]
      rw [hrw, vecD_mk_flat, vecD_flat, vecD_flat, hsa]
      dsimp only
      rcases swapAdj_spec f hm r.b with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2, hb3⟩
      · have hra_f : r.a.val < f := by omega
        rw [hb1, hb2, if_neg (by omega : ¬(f + 1 ≤ f)), if_pos (le_refl f)]
        cases r.negB
        · simp only [hk3, Bool.false_eq_true, ite_false]; split_ifs <;> omega
        · simp only [hk3, ite_true]; split_ifs <;> omega
      · have hra_f : r.a.val < f := by
          have h1 : (swapAdj f r.a).val < (swapAdj f r.b).val := hlt
          omega
        rw [hb1, hb2, if_pos (le_refl f), if_neg (by omega : ¬(f + 1 ≤ f))]
        cases r.negB
        · simp only [hk3, Bool.false_eq_true, ite_false]; split_ifs <;> omega
        · simp only [hk3, ite_true]; split_ifs <;> omega
      · have hbf : r.b.val ≤ f := by omega
        rw [hb1, if_pos hbf]
        cases r.negB
        · simp only [hk3, Bool.false_eq_true, ite_false]; split_ifs <;> omega
        · simp only [hk3, ite_true]; split_ifs <;> omega
    · have hp : r.a.val = f ∧ r.b.val = f + 1 := by have := hlt_iff.not.mp hlt; omega
      have hnb : r.negB = false := by
        cases h : r.negB
        · rfl
        · exfalso; exact hne3 ⟨hp.1, hp.2, h⟩
      have hrw : reflRootD k r = r := by dsimp only [reflRootD]; rw [if_neg hk1, if_neg hk2, dif_neg hlt]
      rw [hrw, vecD_flat, vecD_flat]; dsimp only; simp only [hp.1, hp.2, hnb, hk3, Bool.false_eq_true, ite_false]
      rw [if_neg (by omega : ¬(f + 1 ≤ f))]; split_ifs <;> omega
private lemma stem_close_le_false {f : ℕ} (i : Fin (f + 2)) (hk1 : i.val < f)
    (ra rb sa sb : ℕ) (hlt_r : ra < rb) (hbf : rb ≤ f)
    (ha_c : sa = i.val + 1 ∧ ra = i.val ∨ sa = i.val ∧ ra = i.val + 1 ∨
            sa = ra ∧ ra ≠ i.val ∧ ra ≠ i.val + 1)
    (hb_c : sb = i.val + 1 ∧ rb = i.val ∨ sb = i.val ∧ rb = i.val + 1 ∨
            sb = rb ∧ rb ≠ i.val ∧ rb ≠ i.val + 1) :
    (if sa ≤ i.val then (1 : ℤ) else 0) + (if sb ≤ i.val ∧ i.val < f then 1 else 0) =
    -((if ra ≤ i.val then 1 else 0) + (if rb ≤ i.val ∧ i.val < f then 1 else 0)) +
      ((if 0 < i.val then
          (if ra ≤ i.val - 1 then 1 else 0) + (if rb ≤ i.val - 1 ∧ i.val - 1 < f then 1 else 0)
        else 0) +
       (if i.val + 1 < f then
          (if ra ≤ i.val + 1 then 1 else 0) + (if rb ≤ i.val + 1 ∧ i.val + 1 < f then 1 else 0)
        else 0) +
       (if i.val + 1 = f then (if ra ≤ f then 1 else 0) + 1 else 0)) := by
  have hb_aux :
      (if sb ≤ i.val ∧ i.val < f then (1 : ℤ) else 0) + (if rb ≤ i.val ∧ i.val < f then 1 else 0) =
      (if 0 < i.val then if rb ≤ i.val - 1 ∧ i.val - 1 < f then 1 else 0 else 0) +
       (if i.val + 1 < f then if rb ≤ i.val + 1 ∧ i.val + 1 < f then 1 else 0 else 0) +
       (if i.val + 1 = f then 1 else 0) := by
    by_cases h0 : 0 < i.val
    · rw [if_pos h0]; rcases hb_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hb2, hb3⟩ <;> (split_ifs <;> omega)
    · rw [if_neg h0]; rcases hb_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hb2, hb3⟩ <;> (split_ifs <;> omega)
  have ha_aux :
      (if sa ≤ i.val then (1 : ℤ) else 0) + (if ra ≤ i.val then 1 else 0) =
      (if 0 < i.val then if ra ≤ i.val - 1 then 1 else 0 else 0) +
       (if i.val + 1 < f then if ra ≤ i.val + 1 then 1 else 0 else 0) +
       (if i.val + 1 = f then if ra ≤ f then 1 else 0 else 0) := by
    by_cases h0 : 0 < i.val
    · rw [if_pos h0]; rcases ha_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ha2, ha3⟩ <;> (split_ifs <;> omega)
    · rw [if_neg h0]; rcases ha_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ha2, ha3⟩ <;> (split_ifs <;> omega)
  by_cases h0 : 0 < i.val <;> by_cases h1 : i.val + 1 < f <;> by_cases h2 : i.val + 1 = f <;>
    (simp only [h0, h1, h2, lt_irrefl, ite_true, ite_false] at ha_aux hb_aux ⊢; linarith)

private lemma stem_close_le_true {f : ℕ} (i : Fin (f + 2)) (hk1 : i.val < f)
    (ra rb sa sb : ℕ) (hlt_r : ra < rb) (hbf : rb ≤ f) (hnp : ¬(ra = i.val ∧ rb = i.val + 1))
    (ha_c : sa = i.val + 1 ∧ ra = i.val ∨ sa = i.val ∧ ra = i.val + 1 ∨
            sa = ra ∧ ra ≠ i.val ∧ ra ≠ i.val + 1)
    (hb_c : sb = i.val + 1 ∧ rb = i.val ∨ sb = i.val ∧ rb = i.val + 1 ∨
            sb = rb ∧ rb ≠ i.val ∧ rb ≠ i.val + 1) :
    (if sa ≤ i.val ∧ i.val < sb then (1 : ℤ) else 0) =
    -(if ra ≤ i.val ∧ i.val < rb then 1 else 0) +
      ((if 0 < i.val then if ra ≤ i.val - 1 ∧ i.val - 1 < rb then 1 else 0 else 0) +
       (if i.val + 1 < f then if ra ≤ i.val + 1 ∧ i.val + 1 < rb then 1 else 0 else 0) +
       (if i.val + 1 = f then (0 : ℤ) + 0 else 0)) := by
  by_cases h0 : 0 < i.val
  · rw [if_pos h0]
    rcases ha_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ha2, ha3⟩ <;>
      rcases hb_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hb2, hb3⟩ <;>
      (split_ifs <;> omega)
  · rw [if_neg h0]
    rcases ha_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ha2, ha3⟩ <;>
      rcases hb_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hb2, hb3⟩ <;>
      (split_ifs <;> omega)

private lemma stem_close_gt_false {f : ℕ} (i : Fin (f + 2)) (hk1 : i.val < f)
    (ra sa : ℕ) (ha_lt : ra < f + 2)
    (ha_c : sa = i.val + 1 ∧ ra = i.val ∨ sa = i.val ∧ ra = i.val + 1 ∨
            sa = ra ∧ ra ≠ i.val ∧ ra ≠ i.val + 1) :
    (if sa ≤ i.val ∧ i.val ≤ f then (1 : ℤ) else 0) =
    -(if ra ≤ i.val ∧ i.val ≤ f then 1 else 0) +
      ((if 0 < i.val then if ra ≤ i.val - 1 ∧ i.val - 1 ≤ f then 1 else 0 else 0) +
       (if i.val + 1 < f then if ra ≤ i.val + 1 ∧ i.val + 1 ≤ f then 1 else 0 else 0) +
       (if i.val + 1 = f then (if ra ≤ f then 1 else 0) + 0 else 0)) := by
  by_cases h0 : 0 < i.val
  · rw [if_pos h0]; rcases ha_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ha2, ha3⟩ <;> (split_ifs <;> omega)
  · rw [if_neg h0]; rcases ha_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ha2, ha3⟩ <;> (split_ifs <;> omega)

private lemma stem_close_gt_true {f : ℕ} (i : Fin (f + 2)) (hk1 : i.val < f)
    (ra sa : ℕ) (hra_f : ra ≤ f)
    (ha_c : sa = i.val + 1 ∧ ra = i.val ∨ sa = i.val ∧ ra = i.val + 1 ∨
            sa = ra ∧ ra ≠ i.val ∧ ra ≠ i.val + 1) :
    (if sa ≤ i.val ∧ i.val < f then (1 : ℤ) else 0) =
    -(if ra ≤ i.val ∧ i.val < f then 1 else 0) +
      ((if 0 < i.val then if ra ≤ i.val - 1 ∧ i.val - 1 < f then 1 else 0 else 0) +
       (if i.val + 1 < f then if ra ≤ i.val + 1 ∧ i.val + 1 < f then 1 else 0 else 0) +
       (if i.val + 1 = f then (0 : ℤ) + 1 else 0)) := by
  by_cases h0 : 0 < i.val
  · rw [if_pos h0]; rcases ha_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ha2, ha3⟩ <;> (split_ifs <;> omega)
  · rw [if_neg h0]; rcases ha_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ha2, ha3⟩ <;> (split_ifs <;> omega)

private lemma vecD_reflRootD_diag_stem {f : ℕ} (i : Fin (f + 2)) (hk1 : i.val < f)
    (r : RootD' f) (hne : r ≠ simpleD f i) :
    vecD (reflRootD i r) i =
      -vecD r i +
        ((if h0 : 0 < i.val then vecD r ⟨i.val - 1, by omega⟩ else 0) +
         (if h1 : i.val + 1 < f then vecD r ⟨i.val + 1, by omega⟩ else 0) +
         (if i.val + 1 = f then vecD r ⟨f, by omega⟩ + vecD r ⟨f + 1, by omega⟩ else 0)) := by
  have hi_lt := i.isLt
  have ha_lt := r.a.isLt
  have hb_lt := r.b.isLt
  have hlt_r : r.a.val < r.b.val := r.lt
  have hm : i.val + 1 < f + 2 := by omega
  have hne1 : ¬(r.a.val = i.val ∧ r.b.val = i.val + 1 ∧ r.negB = true) := by
    intro ⟨ha, hb, hn⟩
    apply hne; rw [RootD'.ext_iff]; dsimp only [simpleD]; rw [dif_pos hk1]
    exact ⟨Fin.ext ha, Fin.ext hb, hn⟩
  have hlt_iff : (swapAdj i.val r.a < swapAdj i.val r.b) ↔
      ¬(r.a.val = i.val ∧ r.b.val = i.val + 1) := by
    change (swapAdj i.val r.a).val < (swapAdj i.val r.b).val ↔ _
    rw [swapAdj_val i.val hm, swapAdj_val i.val hm]; split_ifs <;> omega
  by_cases hlt : swapAdj i.val r.a < swapAdj i.val r.b
  · have hnp := hlt_iff.mp hlt
    have hrw : reflRootD i r = ⟨swapAdj i.val r.a, swapAdj i.val r.b, hlt, r.negB⟩ := by
      dsimp only [reflRootD]; rw [if_pos hk1, dif_pos hlt]
    rw [hrw, vecD_mk_flat]
    have hb_f : ((swapAdj i.val r.b).val ≤ f) ↔ (r.b.val ≤ f) := by
      rw [swapAdj_val i.val hm]; split_ifs <;> omega
    simp only [hb_f]
    have hterm0 : (if h0 : 0 < i.val then vecD r ⟨i.val - 1, by omega⟩ else 0) =
        if 0 < i.val then
          if r.b.val ≤ f then
            if r.negB = true then if r.a.val ≤ i.val - 1 ∧ i.val - 1 < r.b.val then 1 else 0
            else (if r.a.val ≤ i.val - 1 then 1 else 0) + (if r.b.val ≤ i.val - 1 ∧ i.val - 1 < f then 1 else 0)
          else if r.negB = true then if r.a.val ≤ i.val - 1 ∧ i.val - 1 < f then 1 else 0
          else if r.a.val ≤ i.val - 1 ∧ i.val - 1 ≤ f then 1 else 0
        else 0 := by
      by_cases h0 : 0 < i.val
      · rw [dif_pos h0, if_pos h0, vecD_flat]; dsimp only
        rw [if_neg (by omega : ¬(i.val - 1 = f + 1))]
      · rw [dif_neg h0, if_neg h0]
    have hterm1 : (if h1 : i.val + 1 < f then vecD r ⟨i.val + 1, by omega⟩ else 0) =
        if i.val + 1 < f then
          if r.b.val ≤ f then
            if r.negB = true then if r.a.val ≤ i.val + 1 ∧ i.val + 1 < r.b.val then 1 else 0
            else (if r.a.val ≤ i.val + 1 then 1 else 0) + (if r.b.val ≤ i.val + 1 ∧ i.val + 1 < f then 1 else 0)
          else if r.negB = true then if r.a.val ≤ i.val + 1 ∧ i.val + 1 < f then 1 else 0
          else if r.a.val ≤ i.val + 1 ∧ i.val + 1 ≤ f then 1 else 0
        else 0 := by
      by_cases h1 : i.val + 1 < f
      · rw [dif_pos h1, if_pos h1, vecD_flat]; dsimp only
        rw [if_neg (by omega : ¬(i.val + 1 = f + 1))]
      · rw [dif_neg h1, if_neg h1]
    have hterm2 : (if i.val + 1 = f then vecD r ⟨f, by omega⟩ + vecD r ⟨f + 1, by omega⟩ else 0) =
        if i.val + 1 = f then
          (if r.b.val ≤ f then
            if r.negB = true then 0 else (if r.a.val ≤ f then 1 else 0)
           else if r.negB = true then 0 else (if r.a.val ≤ f then 1 else 0)) +
          (if r.b.val ≤ f then
            if r.negB = true then 0 else 1
           else if r.negB = true then 1 else 0)
        else 0 := by
      by_cases h2 : i.val + 1 = f
      · rw [if_pos h2, if_pos h2, vecD_flat, vecD_flat]; dsimp only
        by_cases hbf : r.b.val ≤ f <;> cases r.negB <;>
          (simp only [hbf, Bool.false_eq_true, ite_true, ite_false]; split_ifs <;> omega)
      · rw [if_neg h2, if_neg h2]
    rw [hterm0, hterm1, hterm2, vecD_flat r i]
    rw [if_neg (by omega : ¬(i.val = f + 1))]
    have ha_sp := swapAdj_spec i.val hm r.a
    have hb_sp := swapAdj_spec i.val hm r.b
    by_cases hbf : r.b.val ≤ f <;> cases hnb : r.negB
    · simp only [hbf, Bool.false_eq_true, ite_true, ite_false]
      exact stem_close_le_false i hk1 r.a.val r.b.val _ _ hlt_r hbf ha_sp hb_sp
    · simp only [hbf, ite_true]
      exact stem_close_le_true i hk1 r.a.val r.b.val _ _ hlt_r hbf hnp ha_sp hb_sp
    · simp only [hbf, Bool.false_eq_true, ite_false]
      exact stem_close_gt_false i hk1 r.a.val _ ha_lt ha_sp
    · simp only [hbf, ite_true, ite_false]
      exact stem_close_gt_true i hk1 r.a.val _ (by omega) ha_sp
  · have hp : r.a.val = i.val ∧ r.b.val = i.val + 1 := by have := hlt_iff.not.mp hlt; omega
    have hnb : r.negB = false := by
      cases h : r.negB
      · rfl
      · exfalso; exact hne1 ⟨hp.1, hp.2, h⟩
    have hrw : reflRootD i r = r := by dsimp only [reflRootD]; rw [if_pos hk1, dif_neg hlt]
    rw [hrw]
    have hbf : r.b.val ≤ f := by omega
    by_cases h0 : 0 < i.val
    · rw [dif_pos h0]
      by_cases h1 : i.val + 1 < f
      · rw [dif_pos h1, if_neg (by omega : i.val + 1 ≠ f),
            vecD_flat r i, vecD_flat r ⟨i.val - 1, by omega⟩, vecD_flat r ⟨i.val + 1, by omega⟩]
        dsimp only; simp only [if_pos hbf, hnb, Bool.false_eq_true, ite_false]; split_ifs <;> omega
      · have h2 : i.val + 1 = f := by omega
        rw [dif_neg h1, if_pos h2, vecD_flat r i, vecD_flat r ⟨i.val - 1, by omega⟩,
            vecD_flat r ⟨f, by omega⟩, vecD_flat r ⟨f + 1, by omega⟩]
        dsimp only; simp only [if_pos hbf, hnb, Bool.false_eq_true, ite_false]; split_ifs <;> omega
    · rw [dif_neg h0]
      by_cases h1 : i.val + 1 < f
      · rw [dif_pos h1, if_neg (by omega : i.val + 1 ≠ f),
            vecD_flat r i, vecD_flat r ⟨i.val + 1, by omega⟩]
        dsimp only; simp only [if_pos hbf, hnb, Bool.false_eq_true, ite_false]; split_ifs <;> omega
      · have h2 : i.val + 1 = f := by omega
        rw [dif_neg h1, if_pos h2, vecD_flat r i,
            vecD_flat r ⟨f, by omega⟩, vecD_flat r ⟨f + 1, by omega⟩]
        dsimp only; simp only [if_pos hbf, hnb, Bool.false_eq_true, ite_false]; split_ifs <;> omega

/-- `reflRootD` matches `TreeQuiver.reflVec` on `vecD`! -/
lemma vecD_reflRootD {f : ℕ} (hf : 0 < f) (o : ℕ → Bool) (k : Fin (f + 2)) (r : RootD' f)
    (hne : r ≠ simpleD f k) (i : Fin (f + 2)) :
    vecD (reflRootD k r) i =
      if i = k then -(vecD r k) + ∑ j : Fin (f + 2),
        (if typeDQArr f o j k ∨ typeDQArr f o k j then vecD r j else 0)
      else vecD r i := by
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl]
    have hlt_r : r.a.val < r.b.val := r.lt
    have hsum_adj : ∀ (m : Fin (f + 2)),
        (∑ j : Fin (f + 2), if typeDQArr f o j m ∨ typeDQArr f o m j then vecD r j else 0) =
        (if h : 0 < m.val then
          if hm : m.val < f then vecD r ⟨m.val - 1, by omega⟩ else vecD r ⟨f - 1, by omega⟩
        else 0) +
        (if h : m.val + 1 < f then vecD r ⟨m.val + 1, by omega⟩ else 0) +
        (if m.val + 1 = f then vecD r ⟨f, by omega⟩ + vecD r ⟨f + 1, by omega⟩ else 0) := by
      intro m
      have hcongr : ∀ j : Fin (f + 2),
          (if typeDQArr f o j m ∨ typeDQArr f o m j then vecD r j else 0) =
          (if (if m.val < f then j.val + 1 = m.val else j.val + 1 = f) then vecD r j else 0) +
          (if m.val < f ∧ m.val + 1 < f ∧ j.val = m.val + 1 then vecD r j else 0) +
          (if m.val + 1 = f ∧ (j.val = f ∨ j.val = f + 1) then vecD r j else 0) := by
        intro j
        rw [if_congr (typeDQArr_adj o m j) rfl rfl]
        split_ifs <;> omega
      simp_rw [hcongr, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · by_cases hm : m.val < f
          · by_cases h0 : 0 < m.val
            · simp only [hm, h0, ↓reduceIte, ↓reduceDIte]
              have he : ∀ j : Fin (f + 2), (j.val + 1 = m.val) ↔ (j = ⟨m.val - 1, by omega⟩) := by
                intro j; simp [Fin.ext_iff]; omega
              simp [he]
            · simp only [hm, h0, ↓reduceIte, ↓reduceDIte]
              apply Finset.sum_eq_zero; intro j _; split_ifs <;> omega
          · have h0 : 0 < m.val := by omega
            simp only [hm, h0, ↓reduceIte, ↓reduceDIte]
            have he : ∀ j : Fin (f + 2), (j.val + 1 = f) ↔ (j = ⟨f - 1, by omega⟩) := by
              intro j; simp [Fin.ext_iff]; omega
            simp [he]
        · by_cases h1 : m.val + 1 < f
          · have hm : m.val < f := by omega
            simp only [h1, hm, true_and, ↓reduceDIte]
            have he : ∀ j : Fin (f + 2), (j.val = m.val + 1) ↔ (j = ⟨m.val + 1, by omega⟩) := by
              intro j; simp [Fin.ext_iff]
            simp [he]
          · simp only [h1, ↓reduceIte, ↓reduceDIte, and_false, false_and]
            simp
      · by_cases h1 : m.val + 1 = f
        · simp only [h1, true_and]
          have he : ∀ j : Fin (f + 2),
              (if j.val = f ∨ j.val = f + 1 then vecD r j else 0) =
              (if j = ⟨f, by omega⟩ then vecD r j else 0) +
              (if j = ⟨f + 1, by omega⟩ then vecD r j else 0) := by
            intro j; simp only [Fin.ext_iff]; split_ifs <;> omega
          simp_rw [he]
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hsum_adj i]
    by_cases hk1 : i.val < f
    · rw [vecD_reflRootD_diag_stem i hk1 r hne]
      by_cases h0 : 0 < i.val
      · rw [dif_pos h0, dif_pos h0, dif_pos hk1]
      · rw [dif_neg h0, dif_neg h0]
    · rw [vecD_reflRootD_diag_fork hf i hk1 r hne]
      have h0 : 0 < i.val := by omega
      have hnf1 : ¬(i.val + 1 < f) := by omega
      have hnf2 : i.val + 1 ≠ f := by omega
      rw [dif_pos h0, dif_neg hk1, dif_neg hnf1, if_neg hnf2]; ring
  · rw [if_neg hik]
    exact vecD_reflRootD_off k r i hik

end PosRoots

namespace QuiverSys

open Polynomial
open scoped Classical

private lemma finQuiver_ext {n : ℕ} {Q₁ Q₂ : TreeQuiver.FinQuiver n}
    (h : Q₁.arr = Q₂.arr) : Q₁ = Q₂ := by
  cases Q₁; cases Q₂; dsimp only at h; subst h; rfl

def typeDQ (f : ℕ) (o : ℕ → Bool) : TreeQuiver.FinQuiver (f + 2) where
  arr := PosRoots.typeDQArr f o
  loopless i := by
    dsimp only [PosRoots.typeDQArr]
    split_ifs <;> first | rfl | omega
  antisym i j h := by
    dsimp only [PosRoots.typeDQArr] at h ⊢
    by_cases h1 : j.val + 1 = i.val ∧ i.val < f
    · rw [if_pos h1] at h
      rw [if_neg (by omega), if_pos ⟨h1.1, by omega⟩, h]; rfl
    · rw [if_neg h1] at h
      by_cases h2 : i.val + 1 = j.val ∧ j.val < f
      · rw [if_pos h2] at h
        have ho : o j.val = false := by cases hb : o j.val <;> simp_all
        rw [if_pos ⟨h2.1, h2.2⟩, ho]
      · rw [if_neg h2] at h
        by_cases h3 : i.val = f ∧ j.val + 1 = f
        · rw [if_pos h3] at h
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h3.2, h3.1⟩, h]; rfl
        · rw [if_neg h3] at h
          by_cases h4 : i.val + 1 = f ∧ j.val = f
          · rw [if_pos h4] at h
            have ho : o (f + 1) = false := by cases hb : o (f + 1) <;> simp_all
            rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h4.2, h4.1⟩, ho]
          · rw [if_neg h4] at h
            by_cases h5 : i.val = f + 1 ∧ j.val + 1 = f
            · rw [if_pos h5] at h
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_pos ⟨h5.2, h5.1⟩, h]; rfl
            · rw [if_neg h5] at h
              by_cases h6 : i.val + 1 = f ∧ j.val = f + 1
              · rw [if_pos h6] at h
                have ho : o f = false := by cases hb : o f <;> simp_all
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                    if_pos ⟨h6.2, h6.1⟩, ho]
              · rw [if_neg h6] at h; simp at h

def restrictQ {n : ℕ} (S : Finset (Fin n)) (Q : TreeQuiver.FinQuiver n) :
    TreeQuiver.FinQuiver n where
  arr i j := if i ∈ S ∧ j ∈ S then Q.arr i j else false
  loopless i := by simp [Q.loopless]
  antisym i j h := by
    by_cases hij : i ∈ S ∧ j ∈ S
    · rw [if_pos hij] at h
      simp [hij.2, hij.1, Q.antisym i j h]
    · rw [if_neg hij] at h; simp at h

lemma restrictQ_idem {n : ℕ} (S : Finset (Fin n)) (Q : TreeQuiver.FinQuiver n) :
    restrictQ S (restrictQ S Q) = restrictQ S Q := by
  cases Q; simp only [restrictQ, TreeQuiver.FinQuiver.mk.injEq]
  funext i j; by_cases h : i ∈ S ∧ j ∈ S <;> simp [h]

def subAdjD (f : ℕ) (Q : TreeQuiver.FinQuiver (f + 2)) : Prop :=
  ∀ i j : Fin (f + 2), (Q.arr j i = true ∨ Q.arr i j = true) →
    (if i.val < f then
      j.val + 1 = i.val ∨
      (i.val + 1 < f ∧ j.val = i.val + 1) ∨
      (i.val + 1 = f ∧ (j.val = f ∨ j.val = f + 1))
    else
      j.val + 1 = f)

def exactAdjD (f : ℕ) (S : Finset (Fin (f + 2))) (Q : TreeQuiver.FinQuiver (f + 2)) : Prop :=
  (∀ i j, Q.arr i j = true → i ∈ S ∧ j ∈ S) ∧
  ∀ i ∈ S, ∀ j ∈ S, (Q.arr j i = true ∨ Q.arr i j = true) ↔
    (if i.val < f then
      j.val + 1 = i.val ∨
      (i.val + 1 < f ∧ j.val = i.val + 1) ∨
      (i.val + 1 = f ∧ (j.val = f ∨ j.val = f + 1))
    else
      j.val + 1 = f)

lemma exactAdjD_restrict_typeDQ (f : ℕ) (o : ℕ → Bool) (S : Finset (Fin (f + 2))) :
    exactAdjD f S (restrictQ S (typeDQ f o)) := by
  refine ⟨?_, ?_⟩
  · intro i j h; dsimp only [restrictQ] at h; by_cases hs : i ∈ S ∧ j ∈ S
    · exact hs
    · simp [hs] at h
  · intro i hi j hj
    have h1 : (restrictQ S (typeDQ f o)).arr j i = PosRoots.typeDQArr f o j i := by
      simp [restrictQ, typeDQ, hi, hj]
    have h2 : (restrictQ S (typeDQ f o)).arr i j = PosRoots.typeDQArr f o i j := by
      simp [restrictQ, typeDQ, hi, hj]
    rw [h1, h2]
    exact PosRoots.typeDQArr_adj o i j

lemma exactAdjD_flipAt_restrict {f : ℕ} {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (k : Fin (f + 2)) (hQ : exactAdjD f S Q) :
    exactAdjD f S (restrictQ S (TreeQuiver.flipAt k Q)) := by
  refine ⟨?_, ?_⟩
  · intro i j h; dsimp only [restrictQ] at h; by_cases hs : i ∈ S ∧ j ∈ S
    · exact hs
    · simp [hs] at h
  · intro i hi j hj
    simp only [restrictQ, hi, hj, and_self, ↓reduceIte, TreeQuiver.flipAt]
    rw [← hQ.2 i hi j hj]
    by_cases h : i = k ∨ j = k
    · have h' : j = k ∨ i = k := h.symm
      simp only [h, h', ↓reduceIte]; exact or_comm
    · have h' : ¬(j = k ∨ i = k) := fun hc => h hc.symm
      simp [h, h']

lemma subAdjD_of_exactAdjD {f : ℕ} {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : exactAdjD f S Q) : subAdjD f Q := by
  intro i j h
  have hs : i ∈ S ∧ j ∈ S := by
    rcases h with h | h
    · exact ⟨(hQ.1 j i h).2, (hQ.1 j i h).1⟩
    · exact hQ.1 i j h
  exact (hQ.2 i hs.1 j hs.2).mp h

-- Unified namespace continuation

lemma exactAdjD_flipAt {f : ℕ} {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (k : Fin (f + 2)) (hQ : exactAdjD f S Q) :
    exactAdjD f S (TreeQuiver.flipAt k Q) := by
  refine ⟨?_, ?_⟩
  · intro i j h
    dsimp only [TreeQuiver.flipAt] at h
    by_cases hik : i = k ∨ j = k
    · rw [if_pos hik] at h; exact ⟨(hQ.1 j i h).2, (hQ.1 j i h).1⟩
    · rw [if_neg hik] at h; exact hQ.1 i j h
  · intro i hi j hj
    dsimp only [TreeQuiver.flipAt]
    rw [← hQ.2 i hi j hj]
    by_cases hik : i = k ∨ j = k
    · have hjk : j = k ∨ i = k := hik.symm
      simp only [hik, hjk, ↓reduceIte]; exact or_comm
    · have hjk : ¬(j = k ∨ i = k) := fun hc => hik hc.symm
      simp [hik, hjk]

lemma subAdjD_unique_pred {f : ℕ} (hf : 0 < f) {Q : TreeQuiver.FinQuiver (f + 2)}
    (hQ : subAdjD f Q) (u : Fin (f + 2)) (hu : 0 < u.val) :
    ∃ p : Fin (f + 2), p.val < u.val ∧
      ∀ x : Fin (f + 2), x.val < u.val →
        (Q.arr x u = true ∨ Q.arr u x = true) → x = p := by
  have hu_lt := u.isLt
  by_cases huf : u.val < f
  · refine ⟨⟨u.val - 1, by omega⟩, show u.val - 1 < u.val by omega, ?_⟩
    intro x hx hadj
    have h := hQ u x hadj
    rw [if_pos huf] at h
    apply Fin.ext; dsimp only; omega
  · refine ⟨⟨f - 1, by omega⟩, show f - 1 < u.val by omega, ?_⟩
    intro x _ hadj
    have h := hQ u x hadj
    rw [if_neg huf] at h
    apply Fin.ext; dsimp only; omega

lemma subAdjD_acyc {f : ℕ} (hf : 0 < f) {Q : TreeQuiver.FinQuiver (f + 2)}
    (hQ : subAdjD f Q) (T : Finset (Fin (f + 2))) (hne : T.Nonempty) :
    ∃ v ∈ T, ∀ w ∈ T, Q.arr v w = false := by
  have aux : ∀ (m : ℕ), m ≤ f + 2 →
      ∀ U : Finset (Fin (f + 2)), (∀ x ∈ U, x.val < m) → U.Nonempty →
        ∃ v ∈ U, ∀ w ∈ U, Q.arr v w = false := by
    intro m
    induction m with
    | zero =>
      intro _ U hU ⟨x, hx⟩
      exact absurd (hU x hx) (by omega)
    | succ m ih =>
      intro hm U hU hUne
      let u : Fin (f + 2) := ⟨m, hm⟩
      by_cases huU : u ∈ U
      · by_cases hrem : (U.erase u).Nonempty
        · by_cases husink : ∀ w ∈ U.erase u, Q.arr u w = false
          · refine ⟨u, huU, fun w hw => ?_⟩
            by_cases hwu : w = u
            · subst hwu; exact Q.loopless u
            · exact husink w (Finset.mem_erase.mpr ⟨hwu, hw⟩)
          · have hex : ∃ w ∈ U.erase u, Q.arr u w = true := by
              by_contra hc
              apply husink; intro w hw
              cases h : Q.arr u w
              · rfl
              · exact absurd ⟨w, hw, h⟩ hc
            obtain ⟨w₀, hw₀, haw₀⟩ := hex
            have hm_pos : 0 < u.val := by
              have := hU w₀ (Finset.mem_of_mem_erase hw₀)
              have hne_w : w₀.val ≠ m := fun e => (Finset.mem_erase.mp hw₀).1 (Fin.ext e)
              dsimp [u]; omega
            obtain ⟨p, _, hp_uniq⟩ := subAdjD_unique_pred hf hQ u hm_pos
            have hw₀_lt : w₀.val < u.val := by
              have := hU w₀ (Finset.mem_of_mem_erase hw₀)
              have hne_w : w₀.val ≠ m := fun e => (Finset.mem_erase.mp hw₀).1 (Fin.ext e)
              dsimp [u]; omega
            have hw₀_eq : w₀ = p := hp_uniq w₀ hw₀_lt (Or.inr haw₀)
            subst hw₀_eq
            have hno_in : ∀ x ∈ U.erase u, Q.arr x u = false := by
              intro x hx
              have hx_lt : x.val < u.val := by
                have := hU x (Finset.mem_of_mem_erase hx)
                have hne_x : x.val ≠ m := fun e => (Finset.mem_erase.mp hx).1 (Fin.ext e)
                dsimp [u]; omega
              cases h : Q.arr x u
              · rfl
              · have hxp : x = w₀ := hp_uniq x hx_lt (Or.inl h)
                subst hxp
                have := Q.antisym u x haw₀
                rw [this] at h; cases h
            have hU' : ∀ x ∈ U.erase u, x.val < m := by
              intro x hx
              have h1 := hU x (Finset.mem_of_mem_erase hx)
              have h2 : x.val ≠ m := fun e => (Finset.mem_erase.mp hx).1 (Fin.ext e)
              omega
            obtain ⟨v, hv, hvs⟩ := ih (by omega) (U.erase u) hU' hrem
            refine ⟨v, Finset.mem_of_mem_erase hv, fun w hw => ?_⟩
            by_cases hwu : w = u
            · subst hwu; exact hno_in v hv
            · exact hvs w (Finset.mem_erase.mpr ⟨hwu, hw⟩)
        · refine ⟨u, huU, fun w hw => ?_⟩
          have hwu : w = u := by
            by_contra hne'
            exact hrem ⟨w, Finset.mem_erase.mpr ⟨hne', hw⟩⟩
          subst hwu; exact Q.loopless u
      · apply ih (by omega) U _ hUne
        intro x hx
        have h1 := hU x hx
        have h2 : x.val ≠ m := fun (e : x.val = m) => huU ((show x = u from Fin.ext e) ▸ hx)
        omega
  exact aux (f + 2) le_rfl T (fun x _ => x.isLt) hne

-- Unified namespace continuation

noncomputable instance instFintypeRootD' (f : ℕ) : Fintype (PosRoots.RootD' f) :=
  Fintype.ofEquiv {p : (Fin (f + 2) × Fin (f + 2)) × Bool // p.1.1 < p.1.2}
    { toFun := fun ⟨⟨⟨a, b⟩, nb⟩, h⟩ => ⟨a, b, h, nb⟩
      invFun := fun ⟨a, b, h, nb⟩ => ⟨⟨⟨a, b⟩, nb⟩, h⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

lemma vecD_nonneg {f : ℕ} (r : PosRoots.RootD' f) (i : Fin (f + 2)) :
    0 ≤ PosRoots.vecD r i := by
  dsimp only [PosRoots.vecD]; split_ifs <;> omega

lemma vecD_eq_stdBasis_simpleD {f : ℕ} (k : Fin (f + 2)) :
    PosRoots.vecD (PosRoots.simpleD f k) = TreeQuiver.stdBasis k := by
  funext i; rw [PosRoots.vecD_simpleD]; rfl

abbrev SubRoot (f : ℕ) (S : Finset (Fin (f + 2))) :=
  {r : PosRoots.RootD' f // ∀ m ∉ S, PosRoots.vecD r m = 0}

abbrev SubVertex (f : ℕ) (S : Finset (Fin (f + 2))) :=
  SubRoot f S ⊕ {k : Fin (f + 2) // k ∈ S}

def SubSys (f : ℕ) (S : Finset (Fin (f + 2))) (Q : TreeQuiver.FinQuiver (f + 2)) :
    SysIso.Sys (SubVertex f S) where
  rel
    | .inl x, .inl y =>
        0 ≤ TreeQuiver.bilin Q (PosRoots.vecD x.val) (PosRoots.vecD y.val) ∧
        0 ≤ TreeQuiver.bilin Q (PosRoots.vecD y.val) (PosRoots.vecD x.val)
    | .inl x, .inr k => PosRoots.vecD x.val k.val = 0
    | .inr k, .inl x => PosRoots.vecD x.val k.val = 0
    | .inr _, .inr _ => True
  mark
    | .inl _ => False
    | .inr _ => True

lemma SubSys_rel_symm {f : ℕ} {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (u v : SubVertex f S) :
    (SubSys f S Q).rel u v ↔ (SubSys f S Q).rel v u := by
  cases u <;> cases v <;> simp [SubSys, and_comm]

def simpleSubRoot {f : ℕ} {S : Finset (Fin (f + 2))} (k : Fin (f + 2)) (hk : k ∈ S) :
    SubRoot f S :=
  ⟨PosRoots.simpleD f k, fun m hm => by
    rw [PosRoots.vecD_simpleD, if_neg (fun (e : m = k) => hm (e.symm ▸ hk))]⟩

lemma vecD_reflRootD_of_exactAdjD {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (r : SubRoot f S)
    (hne : r.val ≠ PosRoots.simpleD f k) :
    PosRoots.vecD (PosRoots.reflRootD k r.val) =
      TreeQuiver.reflVec Q k (PosRoots.vecD r.val) := by
  funext i
  rw [PosRoots.vecD_reflRootD hf (fun _ => false) k r.val hne i]
  dsimp only [TreeQuiver.reflVec]
  by_cases hik : i = k
  · subst hik; simp only [↓reduceIte]; congr 1
    apply Finset.sum_congr rfl; intro j _
    by_cases hj : j ∈ S
    · have hadj : (Q.arr j i = true ∨ Q.arr i j = true) ↔
          (PosRoots.typeDQArr f (fun _ => false) j i = true ∨
           PosRoots.typeDQArr f (fun _ => false) i j = true) := by
        rw [hQ.2 i hk j hj, PosRoots.typeDQArr_adj (fun _ => false) i j]
      by_cases h1 : Q.arr j i = true ∨ Q.arr i j = true
      · rw [if_pos h1, if_pos (hadj.mp h1)]
      · rw [if_neg h1, if_neg (mt hadj.mpr h1)]
    · simp [r.property j hj]
  · simp [hik]

def reflSubRoot {f : ℕ} {S : Finset (Fin (f + 2))} (k : Fin (f + 2)) (hk : k ∈ S)
    (r : SubRoot f S) : SubRoot f S :=
  ⟨PosRoots.reflRootD k r.val, fun m hm => by
    have hmk : m ≠ k := fun e => hm (e ▸ hk)
    by_cases h0 : f = 0
    · subst h0
      have ha := r.val.a.isLt
      have hb := r.val.b.isLt
      have hlt : r.val.a.val < r.val.b.val := r.val.lt
      have hra : r.val.a = (0 : Fin 2) := Fin.ext (show r.val.a.val = 0 by omega)
      have hrb : r.val.b = (1 : Fin 2) := Fin.ext (show r.val.b.val = 1 by omega)
      have hk0 : ¬(k.val < 0) := by omega
      have hnot : ¬(PosRoots.swapAdj 0 r.val.a < PosRoots.swapAdj 0 r.val.b) := by
        rw [hra, hrb]; decide
      dsimp only [PosRoots.reflRootD]
      rw [if_neg hk0]
      by_cases hk2 : k.val = 0
      · rw [if_pos hk2, dif_neg hnot]; exact r.property m hm
      · rw [if_neg hk2, dif_neg hnot]; exact r.property m hm
    · by_cases hne : r.val = PosRoots.simpleD f k
      · rw [hne]
        by_cases hk1 : k.val < f
        · have hnot : ¬(PosRoots.swapAdj k.val (PosRoots.simpleD f k).a <
              PosRoots.swapAdj k.val (PosRoots.simpleD f k).b) := by
            change ¬((PosRoots.swapAdj k.val _).val < (PosRoots.swapAdj k.val _).val)
            rw [PosRoots.swapAdj_val k.val (by omega), PosRoots.swapAdj_val k.val (by omega)]
            simp [PosRoots.simpleD, hk1]
          simp [PosRoots.reflRootD, hk1, hnot, PosRoots.vecD_simpleD, hmk]
        · have hnot : ¬(PosRoots.swapAdj f (PosRoots.simpleD f k).a <
              PosRoots.swapAdj f (PosRoots.simpleD f k).b) := by
            change ¬((PosRoots.swapAdj f _).val < (PosRoots.swapAdj f _).val)
            rw [PosRoots.swapAdj_val f (by omega), PosRoots.swapAdj_val f (by omega)]
            by_cases hk2 : k.val = f <;> simp [PosRoots.simpleD, hk1, hk2]
          by_cases hk2 : k.val = f <;>
            simp [PosRoots.reflRootD, hk1, hk2, hnot, PosRoots.vecD_simpleD, hmk]
      · have hvec := vecD_reflRootD_of_exactAdjD (by omega : 0 < f)
          (exactAdjD_restrict_typeDQ f (fun _ => false) S) k hk r hne
        have := congrFun hvec m
        rw [this]
        dsimp only [TreeQuiver.reflVec]
        rw [if_neg hmk]
        exact r.property m hm⟩

-- Unified namespace continuation

private lemma reflVec_neg_stdBasis {n : ℕ} (Q : TreeQuiver.FinQuiver n) (k : Fin n) :
    TreeQuiver.reflVec Q k (fun i => - TreeQuiver.stdBasis k i) = TreeQuiver.stdBasis k := by
  funext i
  dsimp only [TreeQuiver.reflVec, TreeQuiver.stdBasis]
  by_cases hik : i = k
  · subst hik
    have h0 : ∑ j : Fin n,
        (if Q.arr j i = true ∨ Q.arr i j = true then -(if j = i then (1 : ℤ) else 0) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      by_cases hji : j = i
      · subst hji; simp [Q.loopless]
      · simp [hji]
    simp [h0]
  · simp [hik]

private lemma bilin_neg_left {n : ℕ} (Q : TreeQuiver.FinQuiver n) (x y : Fin n → ℤ) :
    TreeQuiver.bilin Q (fun i => -x i) y = - TreeQuiver.bilin Q x y := by
  simp only [TreeQuiver.bilin, neg_mul, Finset.sum_neg_distrib]

private lemma bilin_neg_right {n : ℕ} (Q : TreeQuiver.FinQuiver n) (x y : Fin n → ℤ) :
    TreeQuiver.bilin Q x (fun j => -y j) = - TreeQuiver.bilin Q x y := by
  simp only [TreeQuiver.bilin, mul_neg, neg_mul, Finset.sum_neg_distrib]

private lemma bilin_sink_right_reflVec {n : ℕ} (Q : TreeQuiver.FinQuiver n) (k : Fin n)
    (hk : TreeQuiver.isSink Q k) (x : Fin n → ℤ) :
    TreeQuiver.bilin Q x (TreeQuiver.stdBasis k) = -2 * TreeQuiver.reflVec Q k x k := by
  rw [TreeQuiver.bilin_sink_right Q k hk x]
  dsimp only [TreeQuiver.reflVec]
  rw [if_pos rfl]
  have hsum : (∑ j : Fin n, if Q.arr j k = true ∨ Q.arr k j = true then x j else 0) =
      ∑ j : Fin n, if Q.arr j k = true then x j else 0 := by
    apply Finset.sum_congr rfl; intro j _; simp [hk j]
  rw [hsum]; ring

noncomputable def sinkMap {f : ℕ} {S : Finset (Fin (f + 2))} (k : Fin (f + 2)) (hk : k ∈ S) :
    SubVertex f S → SubVertex f S
  | .inl r =>
      if r.val = PosRoots.simpleD f k then .inr ⟨k, hk⟩
      else .inl (reflSubRoot k hk r)
  | .inr j =>
      if j.val = k then .inl (simpleSubRoot k hk)
      else .inr j

lemma sinkMap_invol {f : ℕ} {S : Finset (Fin (f + 2))} (k : Fin (f + 2)) (hk : k ∈ S)
    (v : SubVertex f S) : sinkMap k hk (sinkMap k hk v) = v := by
  rcases v with r | ⟨j, hj⟩
  · by_cases hr : r.val = PosRoots.simpleD f k
    · simp only [sinkMap, hr, ↓reduceIte]
      exact congrArg Sum.inl (Subtype.ext hr.symm)
    · simp only [sinkMap, hr, ↓reduceIte]
      have hne2 : (reflSubRoot k hk r).val ≠ PosRoots.simpleD f k := by
        intro hc
        have := congrArg (PosRoots.reflRootD k) hc
        dsimp only [reflSubRoot] at this
        rw [PosRoots.reflRootD_invol k r.val hr] at this
        have hfix : PosRoots.reflRootD k (PosRoots.simpleD f k) = PosRoots.simpleD f k := by
          by_cases hk1 : k.val < f
          · have hnot : ¬(PosRoots.swapAdj k.val (PosRoots.simpleD f k).a <
                PosRoots.swapAdj k.val (PosRoots.simpleD f k).b) := by
              change ¬((PosRoots.swapAdj k.val _).val < (PosRoots.swapAdj k.val _).val)
              rw [PosRoots.swapAdj_val k.val (by omega), PosRoots.swapAdj_val k.val (by omega)]
              simp [PosRoots.simpleD, hk1]
            simp [PosRoots.reflRootD, hk1, hnot]
          · have hnot : ¬(PosRoots.swapAdj f (PosRoots.simpleD f k).a <
                PosRoots.swapAdj f (PosRoots.simpleD f k).b) := by
              change ¬((PosRoots.swapAdj f _).val < (PosRoots.swapAdj f _).val)
              rw [PosRoots.swapAdj_val f (by omega), PosRoots.swapAdj_val f (by omega)]
              by_cases hk2 : k.val = f <;> simp [PosRoots.simpleD, hk1, hk2]
            by_cases hk2 : k.val = f <;> simp [PosRoots.reflRootD, hk1, hk2, hnot]
        rw [hfix] at this
        exact hr this
      rw [if_neg hne2]
      exact congrArg Sum.inl (Subtype.ext (PosRoots.reflRootD_invol k r.val hr))
  · by_cases hjk : j = k
    · subst hjk; simp [sinkMap, simpleSubRoot]
    · simp [sinkMap, hjk]

noncomputable def sinkEquiv {f : ℕ} {S : Finset (Fin (f + 2))} (k : Fin (f + 2)) (hk : k ∈ S) :
    SubVertex f S ≃ SubVertex f S where
  toFun := sinkMap k hk
  invFun := sinkMap k hk
  left_inv := sinkMap_invol k hk
  right_inv := sinkMap_invol k hk

-- Unified namespace continuation

private lemma sinkMap_rel_inl_inl {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k)
    (x y : SubRoot f S) :
    (SubSys f S (TreeQuiver.flipAt k Q)).rel (sinkMap k hk (.inl x)) (sinkMap k hk (.inl y)) ↔
      (SubSys f S Q).rel (.inl x) (.inl y) := by
  have hhelper : ∀ (u : SubRoot f S), u.val ≠ PosRoots.simpleD f k →
      ((SubSys f S (TreeQuiver.flipAt k Q)).rel (.inl (reflSubRoot k hk u)) (.inr ⟨k, hk⟩) ↔
        (0 ≤ TreeQuiver.bilin Q (PosRoots.vecD u.val) (TreeQuiver.stdBasis k) ∧
         0 ≤ TreeQuiver.bilin Q (TreeQuiver.stdBasis k) (PosRoots.vecD u.val))) := by
    intro u hu
    dsimp only [SubSys, reflSubRoot]
    have hv := vecD_reflRootD_of_exactAdjD hf hQ k hk u hu
    rw [TreeQuiver.bilin_sink_left Q k hks (PosRoots.vecD u.val),
        bilin_sink_right_reflVec Q k hks (PosRoots.vecD u.val), ← hv]
    have h1 := vecD_nonneg u.val k
    have h2 := vecD_nonneg (PosRoots.reflRootD k u.val) k
    omega
  by_cases hx : x.val = PosRoots.simpleD f k <;> by_cases hy : y.val = PosRoots.simpleD f k
  · simp [sinkMap, hx, hy, SubSys, vecD_eq_stdBasis_simpleD,
      TreeQuiver.bilin_stdBasis, TreeQuiver.eulMat]
  · simp only [sinkMap, hx, hy, ↓reduceIte]
    rw [SubSys_rel_symm (.inr ⟨k, hk⟩) _, hhelper y hy]
    dsimp only [SubSys]; rw [hx, vecD_eq_stdBasis_simpleD, and_comm]
  · simp only [sinkMap, hx, hy, ↓reduceIte]
    rw [hhelper x hx]
    dsimp only [SubSys]; rw [hy, vecD_eq_stdBasis_simpleD]
  · simp only [sinkMap, hx, hy, ↓reduceIte, SubSys, reflSubRoot]
    rw [vecD_reflRootD_of_exactAdjD hf hQ k hk x hx,
        vecD_reflRootD_of_exactAdjD hf hQ k hk y hy,
        TreeQuiver.bilin_flipAt_sink Q k hks,
        TreeQuiver.bilin_flipAt_sink Q k hks]

private lemma sinkMap_rel_inl_inr {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k)
    (x : SubRoot f S) (j : {m : Fin (f + 2) // m ∈ S}) :
    (SubSys f S (TreeQuiver.flipAt k Q)).rel (sinkMap k hk (.inl x)) (sinkMap k hk (.inr j)) ↔
      (SubSys f S Q).rel (.inl x) (.inr j) := by
  by_cases hjk : j.val = k
  · by_cases hx : x.val = PosRoots.simpleD f k
    · simp only [sinkMap, hx, hjk, ↓reduceIte, SubSys, simpleSubRoot]
    · simp only [sinkMap, hx, hjk, ↓reduceIte, SubSys, reflSubRoot, simpleSubRoot]
      rw [vecD_eq_stdBasis_simpleD,
          vecD_reflRootD_of_exactAdjD hf hQ k hk x hx,
          ← reflVec_neg_stdBasis Q k,
          TreeQuiver.bilin_flipAt_sink Q k hks,
          TreeQuiver.bilin_flipAt_sink Q k hks,
          bilin_neg_left, bilin_neg_right,
          TreeQuiver.bilin_sink_left Q k hks,
          bilin_sink_right_reflVec Q k hks,
          ← vecD_reflRootD_of_exactAdjD hf hQ k hk x hx]
      have h1 := vecD_nonneg x.val k
      have h2 := vecD_nonneg (PosRoots.reflRootD k x.val) k
      omega
  · by_cases hx : x.val = PosRoots.simpleD f k
    · simp only [sinkMap, hx, hjk, ↓reduceIte, SubSys]
      rw [PosRoots.vecD_simpleD, if_neg hjk]; simp
    · simp only [sinkMap, hx, hjk, ↓reduceIte, SubSys, reflSubRoot]
      have hv := congrFun (vecD_reflRootD_of_exactAdjD hf hQ k hk x hx) j.val
      rw [hv]; dsimp only [TreeQuiver.reflVec]; rw [if_neg hjk]

private lemma sinkMap_rel_inr_inr {f : ℕ} {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)}
    (k : Fin (f + 2)) (hk : k ∈ S) (i j : {m : Fin (f + 2) // m ∈ S}) :
    (SubSys f S (TreeQuiver.flipAt k Q)).rel (sinkMap k hk (.inr i)) (sinkMap k hk (.inr j)) ↔
      (SubSys f S Q).rel (.inr i) (.inr j) := by
  by_cases hik : i.val = k <;> by_cases hjk : j.val = k
  · simp [sinkMap, hik, hjk, SubSys, simpleSubRoot,
      vecD_eq_stdBasis_simpleD, TreeQuiver.bilin_stdBasis, TreeQuiver.eulMat]
  · simp [sinkMap, hik, hjk, SubSys, simpleSubRoot, PosRoots.vecD_simpleD]
  · simp [sinkMap, hik, hjk, SubSys, simpleSubRoot, PosRoots.vecD_simpleD]
  · simp [sinkMap, hik, hjk, SubSys]

noncomputable def sinkRelEquiv {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k) :
    SysIso.RelEquiv (SubSys f S Q) (SubSys f S (TreeQuiver.flipAt k Q)) where
  equiv := sinkEquiv k hk
  map_rel u v := by
    rcases u with x | i <;> rcases v with y | j
    · exact sinkMap_rel_inl_inl hf hQ k hk hks x y
    · exact sinkMap_rel_inl_inr hf hQ k hk hks x j
    · rw [SubSys_rel_symm (sinkEquiv k hk (.inr i)) _, SubSys_rel_symm (.inr i) _]
      exact sinkMap_rel_inl_inr hf hQ k hk hks y i
    · exact sinkMap_rel_inr_inr k hk i j

-- Unified namespace continuation

private def relEquivRefl {V : Type} (G : SysIso.Sys V) : SysIso.RelEquiv G G where
  equiv := Equiv.refl V
  map_rel _ _ := Iff.rfl

private def relEquivTrans {V₁ V₂ V₃ : Type} {G₁ : SysIso.Sys V₁}
    {G₂ : SysIso.Sys V₂} {G₃ : SysIso.Sys V₃}
    (e₁ : SysIso.RelEquiv G₁ G₂) (e₂ : SysIso.RelEquiv G₂ G₃) :
    SysIso.RelEquiv G₁ G₃ where
  equiv := e₁.equiv.trans e₂.equiv
  map_rel a b := (e₂.map_rel (e₁.equiv a) (e₁.equiv b)).trans (e₁.map_rel a b)

private def relEquivCast {f : ℕ} (S : Finset (Fin (f + 2)))
    {Q₁ Q₂ : TreeQuiver.FinQuiver (f + 2)} (h : Q₁ = Q₂) :
    SysIso.RelEquiv (SubSys f S Q₁) (SubSys f S Q₂) := by
  subst h; exact relEquivRefl _

def applyFlipSeq {n : ℕ} : List (Fin n) → TreeQuiver.FinQuiver n → TreeQuiver.FinQuiver n
  | [], Q => Q
  | k :: ks, Q => applyFlipSeq ks (TreeQuiver.flipAt k Q)

def validFlipSeqOn {n : ℕ} (S : Finset (Fin n)) :
    List (Fin n) → TreeQuiver.FinQuiver n → Prop
  | [], _ => True
  | k :: ks, Q => k ∈ S ∧ TreeQuiver.isSink Q k ∧ validFlipSeqOn S ks (TreeQuiver.flipAt k Q)

lemma applyFlipSeq_append {n : ℕ} (ks₁ ks₂ : List (Fin n)) (Q : TreeQuiver.FinQuiver n) :
    applyFlipSeq (ks₁ ++ ks₂) Q = applyFlipSeq ks₂ (applyFlipSeq ks₁ Q) := by
  induction ks₁ generalizing Q with
  | nil => rfl
  | cons k ks₁ ih => exact ih (TreeQuiver.flipAt k Q)

lemma validFlipSeqOn_append {n : ℕ} {S : Finset (Fin n)} {ks₁ ks₂ : List (Fin n)}
    {Q : TreeQuiver.FinQuiver n}
    (h1 : validFlipSeqOn S ks₁ Q) (h2 : validFlipSeqOn S ks₂ (applyFlipSeq ks₁ Q)) :
    validFlipSeqOn S (ks₁ ++ ks₂) Q := by
  induction ks₁ generalizing Q with
  | nil => exact h2
  | cons k ks₁ ih => exact ⟨h1.1, h1.2.1, ih h1.2.2 h2⟩

lemma applyFlipSeq_parity {n : ℕ} (ks : List (Fin n)) (Q : TreeQuiver.FinQuiver n)
    (i j : Fin n) :
    (applyFlipSeq ks Q).arr i j =
      if (ks.count i + ks.count j) % 2 = 0 then Q.arr i j else Q.arr j i := by
  induction ks generalizing Q with
  | nil => simp [applyFlipSeq]
  | cons k ks ih =>
    simp only [applyFlipSeq, ih, TreeQuiver.flipAt, List.count_cons]
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi; subst hj; simp [Q.loopless]
    · have hne : k ≠ j := fun e => hj e.symm
      simp only [hi, hj, beq_self_eq_true, beq_iff_eq, hne, true_or, or_true, ↓reduceIte, add_zero]
      by_cases hmod : (ks.count k + ks.count j) % 2 = 0
      · have hmod' : (ks.count k + 1 + ks.count j) % 2 ≠ 0 := by omega
        simp [hmod, hmod']
      · have hmod' : (ks.count k + 1 + ks.count j) % 2 = 0 := by omega
        simp [hmod, hmod']
    · have hne : k ≠ i := fun e => hi e.symm
      simp only [hi, hj, beq_self_eq_true, beq_iff_eq, hne, true_or, or_true, ↓reduceIte, add_zero]
      by_cases hmod : (ks.count i + ks.count k) % 2 = 0
      · have hmod' : (ks.count i + (ks.count k + 1)) % 2 ≠ 0 := by omega
        simp [hmod, hmod']
      · have hmod' : (ks.count i + (ks.count k + 1)) % 2 = 0 := by omega
        simp [hmod, hmod']
    · have hne1 : k ≠ i := fun e => hi e.symm
      have hne2 : k ≠ j := fun e => hj e.symm
      simp [hi, hj, hne1, hne2]

lemma applyFlipSeq_perm_on {n : ℕ} {S : Finset (Fin n)} (ks : List (Fin n))
    (hnd : ks.Nodup) (hmem : ∀ i, i ∈ ks ↔ i ∈ S)
    (Q : TreeQuiver.FinQuiver n) (hsupp : ∀ i j, Q.arr i j = true → i ∈ S ∧ j ∈ S) :
    applyFlipSeq ks Q = Q := by
  apply finQuiver_ext
  funext i j
  rw [applyFlipSeq_parity ks Q i j]
  by_cases his : i ∈ S <;> by_cases hjs : j ∈ S
  · have hi : ks.count i = 1 := List.count_eq_one_of_mem hnd ((hmem i).mpr his)
    have hj : ks.count j = 1 := List.count_eq_one_of_mem hnd ((hmem j).mpr hjs)
    simp [hi, hj]
  · have h1 : Q.arr i j = false := by
      cases h : Q.arr i j
      · rfl
      · exact absurd (hsupp i j h).2 hjs
    have h2 : Q.arr j i = false := by
      cases h : Q.arr j i
      · rfl
      · exact absurd (hsupp j i h).1 hjs
    rw [h1, h2]; split_ifs <;> rfl
  · have h1 : Q.arr i j = false := by
      cases h : Q.arr i j
      · rfl
      · exact absurd (hsupp i j h).1 his
    have h2 : Q.arr j i = false := by
      cases h : Q.arr j i
      · rfl
      · exact absurd (hsupp j i h).2 his
    rw [h1, h2]; split_ifs <;> rfl
  · have h1 : Q.arr i j = false := by
      cases h : Q.arr i j
      · rfl
      · exact absurd (hsupp i j h).1 his
    have h2 : Q.arr j i = false := by
      cases h : Q.arr j i
      · rfl
      · exact absurd (hsupp j i h).2 his
    rw [h1, h2]; split_ifs <;> rfl

noncomputable def seqRelEquiv {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))} :
    (ks : List (Fin (f + 2))) → (Q : TreeQuiver.FinQuiver (f + 2)) →
    exactAdjD f S Q → validFlipSeqOn S ks Q →
    SysIso.RelEquiv (SubSys f S Q) (SubSys f S (applyFlipSeq ks Q))
  | [], Q, _, _ => relEquivRefl (SubSys f S Q)
  | k :: ks, Q, hQ, ⟨hk, hks, hrest⟩ =>
      relEquivTrans (sinkRelEquiv hf hQ k hk hks)
        (seqRelEquiv hf ks (TreeQuiver.flipAt k Q) (exactAdjD_flipAt k hQ) hrest)

lemma seqRelEquiv_apply_inr_notMem {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    (ks : List (Fin (f + 2))) (Q : TreeQuiver.FinQuiver (f + 2))
    (hQ : exactAdjD f S Q) (hv : validFlipSeqOn S ks Q)
    (j : {m : Fin (f + 2) // m ∈ S}) (hj : j.val ∉ ks) :
    (seqRelEquiv hf ks Q hQ hv).equiv (.inr j) = .inr j := by
  induction ks generalizing Q with
  | nil => rfl
  | cons k ks ih =>
    rcases hv with ⟨hk, hks, hrest⟩
    have hne : j.val ≠ k := fun e => hj (e ▸ List.mem_cons_self)
    have hj' : j.val ∉ ks := fun hc => hj (List.mem_cons_of_mem k hc)
    change (seqRelEquiv hf ks (TreeQuiver.flipAt k Q) (exactAdjD_flipAt k hQ) hrest).equiv
      (sinkMap k hk (.inr j)) = .inr j
    dsimp only [sinkMap]
    rw [if_neg hne]
    exact ih (TreeQuiver.flipAt k Q) (exactAdjD_flipAt k hQ) hrest hj'

-- Unified namespace continuation

lemma build_flipSeq_on {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : subAdjD f Q) :
    ∀ (c : ℕ) (U : Finset (Fin (f + 2))), U.card = c → U ⊆ S →
      ∃ ks : List (Fin (f + 2)), ks.Nodup ∧ (∀ i, i ∈ ks ↔ i ∈ U) ∧
        ∀ R : TreeQuiver.FinQuiver (f + 2),
          (∀ i ∈ U, ∀ j ∈ U, R.arr i j = Q.arr i j) →
          (∀ i ∈ U, ∀ j ∉ U, R.arr i j = false) →
          validFlipSeqOn S ks R := by
  intro c
  induction c with
  | zero =>
    intro U hU _
    exact ⟨[], List.nodup_nil, fun i => by simp [Finset.card_eq_zero.mp hU], fun _ _ _ => trivial⟩
  | succ c ih =>
    intro U hU hUS
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv, hv_sink⟩ := subAdjD_acyc hf hQ U hUne
    have hcard' : (U.erase v).card = c := by rw [Finset.card_erase_of_mem hv, hU]; omega
    have hUS' : U.erase v ⊆ S := (Finset.erase_subset v U).trans hUS
    obtain ⟨ks, hnd, hmem, hval⟩ := ih (U.erase v) hcard' hUS'
    refine ⟨v :: ks,
      List.nodup_cons.mpr ⟨fun hvc => Finset.notMem_erase v U ((hmem v).mp hvc), hnd⟩,
      fun i => by
        simp only [List.mem_cons, hmem, Finset.mem_erase]
        exact ⟨fun h => h.elim (fun e => e ▸ hv) (fun h2 => h2.2),
               fun hi => if h : i = v then Or.inl h else Or.inr ⟨h, hi⟩⟩,
      fun R hagree hout => by
        have hvsink : TreeQuiver.isSink R v := fun j =>
          if hj : j ∈ U then (hagree v hv j hj).trans (hv_sink j hj)
          else hout v hv j hj
        refine ⟨hUS hv, hvsink, hval (TreeQuiver.flipAt v R) ?_ ?_⟩
        · intro i hi j hj
          simp only [TreeQuiver.flipAt, (Finset.mem_erase.mp hi).1,
            (Finset.mem_erase.mp hj).1, or_self, ↓reduceIte]
          exact hagree i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
        · intro i hi j hj
          by_cases hjv : j = v
          · subst hjv; simp only [TreeQuiver.flipAt, or_true, ↓reduceIte]; exact hvsink i
          · simp only [TreeQuiver.flipAt, (Finset.mem_erase.mp hi).1, hjv, or_self, ↓reduceIte]
            exact hout i (Finset.mem_of_mem_erase hi) j
              (fun hc => hj (Finset.mem_erase.mpr ⟨hjv, hc⟩))⟩

lemma exists_full_flipSeq_on {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : exactAdjD f S Q) :
    ∃ ks : List (Fin (f + 2)), ks.Nodup ∧ (∀ i, i ∈ ks ↔ i ∈ S) ∧
      validFlipSeqOn S ks Q := by
  obtain ⟨ks, hnd, hmem, hval⟩ :=
    build_flipSeq_on hf (subAdjD_of_exactAdjD hQ) S.card S rfl (Finset.Subset.refl S)
  refine ⟨ks, hnd, hmem, hval Q (fun _ _ _ _ => rfl) ?_⟩
  intro i _ j hj
  cases h : Q.arr i j
  · rfl
  · exact absurd (hQ.1 i j h).2 hj

lemma exists_flipSeq_ending_at_source {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hsrc : TreeQuiver.isSource Q k) :
    ∃ ks : List (Fin (f + 2)), (ks ++ [k]).Nodup ∧ (∀ i, i ∈ ks ++ [k] ↔ i ∈ S) ∧
      validFlipSeqOn S (ks ++ [k]) Q := by
  let U := S.erase k
  obtain ⟨ks, hnd, hmem, hval⟩ :=
    build_flipSeq_on hf (subAdjD_of_exactAdjD hQ) U.card U rfl (Finset.erase_subset k S)
  have hk_not : k ∉ ks := fun hc => Finset.notMem_erase k S ((hmem k).mp hc)
  have hv_ks : validFlipSeqOn S ks Q :=
    hval Q (fun _ _ _ _ => rfl) (fun i _ j hj => by
      by_cases hjk : j = k
      · subst hjk; exact hsrc i
      · have hjS : j ∉ S := fun hs => hj (Finset.mem_erase.mpr ⟨hjk, hs⟩)
        cases h : Q.arr i j
        · rfl
        · exact absurd (hQ.1 i j h).2 hjS)
  have hlast_sink : TreeQuiver.isSink (applyFlipSeq ks Q) k := by
    intro j
    by_cases hjk : j = k
    · subst hjk; exact (applyFlipSeq ks Q).loopless j
    · rw [applyFlipSeq_parity]
      by_cases hjS : j ∈ S
      · have hcj : ks.count j = 1 :=
          List.count_eq_one_of_mem hnd ((hmem j).mpr (Finset.mem_erase.mpr ⟨hjk, hjS⟩))
        have hck : ks.count k = 0 := List.count_eq_zero.mpr hk_not
        simp [hck, hcj, hsrc j]
      · have h1 : Q.arr k j = false := by
          cases h : Q.arr k j
          · rfl
          · exact absurd (hQ.1 k j h).2 hjS
        rw [h1, hsrc j]; split_ifs <;> rfl
  refine ⟨ks, ?_, ?_, validFlipSeqOn_append hv_ks ⟨hk, hlast_sink, trivial⟩⟩
  · rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton k, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact fun e => hk_not (e ▸ ha)⟩
  · intro i
    dsimp only [U] at hmem
    simp only [List.mem_append, hmem, Finset.mem_erase, List.mem_singleton]
    by_cases hik : i = k
    · subst hik; simp [hk]
    · simp [hik]

lemma eval_one_flipAt_sink {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k) (r m : ℕ) :
    ((SubSys f S Q).chamberPoly r).eval 1 =
      ((SubSys f S (TreeQuiver.flipAt k Q)).chamberPoly r).eval 1 ∧
    ((SubSys f S Q).activePoly r m).eval 1 =
      ((SubSys f S (TreeQuiver.flipAt k Q)).activePoly r m).eval 1 := by
  let Q' := TreeQuiver.flipAt k Q
  have hQ' : exactAdjD f S Q' := exactAdjD_flipAt k hQ
  let e := sinkRelEquiv hf hQ k hk hks
  refine ⟨e.chamberPoly_eval_one r, ?_⟩
  have hsrc : TreeQuiver.isSource Q' k := TreeQuiver.isSource_flipAt_of_isSink Q k hks
  obtain ⟨ks, hnd, hmem, hval⟩ := exists_flipSeq_ending_at_source hf hQ' k hk hsrc
  have hperm : applyFlipSeq (ks ++ [k]) Q' = Q' := applyFlipSeq_perm_on (ks ++ [k]) hnd hmem Q' hQ'.1
  let τ : SysIso.RelEquiv (SubSys f S Q') (SubSys f S Q') :=
    relEquivTrans (seqRelEquiv hf (ks ++ [k]) Q' hQ' hval) (relEquivCast S hperm)
  have hk_not : k ∉ ks := by
    have := (List.nodup_append.mp hnd).2.2
    exact fun hc => this k hc k (List.mem_singleton.mpr rfl) rfl
  have hτ : τ.equiv (.inr ⟨k, hk⟩) = .inl (simpleSubRoot k hk) := by
    have split_seq : ∀ (l : List (Fin (f + 2))) (R : TreeQuiver.FinQuiver (f + 2))
        (hR : exactAdjD f S R) (hv : validFlipSeqOn S (l ++ [k]) R) (hkn : k ∉ l),
        (seqRelEquiv hf (l ++ [k]) R hR hv).equiv (.inr ⟨k, hk⟩) =
          .inl (simpleSubRoot k hk) := by
      intro l
      induction l with
      | nil =>
        intro R hR hv _
        rcases hv with ⟨hk', hks', ⟨⟩⟩
        change sinkMap k hk' (.inr ⟨k, hk⟩) = .inl (simpleSubRoot k hk)
        simp [sinkMap]
      | cons x l ih =>
        intro R hR hv hkn
        rcases hv with ⟨hxS, hxs, hrest⟩
        have hxk : k ≠ x := fun e => hkn (e ▸ List.mem_cons_self)
        have hkn' : k ∉ l := fun hc => hkn (List.mem_cons_of_mem x hc)
        change (seqRelEquiv hf (l ++ [k]) (TreeQuiver.flipAt x R) (exactAdjD_flipAt x hR) hrest).equiv
          (sinkMap x hxS (.inr ⟨k, hk⟩)) = .inl (simpleSubRoot k hk)
        dsimp only [sinkMap]
        rw [if_neg hxk]
        exact ih (TreeQuiver.flipAt x R) (exactAdjD_flipAt x hR) hrest hkn'
    have hcast : ∀ {Q₁ Q₂ : TreeQuiver.FinQuiver (f + 2)} (he : Q₁ = Q₂) (v : SubVertex f S),
        (relEquivCast S he).equiv v = v := by
      intro Q₁ Q₂ he v; subst he; rfl
    dsimp only [τ, relEquivTrans, Equiv.trans_apply]
    rw [hcast hperm]
    exact split_seq ks Q' hQ' hval hk_not
  apply e.activePoly_eval_one_of_swap τ (.inr ⟨k, hk⟩) (.inl (simpleSubRoot k hk))
    trivial (by simp [SubSys]) hτ
  intro u
  have he_ap : ∀ w, e.equiv w = sinkMap k hk w := fun _ => rfl
  simp only [he_ap]
  rcases u with x | ⟨j, hj⟩
  · by_cases hxk : x.val = PosRoots.simpleD f k
    · simp [sinkMap, hxk, SubSys]
    · simp only [sinkMap, hxk, ↓reduceIte]
      by_cases heq : reflSubRoot k hk x = simpleSubRoot k hk
      · exfalso
        have := congrArg (fun z : SubRoot f S => PosRoots.reflRootD k z.val) heq
        dsimp only [reflSubRoot, simpleSubRoot] at this
        rw [PosRoots.reflRootD_invol k x.val hxk, PosRoots.reflRootD_simpleD_self] at this
        exact hxk this
      · have h1 : (Sum.inl (reflSubRoot k hk x) : SubVertex f S) ≠ Sum.inl (simpleSubRoot k hk) :=
          fun hc => heq (Sum.inl.inj hc)
        simp [h1, SubSys]
  · by_cases hjk : j = k
    · subst hjk; simp [sinkMap, SubSys]
    · simp only [sinkMap, hjk, ↓reduceIte]
      have h1 : (⟨j, hj⟩ : {m // m ∈ S}) ≠ ⟨k, hk⟩ := fun hc => hjk (congrArg Subtype.val hc)
      simp [h1, SubSys]

-- Unified namespace continuation

inductive SinkReachOn {n : ℕ} (S : Finset (Fin n)) :
    TreeQuiver.FinQuiver n → TreeQuiver.FinQuiver n → Prop
  | refl (Q) : SinkReachOn S Q Q
  | step {Q₁ Q₂} (k : Fin n) (hk : k ∈ S) (hks : TreeQuiver.isSink Q₁ k)
      (h : SinkReachOn S (TreeQuiver.flipAt k Q₁) Q₂) : SinkReachOn S Q₁ Q₂

lemma SinkReachOn.trans {n : ℕ} {S : Finset (Fin n)} {Q₁ Q₂ Q₃ : TreeQuiver.FinQuiver n}
    (h1 : SinkReachOn S Q₁ Q₂) (h2 : SinkReachOn S Q₂ Q₃) : SinkReachOn S Q₁ Q₃ := by
  induction h1 with
  | refl _ => exact h2
  | step k hk hks _ ih => exact .step k hk hks (ih h2)

lemma SinkReachOn.mono {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hS : S₁ ⊆ S₂)
    {Q₁ Q₂ : TreeQuiver.FinQuiver n} (h : SinkReachOn S₁ Q₁ Q₂) : SinkReachOn S₂ Q₁ Q₂ := by
  induction h with
  | refl Q => exact .refl Q
  | step k hk hks _ ih => exact .step k (hS hk) hks ih

lemma SinkReachOn.of_validFlipSeqOn {n : ℕ} {S : Finset (Fin n)} {ks : List (Fin n)}
    {Q : TreeQuiver.FinQuiver n} (hv : validFlipSeqOn S ks Q) :
    SinkReachOn S Q (applyFlipSeq ks Q) := by
  induction ks generalizing Q with
  | nil => exact .refl Q
  | cons k ks ih => exact .step k hv.1 hv.2.1 (ih hv.2.2)

lemma SinkReachOn.eval_one_eq {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q₁ Q₂ : TreeQuiver.FinQuiver (f + 2)} (hreach : SinkReachOn S Q₁ Q₂)
    (hQ₁ : exactAdjD f S Q₁) (r m : ℕ) :
    ((SubSys f S Q₁).chamberPoly r).eval 1 = ((SubSys f S Q₂).chamberPoly r).eval 1 ∧
    ((SubSys f S Q₁).activePoly r m).eval 1 = ((SubSys f S Q₂).activePoly r m).eval 1 := by
  induction hreach with
  | refl _ => exact ⟨rfl, rfl⟩
  | @step R₁ R₂ k hk hks _ ih =>
    have hstep := eval_one_flipAt_sink hf hQ₁ k hk hks r m
    have hih := ih (exactAdjD_flipAt k hQ₁)
    exact ⟨hstep.1.trans hih.1, hstep.2.trans hih.2⟩

private def attachLeaf {n : ℕ} (p u : Fin n) (hpu : p ≠ u) (b : Bool)
    (R : TreeQuiver.FinQuiver n) (hR : ∀ j, R.arr u j = false ∧ R.arr j u = false) :
    TreeQuiver.FinQuiver n where
  arr i j :=
    if i = u ∧ j = p then b
    else if i = p ∧ j = u then !b
    else R.arr i j
  loopless i := by
    by_cases hiu : i = u
    · subst hiu; simp [hpu.symm, R.loopless]
    · simp [hiu, R.loopless]
  antisym i j h := by
    by_cases h1 : i = u ∧ j = p
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte] at h
      simp [hpu, h]
    · rw [if_neg h1] at h
      by_cases h2 : i = p ∧ j = u
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte] at h
        have hb : b = false := by cases b <;> simp_all
        simp [hb]
      · rw [if_neg h2] at h
        have n1 : ¬(j = u ∧ i = p) := fun ⟨e1, e2⟩ => h2 ⟨e2, e1⟩
        have n2 : ¬(j = p ∧ i = u) := fun ⟨e1, e2⟩ => h1 ⟨e2, e1⟩
        rw [if_neg n1, if_neg n2]
        exact R.antisym i j h

private lemma no_u_flipAt {n : ℕ} {u k : Fin n} (_hku : k ≠ u)
    {R : TreeQuiver.FinQuiver n} (hR : ∀ j, R.arr u j = false ∧ R.arr j u = false) :
    ∀ j, (TreeQuiver.flipAt k R).arr u j = false ∧ (TreeQuiver.flipAt k R).arr j u = false := by
  intro j
  dsimp only [TreeQuiver.flipAt]
  refine ⟨?_, ?_⟩
  · split_ifs <;> [exact (hR j).2; exact (hR j).1]
  · split_ifs <;> [exact (hR j).1; exact (hR j).2]

private lemma flipAt_attachLeaf_u {n : ℕ} (p u : Fin n) (hpu : p ≠ u) (b : Bool)
    (R : TreeQuiver.FinQuiver n) (hR : ∀ j, R.arr u j = false ∧ R.arr j u = false) :
    TreeQuiver.flipAt u (attachLeaf p u hpu b R hR) = attachLeaf p u hpu (!b) R hR := by
  apply finQuiver_ext
  funext i j
  dsimp only [TreeQuiver.flipAt, attachLeaf]
  by_cases hiu : i = u <;> by_cases hju : j = u
  · subst hiu; subst hju; simp [hpu.symm, R.loopless]
  · subst hiu
    simp only [true_or, ↓reduceIte]
    by_cases hjp : j = p
    · subst hjp; simp [hpu]
    · simp [hjp, hju, (hR j).2, (hR j).1]
  · subst hju
    simp only [or_true, ↓reduceIte]
    by_cases hip : i = p
    · subst hip; simp [hpu]
    · simp [hip, hiu, (hR i).1, (hR i).2]
  · simp [hiu, hju]

private lemma flipAt_attachLeaf_other {n : ℕ} (p u k : Fin n) (hpu : p ≠ u) (hku : k ≠ u)
    (b : Bool) (R : TreeQuiver.FinQuiver n)
    (hR : ∀ j, R.arr u j = false ∧ R.arr j u = false) :
    TreeQuiver.flipAt k (attachLeaf p u hpu b R hR) =
      attachLeaf p u hpu (if k = p then !b else b)
        (TreeQuiver.flipAt k R) (no_u_flipAt hku hR) := by
  apply finQuiver_ext
  funext i j
  dsimp only [TreeQuiver.flipAt, attachLeaf]
  by_cases h1 : i = u ∧ j = p
  · rw [h1.1, h1.2]
    by_cases hkp : k = p
    · rw [hkp]; simp [hpu.symm, hpu]
    · simp [hku.symm, Ne.symm hkp, hkp]
  · by_cases h2 : i = p ∧ j = u
    · rw [h2.1, h2.2]
      by_cases hkp : k = p
      · rw [hkp]; simp [hpu]
      · simp [Ne.symm hkp, hku.symm, hkp]
    · have n1 : ¬(j = u ∧ i = p) := fun ⟨e1, e2⟩ => h2 ⟨e2, e1⟩
      have n2 : ¬(j = p ∧ i = u) := fun ⟨e1, e2⟩ => h1 ⟨e2, e1⟩
      by_cases hik : i = k ∨ j = k
      · simp [hik, h1, h2, n1, n2]
      · simp [hik, h1, h2]

private lemma isSink_attachLeaf_u {n : ℕ} (p u : Fin n) (hpu : p ≠ u)
    (R : TreeQuiver.FinQuiver n) (hR : ∀ j, R.arr u j = false ∧ R.arr j u = false) :
    TreeQuiver.isSink (attachLeaf p u hpu false R hR) u := by
  intro j; dsimp only [attachLeaf]
  by_cases hjp : j = p
  · subst hjp; simp
  · simp [hjp, hpu.symm, (hR j).1]

private lemma isSink_attachLeaf_other {n : ℕ} (p u k : Fin n) (hpu : p ≠ u) (hku : k ≠ u)
    (b : Bool) (R : TreeQuiver.FinQuiver n)
    (hR : ∀ j, R.arr u j = false ∧ R.arr j u = false)
    (hks : TreeQuiver.isSink R k) (hbp : k = p → b = true) :
    TreeQuiver.isSink (attachLeaf p u hpu b R hR) k := by
  intro j; dsimp only [attachLeaf]
  rw [if_neg (fun hc => hku hc.1)]
  by_cases h2 : k = p ∧ j = u
  · rw [if_pos h2]; simp [hbp h2.1]
  · rw [if_neg h2]; exact hks j

-- Unified namespace continuation

private lemma sinkReachOn_attachLeaf {n : ℕ} {U : Finset (Fin n)} {p u : Fin n}
    (hpU : p ∈ U) (huU : u ∉ U) (b₁ b₂ : Bool)
    {R₁ R₂ : TreeQuiver.FinQuiver n}
    (hR₁ : ∀ j, R₁.arr u j = false ∧ R₁.arr j u = false)
    (hR₂ : ∀ j, R₂.arr u j = false ∧ R₂.arr j u = false)
    (hsupp₂ : ∀ i j, R₂.arr i j = true → i ∈ U ∧ j ∈ U)
    (hreach : SinkReachOn U R₁ R₂)
    (hfull : ∃ ks : List (Fin n), ks.Nodup ∧ (∀ i, i ∈ ks ↔ i ∈ U) ∧ validFlipSeqOn U ks R₂) :
    SinkReachOn (insert u U)
      (attachLeaf p u (fun e => huU (e ▸ hpU)) b₁ R₁ hR₁)
      (attachLeaf p u (fun e => huU (e ▸ hpU)) b₂ R₂ hR₂) := by
  have hpu : p ≠ u := fun e => huU (e ▸ hpU)
  have lift : ∀ {Q₁ Q₂ : TreeQuiver.FinQuiver n} (b : Bool)
      (h1 : ∀ j, Q₁.arr u j = false ∧ Q₁.arr j u = false)
      (h2 : ∀ j, Q₂.arr u j = false ∧ Q₂.arr j u = false),
      SinkReachOn U Q₁ Q₂ →
      ∃ b', SinkReachOn (insert u U) (attachLeaf p u hpu b Q₁ h1) (attachLeaf p u hpu b' Q₂ h2) := by
    intro Q₁ Q₂ b h1 h2 hr
    induction hr generalizing b with
    | refl Q =>
      have he : h1 = h2 := Subsingleton.elim h1 h2
      subst he; exact ⟨b, .refl _⟩
    | @step Q₁ Q₂ k hk hks _ ih =>
      have hku : k ≠ u := fun e => huU (e ▸ hk)
      have h1' := no_u_flipAt hku h1
      have hkU' : k ∈ insert u U := Finset.mem_insert_of_mem hk
      have huU' : u ∈ insert u U := Finset.mem_insert_self u U
      by_cases hkp : k = p
      · subst hkp
        cases b
        · have hs1 := isSink_attachLeaf_u k u hpu Q₁ h1
          have hf1 := flipAt_attachLeaf_u k u hpu false Q₁ h1
          simp only [Bool.not_false] at hf1
          have hs2 := isSink_attachLeaf_other k u k hpu hku true Q₁ h1 hks (fun _ => rfl)
          have hf2 := flipAt_attachLeaf_other k u k hpu hku true Q₁ h1
          simp only [↓reduceIte, Bool.not_true] at hf2
          obtain ⟨b', hb'⟩ := ih false h1' h2
          refine ⟨b', .step u huU' hs1 ?_⟩
          rw [hf1]; exact .step k hkU' hs2 (by rw [hf2]; exact hb')
        · have hs2 := isSink_attachLeaf_other k u k hpu hku true Q₁ h1 hks (fun _ => rfl)
          have hf2 := flipAt_attachLeaf_other k u k hpu hku true Q₁ h1
          simp only [↓reduceIte, Bool.not_true] at hf2
          obtain ⟨b', hb'⟩ := ih false h1' h2
          exact ⟨b', .step k hkU' hs2 (by rw [hf2]; exact hb')⟩
      · have hs := isSink_attachLeaf_other p u k hpu hku b Q₁ h1 hks (fun hc => absurd hc hkp)
        have hf := flipAt_attachLeaf_other p u k hpu hku b Q₁ h1
        simp only [hkp, ↓reduceIte] at hf
        obtain ⟨b', hb'⟩ := ih b h1' h2
        exact ⟨b', .step k hkU' hs (by rw [hf]; exact hb')⟩
  obtain ⟨b', hb'⟩ := lift b₁ hR₁ hR₂ hreach
  cases b' <;> cases b₂
  · exact hb'
  · have hs := isSink_attachLeaf_u p u hpu R₂ hR₂
    have hf := flipAt_attachLeaf_u p u hpu false R₂ hR₂
    exact hb'.trans (.step u (Finset.mem_insert_self u U) hs (by rw [hf]; exact .refl _))
  · obtain ⟨ks, hnd, hmem, hval⟩ := hfull
    have seq_flip : ∀ (l : List (Fin n)) (Q : TreeQuiver.FinQuiver n)
        (hQ : ∀ j, Q.arr u j = false ∧ Q.arr j u = false) (b : Bool),
        l.Nodup → (∀ x ∈ l, x ∈ U) → validFlipSeqOn U l Q → (b = true ↔ p ∈ l) →
        ∃ hQ', validFlipSeqOn (insert u U) l (attachLeaf p u hpu b Q hQ) ∧
          applyFlipSeq l (attachLeaf p u hpu b Q hQ) =
            attachLeaf p u hpu false (applyFlipSeq l Q) hQ' := by
      intro l
      induction l with
      | nil =>
        intro Q hQ b _ _ _ hb
        have hbf : b = false := by cases b <;> simp_all
        subst hbf; exact ⟨hQ, trivial, rfl⟩
      | cons k l ihl =>
        intro Q hQ b hndl hsub hv hb
        have hkU : k ∈ U := hsub k List.mem_cons_self
        have hku : k ≠ u := fun e => huU (e ▸ hkU)
        have hkl : k ∉ l := (List.nodup_cons.mp hndl).1
        have hs : TreeQuiver.isSink (attachLeaf p u hpu b Q hQ) k :=
          isSink_attachLeaf_other p u k hpu hku b Q hQ hv.2.1
            (fun hkp => hb.mpr (hkp ▸ List.mem_cons_self))
        have hf := flipAt_attachLeaf_other p u k hpu hku b Q hQ
        let b_next := if k = p then !b else b
        have hb_next : b_next = true ↔ p ∈ l := by
          by_cases hkp : k = p
          · subst hkp
            have hbt : b = true := hb.mpr List.mem_cons_self
            simp [b_next, hbt, hkl]
          · simp only [b_next, hkp, ↓reduceIte, hb, List.mem_cons, Ne.symm hkp, false_or]
        obtain ⟨hQ', hv', ha'⟩ := ihl (TreeQuiver.flipAt k Q) (no_u_flipAt hku hQ) b_next
          (List.nodup_cons.mp hndl).2 (fun x hx => hsub x (List.mem_cons_of_mem k hx))
          hv.2.2 hb_next
        refine ⟨hQ', ⟨Finset.mem_insert_of_mem hkU, hs, ?_⟩, ?_⟩
        · dsimp only [b_next] at hv'; rwa [hf]
        · dsimp only [applyFlipSeq]; rw [hf]; exact ha'
    obtain ⟨hQ', hv', ha'⟩ := seq_flip ks R₂ hR₂ true hnd (fun x hx => (hmem x).mp hx)
      hval (by simp [(hmem p).mpr hpU])
    have hperm : applyFlipSeq ks R₂ = R₂ := applyFlipSeq_perm_on ks hnd hmem R₂ hsupp₂
    have hstep : SinkReachOn (insert u U) (attachLeaf p u hpu true R₂ hR₂)
        (attachLeaf p u hpu false R₂ hR₂) := by
      have hr := SinkReachOn.of_validFlipSeqOn hv'
      rw [ha'] at hr
      have hcast : attachLeaf p u hpu false (applyFlipSeq ks R₂) hQ' =
          attachLeaf p u hpu false R₂ hR₂ := by
         generalize hX : applyFlipSeq ks R₂ = X at hQ' hperm
         subst hperm
         have : hQ' = hR₂ := Subsingleton.elim hQ' hR₂
         rw [this]
      rwa [hcast] at hr
    exact hb'.trans hstep
  · exact hb'

-- Unified namespace continuation

lemma sinkReachOn_restrict_typeDQ {f : ℕ} (hf : 0 < f) (S : Finset (Fin (f + 2)))
    (o₁ o₂ : ℕ → Bool) :
    SinkReachOn S (restrictQ S (typeDQ f o₁)) (restrictQ S (typeDQ f o₂)) := by
  let U : ℕ → Finset (Fin (f + 2)) := fun m => S.filter (fun x => x.val < m)
  have aux : ∀ m : ℕ, m ≤ f + 2 →
      SinkReachOn (U m) (restrictQ (U m) (typeDQ f o₁)) (restrictQ (U m) (typeDQ f o₂)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have heq : restrictQ (U 0) (typeDQ f o₁) = restrictQ (U 0) (typeDQ f o₂) := by
        simp only [restrictQ, TreeQuiver.FinQuiver.mk.injEq]
        funext i j
        have hi : i ∉ U 0 := by simp [U]
        simp [hi]
      rw [heq]; exact .refl _
    | succ m ih =>
      intro hm
      let u : Fin (f + 2) := ⟨m, hm⟩
      have ih_m := ih (by omega)
      by_cases huS : u ∈ S
      · have hU_eq : U (m + 1) = insert u (U m) := by
          ext x
          simp only [U, Finset.mem_filter, Finset.mem_insert]
          refine ⟨fun ⟨hx, hlt⟩ => ?_, fun h => ?_⟩
          · by_cases hxm : x.val = m
            · exact Or.inl (Fin.ext hxm)
            · exact Or.inr ⟨hx, by omega⟩
          · rcases h with rfl | ⟨hx, hlt⟩
            · exact ⟨huS, show m < m + 1 by omega⟩
            · exact ⟨hx, by omega⟩
        have hu_not : u ∉ U m := by simp [U, u]
        rw [hU_eq]
        by_cases hm0 : m = 0
        · have heq : restrictQ (insert u (U m)) (typeDQ f o₁) =
              restrictQ (insert u (U m)) (typeDQ f o₂) := by
            subst hm0
            have h0 : U 0 = ∅ := by ext x; simp [U]
            rw [h0]
            apply finQuiver_ext
            funext i j
            dsimp only [restrictQ]
            by_cases hij : i ∈ (insert u ∅ : Finset (Fin (f + 2))) ∧ j ∈ (insert u ∅ : Finset (Fin (f + 2)))
            · rw [if_pos hij, if_pos hij]
              have hi : i = u := by simpa using hij.1
              have hj : j = u := by simpa using hij.2
              rw [hi, hj, (typeDQ f o₁).loopless, (typeDQ f o₂).loopless]
            · rw [if_neg hij, if_neg hij]
          rw [heq]; exact .refl _
        · let p : Fin (f + 2) := if m < f then ⟨m - 1, by omega⟩ else ⟨f - 1, by omega⟩
          have hp_lt : p.val < m := by
            dsimp only [p]
            by_cases hmf : m < f
            · rw [if_pos hmf]; show m - 1 < m; omega
            · rw [if_neg hmf]; show f - 1 < m; omega
          have hpu : p ≠ u := fun e => by have := congrArg Fin.val e; dsimp [u] at this; omega
          have hadj_u : ∀ (o : ℕ → Bool) (x : Fin (f + 2)), x.val < m →
              (((typeDQ f o).arr x u = true ∨ (typeDQ f o).arr u x = true) ↔ x = p) := by
            intro o x hx
            change (PosRoots.typeDQArr f o x u = true ∨ PosRoots.typeDQArr f o u x = true) ↔ x = p
            rw [PosRoots.typeDQArr_adj o u x]
            dsimp only [u, p]
            by_cases hmf : m < f
            · simp only [hmf, ↓reduceIte, Fin.ext_iff]; omega
            · simp only [hmf, ↓reduceIte, Fin.ext_iff]; omega
          by_cases hpS : p ∈ S
          · have hpU : p ∈ U m := Finset.mem_filter.mpr ⟨hpS, hp_lt⟩
            have hno : ∀ o : ℕ → Bool, ∀ j,
                (restrictQ (U m) (typeDQ f o)).arr u j = false ∧
                (restrictQ (U m) (typeDQ f o)).arr j u = false :=
              fun _ j => by simp [restrictQ, hu_not]
            have hleaf : ∀ o : ℕ → Bool,
                restrictQ (insert u (U m)) (typeDQ f o) =
                  attachLeaf p u hpu ((typeDQ f o).arr u p)
                    (restrictQ (U m) (typeDQ f o)) (hno o) := by
              intro o
              apply finQuiver_ext
              funext i j
              dsimp only [restrictQ, attachLeaf]
              by_cases h1 : i = u ∧ j = p
              · rcases h1 with ⟨rfl, rfl⟩
                simp [Finset.mem_insert_of_mem hpU]
              · rw [if_neg h1]
                by_cases h2 : i = p ∧ j = u
                · rcases h2 with ⟨rfl, rfl⟩
                  simp only [and_self, ↓reduceIte, Finset.mem_insert_of_mem hpU,
                    Finset.mem_insert_self]
                  have hor := (hadj_u o p hp_lt).mpr rfl
                  cases hb : (typeDQ f o).arr u p
                  · rcases hor with hpu_t | hup_t
                    · simp [hpu_t]
                    · rw [hb] at hup_t; cases hup_t
                  · simp [(typeDQ f o).antisym u p hb]
                · rw [if_neg h2]
                  by_cases hiu : i = u
                  · subst hiu
                    simp only [hu_not, false_and, ↓reduceIte]
                    by_cases hj' : j ∈ insert u (U m)
                    · rcases Finset.mem_insert.mp hj' with rfl | hjU
                      · simp [(typeDQ f o).loopless]
                      · have hjp : j ≠ p := fun e => h1 ⟨rfl, e⟩
                        have hj_lt : j.val < m := (Finset.mem_filter.mp hjU).2
                        cases hb : (typeDQ f o).arr u j
                        · simp [hj']
                        · exact absurd ((hadj_u o j hj_lt).mp (Or.inr hb)) hjp
                    · simp [hj']
                  · by_cases hju : j = u
                    · subst hju
                      simp only [hu_not, and_false, ↓reduceIte]
                      by_cases hi' : i ∈ insert u (U m)
                      · have hiU : i ∈ U m := (Finset.mem_insert.mp hi').resolve_left hiu
                        have hip : i ≠ p := fun e => h2 ⟨e, rfl⟩
                        have hi_lt : i.val < m := (Finset.mem_filter.mp hiU).2
                        cases hb : (typeDQ f o).arr i u
                        · simp [hi']
                        · exact absurd ((hadj_u o i hi_lt).mp (Or.inl hb)) hip
                      · simp [hi']
                    · simp [Finset.mem_insert, hiu, hju]
            rw [hleaf o₁, hleaf o₂]
            exact sinkReachOn_attachLeaf hpU hu_not _ _ (hno o₁) (hno o₂)
              (exactAdjD_restrict_typeDQ f o₂ (U m)).1 ih_m
              (exists_full_flipSeq_on hf (exactAdjD_restrict_typeDQ f o₂ (U m)))
          · have hdrop : ∀ o : ℕ → Bool,
                restrictQ (insert u (U m)) (typeDQ f o) = restrictQ (U m) (typeDQ f o) := by
              intro o
              apply finQuiver_ext
              funext i j
              dsimp only [restrictQ]
              by_cases hiu : i = u
              · subst hiu
                simp only [hu_not, false_and, ↓reduceIte]
                by_cases hj' : j ∈ insert u (U m)
                · rcases Finset.mem_insert.mp hj' with rfl | hjU
                  · simp [(typeDQ f o).loopless]
                  · have hjp : j ≠ p := fun e => hpS (e ▸ (Finset.mem_filter.mp hjU).1)
                    have hj_lt : j.val < m := (Finset.mem_filter.mp hjU).2
                    cases hb : (typeDQ f o).arr u j
                    · simp [hj']
                    · exact absurd ((hadj_u o j hj_lt).mp (Or.inr hb)) hjp
                · simp [hj']
              · by_cases hju : j = u
                · subst hju
                  simp only [hu_not, and_false, ↓reduceIte]
                  by_cases hi' : i ∈ insert u (U m)
                  · have hiU : i ∈ U m := (Finset.mem_insert.mp hi').resolve_left hiu
                    have hip : i ≠ p := fun e => hpS (e ▸ (Finset.mem_filter.mp hiU).1)
                    have hi_lt : i.val < m := (Finset.mem_filter.mp hiU).2
                    cases hb : (typeDQ f o).arr i u
                    · simp [hi']
                    · exact absurd ((hadj_u o i hi_lt).mp (Or.inl hb)) hip
                  · simp [hi']
                · simp [Finset.mem_insert, hiu, hju]
            rw [hdrop o₁, hdrop o₂]
            exact SinkReachOn.mono (Finset.subset_insert u (U m)) ih_m
      · have hU_eq : U (m + 1) = U m := by
          ext x
          simp only [U, Finset.mem_filter]
          refine ⟨fun ⟨hx, hlt⟩ => ⟨hx, ?_⟩, fun ⟨hx, hlt⟩ => ⟨hx, by omega⟩⟩
          have hne : x.val ≠ m := fun (e : x.val = m) => huS ((show x = u from Fin.ext e) ▸ hx)
          omega
        rw [hU_eq]; exact ih_m
  have hS : U (f + 2) = S := by
    ext x; simp only [U, Finset.mem_filter, and_iff_left_iff_imp]; intro _; exact x.isLt
  have res := aux (f + 2) le_rfl
  rwa [hS] at res

-- Unified namespace continuation

def toOrtho (f : ℕ) (u : Fin (f + 2) → ℤ) (k : Fin (f + 2)) : ℤ :=
  ∑ a : Fin (f + 2), u a * TypeDBridge.simpleOrtho f a k

def orthoVec {f : ℕ} (r : PosRoots.RootD' f) (k : Fin (f + 2)) : ℤ :=
  (if k = r.a then 1 else 0) + (if k = r.b then (if r.negB then -1 else 1) else 0)

lemma formVec_toOrtho (f : ℕ) (o : ℕ → Bool) (u v : Fin (f + 2) → ℤ) :
    TypeDBridge.formVec o (toOrtho f u) (toOrtho f v) = TreeQuiver.bilin (typeDQ f o) u v := by
  have hexp : TypeDBridge.formVec o (toOrtho f u) (toOrtho f v) =
      ∑ a : Fin (f + 2), ∑ b : Fin (f + 2),
        u a * v b * TypeDBridge.formVec o (TypeDBridge.simpleOrtho f a) (TypeDBridge.simpleOrtho f b) := by
    dsimp only [TypeDBridge.formVec, toOrtho]
    have h1 : ∀ i : Fin (f + 2),
        ∑ j : Fin (f + 2), (∑ a, u a * TypeDBridge.simpleOrtho f a i) *
          (∑ b, v b * TypeDBridge.simpleOrtho f b j) * TypeDBridge.D' f o i j =
        ∑ a : Fin (f + 2), ∑ b : Fin (f + 2),
          u a * v b * (TypeDBridge.simpleOrtho f a i *
            ∑ j : Fin (f + 2), TypeDBridge.simpleOrtho f b j * TypeDBridge.D' f o i j) := by
      intro i
      have hmul1 : ∀ j : Fin (f + 2),
          (∑ a, u a * TypeDBridge.simpleOrtho f a i) *
            (∑ b, v b * TypeDBridge.simpleOrtho f b j) * TypeDBridge.D' f o i j =
          ∑ a : Fin (f + 2), ∑ b : Fin (f + 2),
            u a * v b * (TypeDBridge.simpleOrtho f a i *
              (TypeDBridge.simpleOrtho f b j * TypeDBridge.D' f o i j)) := by
        intro j
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro b _
        ring
      simp_rw [hmul1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      simp_rw [← Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hexp]
  dsimp only [TreeQuiver.bilin]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [TypeDBridge.D'_pair f o a b]
  rfl

lemma formVec_self (f : ℕ) (o : ℕ → Bool) (U : Fin (f + 2) → ℤ) :
    TypeDBridge.formVec o U U = ∑ i : Fin (f + 2), U i * U i := by
  have hskew : ∀ i j : Fin (f + 2), TypeDBridge.D' f o i j + TypeDBridge.D' f o j i =
      if i = j then 2 else 0 := by
    intro i j
    dsimp only [TypeDBridge.D', TypeDBridge.entry']
    by_cases hij : i = j
    · subst hij; simp
    · have hne1 : i.val ≠ j.val := fun e => hij (Fin.ext e)
      have hne2 : j.val ≠ i.val := hne1.symm
      simp only [hij, hne1, hne2, ↓reduceIte]
      by_cases hiso : i.val = TypeDBridge.isolated' f (f + 1) o ∨
          j.val = TypeDBridge.isolated' f (f + 1) o
      · have hiso' := hiso.symm; simp [hiso, hiso']
      · have hiso' : ¬(j.val = TypeDBridge.isolated' f (f + 1) o ∨
            i.val = TypeDBridge.isolated' f (f + 1) o) := fun h => hiso h.symm
        simp only [hiso, hiso', ↓reduceIte]
        by_cases hlt : i.val < j.val
        · have hgt : ¬(j.val < i.val) := by omega
          simp [hlt, hgt]
        · have hgt : j.val < i.val := by omega
          simp [hlt, hgt]
  have h2 : 2 * TypeDBridge.formVec o U U = 2 * ∑ i : Fin (f + 2), U i * U i := by
    have hsum : 2 * TypeDBridge.formVec o U U =
        ∑ i : Fin (f + 2), ∑ j : Fin (f + 2),
          U i * U j * (TypeDBridge.D' f o i j + TypeDBridge.D' f o j i) := by
      dsimp only [TypeDBridge.formVec]
      rw [two_mul]
      nth_rw 2 [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [hsum]
    simp only [hskew, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  omega

lemma toOrtho_eq_zero_imp {f : ℕ} (hf : 0 < f) {u : Fin (f + 2) → ℤ}
    (h : ∀ k : Fin (f + 2), toOrtho f u k = 0) : u = 0 := by
  have eval_ortho : ∀ k : Fin (f + 2),
      toOrtho f u k =
        if hk1 : k.val < f then
          u k - (if h0 : 0 < k.val then u ⟨k.val - 1, by omega⟩ else 0)
        else if k.val = f then
          - u ⟨f - 1, by omega⟩ + u ⟨f, by omega⟩ + u ⟨f + 1, by omega⟩
        else
          u ⟨f, by omega⟩ - u ⟨f + 1, by omega⟩ := by
    intro k
    have hk_lt := k.isLt
    dsimp only [toOrtho, TypeDBridge.simpleOrtho]
    by_cases hk1 : k.val < f
    · rw [dif_pos hk1]
      by_cases h0 : 0 < k.val
      · rw [dif_pos h0]
        have hterm : ∀ a : Fin (f + 2),
            u a * (if a.val < f then if k.val = a.val then 1 else if k.val = a.val + 1 then -1 else 0
                   else if a.val = f then if k.val = f then 1 else if k.val = f + 1 then 1 else 0
                   else if k.val = f then 1 else if k.val = f + 1 then -1 else 0) =
            (if a = k then u a else 0) - (if a = ⟨k.val - 1, by omega⟩ then u a else 0) := by
          intro a; have := a.isLt; simp only [Fin.ext_iff]; split_ifs <;> omega
        rw [Finset.sum_congr rfl (fun a _ => hterm a)]
        simp [Finset.sum_sub_distrib]
      · rw [dif_neg h0]
        have hterm : ∀ a : Fin (f + 2),
            u a * (if a.val < f then if k.val = a.val then 1 else if k.val = a.val + 1 then -1 else 0
                   else if a.val = f then if k.val = f then 1 else if k.val = f + 1 then 1 else 0
                   else if k.val = f then 1 else if k.val = f + 1 then -1 else 0) =
            if a = k then u a else 0 := by
          intro a; have := a.isLt; simp only [Fin.ext_iff]; split_ifs <;> omega
        rw [Finset.sum_congr rfl (fun a _ => hterm a)]
        simp
    · rw [dif_neg hk1]
      by_cases hk2 : k.val = f
      · have hterm : ∀ a : Fin (f + 2),
            u a * (if a.val < f then if k.val = a.val then 1 else if k.val = a.val + 1 then -1 else 0
                   else if a.val = f then if k.val = f then 1 else if k.val = f + 1 then 1 else 0
                   else if k.val = f then 1 else if k.val = f + 1 then -1 else 0) =
            -(if a = ⟨f - 1, by omega⟩ then u a else 0) +
             (if a = ⟨f, by omega⟩ then u a else 0) +
             (if a = ⟨f + 1, by omega⟩ then u a else 0) := by
          intro a; have := a.isLt; simp only [Fin.ext_iff]; split_ifs <;> omega
        rw [Finset.sum_congr rfl (fun a _ => hterm a), if_pos hk2]
        simp [Finset.sum_add_distrib, Finset.sum_neg_distrib]
      · have hterm : ∀ a : Fin (f + 2),
            u a * (if a.val < f then if k.val = a.val then 1 else if k.val = a.val + 1 then -1 else 0
                   else if a.val = f then if k.val = f then 1 else if k.val = f + 1 then 1 else 0
                   else if k.val = f then 1 else if k.val = f + 1 then -1 else 0) =
            (if a = ⟨f, by omega⟩ then u a else 0) -
            (if a = ⟨f + 1, by omega⟩ then u a else 0) := by
          intro a; have := a.isLt; simp only [Fin.ext_iff]; split_ifs <;> omega
        rw [Finset.sum_congr rfl (fun a _ => hterm a), if_neg hk2]
        simp [Finset.sum_sub_distrib]
  have hstem : ∀ m : ℕ, (hm : m < f) → u ⟨m, by omega⟩ = 0 := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 := h ⟨0, by omega⟩
      rw [eval_ortho] at h0; simp [hm] at h0; exact h0
    | succ m ih =>
      intro hm
      have hm' := h ⟨m + 1, by omega⟩
      rw [eval_ortho] at hm'
      simp only [hm, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at hm'
      have := ih (by omega)
      omega
  have hfm1 : u ⟨f - 1, by omega⟩ = 0 := hstem (f - 1) (by omega)
  have hf1 := h ⟨f, by omega⟩
  rw [eval_ortho] at hf1; simp [hfm1] at hf1
  have hf2 := h ⟨f + 1, by omega⟩
  rw [eval_ortho] at hf2; simp [show ¬(f + 1 < f) by omega] at hf2
  funext i
  dsimp only [Pi.zero_apply]
  by_cases hif : i.val < f
  · have : i = ⟨i.val, by omega⟩ := rfl
    rw [this]; exact hstem i.val hif
  · by_cases hi2 : i.val = f
    · have : i = ⟨f, by omega⟩ := Fin.ext hi2
      rw [this]; omega
    · have : i = ⟨f + 1, by omega⟩ := Fin.ext (show i.val = f + 1 by have := i.isLt; omega)
      rw [this]; omega

-- Unified namespace continuation

lemma toOrtho_vecD {f : ℕ} (hf : 0 < f) (r : PosRoots.RootD' f) :
    toOrtho f (PosRoots.vecD r) = orthoVec r := by
  funext k
  have hk_lt := k.isLt
  have ha_lt := r.a.isLt
  have hb_lt := r.b.isLt
  have hlt : r.a.val < r.b.val := r.lt
  dsimp only [toOrtho, TypeDBridge.simpleOrtho, orthoVec]
  by_cases hk1 : k.val < f
  · by_cases h0 : 0 < k.val
    · have hterm : ∀ a : Fin (f + 2),
          PosRoots.vecD r a *
            (if a.val < f then if k.val = a.val then 1 else if k.val = a.val + 1 then -1 else 0
             else if a.val = f then if k.val = f then 1 else if k.val = f + 1 then 1 else 0
             else if k.val = f then 1 else if k.val = f + 1 then -1 else 0) =
          (if a = k then PosRoots.vecD r a else 0) -
          (if a = ⟨k.val - 1, by omega⟩ then PosRoots.vecD r a else 0) := by
        intro a; have := a.isLt; simp only [Fin.ext_iff]; split_ifs <;> omega
      rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [Fin.ext_iff]
      by_cases hbf : r.b.val ≤ f <;> cases hnb : r.negB <;>
        (dsimp only [PosRoots.vecD]; simp only [hbf, hnb, ↓reduceIte, Bool.false_eq_true];
         split_ifs <;> omega)
    · have hterm : ∀ a : Fin (f + 2),
          PosRoots.vecD r a *
            (if a.val < f then if k.val = a.val then 1 else if k.val = a.val + 1 then -1 else 0
             else if a.val = f then if k.val = f then 1 else if k.val = f + 1 then 1 else 0
             else if k.val = f then 1 else if k.val = f + 1 then -1 else 0) =
          if a = k then PosRoots.vecD r a else 0 := by
        intro a; have := a.isLt; simp only [Fin.ext_iff]; split_ifs <;> omega
      rw [Finset.sum_congr rfl (fun a _ => hterm a)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [Fin.ext_iff]
      by_cases hbf : r.b.val ≤ f <;> cases hnb : r.negB <;>
        (dsimp only [PosRoots.vecD]; simp only [hbf, hnb, ↓reduceIte, Bool.false_eq_true];
         split_ifs <;> omega)
  · by_cases hk2 : k.val = f
    · have hterm : ∀ a : Fin (f + 2),
          PosRoots.vecD r a *
            (if a.val < f then if k.val = a.val then 1 else if k.val = a.val + 1 then -1 else 0
             else if a.val = f then if k.val = f then 1 else if k.val = f + 1 then 1 else 0
             else if k.val = f then 1 else if k.val = f + 1 then -1 else 0) =
          -(if a = ⟨f - 1, by omega⟩ then PosRoots.vecD r a else 0) +
           (if a = ⟨f, by omega⟩ then PosRoots.vecD r a else 0) +
           (if a = ⟨f + 1, by omega⟩ then PosRoots.vecD r a else 0) := by
        intro a; have := a.isLt; simp only [Fin.ext_iff]; split_ifs <;> omega
      rw [Finset.sum_congr rfl (fun a _ => hterm a),
          Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [Fin.ext_iff]
      simp_rw [PosRoots.vecD_flat]
      by_cases hbf : r.b.val ≤ f
      · rw [if_pos hbf]; cases r.negB
        · simp only [Bool.false_eq_true, ite_false]; split_ifs <;> omega
        · simp only [ite_true]; split_ifs <;> omega
      · rw [if_neg hbf]; cases r.negB
        · simp only [Bool.false_eq_true, ite_false]; split_ifs <;> omega
        · simp only [ite_true]; split_ifs <;> omega
    · have hterm : ∀ a : Fin (f + 2),
          PosRoots.vecD r a *
            (if a.val < f then if k.val = a.val then 1 else if k.val = a.val + 1 then -1 else 0
             else if a.val = f then if k.val = f then 1 else if k.val = f + 1 then 1 else 0
             else if k.val = f then 1 else if k.val = f + 1 then -1 else 0) =
          (if a = ⟨f, by omega⟩ then PosRoots.vecD r a else 0) -
          (if a = ⟨f + 1, by omega⟩ then PosRoots.vecD r a else 0) := by
        intro a; have := a.isLt; simp only [Fin.ext_iff]; split_ifs <;> omega
      rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [Fin.ext_iff]
      simp_rw [PosRoots.vecD_flat]
      by_cases hbf : r.b.val ≤ f
      · rw [if_pos hbf]; cases r.negB
        · simp only [Bool.false_eq_true, ite_false]; split_ifs <;> omega
        · simp only [ite_true]; split_ifs <;> omega
      · rw [if_neg hbf]; cases r.negB
        · simp only [Bool.false_eq_true, ite_false]; split_ifs <;> omega
        · simp only [ite_true]; split_ifs <;> omega

lemma vecD_injective {f : ℕ} (hf : 0 < f) :
    Function.Injective (PosRoots.vecD (f := f)) := by
  intro r₁ r₂ heq
  have ho : orthoVec r₁ = orthoVec r₂ := by
    rw [← toOrtho_vecD hf r₁, ← toOrtho_vecD hf r₂, heq]
  have hlt1 : r₁.a.val < r₁.b.val := r₁.lt
  have hlt2 : r₂.a.val < r₂.b.val := r₂.lt
  have ha : r₁.a = r₂.a := by
    have h1 := congrFun ho r₁.a
    have h2 := congrFun ho r₂.a
    dsimp only [orthoVec] at h1 h2
    simp only [Fin.ext_iff] at h1 h2 ⊢
    split_ifs at h1 h2 <;> omega
  have hb : r₁.b = r₂.b := by
    have h1 := congrFun ho r₁.b
    have h2 := congrFun ho r₂.b
    dsimp only [orthoVec] at h1 h2
    simp only [ha, Fin.ext_iff] at h1 h2 ⊢
    split_ifs at h1 h2 <;> omega
  have hnb : r₁.negB = r₂.negB := by
    have h1 := congrFun ho r₁.b
    dsimp only [orthoVec] at h1
    rw [ha, hb] at h1
    have hne : r₂.b ≠ r₂.a := fun e => by have := congrArg Fin.val e; omega
    simp only [hne, ↓reduceIte, zero_add] at h1
    cases h1b : r₁.negB <;> cases h2b : r₂.negB <;> simp_all
  rcases r₁ with ⟨a1, b1, lt1, nb1⟩
  rcases r₂ with ⟨a2, b2, lt2, nb2⟩
  dsimp only at ha hb hnb
  subst ha; subst hb; subst hnb; rfl

lemma bilin_self_eq_sum_sq {f : ℕ} {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : exactAdjD f S Q)
    {u : Fin (f + 2) → ℤ} (hu : ∀ m ∉ S, u m = 0) :
    TreeQuiver.bilin Q u u = ∑ k : Fin (f + 2), toOrtho f u k * toOrtho f u k := by
  have hsym : ∀ (R : TreeQuiver.FinQuiver (f + 2)),
      2 * TreeQuiver.bilin R u u =
        ∑ i : Fin (f + 2), ∑ j : Fin (f + 2),
          u i * u j * (TreeQuiver.eulMat R i j + TreeQuiver.eulMat R j i) := by
    intro R
    dsimp only [TreeQuiver.bilin]
    rw [two_mul]
    nth_rw 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have heq : 2 * TreeQuiver.bilin Q u u = 2 * TreeQuiver.bilin (typeDQ f (fun _ => false)) u u := by
    rw [hsym Q, hsym (typeDQ f (fun _ => false))]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    by_cases his : i ∈ S <;> by_cases hjs : j ∈ S
    · congr 1
      by_cases hij : i = j
      · subst hij; simp [TreeQuiver.eulMat]
      · have hne2 : j ≠ i := Ne.symm hij
        have hcart : ∀ (R : TreeQuiver.FinQuiver (f + 2)),
            TreeQuiver.eulMat R i j + TreeQuiver.eulMat R j i =
              if R.arr j i = true ∨ R.arr i j = true then -2 else 0 := by
          intro R
          dsimp only [TreeQuiver.eulMat]
          rw [if_neg hij, if_neg hne2]
          cases h1 : R.arr i j
          · cases h2 : R.arr j i <;> simp
          · simp [R.antisym i j h1]
        rw [hcart Q, hcart (typeDQ f (fun _ => false))]
        have hadj : (Q.arr j i = true ∨ Q.arr i j = true) ↔
            ((typeDQ f (fun _ => false)).arr j i = true ∨
             (typeDQ f (fun _ => false)).arr i j = true) := by
          rw [hQ.2 i his j hjs]; exact (PosRoots.typeDQArr_adj (fun _ => false) i j).symm
        exact if_congr hadj rfl rfl
    · simp [hu j hjs]
    · simp [hu i his]
    · simp [hu i his]
  have h1 : TreeQuiver.bilin Q u u = TreeQuiver.bilin (typeDQ f (fun _ => false)) u u := by omega
  rw [h1, ← formVec_toOrtho f (fun _ => false) u u, formVec_self]

lemma bilin_self_nonneg {f : ℕ} {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : exactAdjD f S Q)
    {u : Fin (f + 2) → ℤ} (hu : ∀ m ∉ S, u m = 0) :
    0 ≤ TreeQuiver.bilin Q u u := by
  rw [bilin_self_eq_sum_sq hQ hu]
  exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)

lemma bilin_self_eq_zero {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : exactAdjD f S Q)
    {u : Fin (f + 2) → ℤ} (hu : ∀ m ∉ S, u m = 0)
    (h0 : TreeQuiver.bilin Q u u = 0) : u = 0 := by
  rw [bilin_self_eq_sum_sq hQ hu] at h0
  have hall : ∀ k ∈ (Finset.univ : Finset (Fin (f + 2))),
      toOrtho f u k * toOrtho f u k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg _)).mp h0
  exact toOrtho_eq_zero_imp hf (fun k => mul_self_eq_zero.mp (hall k (Finset.mem_univ k)))

lemma bilin_root_self {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : exactAdjD f S Q) (r : SubRoot f S) :
    TreeQuiver.bilin Q (PosRoots.vecD r.val) (PosRoots.vecD r.val) = 2 := by
  rw [bilin_self_eq_sum_sq hQ r.property, toOrtho_vecD hf r.val]
  have hne : r.val.a ≠ r.val.b := r.val.lt.ne
  have hterm : ∀ k : Fin (f + 2),
      orthoVec r.val k * orthoVec r.val k =
        (if k = r.val.a then 1 else 0) + (if k = r.val.b then 1 else 0) := by
    intro k
    dsimp only [orthoVec]
    by_cases hka : k = r.val.a
    · subst hka; simp [hne]
    · by_cases hkb : k = r.val.b
      · subst hkb; cases r.val.negB <;> simp [hka]
      · simp [hka, hkb]
  simp [hterm, Finset.sum_add_distrib]

lemma SubSys_rel_refl {f : ℕ} {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : exactAdjD f S Q) (a : SubVertex f S) :
    (SubSys f S Q).rel a a := by
  rcases a with r | _
  · have hnn := bilin_self_nonneg hQ r.property
    exact ⟨hnn, hnn⟩
  · trivial

-- Unified namespace continuation

lemma restrictQ_of_subset {n : ℕ} {T S : Finset (Fin n)} (hTS : T ⊆ S)
    (Q : TreeQuiver.FinQuiver n) :
    restrictQ T (restrictQ S Q) = restrictQ T Q := by
  simp only [restrictQ, TreeQuiver.FinQuiver.mk.injEq]
  funext i j
  by_cases h : i ∈ T ∧ j ∈ T
  · simp [h, hTS h.1, hTS h.2]
  · simp [h]

lemma bilin_restrictQ_eq {n : ℕ} (T : Finset (Fin n)) (Q : TreeQuiver.FinQuiver n)
    {u v : Fin n → ℤ} (hu : ∀ m ∉ T, u m = 0) (hv : ∀ m ∉ T, v m = 0) :
    TreeQuiver.bilin (restrictQ T Q) u v = TreeQuiver.bilin Q u v := by
  dsimp only [TreeQuiver.bilin]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
  · simp [TreeQuiver.eulMat, restrictQ, hi, hj]
  · simp [hv j hj]
  · simp [hu i hi]
  · simp [hu i hi]

lemma polys_eq_of_mark {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    {G₁ : SysIso.Sys V₁} {G₂ : SysIso.Sys V₂}
    (e : SysIso.RelEquiv G₁ G₂) (hmark : ∀ x, G₂.mark (e.equiv x) ↔ G₁.mark x)
    (r m : ℕ) :
    G₁.chamberPoly r = G₂.chamberPoly r ∧ G₁.activePoly r m = G₂.activePoly r m := by
  have hmc : ∀ F : Finset V₁, G₂.markCount (F.map e.equiv.toEmbedding) = G₁.markCount F := by
    intro F
    dsimp only [SysIso.Sys.markCount]
    apply Finset.card_bij (fun y _ => e.equiv.symm y)
    · intro y hy
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h1
      simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at h2 ⊢
      exact Finset.mem_filter.mpr ⟨hx, (hmark x).mp h2⟩
    · intro _ _ _ _ h; exact e.equiv.symm.injective h
    · intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      refine ⟨e.equiv x, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, h1, rfl⟩, (hmark x).mpr h2⟩,
        e.equiv.symm_apply_apply x⟩
  have hme : ∀ F : Finset V₁, G₂.markedEars (F.map e.equiv.toEmbedding) m = G₁.markedEars F m := by
    intro F
    have hL : G₂.markedEars (F.map e.equiv.toEmbedding) m =
        (Finset.univ.filter (fun y : V₂ => G₂.mark y ∧ G₂.earOn (F.map e.equiv.toEmbedding) m y)).card := rfl
    have hR : G₁.markedEars F m =
        (Finset.univ.filter (fun x : V₁ => G₁.mark x ∧ G₁.earOn F m x)).card := rfl
    rw [hL, hR]
    apply Finset.card_bij (fun y _ => e.equiv.symm y)
    · intro y hy
      obtain ⟨_, hm2, he2⟩ := Finset.mem_filter.mp hy
      rw [← e.equiv.apply_symm_apply y] at hm2 he2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmark _).mp hm2, (e.map_earOn F m _).mp he2⟩
    · intro _ _ _ _ h; exact e.equiv.symm.injective h
    · intro x hx
      obtain ⟨_, hm1, he1⟩ := Finset.mem_filter.mp hx
      exact ⟨e.equiv x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmark x).mpr hm1,
        (e.map_earOn F m x).mpr he1⟩, e.equiv.symm_apply_apply x⟩
  refine ⟨?_, ?_⟩
  · dsimp only [SysIso.Sys.chamberPoly]
    apply Finset.sum_bij (fun F _ => F.map e.equiv.toEmbedding)
    · intro F hF
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.map_cluster r F).mpr (Finset.mem_filter.mp hF).2⟩
    · intro F₁ _ F₂ _ h
      ext x; have := Finset.ext_iff.mp h (e.equiv x); simpa using this
    · intro F' hF'
      refine ⟨F'.map e.equiv.symm.toEmbedding, ?_, by ext y; simp⟩
      have hmap : (F'.map e.equiv.symm.toEmbedding).map e.equiv.toEmbedding = F' := by ext y; simp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (e.map_cluster r _).mp (by rw [hmap]; exact (Finset.mem_filter.mp hF').2)⟩
    · intro F _; rw [hmc F]
  · dsimp only [SysIso.Sys.activePoly]
    apply Finset.sum_bij (fun F _ => F.map e.equiv.toEmbedding)
    · intro F hF
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.map_flat r m F).mpr (Finset.mem_filter.mp hF).2⟩
    · intro F₁ _ F₂ _ h
      ext x; have := Finset.ext_iff.mp h (e.equiv x); simpa using this
    · intro F' hF'
      refine ⟨F'.map e.equiv.symm.toEmbedding, ?_, by ext y; simp⟩
      have hmap : (F'.map e.equiv.symm.toEmbedding).map e.equiv.toEmbedding = F' := by ext y; simp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (e.map_flat r m _).mp (by rw [hmap]; exact (Finset.mem_filter.mp hF').2)⟩
    · intro F _; rw [hmc F, hme F]

noncomputable def linkOneSubSysRelEquiv {f : ℕ} {S : Finset (Fin (f + 2))}
    (Q : TreeQuiver.FinQuiver (f + 2)) (k : Fin (f + 2)) (hk : k ∈ S) :
    SysIso.RelEquiv
      ((SubSys f S Q).linkOne (.inr ⟨k, hk⟩))
      (SubSys f (S.erase k) (restrictQ (S.erase k) Q)) where
  equiv :=
    { toFun := fun ⟨v, hv1, hv2⟩ =>
        match v, hv1, hv2 with
        | .inl r, _, hv2 =>
            .inl ⟨r.val, fun m hm => by
              by_cases hmk : m = k
              · subst hmk; exact hv2
              · exact r.property m (fun hs => hm (Finset.mem_erase.mpr ⟨hmk, hs⟩))⟩
        | .inr ⟨j, hj⟩, hv1, _ =>
            .inr ⟨j, Finset.mem_erase.mpr
              ⟨fun e => hv1 (congrArg Sum.inr (Subtype.ext e)), hj⟩⟩
      invFun := fun w =>
        match w with
        | .inl r =>
            ⟨.inl ⟨r.val, fun m hm => r.property m (fun hc => hm (Finset.mem_of_mem_erase hc))⟩,
             by simp, r.property k (Finset.notMem_erase k S)⟩
        | .inr ⟨j, hj⟩ =>
            ⟨.inr ⟨j, Finset.mem_of_mem_erase hj⟩,
             fun hc => (Finset.mem_erase.mp hj).1 (congrArg Subtype.val (Sum.inr.inj hc)),
             trivial⟩
      left_inv := fun ⟨v, hv1, hv2⟩ => by
        rcases v with r | ⟨j, hj⟩ <;> rfl
      right_inv := fun w => by
        rcases w with r | ⟨j, hj⟩ <;> rfl }
  map_rel a b := by
    rcases a with ⟨va, ha1, ha2⟩
    rcases b with ⟨vb, hb1, hb2⟩
    rcases va with ra | ⟨ia, hia⟩ <;> rcases vb with rb | ⟨jb, hjb⟩
    · change (0 ≤ TreeQuiver.bilin (restrictQ (S.erase k) Q) (PosRoots.vecD ra.val) (PosRoots.vecD rb.val) ∧
              0 ≤ TreeQuiver.bilin (restrictQ (S.erase k) Q) (PosRoots.vecD rb.val) (PosRoots.vecD ra.val)) ↔
             (0 ≤ TreeQuiver.bilin Q (PosRoots.vecD ra.val) (PosRoots.vecD rb.val) ∧
              0 ≤ TreeQuiver.bilin Q (PosRoots.vecD rb.val) (PosRoots.vecD ra.val))
      have h1 : ∀ m ∉ S.erase k, PosRoots.vecD ra.val m = 0 := fun m hm =>
        if hmk : m = k then hmk ▸ ha2 else ra.property m (fun hs => hm (Finset.mem_erase.mpr ⟨hmk, hs⟩))
      have h2 : ∀ m ∉ S.erase k, PosRoots.vecD rb.val m = 0 := fun m hm =>
        if hmk : m = k then hmk ▸ hb2 else rb.property m (fun hs => hm (Finset.mem_erase.mpr ⟨hmk, hs⟩))
      rw [bilin_restrictQ_eq (S.erase k) Q h1 h2, bilin_restrictQ_eq (S.erase k) Q h2 h1]
    · rfl
    · rfl
    · rfl

-- Unified namespace continuation

lemma SubSys_polys_indep {f : ℕ} (hf : 0 < f) (S : Finset (Fin (f + 2)))
    (o₁ o₂ : ℕ → Bool) (r m : ℕ) :
    (SubSys f S (restrictQ S (typeDQ f o₁))).chamberPoly r =
      (SubSys f S (restrictQ S (typeDQ f o₂))).chamberPoly r ∧
    (SubSys f S (restrictQ S (typeDQ f o₁))).activePoly r m =
      (SubSys f S (restrictQ S (typeDQ f o₂))).activePoly r m := by
  have aux : ∀ (c : ℕ) (T : Finset (Fin (f + 2))), T.card = c → ∀ (r' m' : ℕ),
      (SubSys f T (restrictQ T (typeDQ f o₁))).chamberPoly r' =
        (SubSys f T (restrictQ T (typeDQ f o₂))).chamberPoly r' ∧
      (SubSys f T (restrictQ T (typeDQ f o₁))).activePoly r' m' =
        (SubSys f T (restrictQ T (typeDQ f o₂))).activePoly r' m' := by
    intro c
    induction c with
    | zero =>
      intro T hT r' m'
      let Q₁ := restrictQ T (typeDQ f o₁)
      let Q₂ := restrictQ T (typeDQ f o₂)
      have hev := (sinkReachOn_restrict_typeDQ hf T o₁ o₂).eval_one_eq hf
        (exactAdjD_restrict_typeDQ f o₁ T) r' m'
      have hTe : T = ∅ := Finset.card_eq_zero.mp hT
      have hnomark : ∀ (Q : TreeQuiver.FinQuiver (f + 2)) (F : Finset (SubVertex f T)),
          (SubSys f T Q).markCount F = 0 := by
        intro Q F
        dsimp only [SysIso.Sys.markCount]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _
        rcases v with _ | ⟨k, hk⟩
        · simp [SubSys]
        · rw [hTe] at hk; exact absurd hk (Finset.notMem_empty k)
      have hdc : ∀ (Q : TreeQuiver.FinQuiver (f + 2)),
          ((SubSys f T Q).chamberPoly r').derivative = 0 := by
        intro Q
        rw [SysIso.Sys.chamberPoly, derivative_sum]
        apply Finset.sum_eq_zero; intro F _; simp [hnomark Q F]
      have hda : ∀ (Q : TreeQuiver.FinQuiver (f + 2)),
          ((SubSys f T Q).activePoly r' m').derivative = 0 := by
        intro Q
        rw [SysIso.Sys.activePoly, derivative_sum]
        apply Finset.sum_eq_zero; intro F _; simp [hnomark Q F]
      exact ⟨PolyODE.eq_of_derivative_eq_of_eval_one_eq ((hdc Q₁).trans (hdc Q₂).symm) hev.1,
             PolyODE.eq_of_derivative_eq_of_eval_one_eq ((hda Q₁).trans (hda Q₂).symm) hev.2⟩
    | succ c ih =>
      intro T hT r' m'
      let Q₁ := restrictQ T (typeDQ f o₁)
      let Q₂ := restrictQ T (typeDQ f o₂)
      have hev := (sinkReachOn_restrict_typeDQ hf T o₁ o₂).eval_one_eq hf
        (exactAdjD_restrict_typeDQ f o₁ T) r' m'
      by_cases hr0 : r' = 0
      · subst hr0
        have hdc : ∀ (Q : TreeQuiver.FinQuiver (f + 2)),
            ((SubSys f T Q).chamberPoly 0).derivative = 0 := by
          intro Q
          rw [SysIso.Sys.chamberPoly, derivative_sum]
          apply Finset.sum_eq_zero; intro F hF
          have h0 : F = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hF).2.1
          subst h0; simp [SysIso.Sys.markCount]
        have hda : ∀ (Q : TreeQuiver.FinQuiver (f + 2)),
            ((SubSys f T Q).activePoly 0 m').derivative = 0 := by
          intro Q
          rw [SysIso.Sys.activePoly, derivative_sum]
          apply Finset.sum_eq_zero; intro F hF
          have hcard := (Finset.mem_filter.mp hF).2.1
          have h0 : F = ∅ := Finset.card_eq_zero.mp (by omega)
          subst h0; simp [SysIso.Sys.markCount]
        exact ⟨PolyODE.eq_of_derivative_eq_of_eval_one_eq ((hdc Q₁).trans (hdc Q₂).symm) hev.1,
               PolyODE.eq_of_derivative_eq_of_eval_one_eq ((hda Q₁).trans (hda Q₂).symm) hev.2⟩
      · have hr_pos : 0 < r' := Nat.pos_of_ne_zero hr0
        have hQ₁ := exactAdjD_restrict_typeDQ f o₁ T
        have hQ₂ := exactAdjD_restrict_typeDQ f o₂ T
        have hdc1 := (SubSys f T Q₁).derivative_chamberPoly r' hr_pos
          (SubSys_rel_refl hQ₁) (fun a b => (SubSys_rel_symm a b).mp)
        have hdc2 := (SubSys f T Q₂).derivative_chamberPoly r' hr_pos
          (SubSys_rel_refl hQ₂) (fun a b => (SubSys_rel_symm a b).mp)
        have hda1 := (SubSys f T Q₁).derivative_activePoly r' m' hr_pos
          (SubSys_rel_refl hQ₁) (fun a b => (SubSys_rel_symm a b).mp)
        have hda2 := (SubSys f T Q₂).derivative_activePoly r' m' hr_pos
          (SubSys_rel_refl hQ₂) (fun a b => (SubSys_rel_symm a b).mp)
        have hlink : ∀ a : SubVertex f T, (SubSys f T Q₁).mark a →
            ((SubSys f T Q₁).linkOne a).chamberPoly (r' - 1) =
              ((SubSys f T Q₂).linkOne a).chamberPoly (r' - 1) ∧
            ((SubSys f T Q₁).linkOne a).activePoly (r' - 1) m' =
              ((SubSys f T Q₂).linkOne a).activePoly (r' - 1) m' := by
          intro a ha
          rcases a with r₀ | ⟨k, hk⟩
          · exact absurd ha (by simp [SubSys])
          · have hp1 := polys_eq_of_mark (linkOneSubSysRelEquiv Q₁ k hk)
              (fun ⟨v, _, _⟩ => by cases v <;> rfl) (r' - 1) m'
            have hp2 := polys_eq_of_mark (linkOneSubSysRelEquiv Q₂ k hk)
              (fun ⟨v, _, _⟩ => by cases v <;> rfl) (r' - 1) m'
            have hr1 : restrictQ (T.erase k) Q₁ = restrictQ (T.erase k) (typeDQ f o₁) :=
              restrictQ_of_subset (Finset.erase_subset k T) (typeDQ f o₁)
            have hr2 : restrictQ (T.erase k) Q₂ = restrictQ (T.erase k) (typeDQ f o₂) :=
              restrictQ_of_subset (Finset.erase_subset k T) (typeDQ f o₂)
            have hcard' : (T.erase k).card = c := by rw [Finset.card_erase_of_mem hk, hT]; omega
            have hih := ih (T.erase k) hcard' (r' - 1) m'
            rw [hp1.1, hp2.1, hp1.2, hp2.2, hr1, hr2]
            exact hih
        have hft_c : ∀ {W : Type} (i1 i2 : Fintype W) (G : SysIso.Sys W) (n : ℕ),
            @SysIso.Sys.chamberPoly W i1 G n = @SysIso.Sys.chamberPoly W i2 G n :=
          fun i1 i2 _ _ => by rw [Subsingleton.elim i1 i2]
        have hft_a : ∀ {W : Type} (i1 i2 : Fintype W) (G : SysIso.Sys W) (n k : ℕ),
            @SysIso.Sys.activePoly W i1 G n k = @SysIso.Sys.activePoly W i2 G n k :=
          fun i1 i2 _ _ _ => by rw [Subsingleton.elim i1 i2]
        have heq_dc : ((SubSys f T Q₁).chamberPoly r').derivative =
            ((SubSys f T Q₂).chamberPoly r').derivative := by
          rw [hdc1, hdc2]
          apply Finset.sum_bij (fun a _ => a)
          · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha
          · intro _ _ _ _ h; exact h
          · intro b hb; refine ⟨b, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb
          · intro a ha
            have ha' : (SubSys f T Q₁).mark a := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; exact ha
            exact ((hft_c _ _ _ _).trans (hlink a ha').1).trans (hft_c _ _ _ _)
        have heq_da : ((SubSys f T Q₁).activePoly r' m').derivative =
            ((SubSys f T Q₂).activePoly r' m').derivative := by
          rw [hda1, hda2]
          apply Finset.sum_bij (fun a _ => a)
          · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha
          · intro _ _ _ _ h; exact h
          · intro b hb; refine ⟨b, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb
          · intro a ha
            have ha' : (SubSys f T Q₁).mark a := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; exact ha
            exact ((hft_a _ _ _ _ _).trans (hlink a ha').2).trans (hft_a _ _ _ _ _)
        exact ⟨PolyODE.eq_of_derivative_eq_of_eval_one_eq heq_dc hev.1,
               PolyODE.eq_of_derivative_eq_of_eval_one_eq heq_da hev.2⟩
  exact aux S.card S rfl r m

lemma exists_proj_of_validFlipSeqOn {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    (ks : List (Fin (f + 2))) (Q : TreeQuiver.FinQuiver (f + 2))
    (hQ : exactAdjD f S Q) (hv : validFlipSeqOn S ks Q)
    (k : Fin (f + 2)) (hk_mem : k ∈ ks) :
    ∃ p : SubRoot f S, ∀ y : Fin (f + 2) → ℤ,
      (∀ m ∉ S, y m = 0) →
      TreeQuiver.bilin Q (PosRoots.vecD p.val) y = 2 * y k := by
  induction ks generalizing Q with
  | nil => simp at hk_mem
  | cons m ks ih =>
    obtain ⟨hm, hms, hv'⟩ := hv
    by_cases hkm : k = m
    · subst hkm
      refine ⟨simpleSubRoot k hm, fun y _ => ?_⟩
      dsimp only [simpleSubRoot]
      rw [vecD_eq_stdBasis_simpleD, TreeQuiver.bilin_sink_left Q k hms y]
    · have hk' : k ∈ ks := (List.mem_cons.mp hk_mem).resolve_left hkm
      obtain ⟨p', hp'⟩ := ih (TreeQuiver.flipAt m Q) (exactAdjD_flipAt m hQ) hv' hk'
      have hne' : p'.val ≠ PosRoots.simpleD f m := by
        intro hc
        have hsupp : ∀ x ∉ S, TreeQuiver.stdBasis m x = 0 := fun x hx => by
          dsimp only [TreeQuiver.stdBasis]; rw [if_neg (fun (e : x = m) => hx (e.symm ▸ hm))]
        have ht := hp' (TreeQuiver.stdBasis m) hsupp
        rw [hc, vecD_eq_stdBasis_simpleD, TreeQuiver.bilin_stdBasis] at ht
        dsimp only [TreeQuiver.eulMat, TreeQuiver.stdBasis] at ht
        simp only [↓reduceIte, hkm] at ht
        omega
      let p := reflSubRoot m hm p'
      have hne_p : p.val ≠ PosRoots.simpleD f m := by
        intro hc
        have := congrArg (PosRoots.reflRootD m) hc
        dsimp only [p, reflSubRoot] at this
        rw [PosRoots.reflRootD_invol m p'.val hne', PosRoots.reflRootD_simpleD_self] at this
        exact hne' this
      refine ⟨p, fun y hy => ?_⟩
      have hrefl_p : TreeQuiver.reflVec Q m (PosRoots.vecD p.val) = PosRoots.vecD p'.val := by
        rw [← vecD_reflRootD_of_exactAdjD hf hQ m hm p hne_p]
        dsimp only [p, reflSubRoot]
        rw [PosRoots.reflRootD_invol m p'.val hne']
      have hy' : ∀ x ∉ S, TreeQuiver.reflVec Q m y x = 0 := fun x hx => by
        dsimp only [TreeQuiver.reflVec]
        rw [if_neg (fun (e : x = m) => hx (e.symm ▸ hm))]
        exact hy x hx
      rw [← TreeQuiver.bilin_flipAt_sink Q m hms (PosRoots.vecD p.val) y,
          hrefl_p, hp' _ hy']
      dsimp only [TreeQuiver.reflVec]
      rw [if_neg hkm]

-- Unified namespace continuation

def rootDEquiv (f : ℕ) : TypeDTilting.Cross.RootD f ≃ PosRoots.RootD' f where
  toFun x := ⟨x.val.a, x.val.b, x.val.lt, x.val.negB⟩
  invFun r := ⟨⟨r.a, r.b, r.lt, false, r.negB⟩, rfl⟩
  left_inv x := by
    rcases x with ⟨⟨a, b, lt, na, nb⟩, hpos⟩
    dsimp only [TypeDTilting.Cross.positive] at hpos
    subst hpos; rfl
  right_inv r := by rcases r; rfl

lemma eul_eq_bilin {f : ℕ} (hf : 0 < f) (o : ℕ → Bool)
    (x y : TypeDTilting.Cross.RootD f) :
    TypeDTilting.Cross.eul o x y =
      TreeQuiver.bilin (typeDQ f o)
        (PosRoots.vecD (rootDEquiv f x)) (PosRoots.vecD (rootDEquiv f y)) := by
  rw [← formVec_toOrtho f o, toOrtho_vecD hf, toOrtho_vecD hf]
  change _ = TypeDBridge.formVec o
    (fun k => (if k = x.val.a then 1 else 0) + (if k = x.val.b then (if x.val.negB then -1 else 1) else 0))
    (fun k => (if k = y.val.a then 1 else 0) + (if k = y.val.b then (if y.val.negB then -1 else 1) else 0))
  rw [TypeDBridge.D'_pair_sum]
  rcases x with ⟨⟨xa, xb, xlt, xna, xnb⟩, hxpos⟩
  rcases y with ⟨⟨ya, yb, ylt, yna, ynb⟩, hypos⟩
  dsimp only [TypeDTilting.Cross.positive] at hxpos hypos
  subst hxpos; subst hypos
  dsimp only [TypeDTilting.Cross.eul, TypeDTilting.Cross.form,
    TypeDTilting.Cross.against, TypeDTilting.Cross.factor]
  change (1 * (1 * TypeDBridge.D' f o xa ya + (if ynb then -1 else 1) * TypeDBridge.D' f o xa yb) +
    (if xnb then -1 else 1) *
      (1 * TypeDBridge.D' f o xb ya + (if ynb then -1 else 1) * TypeDBridge.D' f o xb yb)) = _
  ring

lemma exactAdjD_typeDQ (f : ℕ) (o : ℕ → Bool) :
    exactAdjD f Finset.univ (typeDQ f o) := by
  have h := exactAdjD_restrict_typeDQ f o Finset.univ
  have hid : restrictQ Finset.univ (typeDQ f o) = typeDQ f o := by
    apply finQuiver_ext; funext i j; simp [restrictQ]
  rwa [hid] at h

lemma exists_proj_on {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) :
    ∃ p : SubRoot f S, ∀ y : Fin (f + 2) → ℤ,
      (∀ m ∉ S, y m = 0) →
      TreeQuiver.bilin Q (PosRoots.vecD p.val) y = 2 * y k := by
  obtain ⟨ks, _, hmem, hv⟩ := exists_full_flipSeq_on hf hQ
  exact exists_proj_of_validFlipSeqOn hf ks Q hQ hv k ((hmem k).mpr hk)

lemma exists_projsEquiv {f : ℕ} (hf : 0 < f) (o : ℕ → Bool) :
    ∃ e : Fin (f + 2) ≃ TypeDTilting.Endpoint.Projs (TypeDTilting.Cross.eul (f := f) o),
      ∀ (k : Fin (f + 2)) (y : TypeDTilting.Cross.RootD f),
        TypeDTilting.Cross.eul o (e k).val y = 2 * PosRoots.vecD (rootDEquiv f y) k := by
  let Q := typeDQ f o
  have hQ : exactAdjD f Finset.univ Q := exactAdjD_typeDQ f o
  have hex : ∀ j : Fin (f + 2), ∃ p : PosRoots.RootD' f,
      ∀ y : Fin (f + 2) → ℤ, TreeQuiver.bilin Q (PosRoots.vecD p) y = 2 * y j := by
    intro j
    obtain ⟨p, hp⟩ := exists_proj_on hf hQ j (Finset.mem_univ j)
    exact ⟨p.val, fun y => hp y (fun _ hm => absurd (Finset.mem_univ _) hm)⟩
  let P : Fin (f + 2) → PosRoots.RootD' f := fun j => Classical.choose (hex j)
  have hP : ∀ (j : Fin (f + 2)) (y : Fin (f + 2) → ℤ),
      TreeQuiver.bilin Q (PosRoots.vecD (P j)) y = 2 * y j :=
    fun j => Classical.choose_spec (hex j)
  have hP_proj : ∀ j : Fin (f + 2),
      TypeDTilting.Labels.Projective (TypeDTilting.Cross.eul (f := f) o)
        ((rootDEquiv f).symm (P j)) := by
    intro j y
    rw [eul_eq_bilin hf o, Equiv.apply_symm_apply, hP j]
    have := vecD_nonneg (rootDEquiv f y) j
    omega
  have hP_diag : ∀ j : Fin (f + 2), 1 ≤ PosRoots.vecD (P j) j := by
    intro j
    have ht := hP j (TreeQuiver.stdBasis j)
    rw [TreeQuiver.bilin_stdBasis_right] at ht
    dsimp only [TreeQuiver.stdBasis] at ht
    rw [if_pos rfl] at ht
    have hle : ∑ i : Fin (f + 2), PosRoots.vecD (P j) i * TreeQuiver.eulMat Q i j ≤
        2 * PosRoots.vecD (P j) j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have h0 : ∑ i ∈ Finset.univ.erase j, PosRoots.vecD (P j) i * TreeQuiver.eulMat Q i j ≤ 0 := by
        apply Finset.sum_nonpos; intro i hi
        have hne : i ≠ j := Finset.ne_of_mem_erase hi
        have hnn := vecD_nonneg (P j) i
        dsimp only [TreeQuiver.eulMat]; rw [if_neg hne]
        split_ifs <;> omega
      have hdiag : TreeQuiver.eulMat Q j j = 2 := by simp [TreeQuiver.eulMat]
      rw [hdiag]; omega
    omega
  have huniq : ∀ u : PosRoots.RootD' f,
      (∀ y : PosRoots.RootD' f, 0 ≤ TreeQuiver.bilin Q (PosRoots.vecD u) (PosRoots.vecD y)) →
      ∃ k : Fin (f + 2), u = P k := by
    intro u hu
    let c : Fin (f + 2) → ℤ := fun j =>
      ∑ i : Fin (f + 2), PosRoots.vecD u i * (if i = j then 1 else if Q.arr i j then -1 else 0)
    have hc2 : ∀ j : Fin (f + 2),
        TreeQuiver.bilin Q (PosRoots.vecD u) (TreeQuiver.stdBasis j) = 2 * c j := by
      intro j
      rw [TreeQuiver.bilin_stdBasis_right]
      dsimp only [c, TreeQuiver.eulMat]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
    have hc_nn : ∀ j : Fin (f + 2), 0 ≤ c j := by
      intro j
      have := hu (PosRoots.simpleD f j)
      rw [vecD_eq_stdBasis_simpleD, hc2 j] at this; omega
    let W : Fin (f + 2) → ℤ := fun i =>
      PosRoots.vecD u i - ∑ j : Fin (f + 2), c j * PosRoots.vecD (P j) i
    have hW_basis : ∀ m : Fin (f + 2), TreeQuiver.bilin Q W (TreeQuiver.stdBasis m) = 0 := by
      intro m
      rw [TreeQuiver.bilin_stdBasis_right]
      have hlin : ∑ i : Fin (f + 2), W i * TreeQuiver.eulMat Q i m =
          TreeQuiver.bilin Q (PosRoots.vecD u) (TreeQuiver.stdBasis m) -
          ∑ j : Fin (f + 2), c j * TreeQuiver.bilin Q (PosRoots.vecD (P j)) (TreeQuiver.stdBasis m) := by
        simp_rw [TreeQuiver.bilin_stdBasis_right, Finset.mul_sum]
        rw [Finset.sum_comm]
        dsimp only [W]
        simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
      rw [hlin, hc2 m]
      simp_rw [hP _ (TreeQuiver.stdBasis m), TreeQuiver.stdBasis, mul_ite, mul_one, mul_zero]
      simp; ring
    have hWW : TreeQuiver.bilin Q W W = 0 := by
      have hexp : TreeQuiver.bilin Q W W =
          ∑ m : Fin (f + 2), W m * TreeQuiver.bilin Q W (TreeQuiver.stdBasis m) := by
        simp_rw [TreeQuiver.bilin_stdBasis_right, Finset.mul_sum]
        rw [Finset.sum_comm]
        dsimp only [TreeQuiver.bilin]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro m _; ring
      rw [hexp]; simp [hW_basis]
    have hW0 : W = 0 := bilin_self_eq_zero hf hQ (fun _ hm => absurd (Finset.mem_univ _) hm) hWW
    have hu_eq : ∀ i : Fin (f + 2), PosRoots.vecD u i = ∑ j : Fin (f + 2), c j * PosRoots.vecD (P j) i := by
      intro i; have := congrFun hW0 i; dsimp only [W, Pi.zero_apply] at this; omega
    have hu_ge_c : ∀ j : Fin (f + 2), c j ≤ PosRoots.vecD u j := by
      intro j
      rw [hu_eq j, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have h1 : c j ≤ c j * PosRoots.vecD (P j) j :=
        le_mul_of_one_le_right (hc_nn j) (hP_diag j)
      have h2 : 0 ≤ ∑ m ∈ Finset.univ.erase j, c m * PosRoots.vecD (P m) j :=
        Finset.sum_nonneg (fun m _ => mul_nonneg (hc_nn m) (vecD_nonneg (P m) j))
      omega
    have hsum1 : ∑ j : Fin (f + 2), c j * PosRoots.vecD u j = 1 := by
      have hself : TreeQuiver.bilin Q (PosRoots.vecD u) (PosRoots.vecD u) = 2 :=
        bilin_root_self hf hQ ⟨u, fun _ hm => absurd (Finset.mem_univ _) hm⟩
      have hexp : TreeQuiver.bilin Q (PosRoots.vecD u) (PosRoots.vecD u) =
          ∑ j : Fin (f + 2), c j * TreeQuiver.bilin Q (PosRoots.vecD (P j)) (PosRoots.vecD u) := by
        have hfirst : TreeQuiver.bilin Q (PosRoots.vecD u) (PosRoots.vecD u) =
            TreeQuiver.bilin Q (fun i => ∑ j : Fin (f + 2), c j * PosRoots.vecD (P j) i) (PosRoots.vecD u) :=
          congrFun (congrArg (TreeQuiver.bilin Q) (funext hu_eq)) (PosRoots.vecD u)
        rw [hfirst]
        dsimp only [TreeQuiver.bilin]
        have hrow : ∀ i : Fin (f + 2),
            ∑ m : Fin (f + 2), (∑ j, c j * PosRoots.vecD (P j) i) * PosRoots.vecD u m * TreeQuiver.eulMat Q i m =
            ∑ j : Fin (f + 2), c j *
              ∑ m : Fin (f + 2), PosRoots.vecD (P j) i * PosRoots.vecD u m * TreeQuiver.eulMat Q i m := by
          intro i
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _; ring
        simp_rw [hrow]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum]
      rw [hexp] at hself
      simp_rw [hP _ (PosRoots.vecD u)] at hself
      have h2 : 2 * ∑ j : Fin (f + 2), c j * PosRoots.vecD u j = 2 := by
        rw [Finset.mul_sum]
        have hcgr : ∑ j : Fin (f + 2), 2 * (c j * PosRoots.vecD u j) =
            ∑ j : Fin (f + 2), c j * (2 * PosRoots.vecD u j) :=
          Finset.sum_congr rfl (fun j _ => by ring)
        omega
      omega
    have hex_pos : ∃ k : Fin (f + 2), 0 < c k * PosRoots.vecD u k := by
      by_contra hall
      have h0 : ∑ j : Fin (f + 2), c j * PosRoots.vecD u j ≤ 0 :=
        Finset.sum_nonpos (fun j _ => le_of_not_gt (fun hpos => hall ⟨j, hpos⟩))
      omega
    obtain ⟨k, hk_pos⟩ := hex_pos
    have hother : ∀ m : Fin (f + 2), m ≠ k → c m = 0 := by
      intro m hm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hsum1
      rw [← Finset.add_sum_erase (Finset.univ.erase k) _
          (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)] at hsum1
      have hrest : 0 ≤ ∑ j ∈ (Finset.univ.erase k).erase m, c j * PosRoots.vecD u j :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (hc_nn j) (vecD_nonneg u j))
      have hcm_sq : c m * c m ≤ c m * PosRoots.vecD u m :=
        mul_le_mul_of_nonneg_left (hu_ge_c m) (hc_nn m)
      have hcm0 : c m * c m ≤ 0 := by omega
      exact mul_self_eq_zero.mp (le_antisymm hcm0 (mul_self_nonneg _))
    have hck1 : c k = 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hsum1
      have h0 : ∑ j ∈ Finset.univ.erase k, c j * PosRoots.vecD u j = 0 :=
        Finset.sum_eq_zero (fun j hj => by rw [hother j (Finset.ne_of_mem_erase hj), zero_mul])
      rw [h0, add_zero] at hsum1
      have hck_nn := hc_nn k
      have hck_sq : c k * c k ≤ c k * PosRoots.vecD u k :=
        mul_le_mul_of_nonneg_left (hu_ge_c k) hck_nn
      have hne0 : c k ≠ 0 := fun hz => by rw [hz, zero_mul] at hsum1; omega
      by_contra hne1
      have hge2 : 2 ≤ c k := by omega
      have h4 : 2 * 2 ≤ c k * c k := mul_le_mul hge2 hge2 (by omega) (by omega)
      omega
    refine ⟨k, vecD_injective hf (funext fun i => ?_)⟩
    rw [hu_eq i, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have h0 : ∑ j ∈ Finset.univ.erase k, c j * PosRoots.vecD (P j) i = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [hother j (Finset.ne_of_mem_erase hj), zero_mul])
    rw [h0, add_zero, hck1, one_mul]
  have hP_inj : Function.Injective P := by
    intro i j hij
    have ht := hP i (TreeQuiver.stdBasis j)
    rw [hij, hP j (TreeQuiver.stdBasis j)] at ht
    dsimp only [TreeQuiver.stdBasis] at ht
    by_cases h : i = j
    · exact h
    · simp [h] at ht
  let e : Fin (f + 2) ≃ TypeDTilting.Endpoint.Projs (TypeDTilting.Cross.eul (f := f) o) :=
    Equiv.ofBijective (fun j => ⟨(rootDEquiv f).symm (P j), hP_proj j⟩)
      ⟨fun i j h => hP_inj ((rootDEquiv f).symm.injective (congrArg Subtype.val h)),
       fun ⟨x, hx⟩ => by
         obtain ⟨k, hk⟩ := huniq (rootDEquiv f x) (fun y => by
           have := hx ((rootDEquiv f).symm y)
           rwa [eul_eq_bilin hf o, Equiv.apply_symm_apply] at this)
         refine ⟨k, Subtype.ext ?_⟩
         dsimp only
         rw [← hk, Equiv.symm_apply_apply]⟩
  refine ⟨e, fun k y => ?_⟩
  have hval : (e k).val = (rootDEquiv f).symm (P k) := rfl
  rw [hval, eul_eq_bilin hf o, Equiv.apply_symm_apply, hP k]

noncomputable def projsEquiv {f : ℕ} (hf : 0 < f) (o : ℕ → Bool) :
    Fin (f + 2) ≃ TypeDTilting.Endpoint.Projs (TypeDTilting.Cross.eul (f := f) o) :=
  Classical.choose (exists_projsEquiv hf o)

lemma eul_projsEquiv {f : ℕ} (hf : 0 < f) (o : ℕ → Bool)
    (k : Fin (f + 2)) (y : TypeDTilting.Cross.RootD f) :
    TypeDTilting.Cross.eul o ((projsEquiv hf o k).val) y =
      2 * PosRoots.vecD (rootDEquiv f y) k :=
  Classical.choose_spec (exists_projsEquiv hf o) k y

-- Unified namespace continuation

private lemma system_pathType_iff_pathOn {V : Type} [Fintype V] (G : SysIso.Sys V)
    (H : TypeDTilting.Geometry.System.{0}) (S : Finset V)
    (he : H.Vertex ≃ {v : V // v ∈ S})
    (hrel : ∀ x y : H.Vertex, G.rel (he x).val (he y).val ↔ H.rel x y) (k : ℕ) :
    H.pathType k ↔ G.pathOn S k := by
  have hcard : Nat.card H.Vertex = S.card := by
    rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hconn : H.connected ↔ G.connOn S := by
    constructor
    · intro hH a ha b hb
      have hr := hH (he.symm ⟨a, ha⟩) (he.symm ⟨b, hb⟩)
      have h1 : (he (he.symm ⟨a, ha⟩)).val = a := by simp
      have h2 : (he (he.symm ⟨b, hb⟩)).val = b := by simp
      rw [← h1, ← h2]
      generalize he.symm ⟨a, ha⟩ = x₀ at hr
      generalize he.symm ⟨b, hb⟩ = y₀ at hr
      induction hr with
      | refl => exact .refl
      | @tail u v _ huv ih =>
        exact Relation.ReflTransGen.tail ih
          ⟨(he u).property, (he v).property, mt (hrel u v).mp huv⟩
    · intro hG x y
      have hr := hG (he x).val (he x).property (he y).val (he y).property
      generalize hxv : (he x).val = xv at hr
      generalize hyv : (he y).val = yv at hr
      induction hr generalizing x y with
      | refl =>
        have : x = y := he.injective (Subtype.ext (hxv.trans hyv.symm))
        subst this; exact .refl
      | @tail u v _ huv ih =>
        let u' := he.symm ⟨u, huv.1⟩
        have hu_eq : (he u').val = u := by simp [u']
        have hvy : (he y).val = v := hyv
        have hstep : ¬H.rel u' y := by
          intro hc
          have := (hrel u' y).mpr hc
          rw [hu_eq, hvy] at this
          exact huv.2.2 this
        exact Relation.ReflTransGen.tail (ih x u' hxv hu_eq) hstep
  dsimp only [TypeDTilting.Geometry.System.pathType, SysIso.Sys.pathOn]
  rw [hconn, hcard]

private lemma system_polys_eq_sys {V : Type} [Fintype V]
    (W : TypeDTilting.Geometry.System.{0}) [instF : Finite W.Vertex]
    (G : SysIso.Sys V) (ve : W.Vertex ≃ V)
    (hrel : ∀ a b, G.rel (ve a) (ve b) ↔ W.rel a b)
    (hmark : ∀ a, G.mark (ve a) ↔ W.mark a) (r k : ℕ) :
    @TypeDTilting.Geometry.chamberPoly W instF r = G.chamberPoly r ∧
    @TypeDTilting.Geometry.activePoly W instF r k = G.activePoly r k := by
  have hlink_to : ∀ (F : Finset W.Vertex) (x : (W.link (F : Set W.Vertex)).Vertex),
      ve x.val ∈ G.linkSet (F.map ve.toEmbedding) := by
    intro F x
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro hc
      obtain ⟨b, hb, he⟩ := Finset.mem_map.mp hc
      exact x.property.1 ((ve.injective he) ▸ hb)
    · intro _ hb
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hb
      exact (hrel c x.val).mpr (x.property.2 c hc)
  have hlink_inv : ∀ (F : Finset W.Vertex) (v : {v : V // v ∈ G.linkSet (F.map ve.toEmbedding)}),
      ve.symm v.val ∉ (F : Set W.Vertex) ∧
      ∀ b ∈ (F : Set W.Vertex), W.rel b (ve.symm v.val) := by
    intro F v
    refine ⟨?_, ?_⟩
    · intro hc
      exact (Finset.mem_filter.mp v.property).2.1
        (Finset.mem_map.mpr ⟨ve.symm v.val, hc, ve.apply_symm_apply v.val⟩)
    · intro b hb
      apply (hrel b (ve.symm v.val)).mp
      rw [ve.apply_symm_apply]
      exact (Finset.mem_filter.mp v.property).2.2 (ve b) (Finset.mem_map.mpr ⟨b, hb, rfl⟩)
  let linkEquiv : ∀ F : Finset W.Vertex,
      (W.link (F : Set W.Vertex)).Vertex ≃ {v : V // v ∈ G.linkSet (F.map ve.toEmbedding)} :=
    fun F =>
      { toFun := fun x => ⟨ve x.val, hlink_to F x⟩
        invFun := fun v => ⟨ve.symm v.val, hlink_inv F v⟩
        left_inv := fun x => Subtype.ext (ve.symm_apply_apply x.val)
        right_inv := fun v => Subtype.ext (ve.apply_symm_apply v.val) }
  have hlink_path : ∀ (F : Finset W.Vertex) (m : ℕ),
      (W.link (F : Set W.Vertex)).pathType m ↔ G.pathOn (G.linkSet (F.map ve.toEmbedding)) m :=
    fun F m => system_pathType_iff_pathOn G (W.link (F : Set W.Vertex)) _ (linkEquiv F)
      (fun x y => hrel x.val y.val) m
  have hcut_to : ∀ (F : Finset W.Vertex) (a : (W.link (F : Set W.Vertex)).Vertex)
      (b : ((W.link (F : Set W.Vertex)).cut a).Vertex),
      ve b.val.val ∈ G.cutSet (F.map ve.toEmbedding) (ve a.val) := by
    intro F a b
    refine Finset.mem_filter.mpr ⟨hlink_to F b.val, ?_, (hrel a.val b.val.val).mpr b.property.2⟩
    intro hc
    exact b.property.1 (Subtype.ext (ve.injective hc))
  have hcut_inv : ∀ (F : Finset W.Vertex) (a : (W.link (F : Set W.Vertex)).Vertex)
      (v : {v : V // v ∈ G.cutSet (F.map ve.toEmbedding) (ve a.val)}),
      (linkEquiv F).symm ⟨v.val, (Finset.mem_filter.mp v.property).1⟩ ≠ a ∧
      (W.link (F : Set W.Vertex)).rel a
        ((linkEquiv F).symm ⟨v.val, (Finset.mem_filter.mp v.property).1⟩) := by
    intro F a v
    refine ⟨?_, ?_⟩
    · intro hc
      apply (Finset.mem_filter.mp v.property).2.1
      have := congrArg (fun z => ((linkEquiv F) z).val) hc
      rwa [Equiv.apply_symm_apply] at this
    · apply (hrel a.val (ve.symm v.val)).mp
      rw [ve.apply_symm_apply]
      exact (Finset.mem_filter.mp v.property).2.2
  have hcut_path : ∀ (F : Finset W.Vertex) (a : (W.link (F : Set W.Vertex)).Vertex) (m : ℕ),
      ((W.link (F : Set W.Vertex)).cut a).pathType m ↔
        G.pathOn (G.cutSet (F.map ve.toEmbedding) (ve a.val)) m := by
    intro F a m
    let ec : ((W.link (F : Set W.Vertex)).cut a).Vertex ≃
        {v : V // v ∈ G.cutSet (F.map ve.toEmbedding) (ve a.val)} :=
      { toFun := fun b => ⟨ve b.val.val, hcut_to F a b⟩
        invFun := fun v =>
          ⟨(linkEquiv F).symm ⟨v.val, (Finset.mem_filter.mp v.property).1⟩, hcut_inv F a v⟩
        left_inv := fun b => Subtype.ext (Subtype.ext (ve.symm_apply_apply b.val.val))
        right_inv := fun v => Subtype.ext (ve.apply_symm_apply v.val) }
    exact system_pathType_iff_pathOn G ((W.link (F : Set W.Vertex)).cut a) _ ec
      (fun x y => hrel x.val.val y.val.val) m
  have hmc_eq : ∀ F : Finset W.Vertex,
      (TypeDTilting.Geometry.markSet W F).card = G.markCount (F.map ve.toEmbedding) := by
    intro F
    dsimp only [TypeDTilting.Geometry.markSet, SysIso.Sys.markCount]
    apply Finset.card_bij (fun x _ => ve x)
    · intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, h1, rfl⟩, (hmark x).mpr h2⟩
    · intro _ _ _ _ h; exact ve.injective h
    · intro y hy
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h1
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, (hmark x).mp h2⟩, rfl⟩
  have hcliq_iff : ∀ F : Finset W.Vertex,
      W.clique (F : Set W.Vertex) ↔ G.clique (F.map ve.toEmbedding) := by
    intro F
    dsimp only [TypeDTilting.Geometry.System.clique, SysIso.Sys.clique]
    constructor
    · intro h _ ha _ hb
      obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hb
      exact (hrel a b).mpr (h a ha' b hb')
    · intro h a ha b hb
      exact (hrel a b).mp
        (h (ve a) (Finset.mem_map.mpr ⟨a, ha, rfl⟩) (ve b) (Finset.mem_map.mpr ⟨b, hb, rfl⟩))
  refine ⟨?_, ?_⟩
  · dsimp only [TypeDTilting.Geometry.chamberPoly, TypeDTilting.Geometry.enumerator,
      SysIso.Sys.chamberPoly]
    let ec : {F : Finset W.Vertex // W.cluster r F} ≃
        {F' : Finset V // F' ∈ Finset.univ.filter (G.cluster r)} :=
      { toFun := fun F => ⟨F.val.map ve.toEmbedding, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [Finset.card_map]; exact F.property.1,
           (hcliq_iff F.val).mp F.property.2⟩⟩
        invFun := fun F' =>
          have hmap : (F'.val.map ve.symm.toEmbedding).map ve.toEmbedding = F'.val := by ext y; simp
          ⟨F'.val.map ve.symm.toEmbedding,
           by rw [Finset.card_map]; exact (Finset.mem_filter.mp F'.property).2.1,
           (hcliq_iff _).mpr (by rw [hmap]; exact (Finset.mem_filter.mp F'.property).2.2)⟩
        left_inv := fun _ => Subtype.ext (by ext x; simp)
        right_inv := fun _ => Subtype.ext (by ext y; simp) }
    rw [@Fintype.sum_equiv _ _ _ (Fintype.ofFinite _) _ _ ec
      (fun F => C (1 : ℚ) * (X : ℚ[X]) ^ (TypeDTilting.Geometry.markSet W F.val).card)
      (fun F' => (X : ℚ[X]) ^ G.markCount F'.val) (fun F => by
        rw [C_1, one_mul, hmc_eq F.val]; rfl)]
    exact Finset.sum_coe_sort (Finset.univ.filter (G.cluster r))
      (fun F' => (X : ℚ[X]) ^ G.markCount F')
  · dsimp only [TypeDTilting.Geometry.activePoly, TypeDTilting.Geometry.enumerator,
      SysIso.Sys.activePoly]
    let ef : {F : Finset W.Vertex // W.flat r k F} ≃
        {F' : Finset V // F' ∈ Finset.univ.filter (G.flat r k)} :=
      { toFun := fun F => ⟨F.val.map ve.toEmbedding, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [Finset.card_map]; exact F.property.1,
           (hcliq_iff F.val).mp F.property.2.1, (hlink_path F.val k).mp F.property.2.2⟩⟩
        invFun := fun F' =>
          have hmap : (F'.val.map ve.symm.toEmbedding).map ve.toEmbedding = F'.val := by ext y; simp
          ⟨F'.val.map ve.symm.toEmbedding,
           by rw [Finset.card_map]; exact (Finset.mem_filter.mp F'.property).2.1,
           (hcliq_iff _).mpr (by rw [hmap]; exact (Finset.mem_filter.mp F'.property).2.2.1),
           (hlink_path _ k).mpr (by rw [hmap]; exact (Finset.mem_filter.mp F'.property).2.2.2)⟩
        left_inv := fun _ => Subtype.ext (by ext x; simp)
        right_inv := fun _ => Subtype.ext (by ext y; simp) }
    have hme_all : ∀ F : Finset W.Vertex,
        TypeDTilting.Geometry.markedEars (W.link (F : Set W.Vertex)) k
          (W.link (F : Set W.Vertex)).mark = G.markedEars (F.map ve.toEmbedding) k := by
      intro F
      let J : Set (W.link (F : Set W.Vertex)).Vertex := (W.link (F : Set W.Vertex)).mark
      change TypeDTilting.Geometry.markedEars (W.link (F : Set W.Vertex)) k J = _
      dsimp only [TypeDTilting.Geometry.markedEars, SysIso.Sys.markedEars]
      have hee_to : ∀ a : {a : (W.link (F : Set W.Vertex)).Vertex //
          a ∈ J ∧ (W.link (F : Set W.Vertex)).ear k a},
          ve a.val.val ∈ Finset.univ.filter
            (fun v => G.mark v ∧ G.earOn (F.map ve.toEmbedding) k v) :=
        fun a => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hmark a.val.val).mpr a.property.1,
          ⟨hlink_to F a.val, (hcut_path F a.val (k - 1)).mp a.property.2⟩⟩
      have hee_inv : ∀ v : {v : V //
          v ∈ Finset.univ.filter (fun v => G.mark v ∧ G.earOn (F.map ve.toEmbedding) k v)},
          ((linkEquiv F).symm ⟨v.val, (Finset.mem_filter.mp v.property).2.2.1⟩) ∈ J ∧
          (W.link (F : Set W.Vertex)).ear k
            ((linkEquiv F).symm ⟨v.val, (Finset.mem_filter.mp v.property).2.2.1⟩) := by
        intro v
        refine ⟨?_, ?_⟩
        · apply (hmark (ve.symm v.val)).mp
          rw [ve.apply_symm_apply]
          exact (Finset.mem_filter.mp v.property).2.1
        · apply (hcut_path F ((linkEquiv F).symm ⟨v.val, (Finset.mem_filter.mp v.property).2.2.1⟩)
            (k - 1)).mpr
          change G.pathOn (G.cutSet (F.map ve.toEmbedding) (ve (ve.symm v.val))) (k - 1)
          rw [ve.apply_symm_apply]
          exact (Finset.mem_filter.mp v.property).2.2.2
      let ee : {a : (W.link (F : Set W.Vertex)).Vertex //
          a ∈ J ∧ (W.link (F : Set W.Vertex)).ear k a} ≃
          {v : V //
            v ∈ Finset.univ.filter (fun v => G.mark v ∧ G.earOn (F.map ve.toEmbedding) k v)} :=
        { toFun := fun a => ⟨ve a.val.val, hee_to a⟩
          invFun := fun v =>
            ⟨(linkEquiv F).symm ⟨v.val, (Finset.mem_filter.mp v.property).2.2.1⟩, hee_inv v⟩
          left_inv := fun a => Subtype.ext (Subtype.ext (ve.symm_apply_apply a.val.val))
          right_inv := fun v => Subtype.ext (ve.apply_symm_apply v.val) }
      rw [Nat.card_congr ee, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [@Fintype.sum_equiv _ _ _ (Fintype.ofFinite _) _ _ ef
      (fun F => C (TypeDTilting.Geometry.edgeWeight W k F.val) *
        (X : ℚ[X]) ^ (TypeDTilting.Geometry.markSet W F.val).card)
      (fun F' => C (2 - (G.markedEars F'.val k : ℚ)) * (X : ℚ[X]) ^ G.markCount F'.val)
      (fun F => by
        dsimp only [TypeDTilting.Geometry.edgeWeight]
        rw [hmc_eq F.val, hme_all F.val]; rfl)]
    exact Finset.sum_coe_sort (Finset.univ.filter (G.flat r k))
      (fun F' => C (2 - (G.markedEars F' k : ℚ)) * (X : ℚ[X]) ^ G.markCount F')

lemma whole_polys_eq_SubSys {f : ℕ} (hf : 0 < f) (o : ℕ → Bool)
    (T : TypeDTilting.Geometry.System.{0}) [instF : Finite T.Vertex]
    (hT : T = TypeDTilting.Cross.Whole (f := f) o) (r k : ℕ) :
    @TypeDTilting.Geometry.chamberPoly T instF r =
      (SubSys f Finset.univ (typeDQ f o)).chamberPoly r ∧
    @TypeDTilting.Geometry.activePoly T instF r k =
      (SubSys f Finset.univ (typeDQ f o)).activePoly r k := by
  subst hT
  let G := SubSys f Finset.univ (typeDQ f o)
  let ve : (TypeDTilting.Cross.Whole (f := f) o).Vertex ≃ SubVertex f Finset.univ :=
    { toFun := fun v =>
        match v with
        | .inl x => .inl ⟨rootDEquiv f x, fun _ hm => absurd (Finset.mem_univ _) hm⟩
        | .inr p => .inr ⟨(projsEquiv hf o).symm p, Finset.mem_univ _⟩
      invFun := fun w =>
        match w with
        | .inl r => .inl ((rootDEquiv f).symm r.val)
        | .inr j => .inr (projsEquiv hf o j.val)
      left_inv := fun v => by
        rcases v with x | p
        · dsimp only; rw [Equiv.symm_apply_apply]
        · dsimp only; rw [Equiv.apply_symm_apply]
      right_inv := fun w => by
        rcases w with r | j
        · dsimp only; exact congrArg Sum.inl (Subtype.ext (Equiv.apply_symm_apply _ _))
        · dsimp only; exact congrArg Sum.inr (Subtype.ext (Equiv.symm_apply_apply _ _)) }
  have hve_inl : ∀ x, ve (.inl x) = .inl ⟨rootDEquiv f x, fun _ hm => absurd (Finset.mem_univ _) hm⟩ :=
    fun _ => rfl
  have hve_inr : ∀ p, ve (.inr p) = .inr ⟨(projsEquiv hf o).symm p, Finset.mem_univ _⟩ :=
    fun _ => rfl
  have hrel : ∀ a b, G.rel (ve a) (ve b) ↔ (TypeDTilting.Cross.Whole (f := f) o).rel a b := by
    intro a b
    rcases a with xa | pa <;> rcases b with xb | pb
    · rw [hve_inl, hve_inl]
      dsimp only [G, SubSys, TypeDTilting.Cross.Whole, TypeDTilting.Geometry.native,
        TypeDTilting.Geometry.roots, TypeDTilting.Labels.signedRel]
      rw [eul_eq_bilin hf o xa xb, eul_eq_bilin hf o xb xa]
    · rw [hve_inl, hve_inr]
      dsimp only [G, SubSys, TypeDTilting.Cross.Whole, TypeDTilting.Geometry.native,
        TypeDTilting.Geometry.roots, TypeDTilting.Labels.signedRel]
      have hp := eul_projsEquiv hf o ((projsEquiv hf o).symm pb) xa
      rw [Equiv.apply_symm_apply] at hp
      rw [hp]; omega
    · rw [hve_inr, hve_inl]
      dsimp only [G, SubSys, TypeDTilting.Cross.Whole, TypeDTilting.Geometry.native,
        TypeDTilting.Geometry.roots, TypeDTilting.Labels.signedRel]
      have hp := eul_projsEquiv hf o ((projsEquiv hf o).symm pa) xb
      rw [Equiv.apply_symm_apply] at hp
      rw [hp]; omega
    · rw [hve_inr, hve_inr]
      simp [G, SubSys, TypeDTilting.Cross.Whole, TypeDTilting.Geometry.native,
        TypeDTilting.Geometry.roots, TypeDTilting.Labels.signedRel]
  have hmark : ∀ a, G.mark (ve a) ↔ (TypeDTilting.Cross.Whole (f := f) o).mark a := by
    intro a
    rcases a with xa | pa
    · rw [hve_inl]
      simp [G, SubSys, TypeDTilting.Cross.Whole, TypeDTilting.Geometry.native,
        TypeDTilting.Geometry.roots, TypeDTilting.Endpoint.isMark]
    · rw [hve_inr]
      simp [G, SubSys, TypeDTilting.Cross.Whole, TypeDTilting.Geometry.native,
        TypeDTilting.Geometry.roots, TypeDTilting.Endpoint.isMark]
  exact @system_polys_eq_sys _ _ _ instF G ve hrel hmark r k

theorem faceObservation_eq {f : ℕ} (hf : 0 < f) (o o' : ℕ → Bool) :
    TypeDTilting.Cross.faceObservation (f := f) o =
      TypeDTilting.Cross.faceObservation (f := f) o' := by
  have hid : ∀ o₁ : ℕ → Bool, restrictQ Finset.univ (typeDQ f o₁) = typeDQ f o₁ := by
    intro o₁; apply finQuiver_ext; funext i j; simp [restrictQ]
  have hind := fun k => SubSys_polys_indep hf Finset.univ o o' (f + 2) k
  simp only [hid] at hind
  have hc : ∀ (i₁ : Finite (TypeDTilting.Geometry.native (TypeDTilting.Cross.eul (f := f) o)).Vertex)
      (i₂ : Finite (TypeDTilting.Geometry.native (TypeDTilting.Cross.eul (f := f) o')).Vertex),
      @TypeDTilting.Geometry.chamberPoly _ i₁ (f + 2) =
        @TypeDTilting.Geometry.chamberPoly _ i₂ (f + 2) := by
    intro i₁ i₂
    rw [(@whole_polys_eq_SubSys f hf o _ i₁ rfl (f + 2) 0).1,
        (@whole_polys_eq_SubSys f hf o' _ i₂ rfl (f + 2) 0).1, (hind 0).1]
  have ha : ∀ (i₁ : Finite (TypeDTilting.Geometry.native (TypeDTilting.Cross.eul (f := f) o)).Vertex)
      (i₂ : Finite (TypeDTilting.Geometry.native (TypeDTilting.Cross.eul (f := f) o')).Vertex)
      (k : ℕ),
      @TypeDTilting.Geometry.activePoly _ i₁ (f + 2) k =
        @TypeDTilting.Geometry.activePoly _ i₂ (f + 2) k := by
    intro i₁ i₂ k
    rw [(@whole_polys_eq_SubSys f hf o _ i₁ rfl (f + 2) k).2,
        (@whole_polys_eq_SubSys f hf o' _ i₂ rfl (f + 2) k).2, (hind k).2]
  unfold TypeDTilting.Cross.faceObservation
  dsimp only
  rw [hc _ _]
  have hsum : ∑ k ∈ Finset.Icc 2 (f + 2),
        (@TypeDTilting.Geometry.activePoly
          (TypeDTilting.Geometry.native (TypeDTilting.Cross.eul (f := f) o)) _ (f + 2) k).eval 0 =
      ∑ k ∈ Finset.Icc 2 (f + 2),
        (@TypeDTilting.Geometry.activePoly
          (TypeDTilting.Geometry.native (TypeDTilting.Cross.eul (f := f) o')) _ (f + 2) k).eval 0 := by
    apply Finset.sum_congr rfl; intro k _; rw [ha _ _ k]
  rw [hsum]

end QuiverSys

namespace IntervalCount

open Polynomial
open scoped Classical

def oppQ {n : ℕ} (Q : TreeQuiver.FinQuiver n) : TreeQuiver.FinQuiver n where
  arr i j := Q.arr j i
  loopless i := Q.loopless i
  antisym i j h := Q.antisym j i h

lemma exactAdjD_oppQ {f : ℕ} {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q) :
    QuiverSys.exactAdjD f S (oppQ Q) := by
  refine ⟨fun i j h => ⟨(hQ.1 j i h).2, (hQ.1 j i h).1⟩, fun i hi j hj => ?_⟩
  dsimp only [oppQ]
  rw [or_comm]
  exact hQ.2 i hi j hj

lemma bilin_oppQ {n : ℕ} (Q : TreeQuiver.FinQuiver n) (x y : Fin n → ℤ) :
    TreeQuiver.bilin (oppQ Q) x y = TreeQuiver.bilin Q y x := by
  dsimp only [TreeQuiver.bilin]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  dsimp only [TreeQuiver.eulMat, oppQ]
  by_cases hij : i = j
  · subst hij; ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    ring

lemma exists_inj_on {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) :
    ∃ q : QuiverSys.SubRoot f S, ∀ y : Fin (f + 2) → ℤ,
      (∀ m ∉ S, y m = 0) →
      TreeQuiver.bilin Q y (PosRoots.vecD q.val) = 2 * y k := by
  obtain ⟨q, hq⟩ := QuiverSys.exists_proj_on hf (exactAdjD_oppQ hQ) k hk
  refine ⟨q, fun y hy => ?_⟩
  rw [← bilin_oppQ]
  exact hq y hy

def applyReflSeq {n : ℕ} :
    List (Fin n) → TreeQuiver.FinQuiver n → (Fin n → ℤ) → (Fin n → ℤ)
  | [], _, x => x
  | k :: ks, Q, x => applyReflSeq ks (TreeQuiver.flipAt k Q) (TreeQuiver.reflVec Q k x)

lemma applyReflSeq_append {n : ℕ} (ks₁ ks₂ : List (Fin n))
    (Q : TreeQuiver.FinQuiver n) (x : Fin n → ℤ) :
    applyReflSeq (ks₁ ++ ks₂) Q x =
      applyReflSeq ks₂ (QuiverSys.applyFlipSeq ks₁ Q) (applyReflSeq ks₁ Q x) := by
  induction ks₁ generalizing Q x with
  | nil => rfl
  | cons k ks₁ ih => exact ih (TreeQuiver.flipAt k Q) (TreeQuiver.reflVec Q k x)

lemma applyReflSeq_notMem {n : ℕ} (ks : List (Fin n)) (Q : TreeQuiver.FinQuiver n)
    (x : Fin n → ℤ) {m : Fin n} (hm : m ∉ ks) :
    applyReflSeq ks Q x m = x m := by
  induction ks generalizing Q x with
  | nil => rfl
  | cons k ks ih =>
    have hmk : m ≠ k := fun e => hm (e ▸ List.mem_cons_self)
    have hm' : m ∉ ks := fun hc => hm (List.mem_cons_of_mem k hc)
    dsimp only [applyReflSeq]
    rw [ih _ _ hm']
    dsimp only [TreeQuiver.reflVec]
    rw [if_neg hmk]

lemma applyReflSeq_supp {n : ℕ} {S : Finset (Fin n)} (ks : List (Fin n))
    (hks : ∀ k ∈ ks, k ∈ S) (Q : TreeQuiver.FinQuiver n)
    {x : Fin n → ℤ} (hx : ∀ m ∉ S, x m = 0) :
    ∀ m ∉ S, applyReflSeq ks Q x m = 0 := by
  intro m hm
  rw [applyReflSeq_notMem ks Q x (fun hc => hm (hks m hc))]
  exact hx m hm

lemma applyReflSeq_add {n : ℕ} (ks : List (Fin n)) (Q : TreeQuiver.FinQuiver n)
    (x y : Fin n → ℤ) :
    applyReflSeq ks Q (fun i => x i + y i) =
      fun i => applyReflSeq ks Q x i + applyReflSeq ks Q y i := by
  induction ks generalizing Q x y with
  | nil => rfl
  | cons k ks ih =>
    have hrefl : TreeQuiver.reflVec Q k (fun i => x i + y i) =
        fun i => TreeQuiver.reflVec Q k x i + TreeQuiver.reflVec Q k y i := by
      funext i
      dsimp only [TreeQuiver.reflVec]
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte]
        have hsum : (∑ j : Fin n, if Q.arr j i = true ∨ Q.arr i j = true then x j + y j else 0) =
            (∑ j : Fin n, if Q.arr j i = true ∨ Q.arr i j = true then x j else 0) +
            (∑ j : Fin n, if Q.arr j i = true ∨ Q.arr i j = true then y j else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
        rw [hsum]; ring
      · simp [hik]
    dsimp only [applyReflSeq]
    rw [hrefl]
    exact ih (TreeQuiver.flipAt k Q) _ _

lemma validFlipSeqOn_split {n : ℕ} {S : Finset (Fin n)} {ks₁ ks₂ : List (Fin n)}
    {Q : TreeQuiver.FinQuiver n}
    (hv : QuiverSys.validFlipSeqOn S (ks₁ ++ ks₂) Q) :
    QuiverSys.validFlipSeqOn S ks₁ Q ∧
    QuiverSys.validFlipSeqOn S ks₂ (QuiverSys.applyFlipSeq ks₁ Q) := by
  induction ks₁ generalizing Q with
  | nil => exact ⟨trivial, hv⟩
  | cons k ks₁ ih =>
    obtain ⟨hk, hks, hrest⟩ := hv
    obtain ⟨h1, h2⟩ := ih hrest
    exact ⟨⟨hk, hks, h1⟩, h2⟩

lemma bilin_applyReflSeq {n : ℕ} {S : Finset (Fin n)} (ks : List (Fin n))
    (Q : TreeQuiver.FinQuiver n) (hv : QuiverSys.validFlipSeqOn S ks Q)
    (x y : Fin n → ℤ) :
    TreeQuiver.bilin (QuiverSys.applyFlipSeq ks Q)
      (applyReflSeq ks Q x) (applyReflSeq ks Q y) = TreeQuiver.bilin Q x y := by
  induction ks generalizing Q x y with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨_, hks, hrest⟩ := hv
    dsimp only [QuiverSys.applyFlipSeq, applyReflSeq]
    rw [ih (TreeQuiver.flipAt k Q) hrest]
    exact TreeQuiver.bilin_flipAt_sink Q k hks x y

lemma applyReflSeq_coord {n : ℕ} {S : Finset (Fin n)} (ks : List (Fin n))
    (hnd : ks.Nodup) (Q : TreeQuiver.FinQuiver n)
    (hv : QuiverSys.validFlipSeqOn S ks Q)
    (x : Fin n → ℤ) {k : Fin n} (hk : k ∈ ks) :
    applyReflSeq ks Q x k =
      - x k +
      (∑ j : Fin n, if Q.arr k j = true then applyReflSeq ks Q x j else 0) +
      (∑ j : Fin n, if Q.arr j k = true then x j else 0) := by
  obtain ⟨ks₁, ks₂, rfl⟩ := List.append_of_mem hk
  obtain ⟨hnd₁, hnd₂', hdisj⟩ := List.nodup_append.mp hnd
  obtain ⟨hk₂, _⟩ := List.nodup_cons.mp hnd₂'
  have hk₁ : k ∉ ks₁ := fun hc => hdisj k hc k List.mem_cons_self rfl
  obtain ⟨_, hv₂⟩ := validFlipSeqOn_split hv
  obtain ⟨_, hsink, _⟩ := hv₂
  let Q₁ := QuiverSys.applyFlipSeq ks₁ Q
  let x₁ := applyReflSeq ks₁ Q x
  have hzk : applyReflSeq (ks₁ ++ k :: ks₂) Q x k =
      TreeQuiver.reflVec Q₁ k x₁ k := by
    rw [applyReflSeq_append ks₁ (k :: ks₂) Q x]
    dsimp only [applyReflSeq]
    exact applyReflSeq_notMem ks₂ (TreeQuiver.flipAt k Q₁) (TreeQuiver.reflVec Q₁ k x₁) hk₂
  have hxk : x₁ k = x k := applyReflSeq_notMem ks₁ Q x hk₁
  rw [hzk]
  dsimp only [TreeQuiver.reflVec]
  rw [if_pos rfl, hxk, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  have hsj : Q₁.arr k j = false := hsink j
  rw [hsj]
  simp only [Bool.false_eq_true, or_false]
  have hck : ks₁.count k = 0 := List.count_eq_zero.mpr hk₁
  have hp1 := QuiverSys.applyFlipSeq_parity ks₁ Q j k
  have hp2 := QuiverSys.applyFlipSeq_parity ks₁ Q k j
  change Q₁.arr j k = _ at hp1
  change Q₁.arr k j = _ at hp2
  rw [hsj] at hp2
  by_cases hj₁ : j ∈ ks₁
  · have hcj : ks₁.count j = 1 := List.count_eq_one_of_mem hnd₁ hj₁
    have hmod1 : (1 : ℕ) % 2 ≠ 0 := by decide
    rw [hcj, hck, Nat.add_zero, if_neg hmod1] at hp1
    rw [hcj, hck, Nat.zero_add, if_neg hmod1] at hp2
    have hzj : applyReflSeq (ks₁ ++ k :: ks₂) Q x j = x₁ j := by
      rw [applyReflSeq_append ks₁ (k :: ks₂) Q x]
      exact applyReflSeq_notMem (k :: ks₂) Q₁ x₁ (fun hc => hdisj j hj₁ j hc rfl)
    rw [hp1, ← hp2, hzj]; simp
  · have hcj : ks₁.count j = 0 := List.count_eq_zero.mpr hj₁
    rw [hcj, hck] at hp1 hp2
    simp only [Nat.add_zero, Nat.zero_mod, ↓reduceIte] at hp1 hp2
    have hxj : x₁ j = x j := applyReflSeq_notMem ks₁ Q x hj₁
    rw [hp1, ← hp2, hxj]; simp

lemma bilin_applyReflSeq_full {n : ℕ} {S : Finset (Fin n)} (ks : List (Fin n))
    (hnd : ks.Nodup) (hmem : ∀ i, i ∈ ks ↔ i ∈ S)
    (Q : TreeQuiver.FinQuiver n) (hv : QuiverSys.validFlipSeqOn S ks Q)
    {x y : Fin n → ℤ} (hy : ∀ m ∉ S, y m = 0) :
    TreeQuiver.bilin Q y (applyReflSeq ks Q x) = - TreeQuiver.bilin Q x y := by
  let z := applyReflSeq ks Q x
  have hexp : ∀ u v : Fin n → ℤ,
      TreeQuiver.bilin Q u v =
        ∑ i : Fin n, 2 * u i *
          (v i - ∑ j : Fin n, if Q.arr i j = true then v j else 0) := by
    intro u v
    dsimp only [TreeQuiver.bilin]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : u i * v i * TreeQuiver.eulMat Q i i = 2 * u i * v i := by
      dsimp only [TreeQuiver.eulMat]; rw [if_pos rfl]; ring
    have hoff : ∑ j ∈ Finset.univ.erase i, u i * v j * TreeQuiver.eulMat Q i j =
        -(2 * u i * ∑ j : Fin n, if Q.arr i j = true then v j else 0) := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j => if Q.arr i j = true then v j else 0) (Finset.mem_univ i)]
      simp only [Q.loopless i, Bool.false_eq_true, ↓reduceIte, zero_add, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j hj
      dsimp only [TreeQuiver.eulMat]
      rw [if_neg (Finset.ne_of_mem_erase hj).symm]
      split_ifs <;> ring
    rw [hdiag, hoff]; ring
  have hL : TreeQuiver.bilin Q y z =
      ∑ k : Fin n, 2 * y k * (- x k + ∑ j : Fin n, if Q.arr j k = true then x j else 0) := by
    rw [hexp y z]
    apply Finset.sum_congr rfl; intro k _
    by_cases hk : k ∈ S
    · have hc := applyReflSeq_coord ks hnd Q hv x ((hmem k).mpr hk)
      change z k = _ at hc
      rw [hc]; ring
    · simp [hy k hk]
  rw [hL, hexp x y]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k j => 2 * y k * if Q.arr j k = true then x j else 0)]
  rw [← Finset.sum_neg_distrib]
  have h1 : (∑ k : Fin n, 2 * y k * -x k) +
      (∑ j : Fin n, ∑ k : Fin n, 2 * y k * if Q.arr j k = true then x j else 0) =
      ∑ j : Fin n, ((2 * y j * -x j) +
        ∑ k : Fin n, 2 * y k * if Q.arr j k = true then x j else 0) :=
    (Finset.sum_add_distrib).symm
  rw [h1]
  apply Finset.sum_congr rfl; intro j _
  rw [mul_sub, Finset.mul_sum]
  have h2 : ∑ k : Fin n, 2 * y k * (if Q.arr j k = true then x j else 0) =
      ∑ k : Fin n, 2 * x j * (if Q.arr j k = true then y k else 0) := by
    apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
  rw [h2]; ring

lemma seqRelEquiv_inl_cases {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    (l : List (Fin (f + 2))) (hnd : l.Nodup)
    (Q : TreeQuiver.FinQuiver (f + 2)) (hQ : QuiverSys.exactAdjD f S Q)
    (hv : QuiverSys.validFlipSeqOn S l Q) (r : QuiverSys.SubRoot f S) :
    (∃ k ∈ l, ∃ hk : k ∈ S,
      (QuiverSys.seqRelEquiv hf l Q hQ hv).equiv (.inl r) = .inr ⟨k, hk⟩ ∧
      ∀ y : Fin (f + 2) → ℤ, (∀ m ∉ S, y m = 0) →
        TreeQuiver.bilin Q (PosRoots.vecD r.val) y = 2 * y k) ∨
    (∃ r' : QuiverSys.SubRoot f S,
      (QuiverSys.seqRelEquiv hf l Q hQ hv).equiv (.inl r) = .inl r' ∧
      PosRoots.vecD r'.val = applyReflSeq l Q (PosRoots.vecD r.val)) := by
  induction l generalizing Q r with
  | nil => exact Or.inr ⟨r, rfl, rfl⟩
  | cons m l ih =>
    obtain ⟨hm_not, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hmS, hmsink, hv'⟩ := hv
    by_cases hr : r.val = PosRoots.simpleD f m
    · left
      refine ⟨m, List.mem_cons_self, hmS, ?_, ?_⟩
      · change (QuiverSys.seqRelEquiv hf l (TreeQuiver.flipAt m Q)
            (QuiverSys.exactAdjD_flipAt m hQ) hv').equiv
            (QuiverSys.sinkMap m hmS (.inl r)) = .inr ⟨m, hmS⟩
        dsimp only [QuiverSys.sinkMap]
        rw [if_pos hr]
        exact QuiverSys.seqRelEquiv_apply_inr_notMem hf l (TreeQuiver.flipAt m Q)
          (QuiverSys.exactAdjD_flipAt m hQ) hv' ⟨m, hmS⟩ hm_not
      · intro y _
        rw [hr, QuiverSys.vecD_eq_stdBasis_simpleD, TreeQuiver.bilin_sink_left Q m hmsink y]
    · let r₁ := QuiverSys.reflSubRoot m hmS r
      have hvec₁ : PosRoots.vecD r₁.val = TreeQuiver.reflVec Q m (PosRoots.vecD r.val) :=
        QuiverSys.vecD_reflRootD_of_exactAdjD hf hQ m hmS r hr
      have hstep : (QuiverSys.seqRelEquiv hf (m :: l) Q hQ ⟨hmS, hmsink, hv'⟩).equiv (.inl r) =
          (QuiverSys.seqRelEquiv hf l (TreeQuiver.flipAt m Q)
            (QuiverSys.exactAdjD_flipAt m hQ) hv').equiv (.inl r₁) := by
        change (QuiverSys.seqRelEquiv hf l (TreeQuiver.flipAt m Q)
            (QuiverSys.exactAdjD_flipAt m hQ) hv').equiv
            (QuiverSys.sinkMap m hmS (.inl r)) = _
        dsimp only [QuiverSys.sinkMap]
        rw [if_neg hr]
      rcases ih hnd' (TreeQuiver.flipAt m Q) (QuiverSys.exactAdjD_flipAt m hQ) hv' r₁ with
        ⟨k, hkl, hkS, heq, hbil⟩ | ⟨r', heq, hvec'⟩
      · left
        have hkm : k ≠ m := fun e => hm_not (e ▸ hkl)
        refine ⟨k, List.mem_cons_of_mem m hkl, hkS, hstep.trans heq, fun y hy => ?_⟩
        have hy' : ∀ x ∉ S, TreeQuiver.reflVec Q m y x = 0 := fun x hx => by
          dsimp only [TreeQuiver.reflVec]
          rw [if_neg (fun (e : x = m) => hx (e ▸ hmS))]
          exact hy x hx
        rw [← TreeQuiver.bilin_flipAt_sink Q m hmsink (PosRoots.vecD r.val) y,
            ← hvec₁, hbil _ hy']
        dsimp only [TreeQuiver.reflVec]
        rw [if_neg hkm]
      · right
        refine ⟨r', hstep.trans heq, ?_⟩
        rw [hvec']
        dsimp only [applyReflSeq]
        rw [hvec₁]

noncomputable def relEquivIter {V : Type} {G : SysIso.Sys V}
    (e : SysIso.RelEquiv G G) : ℕ → SysIso.RelEquiv G G
  | 0 => { equiv := Equiv.refl V, map_rel := fun _ _ => Iff.rfl }
  | m + 1 =>
      let em := relEquivIter e m
      { equiv := em.equiv.trans e.equiv
        map_rel := fun a b => (e.map_rel (em.equiv a) (em.equiv b)).trans (em.map_rel a b) }

noncomputable def coxRelEquiv {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    (ks : List (Fin (f + 2))) (hnd : ks.Nodup) (hmem : ∀ i, i ∈ ks ↔ i ∈ S)
    (Q : TreeQuiver.FinQuiver (f + 2)) (hQ : QuiverSys.exactAdjD f S Q)
    (hv : QuiverSys.validFlipSeqOn S ks Q) :
    SysIso.RelEquiv (QuiverSys.SubSys f S Q) (QuiverSys.SubSys f S Q) :=
  let hperm : QuiverSys.applyFlipSeq ks Q = Q :=
    QuiverSys.applyFlipSeq_perm_on ks hnd hmem Q hQ.1
  let e₀ := QuiverSys.seqRelEquiv hf ks Q hQ hv
  let eqv : QuiverSys.SubVertex f S ≃ QuiverSys.SubVertex f S := e₀.equiv
  { equiv := eqv
    map_rel := fun a b => by
      have h : (QuiverSys.SubSys f S (QuiverSys.applyFlipSeq ks Q)).rel (eqv a) (eqv b) ↔
          (QuiverSys.SubSys f S Q).rel a b := e₀.map_rel a b
      rwa [hperm] at h }

lemma coxRelEquiv_apply_eq_seq {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    (ks : List (Fin (f + 2))) (hnd : ks.Nodup) (hmem : ∀ i, i ∈ ks ↔ i ∈ S)
    (Q : TreeQuiver.FinQuiver (f + 2)) (hQ : QuiverSys.exactAdjD f S Q)
    (hv : QuiverSys.validFlipSeqOn S ks Q) (v : QuiverSys.SubVertex f S) :
    (coxRelEquiv hf ks hnd hmem Q hQ hv).equiv v =
      (QuiverSys.seqRelEquiv hf ks Q hQ hv).equiv v := rfl

lemma exists_tau_or_proj {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (r : QuiverSys.SubRoot f S) :
    (∃ k ∈ S, ∀ y : Fin (f + 2) → ℤ, (∀ m ∉ S, y m = 0) →
      TreeQuiver.bilin Q (PosRoots.vecD r.val) y = 2 * y k) ∨
    (∃ r' : QuiverSys.SubRoot f S, ∀ y : Fin (f + 2) → ℤ, (∀ m ∉ S, y m = 0) →
      TreeQuiver.bilin Q y (PosRoots.vecD r'.val) =
        - TreeQuiver.bilin Q (PosRoots.vecD r.val) y) := by
  obtain ⟨ks, hnd, hmem, hv⟩ := QuiverSys.exists_full_flipSeq_on hf hQ
  rcases seqRelEquiv_inl_cases hf ks hnd Q hQ hv r with
    ⟨k, _, hkS, _, hbil⟩ | ⟨r', _, hvec'⟩
  · exact Or.inl ⟨k, hkS, hbil⟩
  · refine Or.inr ⟨r', fun y hy => ?_⟩
    rw [hvec']
    exact bilin_applyReflSeq_full ks hnd hmem Q hv hy

lemma applyReflSeq_sum {n : ℕ} {ι : Type} (ks : List (Fin n))
    (Q : TreeQuiver.FinQuiver n) (s : Finset ι) (g : ι → Fin n → ℤ) :
    applyReflSeq ks Q (fun i => ∑ a ∈ s, g a i) =
      fun i => ∑ a ∈ s, applyReflSeq ks Q (g a) i := by
  induction s using Finset.cons_induction with
  | empty =>
    have h0 : ∀ l : List (Fin n), ∀ R : TreeQuiver.FinQuiver n,
        applyReflSeq l R (fun _ => 0) = fun _ => 0 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons k l ih =>
        intro R
        have hr0 : TreeQuiver.reflVec R k (fun _ => 0) = fun _ => 0 := by
          funext i; dsimp only [TreeQuiver.reflVec]; split_ifs <;> simp
        dsimp only [applyReflSeq]; rw [hr0]; exact ih _
    simpa using h0 ks Q
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    rw [applyReflSeq_add, ih]

lemma exists_coxRelEquiv_iter_inr {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (r₀ : QuiverSys.SubRoot f S) :
    ∃ (e : SysIso.RelEquiv (QuiverSys.SubSys f S Q) (QuiverSys.SubSys f S Q))
      (j : {k : Fin (f + 2) // k ∈ S}),
      e.equiv (.inl r₀) = .inr j := by
  obtain ⟨ks, hnd, hmem, hv⟩ := QuiverSys.exists_full_flipSeq_on hf hQ
  let ce := coxRelEquiv hf ks hnd hmem Q hQ hv
  by_contra hno
  have hall_inl : ∀ m : ℕ, ∃ u : QuiverSys.SubRoot f S,
      (relEquivIter ce m).equiv (.inl r₀) = .inl u := by
    intro m
    rcases h : (relEquivIter ce m).equiv (.inl r₀) with u | j
    · exact ⟨u, rfl⟩
    · exact absurd ⟨relEquivIter ce m, j, h⟩ hno
  let u : ℕ → QuiverSys.SubRoot f S := fun m => Classical.choose (hall_inl m)
  have hu : ∀ m : ℕ, (relEquivIter ce m).equiv (.inl r₀) = .inl (u m) :=
    fun m => Classical.choose_spec (hall_inl m)
  have hu_step : ∀ m : ℕ, ce.equiv (.inl (u m)) = .inl (u (m + 1)) := by
    intro m
    have := hu (m + 1)
    dsimp only [relEquivIter, Equiv.trans_apply] at this
    rw [hu m] at this
    exact this
  have hu_vec : ∀ m : ℕ,
      PosRoots.vecD (u (m + 1)).val = applyReflSeq ks Q (PosRoots.vecD (u m).val) := by
    intro m
    have h1 := hu_step m
    rw [coxRelEquiv_apply_eq_seq] at h1
    rcases seqRelEquiv_inl_cases hf ks hnd Q hQ hv (u m) with
      ⟨k, _, hkS, heq, _⟩ | ⟨r', heq, hvec'⟩
    · rw [h1] at heq; cases heq
    · rw [h1] at heq
      have hr' : u (m + 1) = r' := Sum.inl.inj heq
      rwa [hr']
  obtain ⟨i₁, i₂, hne, heq_u⟩ := Finite.exists_ne_map_eq_of_infinite u
  obtain ⟨a, b, hab, hab_eq⟩ : ∃ a b : ℕ, a < b ∧ u a = u b := by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact ⟨i₁, i₂, hlt, heq_u⟩
    · exact absurd rfl hne
    · exact ⟨i₂, i₁, hgt, heq_u.symm⟩
  let p := b - a
  have hp_pos : 0 < p := by omega
  have hup : u (a + p) = u a := by
    have : a + p = b := by omega
    rw [this, hab_eq]
  let W : Fin (f + 2) → ℤ := fun i => ∑ s ∈ Finset.range p, PosRoots.vecD (u (a + s)).val i
  have hW_supp : ∀ m ∉ S, W m = 0 := fun m hm =>
    Finset.sum_eq_zero (fun s _ => (u (a + s)).property m hm)
  have hW_fix : applyReflSeq ks Q W = W := by
    dsimp only [W]
    rw [applyReflSeq_sum]
    funext i
    have hsh : ∀ s : ℕ,
        applyReflSeq ks Q (PosRoots.vecD (u (a + s)).val) i =
          PosRoots.vecD (u (a + (s + 1))).val i := by
      intro s
      have : a + (s + 1) = (a + s) + 1 := by omega
      rw [this, hu_vec (a + s)]
    simp_rw [hsh]
    obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [hp']
    have h1 := Finset.sum_range_succ (fun s => PosRoots.vecD (u (a + (s + 1))).val i) p'
    have h2 := Finset.sum_range_succ' (fun s => PosRoots.vecD (u (a + s)).val i) p'
    have hu0 : u (a + 0) = u a := congrArg u (Nat.add_zero a)
    have hup' : u (a + (p' + 1)) = u a := hp' ▸ hup
    rw [h1, h2, hu0, hup']
  have hWW2 : TreeQuiver.bilin Q W W = - TreeQuiver.bilin Q W W := by
    have := bilin_applyReflSeq_full ks hnd hmem Q hv (x := W) (y := W) hW_supp
    rwa [hW_fix] at this
  have hWW0 : TreeQuiver.bilin Q W W = 0 := by omega
  have hW0 : W = 0 := QuiverSys.bilin_self_eq_zero hf hQ hW_supp hWW0
  have hua0 : PosRoots.vecD (u a).val = 0 := by
    funext i
    change PosRoots.vecD (u a).val i = 0
    have hi0 : W i = 0 := congrFun hW0 i
    dsimp only [W] at hi0
    have hmem0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp_pos
    have hu0 : u (a + 0) = u a := congrArg u (Nat.add_zero a)
    rw [← Finset.add_sum_erase (Finset.range p) _ hmem0, hu0] at hi0
    have hnn1 := QuiverSys.vecD_nonneg (u a).val i
    have hnn2 : 0 ≤ ∑ x ∈ (Finset.range p).erase 0, PosRoots.vecD (u (a + x)).val i :=
      Finset.sum_nonneg (fun x _ => QuiverSys.vecD_nonneg (u (a + x)).val i)
    omega
  have h2 := QuiverSys.bilin_root_self hf hQ (u a)
  rw [hua0] at h2
  dsimp only [TreeQuiver.bilin] at h2
  simp at h2

lemma exactAdjD_restrict_subset {f : ℕ} {T S : Finset (Fin (f + 2))} (hTS : T ⊆ S)
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q) :
    QuiverSys.exactAdjD f T (QuiverSys.restrictQ T Q) := by
  refine ⟨?_, ?_⟩
  · intro i j h
    dsimp only [QuiverSys.restrictQ] at h
    by_cases hij : i ∈ T ∧ j ∈ T
    · exact hij
    · simp [hij] at h
  · intro i hi j hj
    have h1 : (QuiverSys.restrictQ T Q).arr j i = Q.arr j i := by
      simp [QuiverSys.restrictQ, hj, hi]
    have h2 : (QuiverSys.restrictQ T Q).arr i j = Q.arr i j := by
      simp [QuiverSys.restrictQ, hi, hj]
    rw [h1, h2]
    exact hQ.2 i (hTS hi) j (hTS hj)

noncomputable def linkSys {V : Type} [Fintype V] (G : SysIso.Sys V) (C : Finset V) :
    SysIso.Sys {v : V // v ∈ G.linkSet C} where
  rel a b := G.rel a.val b.val
  mark a := G.mark a.val

private lemma linkSys_peel_step {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    (G : SysIso.Sys V₁) (G' : SysIso.Sys V₂)
    (e₀ : SysIso.RelEquiv G G) (v_inr : V₁)
    (le : SysIso.RelEquiv (G.linkOne v_inr) G')
    (C : Finset V₁) (hk_mem₁ : v_inr ∈ C.map e₀.equiv.toEmbedding)
    (hC₁ : G.clique (C.map e₀.equiv.toEmbedding)) :
    ∃ C₂ : Finset V₂, C₂.card + 1 = C.card ∧ G'.clique C₂ ∧
      Nonempty (SysIso.RelEquiv (linkSys G C) (linkSys G' C₂)) := by
  let C₁ := C.map e₀.equiv.toEmbedding
  have hmem_link1 : ∀ v ∈ C₁.erase v_inr, v ≠ v_inr ∧ G.rel v_inr v :=
    fun v hv => ⟨(Finset.mem_erase.mp hv).1, hC₁ _ hk_mem₁ v (Finset.mem_of_mem_erase hv)⟩
  let emb : {v : V₁ // v ∈ C₁.erase v_inr} ↪ V₂ :=
    ⟨fun x => le.equiv ⟨x.val, hmem_link1 x.val x.property⟩,
     fun x y h => Subtype.ext
       (congrArg (fun z : {v : V₁ // v ≠ v_inr ∧ G.rel v_inr v} => z.val)
         (le.equiv.injective h))⟩
  let C₂ : Finset V₂ := (C₁.erase v_inr).attach.map emb
  have hC₂_card : C₂.card + 1 = C.card := by
    dsimp only [C₂]
    rw [Finset.card_map, Finset.card_attach, Finset.card_erase_add_one hk_mem₁]
    exact Finset.card_map _
  have hC₂_cliq : G'.clique C₂ := by
    intro a ha b hb
    obtain ⟨xa, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨xb, _, rfl⟩ := Finset.mem_map.mp hb
    exact (le.map_rel _ _).mpr (hC₁ xa.val (Finset.mem_of_mem_erase xa.property)
      xb.val (Finset.mem_of_mem_erase xb.property))
  have hto : ∀ x : {v // v ∈ G.linkSet C},
      ∃ h1 : e₀.equiv x.val ≠ v_inr ∧ G.rel v_inr (e₀.equiv x.val),
        le.equiv ⟨e₀.equiv x.val, h1⟩ ∈ G'.linkSet C₂ := by
    intro x
    have hx₁ : e₀.equiv x.val ∈ G.linkSet C₁ := by
      rw [e₀.map_linkSet C]
      exact Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩
    obtain ⟨_, hx_not₁, hx_rel₁⟩ := Finset.mem_filter.mp hx₁
    have h1 : e₀.equiv x.val ≠ v_inr ∧ G.rel v_inr (e₀.equiv x.val) :=
      ⟨fun hc => hx_not₁ (hc ▸ hk_mem₁), hx_rel₁ _ hk_mem₁⟩
    refine ⟨h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro hc
      obtain ⟨y, _, hy_eq⟩ := Finset.mem_map.mp hc
      have heq_v : y.val = e₀.equiv x.val :=
        congrArg Subtype.val (le.equiv.injective hy_eq)
      exact hx_not₁ (heq_v ▸ Finset.mem_of_mem_erase y.property)
    · intro b hb
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hb
      exact (le.map_rel _ _).mpr (hx_rel₁ y.val (Finset.mem_of_mem_erase y.property))
  have hinv : ∀ w : {u // u ∈ G'.linkSet C₂},
      e₀.equiv.symm (le.equiv.symm w.val).val ∈ G.linkSet C := by
    intro w
    obtain ⟨_, hw_not₂, hw_rel₂⟩ := Finset.mem_filter.mp w.property
    let u₁ := le.equiv.symm w.val
    have hu₁_link : u₁.val ∈ G.linkSet C₁ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro hc
        by_cases huk : u₁.val = v_inr
        · exact u₁.property.1 huk
        · have hmem_er : u₁.val ∈ C₁.erase v_inr := Finset.mem_erase.mpr ⟨huk, hc⟩
          apply hw_not₂
          refine Finset.mem_map.mpr ⟨⟨u₁.val, hmem_er⟩, Finset.mem_attach _ _, ?_⟩
          change le.equiv ⟨u₁.val, hmem_link1 u₁.val hmem_er⟩ = w.val
          have : (⟨u₁.val, hmem_link1 u₁.val hmem_er⟩ : {x : V₁ // x ≠ v_inr ∧ G.rel v_inr x}) = u₁ :=
            Subtype.ext rfl
          rw [this, le.equiv.apply_symm_apply]
      · intro b hb
        by_cases hbk : b = v_inr
        · subst hbk; exact u₁.property.2
        · have hmem_er : b ∈ C₁.erase v_inr := Finset.mem_erase.mpr ⟨hbk, hb⟩
          have h2 := hw_rel₂ (emb ⟨b, hmem_er⟩)
            (Finset.mem_map.mpr ⟨⟨b, hmem_er⟩, Finset.mem_attach _ _, rfl⟩)
          dsimp only [emb, Function.Embedding.coeFn_mk] at h2
          have : le.equiv u₁ = w.val := le.equiv.apply_symm_apply w.val
          rw [← this] at h2
          exact (le.map_rel _ _).mp h2
    rw [e₀.map_linkSet C] at hu₁_link
    obtain ⟨z, hz, hzeq⟩ := Finset.mem_map.mp hu₁_link
    have : e₀.equiv.symm u₁.val = z := by
      dsimp only [Equiv.coe_toEmbedding] at hzeq
      rw [← hzeq, e₀.equiv.symm_apply_apply]
    rwa [this]
  refine ⟨C₂, hC₂_card, hC₂_cliq, ⟨{
    equiv :=
      { toFun := fun x => ⟨le.equiv ⟨e₀.equiv x.val, (hto x).1⟩, (hto x).2⟩
        invFun := fun w => ⟨e₀.equiv.symm (le.equiv.symm w.val).val, hinv w⟩
        left_inv := fun x => Subtype.ext (by
          dsimp only
          rw [le.equiv.symm_apply_apply]
          exact e₀.equiv.symm_apply_apply x.val)
        right_inv := fun w => Subtype.ext (by
          dsimp only
          have h1 : (⟨e₀.equiv (e₀.equiv.symm (le.equiv.symm w.val).val),
              (hto ⟨e₀.equiv.symm (le.equiv.symm w.val).val, hinv w⟩).1⟩ :
              {x : V₁ // x ≠ v_inr ∧ G.rel v_inr x}) = le.equiv.symm w.val :=
            Subtype.ext (e₀.equiv.apply_symm_apply _)
          rw [h1, le.equiv.apply_symm_apply]) }
    map_rel := fun x y => by
      change G'.rel (le.equiv _) (le.equiv _) ↔ G.rel x.val y.val
      exact (le.map_rel _ _).trans (e₀.map_rel x.val y.val)
  }⟩⟩

lemma exists_link_subSys {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (C : Finset (QuiverSys.SubVertex f S))
    (hC : (QuiverSys.SubSys f S Q).clique C) :
    ∃ (T : Finset (Fin (f + 2))), T ⊆ S ∧ T.card + C.card = S.card ∧
      Nonempty (SysIso.RelEquiv (linkSys (QuiverSys.SubSys f S Q) C)
        (QuiverSys.SubSys f T (QuiverSys.restrictQ T Q))) := by
  have aux : ∀ (c : ℕ) (S : Finset (Fin (f + 2))) (Q : TreeQuiver.FinQuiver (f + 2)),
      QuiverSys.exactAdjD f S Q →
      ∀ (C : Finset (QuiverSys.SubVertex f S)),
        C.card = c → (QuiverSys.SubSys f S Q).clique C →
        ∃ (T : Finset (Fin (f + 2))), T ⊆ S ∧ T.card + C.card = S.card ∧
          Nonempty (SysIso.RelEquiv (linkSys (QuiverSys.SubSys f S Q) C)
            (QuiverSys.SubSys f T (QuiverSys.restrictQ T Q))) := by
    intro c
    induction c with
    | zero =>
      intro S Q hQ C hCc _
      have hCe : C = ∅ := Finset.card_eq_zero.mp hCc
      subst hCe
      have hlink_all : ∀ v : QuiverSys.SubVertex f S,
          v ∈ (QuiverSys.SubSys f S Q).linkSet ∅ := fun v => by simp [SysIso.Sys.linkSet]
      have hrestr_self : QuiverSys.restrictQ S Q = Q := by
        cases Q with | mk arr ll as =>
        simp only [QuiverSys.restrictQ, TreeQuiver.FinQuiver.mk.injEq]
        funext i j
        by_cases hij : i ∈ S ∧ j ∈ S
        · simp [hij]
        · rw [if_neg hij]
          cases h : arr i j
          · rfl
          · exact absurd (hQ.1 i j h) hij
      refine ⟨S, Finset.Subset.refl S, by simp, ⟨?_⟩⟩
      rw [hrestr_self]
      exact
        { equiv :=
            { toFun := fun x => x.val
              invFun := fun v => ⟨v, hlink_all v⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun _ => rfl }
          map_rel := fun _ _ => Iff.rfl }
    | succ c ih =>
      intro S Q hQ C hCc hC
      obtain ⟨v₀, hv₀⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
      have hex_inr : ∃ (e₀ : SysIso.RelEquiv (QuiverSys.SubSys f S Q) (QuiverSys.SubSys f S Q))
          (j : {k : Fin (f + 2) // k ∈ S}), e₀.equiv v₀ = .inr j := by
        rcases v₀ with r₀ | j₀
        · exact exists_coxRelEquiv_iter_inr hf hQ r₀
        · exact ⟨{ equiv := Equiv.refl _, map_rel := fun _ _ => Iff.rfl }, j₀, rfl⟩
      obtain ⟨e₀, ⟨k, hk⟩, he₀⟩ := hex_inr
      obtain ⟨C₂, hC₂_card, hC₂_cliq, ⟨e_step⟩⟩ :=
        linkSys_peel_step (QuiverSys.SubSys f S Q)
          (QuiverSys.SubSys f (S.erase k) (QuiverSys.restrictQ (S.erase k) Q))
          e₀ (.inr ⟨k, hk⟩) (QuiverSys.linkOneSubSysRelEquiv Q k hk) C
          (Finset.mem_map.mpr ⟨v₀, hv₀, he₀⟩) ((e₀.map_clique C).mpr hC)
      have hQ' : QuiverSys.exactAdjD f (S.erase k) (QuiverSys.restrictQ (S.erase k) Q) :=
        exactAdjD_restrict_subset (Finset.erase_subset k S) hQ
      obtain ⟨T, hTS', hTcard, ⟨e₂⟩⟩ :=
        ih (S.erase k) (QuiverSys.restrictQ (S.erase k) Q) hQ' C₂ (by omega) hC₂_cliq
      have hTS : T ⊆ S := hTS'.trans (Finset.erase_subset k S)
      have hcard_tot : T.card + C.card = S.card := by
        have hS' : (S.erase k).card + 1 = S.card := Finset.card_erase_add_one hk
        omega
      rw [QuiverSys.restrictQ_of_subset hTS' Q] at e₂
      exact ⟨T, hTS, hcard_tot, ⟨{
        equiv := e_step.equiv.trans e₂.equiv
        map_rel := fun a b =>
          (e₂.map_rel (e_step.equiv a) (e_step.equiv b)).trans (e_step.map_rel a b)
      }⟩⟩
  exact aux C.card S Q hQ C rfl hC

lemma clique_card_le {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (C : Finset (QuiverSys.SubVertex f S))
    (hC : (QuiverSys.SubSys f S Q).clique C) :
    C.card ≤ S.card := by
  obtain ⟨T, _, hcard, _⟩ := exists_link_subSys hf hQ C hC
  omega


def subEul {f : ℕ} {S : Finset (Fin (f + 2))} (Q : TreeQuiver.FinQuiver (f + 2))
    (x y : QuiverSys.SubRoot f S) : ℤ :=
  TreeQuiver.bilin Q (PosRoots.vecD x.val) (PosRoots.vecD y.val)

def subH {f : ℕ} {S : Finset (Fin (f + 2))} (Q : TreeQuiver.FinQuiver (f + 2))
    (x y : QuiverSys.SubRoot f S) : Prop :=
  0 < subEul Q x y

abbrev SubClasses (f : ℕ) (S : Finset (Fin (f + 2))) (Q : TreeQuiver.FinQuiver (f + 2)) :=
  {X : Set (QuiverSys.SubRoot f S) // TypeDTilting.Torsion.Closed (subH Q) X}

def torsionSet {f : ℕ} {S : Finset (Fin (f + 2))} (Q : TreeQuiver.FinQuiver (f + 2))
    (F : Finset (QuiverSys.SubVertex f S)) : Set (QuiverSys.SubRoot f S) :=
  {y | (∀ x : QuiverSys.SubRoot f S, .inl x ∈ F → 0 ≤ subEul Q x y) ∧
       (∀ j : {k : Fin (f + 2) // k ∈ S}, .inr j ∈ F → PosRoots.vecD y.val j.val = 0)}

lemma torsionSet_closed {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (F : Finset (QuiverSys.SubVertex f S)) :
    TypeDTilting.Torsion.Closed (subH Q) (torsionSet Q F) := by
  ext u
  constructor
  · intro hu
    by_contra hnot
    dsimp only [torsionSet] at hnot
    by_cases h1 : ∀ x : QuiverSys.SubRoot f S, .inl x ∈ F → 0 ≤ subEul Q x u
    · have h2 : ∃ j : {k : Fin (f + 2) // k ∈ S}, .inr j ∈ F ∧ PosRoots.vecD u.val j.val ≠ 0 := by
        by_contra hall
        exact hnot ⟨h1, fun j hj => by by_contra hne; exact hall ⟨j, hj, hne⟩⟩
      obtain ⟨⟨k, hk⟩, hkj, hne0⟩ := h2
      dsimp only at hne0
      have hpos : 0 < PosRoots.vecD u.val k := by
        have := QuiverSys.vecD_nonneg u.val k; omega
      obtain ⟨q, hq⟩ := exists_inj_on hf hQ k hk
      have hq_right : q ∈ TypeDTilting.Torsion.right (subH Q) (torsionSet Q F) := by
        intro a ha
        dsimp only [subH, subEul]
        rw [hq (PosRoots.vecD a.val) a.property, ha.2 ⟨k, hk⟩ hkj]
        omega
      have huq : subH Q u q := by
        dsimp only [subH, subEul]
        rw [hq (PosRoots.vecD u.val) u.property]
        omega
      exact hu q hq_right huq
    · have h1' : ∃ x : QuiverSys.SubRoot f S, .inl x ∈ F ∧ subEul Q x u < 0 := by
        by_contra hall
        exact h1 (fun x hx => by by_contra hlt; exact hall ⟨x, hx, by omega⟩)
      obtain ⟨x, hxF, hneg⟩ := h1'
      rcases exists_tau_or_proj hf hQ x with ⟨k, _, hproj⟩ | ⟨r', htau⟩
      · have hnn : 0 ≤ subEul Q x u := by
          dsimp only [subEul]
          rw [hproj (PosRoots.vecD u.val) u.property]
          have := QuiverSys.vecD_nonneg u.val k
          omega
        omega
      · have hr_right : r' ∈ TypeDTilting.Torsion.right (subH Q) (torsionSet Q F) := by
          intro a ha
          have hxa : 0 ≤ subEul Q x a := ha.1 x hxF
          dsimp only [subH, subEul] at hxa ⊢
          rw [htau (PosRoots.vecD a.val) a.property]
          omega
        have hur : subH Q u r' := by
          dsimp only [subH, subEul] at hneg ⊢
          rw [htau (PosRoots.vecD u.val) u.property]
          omega
        exact hu r' hr_right hur
  · intro hu b hb
    exact hb u hu

noncomputable def incSet {f : ℕ} {S : Finset (Fin (f + 2))} (Q : TreeQuiver.FinQuiver (f + 2))
    (X : Set (QuiverSys.SubRoot f S)) : Finset (QuiverSys.SubVertex f S) :=
  Finset.univ.filter (fun v =>
    match v with
    | .inl x => x ∈ X ∧ ∀ y ∈ X, 0 ≤ subEul Q x y
    | .inr j => ∀ y ∈ X, PosRoots.vecD y.val j.val = 0)

lemma incSet_clique {f : ℕ} {S : Finset (Fin (f + 2))} (Q : TreeQuiver.FinQuiver (f + 2))
    (X : Set (QuiverSys.SubRoot f S)) :
    (QuiverSys.SubSys f S Q).clique (incSet Q X) := by
  intro a ha b hb
  simp only [incSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  rcases a with xa | ja <;> rcases b with xb | jb
  · exact ⟨ha.2 xb hb.1, hb.2 xa ha.1⟩
  · exact hb xa ha.1
  · exact ha xb hb.1
  · trivial

lemma subset_incSet_torsionSet {f : ℕ} {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)}
    {F : Finset (QuiverSys.SubVertex f S)}
    (hF : (QuiverSys.SubSys f S Q).clique F) :
    F ⊆ incSet Q (torsionSet Q F) := by
  intro v hv
  simp only [incSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases v with x | j
  · refine ⟨⟨fun x' hx' => (hF (.inl x') hx' (.inl x) hv).1,
      fun j' hj' => hF (.inl x) hv (.inr j') hj'⟩, fun y hy => hy.1 x hv⟩
  · exact fun y hy => hy.2 j hv

lemma incSet_torsionSet_eq {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    {F : Finset (QuiverSys.SubVertex f S)}
    (hF : (QuiverSys.SubSys f S Q).cluster S.card F) :
    incSet Q (torsionSet Q F) = F :=
  (Finset.eq_of_subset_of_card_le (subset_incSet_torsionSet hF.2)
    (by rw [hF.1]; exact clique_card_le hf hQ _ (incSet_clique Q _))).symm

lemma torsionSet_injective {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    {F₁ F₂ : Finset (QuiverSys.SubVertex f S)}
    (h₁ : (QuiverSys.SubSys f S Q).cluster S.card F₁)
    (h₂ : (QuiverSys.SubSys f S Q).cluster S.card F₂)
    (heq : torsionSet Q F₁ = torsionSet Q F₂) : F₁ = F₂ := by
  rw [← incSet_torsionSet_eq hf hQ h₁, ← incSet_torsionSet_eq hf hQ h₂, heq]

lemma torsionSet_sandwich {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    {F₁ F F₂ : Finset (QuiverSys.SubVertex f S)}
    (h₁ : (QuiverSys.SubSys f S Q).cluster S.card F₁)
    (h : (QuiverSys.SubSys f S Q).cluster S.card F)
    (h₂ : (QuiverSys.SubSys f S Q).cluster S.card F₂)
    (hsub₁ : torsionSet Q F₁ ⊆ torsionSet Q F)
    (hsub₂ : torsionSet Q F ⊆ torsionSet Q F₂) :
    F₁ ∩ F₂ ⊆ F := by
  intro v hv
  obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp hv
  rw [← incSet_torsionSet_eq hf hQ h₁] at hv₁
  rw [← incSet_torsionSet_eq hf hQ h₂] at hv₂
  rw [← incSet_torsionSet_eq hf hQ h]
  simp only [incSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂ ⊢
  rcases v with x | j
  · exact ⟨hsub₁ hv₁.1, fun y hy => hv₂.2 y (hsub₂ hy)⟩
  · exact fun y hy => hv₂ y (hsub₂ hy)

lemma subH_oppQ_iff {f : ℕ} {S : Finset (Fin (f + 2))}
    (Q : TreeQuiver.FinQuiver (f + 2)) (x y : QuiverSys.SubRoot f S) :
    subH (oppQ Q) x y ↔ subH Q y x := by
  dsimp only [subH, subEul]
  rw [bilin_oppQ]

lemma closed_right_oppQ {f : ℕ} {S : Finset (Fin (f + 2))}
    (Q : TreeQuiver.FinQuiver (f + 2)) {X : Set (QuiverSys.SubRoot f S)}
    (hX : TypeDTilting.Torsion.Closed (subH Q) X) :
    TypeDTilting.Torsion.Closed (subH (oppQ Q)) (TypeDTilting.Torsion.right (subH Q) X) ∧
    TypeDTilting.Torsion.right (subH (oppQ Q)) (TypeDTilting.Torsion.right (subH Q) X) = X := by
  have hr : TypeDTilting.Torsion.right (subH (oppQ Q))
      (TypeDTilting.Torsion.right (subH Q) X) = X := by
    have heq : TypeDTilting.Torsion.right (subH (oppQ Q))
        (TypeDTilting.Torsion.right (subH Q) X) = TypeDTilting.Torsion.close (subH Q) X := by
      ext a
      simp only [TypeDTilting.Torsion.right, TypeDTilting.Torsion.close,
        TypeDTilting.Torsion.left, subH_oppQ_iff]
    exact heq.trans hX
  refine ⟨?_, hr⟩
  dsimp only [TypeDTilting.Torsion.Closed, TypeDTilting.Torsion.close]
  rw [hr]
  ext b
  simp only [TypeDTilting.Torsion.left, TypeDTilting.Torsion.right, subH_oppQ_iff]

noncomputable def subClassesOppEquiv {f : ℕ} {S : Finset (Fin (f + 2))}
    (Q : TreeQuiver.FinQuiver (f + 2)) :
    SubClasses f S Q ≃ SubClasses f S (oppQ Q) where
  toFun X := ⟨TypeDTilting.Torsion.right (subH Q) X.val, (closed_right_oppQ Q X.property).1⟩
  invFun Y := ⟨TypeDTilting.Torsion.right (subH (oppQ Q)) Y.val, by
    have h := (closed_right_oppQ (oppQ Q) Y.property).1
    have hopp : oppQ (oppQ Q) = Q := by cases Q; rfl
    rwa [hopp] at h⟩
  left_inv X := Subtype.ext (closed_right_oppQ Q X.property).2
  right_inv Y := Subtype.ext (by
    have h1 := (closed_right_oppQ (oppQ Q) Y.property).2
    have hopp : oppQ (oppQ Q) = Q := by cases Q; rfl
    dsimp only
    rwa [hopp] at h1)

lemma reflSubRoot_invol {f : ℕ} {S : Finset (Fin (f + 2))}
    (k : Fin (f + 2)) (hk : k ∈ S) {r : QuiverSys.SubRoot f S}
    (hr : r ≠ QuiverSys.simpleSubRoot k hk) :
    QuiverSys.reflSubRoot k hk (QuiverSys.reflSubRoot k hk r) = r := by
  have hr' : r.val ≠ PosRoots.simpleD f k := fun hc => hr (Subtype.ext hc)
  exact Subtype.ext (PosRoots.reflRootD_invol k r.val hr')

lemma reflSubRoot_ne_simple {f : ℕ} {S : Finset (Fin (f + 2))}
    (k : Fin (f + 2)) (hk : k ∈ S) {r : QuiverSys.SubRoot f S}
    (hr : r ≠ QuiverSys.simpleSubRoot k hk) :
    QuiverSys.reflSubRoot k hk r ≠ QuiverSys.simpleSubRoot k hk := by
  intro hc
  have h1 := congrArg (PosRoots.reflRootD k) (congrArg Subtype.val hc)
  have hr' : r.val ≠ PosRoots.simpleD f k := fun e => hr (Subtype.ext e)
  dsimp only [QuiverSys.reflSubRoot, QuiverSys.simpleSubRoot] at h1
  rw [PosRoots.reflRootD_invol k r.val hr', PosRoots.reflRootD_simpleD_self] at h1
  exact hr' h1

def phiSink {f : ℕ} {S : Finset (Fin (f + 2))} (k : Fin (f + 2)) (hk : k ∈ S)
    (X : Set (QuiverSys.SubRoot f S)) : Set (QuiverSys.SubRoot f S) :=
  insert (QuiverSys.simpleSubRoot k hk) (QuiverSys.reflSubRoot k hk '' X)

def psiSink {f : ℕ} {S : Finset (Fin (f + 2))} (k : Fin (f + 2)) (hk : k ∈ S)
    (X' : Set (QuiverSys.SubRoot f S)) : Set (QuiverSys.SubRoot f S) :=
  QuiverSys.reflSubRoot k hk '' (X' \ {QuiverSys.simpleSubRoot k hk})

lemma psiSink_phiSink {f : ℕ} {S : Finset (Fin (f + 2))} (k : Fin (f + 2)) (hk : k ∈ S)
    {X : Set (QuiverSys.SubRoot f S)} (hnot : QuiverSys.simpleSubRoot k hk ∉ X) :
    psiSink k hk (phiSink k hk X) = X := by
  ext r
  simp only [psiSink, phiSink, Set.mem_image, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, ⟨rfl | ⟨x, hx, rfl⟩, hyne⟩, rfl⟩
    · exact absurd rfl hyne
    · have hne : x ≠ QuiverSys.simpleSubRoot k hk := fun e => hnot (e ▸ hx)
      rw [reflSubRoot_invol k hk hne]; exact hx
  · intro hr
    have hne : r ≠ QuiverSys.simpleSubRoot k hk := fun e => hnot (e ▸ hr)
    exact ⟨QuiverSys.reflSubRoot k hk r,
      ⟨Or.inr ⟨r, hr, rfl⟩, reflSubRoot_ne_simple k hk hne⟩,
      reflSubRoot_invol k hk hne⟩

lemma phiSink_psiSink {f : ℕ} {S : Finset (Fin (f + 2))} (k : Fin (f + 2)) (hk : k ∈ S)
    {X' : Set (QuiverSys.SubRoot f S)} (hmem : QuiverSys.simpleSubRoot k hk ∈ X') :
    phiSink k hk (psiSink k hk X') = X' := by
  ext r
  simp only [phiSink, psiSink, Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨_, ⟨x, ⟨hx, hxne⟩, rfl⟩, rfl⟩)
    · exact hmem
    · rw [reflSubRoot_invol k hk hxne]; exact hx
  · intro hr
    by_cases hre : r = QuiverSys.simpleSubRoot k hk
    · exact Or.inl hre
    · exact Or.inr ⟨QuiverSys.reflSubRoot k hk r,
        ⟨r, ⟨hr, hre⟩, rfl⟩, reflSubRoot_invol k hk hre⟩

lemma subEul_refl_refl {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k)
    {x y : QuiverSys.SubRoot f S}
    (hx : x ≠ QuiverSys.simpleSubRoot k hk) (hy : y ≠ QuiverSys.simpleSubRoot k hk) :
    subEul (TreeQuiver.flipAt k Q) (QuiverSys.reflSubRoot k hk x) (QuiverSys.reflSubRoot k hk y) =
      subEul Q x y := by
  have hx' : x.val ≠ PosRoots.simpleD f k := fun e => hx (Subtype.ext e)
  have hy' : y.val ≠ PosRoots.simpleD f k := fun e => hy (Subtype.ext e)
  dsimp only [subEul, QuiverSys.reflSubRoot]
  rw [QuiverSys.vecD_reflRootD_of_exactAdjD hf hQ k hk x hx',
      QuiverSys.vecD_reflRootD_of_exactAdjD hf hQ k hk y hy',
      TreeQuiver.bilin_flipAt_sink Q k hks]

lemma subEul_sink_simple_left {f : ℕ} {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (k : Fin (f + 2)) (hk : k ∈ S)
    (hks : TreeQuiver.isSink Q k) (y : QuiverSys.SubRoot f S) :
    subEul Q (QuiverSys.simpleSubRoot k hk) y = 2 * PosRoots.vecD y.val k := by
  dsimp only [subEul, QuiverSys.simpleSubRoot]
  rw [QuiverSys.vecD_eq_stdBasis_simpleD, TreeQuiver.bilin_sink_left Q k hks]

lemma subEul_sink_simple_right {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k)
    {x : QuiverSys.SubRoot f S} (hx : x ≠ QuiverSys.simpleSubRoot k hk) :
    subEul Q x (QuiverSys.simpleSubRoot k hk) =
      -2 * PosRoots.vecD (QuiverSys.reflSubRoot k hk x).val k := by
  have hx' : x.val ≠ PosRoots.simpleD f k := fun e => hx (Subtype.ext e)
  dsimp only [subEul, QuiverSys.simpleSubRoot, QuiverSys.reflSubRoot]
  rw [QuiverSys.vecD_eq_stdBasis_simpleD,
      QuiverSys.vecD_reflRootD_of_exactAdjD hf hQ k hk x hx',
      TreeQuiver.bilin_sink_right Q k hks]
  dsimp only [TreeQuiver.reflVec]
  rw [if_pos rfl]
  have hsum : (∑ j : Fin (f + 2),
        if Q.arr j k = true ∨ Q.arr k j = true then PosRoots.vecD x.val j else 0) =
      ∑ j : Fin (f + 2), if Q.arr j k = true then PosRoots.vecD x.val j else 0 := by
    apply Finset.sum_congr rfl; intro j _; simp [hks j]
  rw [hsum]; ring

lemma subEul_flipAt_simple_left {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k)
    {y : QuiverSys.SubRoot f S} (hy : y ≠ QuiverSys.simpleSubRoot k hk) :
    subEul (TreeQuiver.flipAt k Q) (QuiverSys.simpleSubRoot k hk)
      (QuiverSys.reflSubRoot k hk y) = -2 * PosRoots.vecD y.val k := by
  have hsrc : TreeQuiver.isSource (TreeQuiver.flipAt k Q) k :=
    TreeQuiver.isSource_flipAt_of_isSink Q k hks
  have hy' : y.val ≠ PosRoots.simpleD f k := fun e => hy (Subtype.ext e)
  dsimp only [subEul, QuiverSys.simpleSubRoot, QuiverSys.reflSubRoot]
  rw [QuiverSys.vecD_eq_stdBasis_simpleD,
      QuiverSys.vecD_reflRootD_of_exactAdjD hf hQ k hk y hy']
  have hneg : TreeQuiver.stdBasis k =
      TreeQuiver.reflVec Q k (fun i => - TreeQuiver.stdBasis k i) := by
    funext i; dsimp only [TreeQuiver.reflVec, TreeQuiver.stdBasis]
    by_cases hik : i = k
    · subst hik
      have h0 : ∑ j : Fin (f + 2),
          (if Q.arr j i = true ∨ Q.arr i j = true then -(if j = i then (1 : ℤ) else 0) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        by_cases hji : j = i <;> [subst hji; skip] <;> simp [Q.loopless, *]
      simp [h0]
    · simp [hik]
  rw [hneg, TreeQuiver.bilin_flipAt_sink Q k hks]
  have hlin : TreeQuiver.bilin Q (fun i => - TreeQuiver.stdBasis k i) (PosRoots.vecD y.val) =
      - TreeQuiver.bilin Q (TreeQuiver.stdBasis k) (PosRoots.vecD y.val) := by
    simp only [TreeQuiver.bilin, neg_mul, Finset.sum_neg_distrib]
  rw [hlin, TreeQuiver.bilin_sink_left Q k hks]; ring

lemma subEul_flipAt_simple_right {f : ℕ} {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (k : Fin (f + 2)) (hk : k ∈ S)
    (hks : TreeQuiver.isSink Q k) (x' : QuiverSys.SubRoot f S) :
    subEul (TreeQuiver.flipAt k Q) x' (QuiverSys.simpleSubRoot k hk) =
      2 * PosRoots.vecD x'.val k := by
  have hsrc : TreeQuiver.isSource (TreeQuiver.flipAt k Q) k :=
    TreeQuiver.isSource_flipAt_of_isSink Q k hks
  dsimp only [subEul, QuiverSys.simpleSubRoot]
  rw [QuiverSys.vecD_eq_stdBasis_simpleD, TreeQuiver.bilin_stdBasis_right]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have h0 : ∑ i ∈ Finset.univ.erase k,
      PosRoots.vecD x'.val i * TreeQuiver.eulMat (TreeQuiver.flipAt k Q) i k = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    dsimp only [TreeQuiver.eulMat]
    rw [if_neg (Finset.ne_of_mem_erase hi), hsrc i]; simp
  rw [h0, add_zero]; dsimp only [TreeQuiver.eulMat]; rw [if_pos rfl]; ring

lemma phiSink_closed {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k)
    {X : Set (QuiverSys.SubRoot f S)}
    (hX : TypeDTilting.Torsion.Closed (subH Q) X)
    (hnot : QuiverSys.simpleSubRoot k hk ∉ X) :
    TypeDTilting.Torsion.Closed (subH (TreeQuiver.flipAt k Q)) (phiSink k hk X) := by
  let sk := QuiverSys.simpleSubRoot k hk
  let Q' := TreeQuiver.flipAt k Q
  ext u'
  constructor
  · intro hu'
    by_contra hnu'
    have hne_u' : u' ≠ sk := fun e => hnu' (Or.inl e)
    let u := QuiverSys.reflSubRoot k hk u'
    have hne_u : u ≠ sk := reflSubRoot_ne_simple k hk hne_u'
    have hnu : u ∉ X := by
      intro huX
      apply hnu'
      right
      refine ⟨u, huX, ?_⟩
      exact reflSubRoot_invol k hk hne_u'
    have hnot_close : u ∉ TypeDTilting.Torsion.close (subH Q) X := by rwa [hX]
    have hex_b : ∃ b ∈ TypeDTilting.Torsion.right (subH Q) X, subH Q u b := by
      by_contra hall
      exact hnot_close (fun b hb hub => hall ⟨b, hb, hub⟩)
    obtain ⟨b, hb_right, hub⟩ := hex_b
    have hne_b : b ≠ sk := by
      intro hbk
      subst hbk
      dsimp only [subH] at hub
      rw [subEul_sink_simple_right hf hQ k hk hks hne_u] at hub
      have : QuiverSys.reflSubRoot k hk u = u' := reflSubRoot_invol k hk hne_u'
      rw [this] at hub
      have := QuiverSys.vecD_nonneg u'.val k
      omega
    let b' := QuiverSys.reflSubRoot k hk b
    have hb'_right : b' ∈ TypeDTilting.Torsion.right (subH Q') (phiSink k hk X) := by
      intro x' hx'
      rcases hx' with rfl | ⟨x, hxX, rfl⟩
      · dsimp only [subH]
        rw [subEul_flipAt_simple_left hf hQ k hk hks hne_b]
        have := QuiverSys.vecD_nonneg b.val k
        omega
      · have hne_x : x ≠ sk := fun e => hnot (by dsimp only [sk] at e; rw [← e]; exact hxX)
        dsimp only [subH]
        rw [subEul_refl_refl hf hQ k hk hks hne_x hne_b]
        exact hb_right x hxX
    have hu'b' : subH Q' u' b' := by
      have hu'_eq : u' = QuiverSys.reflSubRoot k hk u := (reflSubRoot_invol k hk hne_u').symm
      rw [hu'_eq]
      dsimp only [subH] at hub ⊢
      rwa [subEul_refl_refl hf hQ k hk hks hne_u hne_b]
    exact hu' b' hb'_right hu'b'
  · intro hu' b' hb'
    exact hb' u' hu'

lemma psiSink_closed {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k)
    {X' : Set (QuiverSys.SubRoot f S)}
    (hX' : TypeDTilting.Torsion.Closed (subH (TreeQuiver.flipAt k Q)) X')
    (hmem : QuiverSys.simpleSubRoot k hk ∈ X') :
    TypeDTilting.Torsion.Closed (subH Q) (psiSink k hk X') := by
  let sk := QuiverSys.simpleSubRoot k hk
  let Q' := TreeQuiver.flipAt k Q
  ext u
  constructor
  · intro hu
    by_contra hnu
    by_cases hue : u = sk
    · subst hue
      have hsk_right : sk ∈ TypeDTilting.Torsion.right (subH Q) (psiSink k hk X') := by
        rintro _ ⟨x', ⟨_, hx'ne⟩, rfl⟩
        have hne_rx : QuiverSys.reflSubRoot k hk x' ≠ sk := reflSubRoot_ne_simple k hk hx'ne
        dsimp only [subH]
        rw [subEul_sink_simple_right hf hQ k hk hks hne_rx, reflSubRoot_invol k hk hx'ne]
        have := QuiverSys.vecD_nonneg x'.val k
        omega
      have hsk_pos : subH Q sk sk := by
        dsimp only [subH]
        rw [subEul_sink_simple_left k hk hks sk]
        dsimp only [sk, QuiverSys.simpleSubRoot]
        rw [PosRoots.vecD_simpleD, if_pos rfl]; omega
      exact hu sk hsk_right hsk_pos
    · let u' := QuiverSys.reflSubRoot k hk u
      have hne_u' : u' ≠ sk := reflSubRoot_ne_simple k hk hue
      have hnu' : u' ∉ X' := by
        intro hu'X'
        apply hnu
        refine ⟨u', ⟨hu'X', hne_u'⟩, reflSubRoot_invol k hk hue⟩
      have hnot_close : u' ∉ TypeDTilting.Torsion.close (subH Q') X' := by rwa [hX']
      have hex_b' : ∃ b' ∈ TypeDTilting.Torsion.right (subH Q') X', subH Q' u' b' := by
        by_contra hall
        exact hnot_close (fun b' hb' hu'b' => hall ⟨b', hb', hu'b'⟩)
      obtain ⟨b', hb'_right, hu'b'⟩ := hex_b'
      have hne_b' : b' ≠ sk := by
        intro hbk
        subst hbk
        have hself : ¬ subH Q' sk sk := hb'_right sk hmem
        apply hself
        dsimp only [subH]
        rw [subEul_flipAt_simple_right k hk hks sk]
        dsimp only [sk, QuiverSys.simpleSubRoot]
        rw [PosRoots.vecD_simpleD, if_pos rfl]; omega
      let b := QuiverSys.reflSubRoot k hk b'
      have hne_b : b ≠ sk := reflSubRoot_ne_simple k hk hne_b'
      have hb_right : b ∈ TypeDTilting.Torsion.right (subH Q) (psiSink k hk X') := by
        rintro _ ⟨x', ⟨hx'X', hx'ne⟩, rfl⟩
        have hne_x : QuiverSys.reflSubRoot k hk x' ≠ sk := reflSubRoot_ne_simple k hk hx'ne
        dsimp only [subH]
        rw [← subEul_refl_refl hf hQ k hk hks hne_x hne_b,
            reflSubRoot_invol k hk hx'ne, reflSubRoot_invol k hk hne_b']
        exact hb'_right x' hx'X'
      have hub : subH Q u b := by
        dsimp only [subH] at hu'b' ⊢
        rw [← subEul_refl_refl hf hQ k hk hks hue hne_b, reflSubRoot_invol k hk hne_b']
        exact hu'b'
      exact hu b hb_right hub
  · intro hu b hb
    exact hb u hu

lemma torsionSet_flipAt_sink {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k)
    {F : Finset (QuiverSys.SubVertex f S)}
    (hnot : (.inl (QuiverSys.simpleSubRoot k hk) : QuiverSys.SubVertex f S) ∉ F) :
    torsionSet (TreeQuiver.flipAt k Q) (F.map (QuiverSys.sinkEquiv k hk).toEmbedding) =
      phiSink k hk (torsionSet Q F) := by
  let sk := QuiverSys.simpleSubRoot k hk
  let Q' := TreeQuiver.flipAt k Q
  let se := QuiverSys.sinkEquiv k hk
  let F' := F.map se.toEmbedding
  have hinr_not : (.inr ⟨k, hk⟩ : QuiverSys.SubVertex f S) ∉ F' := by
    intro hc
    obtain ⟨v, hv, hveq⟩ := Finset.mem_map.mp hc
    have hinv : se (.inr ⟨k, hk⟩) = .inl sk := by
      change QuiverSys.sinkMap k hk (.inr ⟨k, hk⟩) = .inl sk
      simp [QuiverSys.sinkMap, sk]
    have hv_eq : v = .inl sk := by
      have h1 : (QuiverSys.sinkEquiv k hk).symm ((QuiverSys.sinkEquiv k hk) v) =
          (QuiverSys.sinkEquiv k hk).symm (.inr ⟨k, hk⟩) :=
        congrArg (QuiverSys.sinkEquiv k hk).symm hveq
      rw [Equiv.symm_apply_apply] at h1
      exact h1.trans hinv
    exact hnot (hv_eq ▸ hv)
  ext y'
  by_cases hy' : y' = sk
  · subst hy'
    have hR : sk ∈ phiSink k hk (torsionSet Q F) := Or.inl rfl
    simp only [hR, iff_true]
    refine ⟨fun x' hx' => ?_, fun j' hj' => ?_⟩
    · by_cases hx'k : x' = sk
      · subst hx'k
        dsimp only [subEul]
        rw [QuiverSys.bilin_root_self hf (QuiverSys.exactAdjD_flipAt k hQ) sk]; omega
      · rw [subEul_flipAt_simple_right k hk hks x']
        have := QuiverSys.vecD_nonneg x'.val k; omega
    · have hjk : j'.val ≠ k := fun e => hinr_not ((show j' = ⟨k, hk⟩ from Subtype.ext e) ▸ hj')
      dsimp only [sk, QuiverSys.simpleSubRoot]
      rw [PosRoots.vecD_simpleD, if_neg hjk]
  · let y := QuiverSys.reflSubRoot k hk y'
    have hne_y : y ≠ sk := reflSubRoot_ne_simple k hk hy'
    have hy'_eq : y' = QuiverSys.reflSubRoot k hk y := (reflSubRoot_invol k hk hy').symm
    have hphi_iff : y' ∈ phiSink k hk (torsionSet Q F) ↔ y ∈ torsionSet Q F := by
      dsimp only [phiSink]
      simp only [Set.mem_insert_iff, Set.mem_image]
      refine ⟨?_, fun hyF => Or.inr ⟨y, hyF, hy'_eq.symm⟩⟩
      rintro (h1 | ⟨z, hz, hzeq⟩)
      · exact absurd h1 hy'
      · have hnez : z ≠ sk := fun e => hy' (by
          rw [← hzeq, e]
          exact Subtype.ext (@PosRoots.reflRootD_simpleD_self f k))
        have : z = y := by rw [← reflSubRoot_invol k hk hnez, hzeq]
        rwa [← this]
    rw [hphi_iff]
    constructor
    · intro hy'F'
      refine ⟨fun x hxF => ?_, fun j hjF => ?_⟩
      · have hne_x : x ≠ sk := fun e => hnot (by dsimp only [sk] at e; rw [← e]; exact hxF)
        have hse_x : se (.inl x) = .inl (QuiverSys.reflSubRoot k hk x) := by
          change QuiverSys.sinkMap k hk (.inl x) = _
          have hxv : x.val ≠ PosRoots.simpleD f k := fun e => hne_x (Subtype.ext e)
          simp [QuiverSys.sinkMap, hxv]
        have hx'F' : .inl (QuiverSys.reflSubRoot k hk x) ∈ F' :=
          Finset.mem_map.mpr ⟨.inl x, hxF, hse_x⟩
        have h1 := hy'F'.1 _ hx'F'
        rw [hy'_eq, subEul_refl_refl hf hQ k hk hks hne_x hne_y] at h1
        exact h1
      · by_cases hjk : j.val = k
        · have hj_eq : j = ⟨k, hk⟩ := Subtype.ext hjk
          have hse_k : se (.inr j) = .inl sk := by
            rw [hj_eq]; change QuiverSys.sinkMap k hk (.inr ⟨k, hk⟩) = .inl sk
            simp [QuiverSys.sinkMap, sk]
          have hsk_F' : .inl sk ∈ F' := Finset.mem_map.mpr ⟨.inr j, hjF, hse_k⟩
          have h1 := hy'F'.1 sk hsk_F'
          rw [hy'_eq, subEul_flipAt_simple_left hf hQ k hk hks hne_y] at h1
          have := QuiverSys.vecD_nonneg y.val k
          rw [hjk]; omega
        · have hse_j : se (.inr j) = .inr j := by
            change QuiverSys.sinkMap k hk (.inr j) = .inr j
            simp [QuiverSys.sinkMap, hjk]
          have hj_F' : .inr j ∈ F' := Finset.mem_map.mpr ⟨.inr j, hjF, hse_j⟩
          have h1 := hy'F'.2 j hj_F'
          have hy_v : y.val ≠ PosRoots.simpleD f k := fun e => hne_y (Subtype.ext e)
          have hvec := congrFun (QuiverSys.vecD_reflRootD_of_exactAdjD hf hQ k hk y hy_v) j.val
          rw [hy'_eq] at h1
          dsimp only [QuiverSys.reflSubRoot] at h1
          rw [hvec] at h1
          dsimp only [TreeQuiver.reflVec] at h1
          rwa [if_neg hjk] at h1
    · intro hyF
      refine ⟨fun x' hx'F' => ?_, fun j' hj'F' => ?_⟩
      · obtain ⟨v, hvF, hveq⟩ := Finset.mem_map.mp hx'F'
        dsimp only [Equiv.coe_toEmbedding] at hveq
        rcases v with x | j
        · have hne_x : x ≠ sk := fun e => hnot (by dsimp only [sk] at e; rw [← e]; exact hvF)
          have hxv : x.val ≠ PosRoots.simpleD f k := fun e => hne_x (Subtype.ext e)
          change QuiverSys.sinkMap k hk (.inl x) = .inl x' at hveq
          dsimp only [QuiverSys.sinkMap] at hveq
          rw [if_neg hxv] at hveq
          have hx'_eq : x' = QuiverSys.reflSubRoot k hk x := (Sum.inl.inj hveq).symm
          rw [hx'_eq, hy'_eq, subEul_refl_refl hf hQ k hk hks hne_x hne_y]
          exact hyF.1 x hvF
        · change QuiverSys.sinkMap k hk (.inr j) = .inl x' at hveq
          dsimp only [QuiverSys.sinkMap] at hveq
          by_cases hjk : j.val = k
          · rw [if_pos hjk] at hveq
            have hx'_eq : x' = sk := (Sum.inl.inj hveq).symm
            rw [hx'_eq, hy'_eq, subEul_flipAt_simple_left hf hQ k hk hks hne_y]
            have h0 := hyF.2 j hvF
            rw [hjk] at h0; rw [h0]; omega
          · rw [if_neg hjk] at hveq; cases hveq
      · have hjk : j'.val ≠ k := fun e => hinr_not ((show j' = ⟨k, hk⟩ from Subtype.ext e) ▸ hj'F')
        obtain ⟨v, hvF, hveq⟩ := Finset.mem_map.mp hj'F'
        have hv_eq : v = .inr j' := by
          have h1 : (QuiverSys.sinkEquiv k hk).symm ((QuiverSys.sinkEquiv k hk) v) =
              (QuiverSys.sinkEquiv k hk).symm (.inr j') :=
            congrArg (QuiverSys.sinkEquiv k hk).symm hveq
          rw [Equiv.symm_apply_apply] at h1
          refine h1.trans ?_
          change QuiverSys.sinkMap k hk (.inr j') = .inr j'
          simp [QuiverSys.sinkMap, hjk]
        have hj'F : .inr j' ∈ F := hv_eq ▸ hvF
        have hy_v : y.val ≠ PosRoots.simpleD f k := fun e => hne_y (Subtype.ext e)
        have hvec := congrFun (QuiverSys.vecD_reflRootD_of_exactAdjD hf hQ k hk y hy_v) j'.val
        rw [hy'_eq]
        dsimp only [QuiverSys.reflSubRoot]
        rw [hvec]
        dsimp only [TreeQuiver.reflVec]
        rw [if_neg hjk]
        exact hyF.2 j' hj'F

lemma exists_o_of_exactAdjD {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q) :
    ∃ o : ℕ → Bool, Q = QuiverSys.restrictQ S (QuiverSys.typeDQ f o) := by
  let o : ℕ → Bool := fun m =>
    if h1 : 0 < m ∧ m < f then Q.arr ⟨m, by omega⟩ ⟨m - 1, by omega⟩
    else if m = f then Q.arr ⟨f + 1, by omega⟩ ⟨f - 1, by omega⟩
    else if m = f + 1 then Q.arr ⟨f, by omega⟩ ⟨f - 1, by omega⟩
    else false
  refine ⟨o, ?_⟩
  cases Q with | mk arr ll as =>
  simp only [QuiverSys.restrictQ, QuiverSys.typeDQ, TreeQuiver.FinQuiver.mk.injEq]
  funext i j
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  by_cases hij : i ∈ S ∧ j ∈ S
  · rw [if_pos hij]
    have hadj : (arr j i = true ∨ arr i j = true) ↔
        (if i.val < f then
          j.val + 1 = i.val ∨
          (i.val + 1 < f ∧ j.val = i.val + 1) ∨
          (i.val + 1 = f ∧ (j.val = f ∨ j.val = f + 1))
        else
          j.val + 1 = f) := hQ.2 i hij.1 j hij.2
    have hflip : ∀ (a b : Fin (f + 2)),
        (arr a b = true ∨ arr b a = true) → (!arr a b) = arr b a := by
      intro a b hor
      cases h1 : arr a b
      · rcases hor with h | h
        · rw [h1] at h; cases h
        · simp [h]
      · simp [as a b h1]
    dsimp only [PosRoots.typeDQArr]
    by_cases c1 : j.val + 1 = i.val ∧ i.val < f
    · rw [if_pos c1]
      dsimp only [o]
      rw [dif_pos (show 0 < i.val ∧ i.val < f by omega)]
      have hi_eq : (⟨i.val, by omega⟩ : Fin (f + 2)) = i := rfl
      have hj_eq : (⟨i.val - 1, by omega⟩ : Fin (f + 2)) = j := Fin.ext (by dsimp only; omega)
      rw [hi_eq, hj_eq]
    · rw [if_neg c1]
      by_cases c2 : i.val + 1 = j.val ∧ j.val < f
      · rw [if_pos c2]
        dsimp only [o]
        rw [dif_pos (show 0 < j.val ∧ j.val < f by omega)]
        have hj_eq : (⟨j.val, by omega⟩ : Fin (f + 2)) = j := rfl
        have hi_eq : (⟨j.val - 1, by omega⟩ : Fin (f + 2)) = i := Fin.ext (by dsimp only; omega)
        rw [hj_eq, hi_eq]
        have hor : arr j i = true ∨ arr i j = true := by
          rw [hadj, if_pos (by omega : i.val < f)]
          exact Or.inr (Or.inl ⟨by omega, c2.1.symm⟩)
        exact (hflip j i hor).symm
      · rw [if_neg c2]
        by_cases c3 : i.val = f ∧ j.val + 1 = f
        · rw [if_pos c3]
          dsimp only [o]
          rw [dif_neg (by omega), if_neg (by omega), if_pos rfl]
          have hi_eq : (⟨f, by omega⟩ : Fin (f + 2)) = i := Fin.ext c3.1.symm
          have hj_eq : (⟨f - 1, by omega⟩ : Fin (f + 2)) = j := Fin.ext (by dsimp only; omega)
          rw [hi_eq, hj_eq]
        · rw [if_neg c3]
          by_cases c4 : i.val + 1 = f ∧ j.val = f
          · rw [if_pos c4]
            dsimp only [o]
            rw [dif_neg (by omega), if_neg (by omega), if_pos rfl]
            have hj_eq : (⟨f, by omega⟩ : Fin (f + 2)) = j := Fin.ext c4.2.symm
            have hi_eq : (⟨f - 1, by omega⟩ : Fin (f + 2)) = i := Fin.ext (by dsimp only; omega)
            rw [hj_eq, hi_eq]
            have hor : arr j i = true ∨ arr i j = true := by
              rw [hadj, if_pos (by omega : i.val < f)]
              exact Or.inr (Or.inr ⟨c4.1, Or.inl c4.2⟩)
            exact (hflip j i hor).symm
          · rw [if_neg c4]
            by_cases c5 : i.val = f + 1 ∧ j.val + 1 = f
            · rw [if_pos c5]
              dsimp only [o]
              rw [dif_neg (by omega), if_pos rfl]
              have hi_eq : (⟨f + 1, by omega⟩ : Fin (f + 2)) = i := Fin.ext c5.1.symm
              have hj_eq : (⟨f - 1, by omega⟩ : Fin (f + 2)) = j := Fin.ext (by dsimp only; omega)
              rw [hi_eq, hj_eq]
            · rw [if_neg c5]
              by_cases c6 : i.val + 1 = f ∧ j.val = f + 1
              · rw [if_pos c6]
                dsimp only [o]
                rw [dif_neg (by omega), if_pos rfl]
                have hj_eq : (⟨f + 1, by omega⟩ : Fin (f + 2)) = j := Fin.ext c6.2.symm
                have hi_eq : (⟨f - 1, by omega⟩ : Fin (f + 2)) = i := Fin.ext (by dsimp only; omega)
                rw [hj_eq, hi_eq]
                have hor : arr j i = true ∨ arr i j = true := by
                  rw [hadj, if_pos (by omega : i.val < f)]
                  exact Or.inr (Or.inr ⟨c6.1, Or.inr c6.2⟩)
                exact (hflip j i hor).symm
              · rw [if_neg c6]
                cases h : arr i j
                · rfl
                · exfalso
                  have hr := hadj.mp (Or.inr h)
                  split_ifs at hr <;> omega
  · rw [if_neg hij]
    cases h : arr i j
    · rfl
    · exact absurd (hQ.1 i j h) hij

lemma bilin_typeDQ_vecD {f : ℕ} (hf : 0 < f) (o : ℕ → Bool)
    (x y : PosRoots.RootD' f) :
    TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD x) (PosRoots.vecD y) =
      TypeDBridge.D' f o x.a y.a +
      (if y.negB then -1 else 1) * TypeDBridge.D' f o x.a y.b +
      (if x.negB then -1 else 1) * TypeDBridge.D' f o x.b y.a +
      (if x.negB then -1 else 1) * (if y.negB then -1 else 1) * TypeDBridge.D' f o x.b y.b := by
  rw [← QuiverSys.formVec_toOrtho f o, QuiverSys.toOrtho_vecD hf, QuiverSys.toOrtho_vecD hf]
  exact TypeDBridge.D'_pair_sum f o x.a x.b y.a y.b _ _

lemma bilin_even {n : ℕ} (Q : TreeQuiver.FinQuiver n) (u v : Fin n → ℤ) :
    ∃ m : ℤ, TreeQuiver.bilin Q u v = 2 * m := by
  refine ⟨∑ i : Fin n, ∑ j : Fin n,
    u i * v j * (if i = j then 1 else if Q.arr i j then -1 else 0), ?_⟩
  dsimp only [TreeQuiver.bilin, TreeQuiver.eulMat]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  split_ifs <;> ring

private lemma sign_iso_pair {f : ℕ} (hf : 0 < f) (o : ℕ → Bool)
    (p iso : Fin (f + 2)) (hlt : p < iso)
    (hiso : iso.val = TypeDBridge.isolated' f (f + 1) o)
    (y : PosRoots.RootD' f) :
    let r₁ : PosRoots.RootD' f := ⟨p, iso, hlt, false⟩
    let r₂ : PosRoots.RootD' f := ⟨p, iso, hlt, true⟩
    TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₁) (PosRoots.vecD y) +
      TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₂) (PosRoots.vecD y) ≤ 0 →
    TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₁) (PosRoots.vecD y) ≤ 0 ∧
    TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₂) (PosRoots.vecD y) ≤ 0 := by
  intro r₁ r₂ hsum
  obtain ⟨m₁, hm₁⟩ := bilin_even (QuiverSys.typeDQ f o) (PosRoots.vecD r₁) (PosRoots.vecD y)
  have he1 := bilin_typeDQ_vecD hf o r₁ y
  have he2 := bilin_typeDQ_vecD hf o r₂ y
  dsimp only [r₁, r₂] at he1 he2
  let sy : ℤ := if y.negB then -1 else 1
  have hsy : sy = 1 ∨ sy = -1 := by dsimp only [sy]; cases y.negB <;> simp
  let hb : ℤ := TypeDBridge.D' f o p y.a + sy * TypeDBridge.D' f o p y.b
  let hi : ℤ := TypeDBridge.D' f o iso y.a + sy * TypeDBridge.D' f o iso y.b
  have hr1 : TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₁) (PosRoots.vecD y) =
      hb + hi := by
    rw [he1]; dsimp only [hb, hi, sy]
    simp only [Bool.false_eq_true, ite_false]; ring
  have hr2 : TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₂) (PosRoots.vecD y) =
      hb - hi := by
    rw [he2]; dsimp only [hb, hi, sy]
    simp only [ite_true]; ring
  have hdiso : ∀ z : Fin (f + 2), TypeDBridge.D' f o iso z = if iso.val = z.val then 1 else 0 := by
    intro z; dsimp only [TypeDBridge.D', TypeDBridge.entry']
    by_cases h : iso.val = z.val
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, if_pos (Or.inl hiso)]
  have hya_ne_yb : y.a.val ≠ y.b.val := fun e => y.lt.ne (Fin.ext e)
  have hhi_cases : hi = 0 ∨ hi = 1 ∨ hi = -1 := by
    dsimp only [hi]
    rw [hdiso y.a, hdiso y.b]
    rcases hsy with hsy' | hsy' <;> (rw [hsy']; split_ifs <;> omega)
  rw [hr1, hr2] at hsum ⊢
  rw [hr1] at hm₁
  rcases hhi_cases with h0 | h1 | hm1 <;> omega

private lemma bilin_sep_stem {f : ℕ} (hf : 0 < f) (o : ℕ → Bool)
    (k : ℕ) (hk : k < f) (x y : PosRoots.RootD' f)
    (hx : x.b.val ≤ k ∧ x.negB = true) (hy : k < y.a.val) :
    TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD x) (PosRoots.vecD y) = 0 ∧
    TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD y) (PosRoots.vecD x) = 0 := by
  have hxa : x.a.val < x.b.val := x.lt
  have hya : y.a.val < y.b.val := y.lt
  have hdiff_r : ∀ z : Fin (f + 2), k < z.val →
      TypeDBridge.D' f o x.a z - TypeDBridge.D' f o x.b z = 0 := by
    intro z hz
    dsimp only [TypeDBridge.D', TypeDBridge.entry', TypeDBridge.isolated']
    split_ifs <;> omega
  have hdiff_l : ∀ z : Fin (f + 2), k < z.val →
      TypeDBridge.D' f o z x.a - TypeDBridge.D' f o z x.b = 0 := by
    intro z hz
    dsimp only [TypeDBridge.D', TypeDBridge.entry', TypeDBridge.isolated']
    split_ifs <;> omega
  have h1 := hdiff_r y.a hy
  have h2 := hdiff_r y.b (by omega)
  have h3 := hdiff_l y.a hy
  have h4 := hdiff_l y.b (by omega)
  rw [bilin_typeDQ_vecD hf o x y, bilin_typeDQ_vecD hf o y x, hx.2]
  cases y.negB <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> constructor <;> linarith

private lemma sign_left_one {f : ℕ} (hf : 0 < f) (o : ℕ → Bool)
    (k : Fin (f + 2)) (hk : k.val < f) (hok : o k.val = false)
    (u : Fin (f + 2)) (huk : u < k)
    (y : PosRoots.RootD' f) (hy : y.b.val ≤ k.val ∧ y.negB = true) :
    let ru : PosRoots.RootD' f := ⟨u, k, huk, true⟩
    if o y.b.val = false then
      0 ≤ TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD ru) (PosRoots.vecD y)
    else
      TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD ru) (PosRoots.vecD y) ≤ 0 := by
  intro ru
  have hlt_y : y.a.val < y.b.val := y.lt
  have hlt_uk : u.val < k.val := huk
  have hD : ∀ (p q : Fin (f + 2)), p.val < f → q.val < f →
      TypeDBridge.D' f o p q =
        if p.val = q.val then 1
        else if p.val < q.val then (if o q.val then 1 else -1)
        else -(if o p.val then 1 else -1) := by
    intro p q hp hq
    dsimp only [TypeDBridge.D']
    rw [TypeDBridge.entry'_eq_of_not_iso f o p.val q.val
      (by dsimp only [TypeDBridge.isolated']; split_ifs <;> omega)
      (by dsimp only [TypeDBridge.isolated']; split_ifs <;> omega)]
    dsimp only [TypeDBridge.sSign, TypeDBridge.sign']
    rw [if_pos hq, if_pos hp]
  rw [bilin_typeDQ_vecD hf o ru y]
  dsimp only [ru]
  rw [hy.2]
  simp only [ite_true]
  have hk_ya : TypeDBridge.D' f o k y.a = 1 := by
    rw [hD k y.a hk (by omega), if_neg (by omega), if_neg (by omega), hok]
    simp
  have hk_yb : TypeDBridge.D' f o k y.b = 1 := by
    rw [hD k y.b hk (by omega)]
    by_cases h1 : k.val = y.b.val
    · rw [if_pos h1]
    · rw [if_neg h1, if_neg (by omega), hok]; simp
  rw [hk_ya, hk_yb, hD u y.a (by omega) (by omega), hD u y.b (by omega) (by omega)]
  by_cases c1 : u.val < y.a.val
  · rw [if_neg (show ¬(u.val = y.a.val) by omega), if_pos c1,
        if_neg (show ¬(u.val = y.b.val) by omega), if_pos (show u.val < y.b.val by omega)]
    cases o y.b.val <;> cases o y.a.val <;> simp
  · by_cases c2 : u.val = y.a.val
    · rw [if_pos c2, if_neg (show ¬(u.val = y.b.val) by omega),
          if_pos (show u.val < y.b.val by omega)]
      cases o y.b.val <;> simp
    · by_cases c3 : u.val < y.b.val
      · rw [if_neg c2, if_neg c1, if_neg (show ¬(u.val = y.b.val) by omega), if_pos c3]
        cases o y.b.val <;> cases o u.val <;> simp
      · by_cases c4 : u.val = y.b.val
        · rw [if_neg c2, if_neg c1, if_pos c4, c4]
          cases o y.b.val <;> simp
        · rw [if_neg c2, if_neg c1, if_neg c4, if_neg c3]
          cases o y.b.val <;> cases o u.val <;> simp

private lemma sign_left_two {f : ℕ} (hf : 0 < f) (o : ℕ → Bool)
    (k : Fin (f + 2)) (hk : k.val < f) (hok : o k.val = false)
    (a b : Fin (f + 2)) (hab : a < b) (hbk : b < k)
    (y : PosRoots.RootD' f) (hy : y.b.val ≤ k.val ∧ y.negB = true)
    (hsum : TreeQuiver.bilin (QuiverSys.typeDQ f o)
        (PosRoots.vecD ⟨a, k, hab.trans hbk, true⟩) (PosRoots.vecD y) +
      TreeQuiver.bilin (QuiverSys.typeDQ f o)
        (PosRoots.vecD ⟨b, k, hbk, true⟩) (PosRoots.vecD y) ≤ 0) :
    TreeQuiver.bilin (QuiverSys.typeDQ f o)
      (PosRoots.vecD ⟨a, k, hab.trans hbk, true⟩) (PosRoots.vecD y) ≤ 0 ∧
    TreeQuiver.bilin (QuiverSys.typeDQ f o)
      (PosRoots.vecD ⟨b, k, hbk, true⟩) (PosRoots.vecD y) ≤ 0 := by
  have ha := sign_left_one hf o k hk hok a (hab.trans hbk) y hy
  have hb := sign_left_one hf o k hk hok b hbk y hy
  dsimp only at ha hb
  by_cases hob : o y.b.val = false
  · rw [if_pos hob] at ha hb; omega
  · rw [if_neg hob] at ha hb; exact ⟨ha, hb⟩

private def stemVal (o : ℕ → Bool) (u ya : ℕ) : ℤ :=
  if u = ya then 1 else if u < ya then (if o ya then 1 else -1) else -(if o u then 1 else -1)

private lemma fork_pair_sign_aux (o : ℕ → Bool) (a b ya : ℕ) (hab : a < b)
    (ca cb : ℤ)
    (hprod : (ca = 1 ∧ cb = 1) ∨ (o b = true ∧ ca = -1 ∧ cb = 1) ∨ (o b = false ∧ ca = 1 ∧ cb = -1))
    (hle : (stemVal o a ya + ca) + (stemVal o b ya + cb) ≤ 0) :
    stemVal o a ya + ca ≤ 0 ∧ stemVal o b ya + cb ≤ 0 := by
  dsimp only [stemVal] at hle ⊢
  by_cases hb_eq : b = ya
  · subst hb_eq
    rcases hprod with ⟨rfl, rfl⟩ | ⟨hob, rfl, rfl⟩ | ⟨hob, rfl, rfl⟩
    · split_ifs at hle ⊢ <;> omega
    · rw [hob] at hle ⊢; (try simp at hle ⊢); split_ifs at hle ⊢ <;> omega
    · rw [hob] at hle ⊢; (try simp at hle ⊢); split_ifs at hle ⊢ <;> omega
  · by_cases ha_eq : a = ya
    · subst ha_eq
      rcases hprod with ⟨rfl, rfl⟩ | ⟨hob, rfl, rfl⟩ | ⟨hob, rfl, rfl⟩
      · cases hob : o b <;> (rw [hob] at hle; (try simp at hle ⊢); split_ifs at hle ⊢ <;> omega)
      · rw [hob] at hle ⊢; (try simp at hle ⊢); split_ifs at hle ⊢ <;> omega
      · rw [hob] at hle ⊢; (try simp at hle ⊢); split_ifs at hle ⊢ <;> omega
    · rcases hprod with ⟨rfl, rfl⟩ | ⟨hob, rfl, rfl⟩ | ⟨hob, rfl, rfl⟩
      · cases hoa : o a <;> cases hob : o b <;> cases hoya : o ya <;>
          (rw [hoa, hob, hoya] at hle; first | (simp at hle ⊢; done) | ((try simp at hle ⊢); split_ifs at hle ⊢ <;> omega))
      · rw [hob] at hle ⊢; cases hoa : o a <;> cases hoya : o ya <;>
          (rw [hoa, hoya] at hle; first | (simp at hle ⊢; done) | ((try simp at hle ⊢); split_ifs at hle ⊢ <;> omega))
      · rw [hob] at hle ⊢; cases hoa : o a <;> cases hoya : o ya <;>
          (rw [hoa, hoya] at hle; first | (simp at hle ⊢; done) | ((try simp at hle ⊢); split_ifs at hle ⊢ <;> omega))

private lemma D'_eval_explicit {f : ℕ} (o : ℕ → Bool) (p q : Fin (f + 2)) :
    TypeDBridge.D' f o p q =
      if p.val = q.val then 1
      else if p.val = (if o f = o (f + 1) then f + 1 else f) ∨
              q.val = (if o f = o (f + 1) then f + 1 else f) then 0
      else if p.val < q.val then (if q.val < f then (if o q.val then 1 else -1) else (if o (f + 1) then 1 else -1))
      else -(if p.val < f then (if o p.val then 1 else -1) else (if o (f + 1) then 1 else -1)) := by
  dsimp only [TypeDBridge.D', TypeDBridge.entry', TypeDBridge.isolated',
    TypeDBridge.edgeSign', TypeDBridge.alpha', TypeDBridge.sign']
  split_ifs <;> ring

private lemma D'_fork_stem {f : ℕ} (o : ℕ → Bool) (p q : Fin (f + 2))
    (hp : f ≤ p.val) (hq : q.val < f) :
    TypeDBridge.D' f o p q =
      if p.val = (if o f = o (f + 1) then f + 1 else f) then 0
      else -(if o (f + 1) then 1 else -1) := by
  rw [D'_eval_explicit o p q, if_neg (by omega : ¬(p.val = q.val))]
  have hnq : ¬(q.val = if o f = o (f + 1) then f + 1 else f) := by split_ifs <;> omega
  by_cases hp_iso : p.val = (if o f = o (f + 1) then f + 1 else f)
  · rw [if_pos (Or.inl hp_iso), if_pos hp_iso]
  · rw [if_neg (fun h => h.elim hp_iso hnq), if_neg hp_iso,
        if_neg (by omega : ¬(p.val < q.val)), if_neg (by omega : ¬(p.val < f))]

private lemma D'_stem_fork {f : ℕ} (o : ℕ → Bool) (p q : Fin (f + 2))
    (hp : p.val < f) (hq : f ≤ q.val) :
    TypeDBridge.D' f o p q =
      if q.val = (if o f = o (f + 1) then f + 1 else f) then 0
      else (if o (f + 1) then 1 else -1) := by
  rw [D'_eval_explicit o p q, if_neg (by omega : ¬(p.val = q.val))]
  have hnp : ¬(p.val = if o f = o (f + 1) then f + 1 else f) := by split_ifs <;> omega
  by_cases hq_iso : q.val = (if o f = o (f + 1) then f + 1 else f)
  · rw [if_pos (Or.inr hq_iso), if_pos hq_iso]
  · rw [if_neg (fun h => h.elim hnp hq_iso), if_neg hq_iso,
        if_pos (by omega : p.val < q.val), if_neg (by omega : ¬(q.val < f))]

private lemma D'_fork_fork {f : ℕ} (o : ℕ → Bool) (p q : Fin (f + 2))
    (hp : f ≤ p.val) (hq : f ≤ q.val) :
    TypeDBridge.D' f o p q = if p.val = q.val then 1 else 0 := by
  have hp_lt := p.isLt; have hq_lt := q.isLt
  rw [D'_eval_explicit o p q]
  by_cases hpq : p.val = q.val
  · rw [if_pos hpq, if_pos hpq]
  · rw [if_neg hpq, if_neg hpq]
    have hiso : p.val = (if o f = o (f + 1) then f + 1 else f) ∨
        q.val = (if o f = o (f + 1) then f + 1 else f) := by split_ifs <;> omega
    rw [if_pos hiso]

private lemma D'_stem_stem {f : ℕ} (o : ℕ → Bool) (u q : Fin (f + 2))
    (hu : u.val < f) (hq : q.val < f) :
    TypeDBridge.D' f o u q = stemVal o u.val q.val := by
  dsimp only [stemVal]
  rw [D'_eval_explicit o u q]
  by_cases he : u.val = q.val
  · rw [if_pos he, if_pos he]
  · rw [if_neg he, if_neg he]
    have h1 : ¬(u.val = if o f = o (f + 1) then f + 1 else f) := by split_ifs <;> omega
    have h2 : ¬(q.val = if o f = o (f + 1) then f + 1 else f) := by split_ifs <;> omega
    rw [if_neg (fun h : _ ∨ _ => h.elim h1 h2)]
    by_cases hl : u.val < q.val
    · rw [if_pos hl, if_pos hq, if_pos hl]
    · rw [if_neg hl, if_pos hu, if_neg hl]

private def forkPairFy {f : ℕ} (o : ℕ → Bool) (y : PosRoots.RootD' f) (p : Fin (f + 2)) : ℤ :=
  TypeDBridge.D' f o p y.a + (if y.negB then -1 else 1) * TypeDBridge.D' f o p y.b

private lemma bilin_eq_forkPairFy {f : ℕ} (hf : 0 < f) (o : ℕ → Bool)
    (x y : PosRoots.RootD' f) :
    TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD x) (PosRoots.vecD y) =
      forkPairFy o y x.a + (if x.negB then -1 else 1) * forkPairFy o y x.b := by
  rw [bilin_typeDQ_vecD hf o x y]; dsimp only [forkPairFy]; ring

private lemma sign_fork_two_eq_l {f : ℕ} (hf : 0 < f) (o : ℕ → Bool)
    (k : Fin (f + 2))
    (hosink : if k.val = f then o (f + 1) = false else o f = false)
    (a b : Fin (f + 2)) (hab : a < b) (hbf : b.val < f)
    (y : PosRoots.RootD' f)
    (hy1 : y.b.val = f + 1) (hy2 : y.negB = decide (k.val = f))
    (r₁ r₂ : PosRoots.RootD' f)
    (hr₁ : r₁ = if (if k.val = f then decide (o b.val = o f) else decide (o b.val = o (f + 1)))
      then ⟨a, ⟨f + 1, by omega⟩, by change a.val < f + 1; omega, decide (k.val = f)⟩
      else ⟨b, ⟨f + 1, by omega⟩, by change b.val < f + 1; omega, decide (k.val = f)⟩)
    (hr₂ : r₂ = if (if k.val = f then decide (o b.val = o f) else decide (o b.val = o (f + 1)))
      then ⟨b, ⟨f, by omega⟩, hbf, true⟩
      else ⟨a, ⟨f, by omega⟩, by change a.val < f; omega, true⟩)
    (hle : TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₁) (PosRoots.vecD y) +
      TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₂) (PosRoots.vecD y) ≤ 0) :
    TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₁) (PosRoots.vecD y) ≤ 0 ∧
    TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₂) (PosRoots.vecD y) ≤ 0 := by
  have ha_lt : a.val < b.val := hab
  have hya_lt : y.a.val < y.b.val := y.lt
  rw [hr₁, hr₂] at hle ⊢
  by_cases hyaf : y.a.val < f
  · have hFa : forkPairFy o y a = stemVal o a.val y.a.val +
        (if decide (k.val = f) then -1 else 1) * (if o f = o (f + 1) then 0 else (if o (f + 1) then 1 else -1)) := by
      dsimp only [forkPairFy]; rw [hy2, D'_stem_stem o a y.a (by omega) hyaf, D'_stem_fork o a y.b (by omega) (by omega), hy1]
      congr 1; congr 1
      cases o f <;> cases o (f + 1) <;> simp
    have hFb : forkPairFy o y b = stemVal o b.val y.a.val +
        (if decide (k.val = f) then -1 else 1) * (if o f = o (f + 1) then 0 else (if o (f + 1) then 1 else -1)) := by
      dsimp only [forkPairFy]; rw [hy2, D'_stem_stem o b y.a hbf hyaf, D'_stem_fork o b y.b hbf (by omega), hy1]
      congr 1; congr 1
      cases o f <;> cases o (f + 1) <;> simp
    have hFf : forkPairFy o y ⟨f, by omega⟩ = if o f = o (f + 1) then -(if o (f + 1) then 1 else -1) else 0 := by
      dsimp only [forkPairFy]; rw [D'_fork_stem o ⟨f, by omega⟩ y.a (by dsimp only; omega) hyaf,
        D'_fork_fork o ⟨f, by omega⟩ y.b (by dsimp only; omega) (by omega), hy1,
        if_neg (show ¬((⟨f, _⟩ : Fin (f + 2)).val = f + 1) by dsimp only; omega)]
      cases y.negB <;> cases o f <;> cases o (f + 1) <;> simp
    have hFl : forkPairFy o y ⟨f + 1, by omega⟩ = (if o f = o (f + 1) then 0 else -(if o (f + 1) then 1 else -1)) +
        (if decide (k.val = f) then -1 else 1) := by
      dsimp only [forkPairFy]; rw [hy2, D'_fork_stem o ⟨f + 1, by omega⟩ y.a (by dsimp only; omega) hyaf,
        D'_fork_fork o ⟨f + 1, by omega⟩ y.b (by dsimp only; omega) (by omega), hy1, if_pos rfl]
      cases decide (k.val = f) <;> cases o f <;> cases o (f + 1) <;> simp
    by_cases hsel : (if k.val = f then decide (o b.val = o f) else decide (o b.val = o (f + 1))) = true
    · rw [if_pos hsel, if_pos hsel] at hle ⊢
      rw [bilin_eq_forkPairFy hf o _ y, bilin_eq_forkPairFy hf o _ y] at hle ⊢
      dsimp only at hle ⊢
      rw [hFa, hFb, hFf, hFl] at hle ⊢
      by_cases hkf : k.val = f
      · rw [if_pos hkf] at hosink hsel
        have hsel' : o b.val = o f := of_decide_eq_true hsel
        cases hof : o f
        · have hob : o b.val = false := hsel'.trans hof
          rw [hof] at hle
          have h1 := fork_pair_sign_aux o a.val b.val y.a.val ha_lt 1 (-1) (Or.inr (Or.inr ⟨hob, rfl, rfl⟩))
            (by simp [hkf, hosink] at hle; omega)
          simp [hkf, hosink] at h1 ⊢; omega
        · rw [hof] at hle
          have h1 := fork_pair_sign_aux o a.val b.val y.a.val ha_lt 1 1 (Or.inl ⟨rfl, rfl⟩)
            (by simp [hkf, hosink] at hle; omega)
          simp [hkf, hosink] at h1 ⊢; omega
      · rw [if_neg hkf] at hosink hsel
        have hsel' : o b.val = o (f + 1) := of_decide_eq_true hsel
        cases hol : o (f + 1)
        · have hob : o b.val = false := hsel'.trans hol
          rw [hol] at hle
          have h1 := fork_pair_sign_aux o a.val b.val y.a.val ha_lt 1 (-1) (Or.inr (Or.inr ⟨hob, rfl, rfl⟩))
            (by simp [hkf, hosink] at hle; omega)
          simp [hkf, hosink] at h1 ⊢; omega
        · rw [hol] at hle
          have h1 := fork_pair_sign_aux o a.val b.val y.a.val ha_lt 1 1 (Or.inl ⟨rfl, rfl⟩)
            (by simp [hkf, hosink] at hle; omega)
          simp [hkf, hosink] at h1 ⊢; omega
    · rw [if_neg hsel, if_neg hsel] at hle ⊢
      rw [bilin_eq_forkPairFy hf o _ y, bilin_eq_forkPairFy hf o _ y] at hle ⊢
      dsimp only at hle ⊢
      rw [hFa, hFb, hFf, hFl] at hle ⊢
      by_cases hkf : k.val = f
      · rw [if_pos hkf] at hosink hsel
        have hsel' : o b.val ≠ o f := of_decide_eq_false (Bool.eq_false_of_not_eq_true hsel)
        cases hof : o f <;> cases hob : o b.val
        · exact absurd (hob.trans hof.symm) hsel'
        · rw [hof] at hle
          have h1 := fork_pair_sign_aux o a.val b.val y.a.val ha_lt (-1) 1 (Or.inr (Or.inl ⟨hob, rfl, rfl⟩))
            (by simp [hkf, hosink] at hle; omega)
          simp [hkf, hosink] at h1 ⊢; omega
        · rw [hof] at hle
          have h1 := fork_pair_sign_aux o a.val b.val y.a.val ha_lt 1 1 (Or.inl ⟨rfl, rfl⟩)
            (by simp [hkf, hosink] at hle; omega)
          simp [hkf, hosink] at h1 ⊢; omega
        · exact absurd (hob.trans hof.symm) hsel'
      · rw [if_neg hkf] at hosink hsel
        have hsel' : o b.val ≠ o (f + 1) := of_decide_eq_false (Bool.eq_false_of_not_eq_true hsel)
        cases hol : o (f + 1) <;> cases hob : o b.val
        · exact absurd (hob.trans hol.symm) hsel'
        · rw [hol] at hle
          have h1 := fork_pair_sign_aux o a.val b.val y.a.val ha_lt (-1) 1 (Or.inr (Or.inl ⟨hob, rfl, rfl⟩))
            (by simp [hkf, hosink] at hle; omega)
          simp [hkf, hosink] at h1 ⊢; omega
        · rw [hol] at hle
          have h1 := fork_pair_sign_aux o a.val b.val y.a.val ha_lt 1 1 (Or.inl ⟨rfl, rfl⟩)
            (by simp [hkf, hosink] at hle; omega)
          simp [hkf, hosink] at h1 ⊢; omega
        · exact absurd (hob.trans hol.symm) hsel'
  · have hyaf_eq : y.a.val = f := by omega
    have hFu : ∀ u : Fin (f + 2), u.val < f →
        forkPairFy o y u = (if f = (if o f = o (f + 1) then f + 1 else f) then 0 else (if o (f + 1) then 1 else -1)) +
          (if decide (k.val = f) then -1 else 1) * (if f + 1 = (if o f = o (f + 1) then f + 1 else f) then 0 else (if o (f + 1) then 1 else -1)) := by
      intro u hu; dsimp only [forkPairFy]
      rw [hy2, D'_stem_fork o u y.a hu (by omega), D'_stem_fork o u y.b hu (by omega), hyaf_eq, hy1]
    have hFf : forkPairFy o y ⟨f, by omega⟩ = 1 := by
      dsimp only [forkPairFy]; rw [D'_fork_fork o ⟨f, by omega⟩ y.a (by dsimp only; omega) (by omega),
        D'_fork_fork o ⟨f, by omega⟩ y.b (by dsimp only; omega) (by omega), hyaf_eq, hy1,
        if_pos rfl, if_neg (show ¬((⟨f, _⟩ : Fin (f + 2)).val = f + 1) by dsimp only; omega)]; simp
    have hFl : forkPairFy o y ⟨f + 1, by omega⟩ = if decide (k.val = f) then -1 else 1 := by
      dsimp only [forkPairFy]; rw [hy2, D'_fork_fork o ⟨f + 1, by omega⟩ y.a (by dsimp only; omega) (by omega),
        D'_fork_fork o ⟨f + 1, by omega⟩ y.b (by dsimp only; omega) (by omega), hyaf_eq, hy1,
        if_neg (show ¬((⟨f + 1, _⟩ : Fin (f + 2)).val = f) by dsimp only; omega), if_pos rfl]; simp
    have hFa := hFu a (by omega)
    have hFb := hFu b hbf
    by_cases hsel : (if k.val = f then decide (o b.val = o f) else decide (o b.val = o (f + 1))) = true
    · rw [if_pos hsel, if_pos hsel] at hle ⊢
      rw [bilin_eq_forkPairFy hf o _ y, bilin_eq_forkPairFy hf o _ y] at hle ⊢
      dsimp only at hle ⊢
      rw [hFa, hFb, hFf, hFl] at hle ⊢
      by_cases hkf : k.val = f <;> cases hof : o f <;> cases hol : o (f + 1) <;>
        (rw [hof, hol] at hle; simp [hkf] at hle ⊢)
    · rw [if_neg hsel, if_neg hsel] at hle ⊢
      rw [bilin_eq_forkPairFy hf o _ y, bilin_eq_forkPairFy hf o _ y] at hle ⊢
      dsimp only at hle ⊢
      rw [hFa, hFb, hFf, hFl] at hle ⊢
      by_cases hkf : k.val = f <;> cases hof : o f <;> cases hol : o (f + 1) <;>
        (rw [hof, hol] at hle; simp [hkf] at hle ⊢)

private lemma sign_fork_two_le_f {f : ℕ} (hf : 0 < f) (o : ℕ → Bool)
    (k : Fin (f + 2))
    (hosink : if k.val = f then o (f + 1) = false else o f = false)
    (a b : Fin (f + 2)) (hab : a < b) (hbf : b.val < f)
    (y : PosRoots.RootD' f)
    (hy1 : y.b.val ≤ f) (hy2 : y.negB = true)
    (r₁ r₂ : PosRoots.RootD' f)
    (hr₁ : r₁ = if (if k.val = f then decide (o b.val = o f) else decide (o b.val = o (f + 1)))
      then ⟨a, ⟨f + 1, by omega⟩, by change a.val < f + 1; omega, decide (k.val = f)⟩
      else ⟨b, ⟨f + 1, by omega⟩, by change b.val < f + 1; omega, decide (k.val = f)⟩)
    (hr₂ : r₂ = if (if k.val = f then decide (o b.val = o f) else decide (o b.val = o (f + 1)))
      then ⟨b, ⟨f, by omega⟩, hbf, true⟩
      else ⟨a, ⟨f, by omega⟩, by change a.val < f; omega, true⟩)
    (hle : TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₁) (PosRoots.vecD y) +
      TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₂) (PosRoots.vecD y) ≤ 0) :
    TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₁) (PosRoots.vecD y) ≤ 0 ∧
    TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₂) (PosRoots.vecD y) ≤ 0 := by
  have ha_lt : a.val < b.val := hab
  have hya_lt : y.a.val < y.b.val := y.lt
  rw [hr₁, hr₂] at hle ⊢
  by_cases hybf : y.b.val < f
  · have hf0 : forkPairFy o y ⟨f, by omega⟩ = 0 := by
      dsimp only [forkPairFy]; rw [hy2, if_pos rfl,
        D'_fork_stem o ⟨f, by omega⟩ y.a (by dsimp only; omega) (by omega),
        D'_fork_stem o ⟨f, by omega⟩ y.b (by dsimp only; omega) hybf]; ring
    have hl0 : forkPairFy o y ⟨f + 1, by omega⟩ = 0 := by
      dsimp only [forkPairFy]; rw [hy2, if_pos rfl,
        D'_fork_stem o ⟨f + 1, by omega⟩ y.a (by dsimp only; omega) (by omega),
        D'_fork_stem o ⟨f + 1, by omega⟩ y.b (by dsimp only; omega) hybf]; ring
    have hst : ∀ u : Fin (f + 2), u.val < f → (if o y.b.val = false then 0 ≤ forkPairFy o y u else forkPairFy o y u ≤ 0) := by
      intro u hu
      dsimp only [forkPairFy]; rw [hy2, if_pos rfl, D'_stem_stem o u y.a hu (by omega), D'_stem_stem o u y.b hu hybf]
      dsimp only [stemVal]
      by_cases c1 : u.val < y.a.val
      · rw [if_neg (show ¬(u.val = y.a.val) by omega), if_pos c1,
            if_neg (show ¬(u.val = y.b.val) by omega), if_pos (show u.val < y.b.val by omega)]
        cases o y.b.val <;> cases o y.a.val <;> simp
      · by_cases c2 : u.val = y.a.val
        · rw [if_pos c2, if_neg (show ¬(u.val = y.b.val) by omega),
              if_pos (show u.val < y.b.val by omega)]
          cases o y.b.val <;> simp
        · by_cases c3 : u.val < y.b.val
          · rw [if_neg c2, if_neg c1, if_neg (show ¬(u.val = y.b.val) by omega), if_pos c3]
            cases o y.b.val <;> cases o u.val <;> simp
          · by_cases c4 : u.val = y.b.val
            · rw [if_neg c2, if_neg c1, if_pos c4, c4]
              cases o y.b.val <;> simp
            · rw [if_neg c2, if_neg c1, if_neg c4, if_neg c3]
              cases o y.b.val <;> cases o u.val <;> simp
    have ha_s := hst a (by omega)
    have hb_s := hst b hbf
    by_cases hs : (if k.val = f then decide (o b.val = o f) else decide (o b.val = o (f + 1))) = true
    · rw [if_pos hs, if_pos hs] at hle ⊢
      rw [bilin_eq_forkPairFy hf o _ y, bilin_eq_forkPairFy hf o _ y] at hle ⊢
      dsimp only at hle ⊢
      rw [hl0, hf0, mul_zero, mul_zero, add_zero, add_zero] at hle ⊢
      by_cases hob : o y.b.val = false <;> [rw [if_pos hob] at ha_s hb_s; rw [if_neg hob] at ha_s hb_s] <;> omega
    · rw [if_neg hs, if_neg hs] at hle ⊢
      rw [bilin_eq_forkPairFy hf o _ y, bilin_eq_forkPairFy hf o _ y] at hle ⊢
      dsimp only at hle ⊢
      rw [hl0, hf0, mul_zero, mul_zero, add_zero, add_zero] at hle ⊢
      by_cases hob : o y.b.val = false <;> [rw [if_pos hob] at ha_s hb_s; rw [if_neg hob] at ha_s hb_s] <;> omega
  · have hybeq : y.b.val = f := by omega
    have hyaf : y.a.val < f := by omega
    have hFa : forkPairFy o y a = stemVal o a.val y.a.val -
        (if o f = o (f + 1) then (if o (f + 1) then 1 else -1) else 0) := by
      dsimp only [forkPairFy]; rw [hy2, if_pos rfl, D'_stem_stem o a y.a (by omega) hyaf, D'_stem_fork o a y.b (by omega) (by omega), hybeq]
      have hrhs : (-1 : ℤ) * (if f = (if o f = o (f + 1) then f + 1 else f) then 0 else if o (f + 1) = true then 1 else -1) =
          -(if o f = o (f + 1) then if o (f + 1) = true then 1 else -1 else 0) := by
        cases o f <;> cases o (f + 1) <;> simp
      rw [hrhs]; ring
    have hFb : forkPairFy o y b = stemVal o b.val y.a.val -
        (if o f = o (f + 1) then (if o (f + 1) then 1 else -1) else 0) := by
      dsimp only [forkPairFy]; rw [hy2, if_pos rfl, D'_stem_stem o b y.a hbf hyaf, D'_stem_fork o b y.b hbf (by omega), hybeq]
      have hrhs : (-1 : ℤ) * (if f = (if o f = o (f + 1) then f + 1 else f) then 0 else if o (f + 1) = true then 1 else -1) =
          -(if o f = o (f + 1) then if o (f + 1) = true then 1 else -1 else 0) := by
        cases o f <;> cases o (f + 1) <;> simp
      rw [hrhs]; ring
    have hFf : forkPairFy o y ⟨f, by omega⟩ = (if o f = o (f + 1) then -(if o (f + 1) then 1 else -1) else 0) - 1 := by
      dsimp only [forkPairFy]; rw [hy2, if_pos rfl, D'_fork_stem o ⟨f, by omega⟩ y.a (by dsimp only; omega) hyaf,
        D'_fork_fork o ⟨f, by omega⟩ y.b (by dsimp only; omega) (by omega), hybeq, if_pos rfl]
      cases o f <;> cases o (f + 1) <;> simp
    have hFl : forkPairFy o y ⟨f + 1, by omega⟩ = if o f = o (f + 1) then 0 else -(if o (f + 1) then 1 else -1) := by
      dsimp only [forkPairFy]; rw [hy2, if_pos rfl, D'_fork_stem o ⟨f + 1, by omega⟩ y.a (by dsimp only; omega) hyaf,
        D'_fork_fork o ⟨f + 1, by omega⟩ y.b (by dsimp only; omega) (by omega), hybeq,
        if_neg (show ¬((⟨f + 1, _⟩ : Fin (f + 2)).val = f) by dsimp only; omega)]
      cases o f <;> cases o (f + 1) <;> simp
    by_cases hsel : (if k.val = f then decide (o b.val = o f) else decide (o b.val = o (f + 1))) = true
    · rw [if_pos hsel, if_pos hsel] at hle ⊢
      rw [bilin_eq_forkPairFy hf o _ y, bilin_eq_forkPairFy hf o _ y] at hle ⊢
      dsimp only at hle ⊢
      rw [hFa, hFb, hFf, hFl] at hle ⊢
      by_cases hkf : k.val = f
      · rw [if_pos hkf] at hosink hsel
        have hsel' : o b.val = o f := of_decide_eq_true hsel
        cases hof : o f
        · rw [hof] at hle
          have h1 := fork_pair_sign_aux o a.val b.val y.a.val ha_lt 1 1 (Or.inl ⟨rfl, rfl⟩)
            (by simp [hkf, hosink] at hle; omega)
          simp [hkf, hosink] at h1 ⊢; omega
        · have hob : o b.val = true := hsel'.trans hof
          rw [hof] at hle
          have h1 := fork_pair_sign_aux o a.val b.val y.a.val ha_lt (-1) 1 (Or.inr (Or.inl ⟨hob, rfl, rfl⟩))
            (by simp [hkf, hosink] at hle; omega)
          simp [hkf, hosink] at h1 ⊢; omega
      · rw [if_neg hkf] at hosink hsel
        have hsel' : o b.val = o (f + 1) := of_decide_eq_true hsel
        cases hol : o (f + 1)
        · rw [hol] at hle
          have h1 := fork_pair_sign_aux o a.val b.val y.a.val ha_lt 1 1 (Or.inl ⟨rfl, rfl⟩)
            (by simp [hkf, hosink] at hle; omega)
          simp [hkf, hosink] at h1 ⊢; omega
        · have hob : o b.val = true := hsel'.trans hol
          rw [hol] at hle
          have h1 := fork_pair_sign_aux o a.val b.val y.a.val ha_lt (-1) 1 (Or.inr (Or.inl ⟨hob, rfl, rfl⟩))
            (by simp [hkf, hosink] at hle; omega)
          simp [hkf, hosink] at h1 ⊢; omega
    · rw [if_neg hsel, if_neg hsel] at hle ⊢
      rw [bilin_eq_forkPairFy hf o _ y, bilin_eq_forkPairFy hf o _ y] at hle ⊢
      dsimp only at hle ⊢
      rw [hFa, hFb, hFf, hFl] at hle ⊢
      by_cases hkf : k.val = f
      · rw [if_pos hkf] at hosink hsel
        have hsel' : o b.val ≠ o f := of_decide_eq_false (Bool.eq_false_of_not_eq_true hsel)
        cases hof : o f <;> cases hob : o b.val
        · exact absurd (hob.trans hof.symm) hsel'
        · rw [hof] at hle
          have h1 := fork_pair_sign_aux o a.val b.val y.a.val ha_lt 1 1 (Or.inl ⟨rfl, rfl⟩)
            (by simp [hkf, hosink] at hle; omega)
          simp [hkf, hosink] at h1 ⊢; omega
        · rw [hof] at hle
          have h1 := fork_pair_sign_aux o a.val b.val y.a.val ha_lt 1 (-1) (Or.inr (Or.inr ⟨hob, rfl, rfl⟩))
            (by simp [hkf, hosink] at hle; omega)
          simp [hkf, hosink] at h1 ⊢; omega
        · exact absurd (hob.trans hof.symm) hsel'
      · rw [if_neg hkf] at hosink hsel
        have hsel' : o b.val ≠ o (f + 1) := of_decide_eq_false (Bool.eq_false_of_not_eq_true hsel)
        cases hol : o (f + 1) <;> cases hob : o b.val
        · exact absurd (hob.trans hol.symm) hsel'
        · rw [hol] at hle
          have h1 := fork_pair_sign_aux o a.val b.val y.a.val ha_lt 1 1 (Or.inl ⟨rfl, rfl⟩)
            (by simp [hkf, hosink] at hle; omega)
          simp [hkf, hosink] at h1 ⊢; omega
        · rw [hol] at hle
          have h1 := fork_pair_sign_aux o a.val b.val y.a.val ha_lt 1 (-1) (Or.inr (Or.inr ⟨hob, rfl, rfl⟩))
            (by simp [hkf, hosink] at hle; omega)
          simp [hkf, hosink] at h1 ⊢; omega
        · exact absurd (hob.trans hol.symm) hsel'

private lemma sign_fork_two {f : ℕ} (hf : 0 < f) (o : ℕ → Bool)
    (k : Fin (f + 2)) (hk : f ≤ k.val)
    (hosink : if k.val = f then o (f + 1) = false else o f = false)
    (a b : Fin (f + 2)) (hab : a < b) (hbf : b.val < f)
    (y : PosRoots.RootD' f) (hyk : PosRoots.vecD y k = 0) :
    let nb_other : Bool := decide (k.val = f)
    let sel : Bool := if k.val = f then decide (o b.val = o f) else decide (o b.val = o (f + 1))
    let r₁ : PosRoots.RootD' f :=
      if sel then ⟨a, ⟨f + 1, by omega⟩, by change a.val < f + 1; omega, nb_other⟩
      else ⟨b, ⟨f + 1, by omega⟩, by change b.val < f + 1; omega, nb_other⟩
    let r₂ : PosRoots.RootD' f :=
      if sel then ⟨b, ⟨f, by omega⟩, hbf, true⟩
      else ⟨a, ⟨f, by omega⟩, by change a.val < f; omega, true⟩
    TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD ⟨a, b, hab, false⟩) (PosRoots.vecD y) =
      TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₁) (PosRoots.vecD y) +
      TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₂) (PosRoots.vecD y) ∧
    (TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD ⟨a, b, hab, false⟩) (PosRoots.vecD y) ≤ 0 →
      TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₁) (PosRoots.vecD y) ≤ 0 ∧
      TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₂) (PosRoots.vecD y) ≤ 0) := by
  intro nb_other sel r₁ r₂
  have hk_lt := k.isLt
  have ha_lt : a.val < b.val := hab
  have hya_lt : y.a.val < y.b.val := y.lt
  have hyb_lt := y.b.isLt
  have hy_shape : (y.b.val ≤ f ∧ y.negB = true) ∨
      (y.b.val = f + 1 ∧ y.negB = decide (k.val = f)) := by
    rw [PosRoots.vecD_flat] at hyk
    by_cases h1 : y.b.val ≤ f <;> cases hnb : y.negB <;> by_cases hkf : k.val = f
    · rw [if_pos h1, hnb, if_neg Bool.false_ne_true] at hyk; split_ifs at hyk <;> omega
    · rw [if_pos h1, hnb, if_neg Bool.false_ne_true] at hyk; split_ifs at hyk <;> omega
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inl ⟨h1, rfl⟩
    · rw [if_neg h1, hnb, if_neg Bool.false_ne_true] at hyk; split_ifs at hyk <;> omega
    · exact Or.inr ⟨by omega, by simp [hkf]⟩
    · exact Or.inr ⟨by omega, by simp [hkf]⟩
    · rw [if_neg h1, hnb, if_pos rfl] at hyk; split_ifs at hyk <;> omega
  have hD_eval := D'_eval_explicit (f := f) o
  have hks_Q₀ : TreeQuiver.isSink (QuiverSys.typeDQ f o) k := by
    intro j
    have hj_lt := j.isLt
    dsimp only [QuiverSys.typeDQ, PosRoots.typeDQArr]
    by_cases hkf : k.val = f
    · rw [if_pos hkf] at hosink
      by_cases hj : j.val + 1 = f
      · rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hkf, hj⟩]; exact hosink
      · split_ifs <;> first | rfl | omega
    · rw [if_neg hkf] at hosink
      have hkl : k.val = f + 1 := by omega
      by_cases hj : j.val + 1 = f
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos ⟨hkl, hj⟩]; exact hosink
      · split_ifs <;> first | rfl | omega
  have hvec_eq : PosRoots.vecD ⟨a, b, hab, false⟩ =
      fun i => (1 : ℤ) * TreeQuiver.stdBasis k i + (PosRoots.vecD r₁ i + PosRoots.vecD r₂ i) := by
    funext i
    dsimp only [TreeQuiver.stdBasis, r₁, r₂, nb_other]
    rw [PosRoots.vecD_mk_flat, if_pos (by omega : b.val ≤ f), if_neg Bool.false_ne_true]
    by_cases hsel : sel = true
    · rw [if_pos hsel, if_pos hsel, PosRoots.vecD_mk_flat, PosRoots.vecD_mk_flat]
      dsimp only
      by_cases hkf : k.val = f
      · simp only [Fin.ext_iff, hkf, decide_true, le_refl, ite_true]; split_ifs <;> omega
      · simp only [Fin.ext_iff, hkf, decide_false, le_refl, Bool.false_eq_true, ite_true, ite_false]; split_ifs <;> omega
    · rw [if_neg hsel, if_neg hsel, PosRoots.vecD_mk_flat, PosRoots.vecD_mk_flat]
      dsimp only
      by_cases hkf : k.val = f
      · simp only [Fin.ext_iff, hkf, decide_true, le_refl, ite_true]; split_ifs <;> omega
      · simp only [Fin.ext_iff, hkf, decide_false, le_refl, Bool.false_eq_true, ite_true, ite_false]; split_ifs <;> omega
  have hsum_eq : TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD ⟨a, b, hab, false⟩) (PosRoots.vecD y) =
      TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₁) (PosRoots.vecD y) +
      TreeQuiver.bilin (QuiverSys.typeDQ f o) (PosRoots.vecD r₂) (PosRoots.vecD y) := by
    have h1 := congrArg (fun u => TreeQuiver.bilin (QuiverSys.typeDQ f o) u (PosRoots.vecD y)) hvec_eq
    have hst : TreeQuiver.bilin (QuiverSys.typeDQ f o) (fun i => (1 : ℤ) * TreeQuiver.stdBasis k i) (PosRoots.vecD y) = 0 := by
      have hm : TreeQuiver.bilin (QuiverSys.typeDQ f o) (fun i => (1 : ℤ) * TreeQuiver.stdBasis k i) (PosRoots.vecD y) =
          TreeQuiver.bilin (QuiverSys.typeDQ f o) (TreeQuiver.stdBasis k) (PosRoots.vecD y) := by
        simp only [one_mul]
      rw [hm, TreeQuiver.bilin_sink_left _ k hks_Q₀, hyk, mul_zero]
    have hadd : ∀ (u₁ u₂ : Fin (f + 2) → ℤ),
        TreeQuiver.bilin (QuiverSys.typeDQ f o) (fun i => u₁ i + u₂ i) (PosRoots.vecD y) =
          TreeQuiver.bilin (QuiverSys.typeDQ f o) u₁ (PosRoots.vecD y) +
          TreeQuiver.bilin (QuiverSys.typeDQ f o) u₂ (PosRoots.vecD y) := by
      intro u₁ u₂; dsimp only [TreeQuiver.bilin]
      simp_rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [h1, hadd, hst, zero_add, hadd]
  refine ⟨hsum_eq, fun hle => ?_⟩
  rw [hsum_eq] at hle
  rcases hy_shape with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
  · exact sign_fork_two_le_f hf o k hosink a b hab hbf y hy1 hy2 r₁ r₂ rfl rfl hle
  · exact sign_fork_two_eq_l hf o k hosink a b hab hbf y hy1 hy2 r₁ r₂ rfl rfl hle

def inclSubRoot {f : ℕ} {S : Finset (Fin (f + 2))} (k : Fin (f + 2))
    (r₀ : QuiverSys.SubRoot f (S.erase k)) : QuiverSys.SubRoot f S :=
  ⟨r₀.val, fun m hm => r₀.property m (fun h => hm (Finset.mem_of_mem_erase h))⟩

lemma inclSubRoot_injective {f : ℕ} {S : Finset (Fin (f + 2))} (k : Fin (f + 2)) :
    Function.Injective (inclSubRoot (f := f) (S := S) k) := by
  intro a b h
  exact Subtype.ext (congrArg (fun r : QuiverSys.SubRoot f S => r.val) h)

lemma subEul_restrictQ_eq {f : ℕ} {S T : Finset (Fin (f + 2))}
    (Q : TreeQuiver.FinQuiver (f + 2))
    (x y : PosRoots.RootD' f)
    (hx : ∀ m ∉ T, PosRoots.vecD x m = 0)
    (hy : ∀ m ∉ T, PosRoots.vecD y m = 0)
    (hTS : T ⊆ S) :
    TreeQuiver.bilin (QuiverSys.restrictQ T Q) (PosRoots.vecD x) (PosRoots.vecD y) =
      TreeQuiver.bilin (QuiverSys.restrictQ S Q) (PosRoots.vecD x) (PosRoots.vecD y) := by
  dsimp only [TreeQuiver.bilin, TreeQuiver.eulMat, QuiverSys.restrictQ]
  apply Finset.sum_congr rfl; intro i _
  by_cases hi : i ∈ T
  · apply Finset.sum_congr rfl; intro j _
    by_cases hj : j ∈ T
    · simp [hi, hj, hTS hi, hTS hj]
    · simp [hy j hj]
  · simp [hx i hi]

lemma subEul_incl_eq {f : ℕ} {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)}
    (k : Fin (f + 2)) (a b : QuiverSys.SubRoot f (S.erase k)) :
    subEul (QuiverSys.restrictQ (S.erase k) Q) a b =
      subEul Q (inclSubRoot k a) (inclSubRoot k b) := by
  dsimp only [subEul, inclSubRoot, TreeQuiver.bilin, TreeQuiver.eulMat, QuiverSys.restrictQ]
  apply Finset.sum_congr rfl; intro i _
  by_cases hi : i ∈ S.erase k
  · apply Finset.sum_congr rfl; intro j _
    by_cases hj : j ∈ S.erase k
    · simp [hi, hj]
    · simp [b.property j hj]
  · simp [a.property i hi]

private lemma bilin_add_left {n : ℕ} (Q : TreeQuiver.FinQuiver n) (u₁ u₂ v : Fin n → ℤ) :
    TreeQuiver.bilin Q (fun i => u₁ i + u₂ i) v =
      TreeQuiver.bilin Q u₁ v + TreeQuiver.bilin Q u₂ v := by
  dsimp only [TreeQuiver.bilin]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _; ring

private lemma bilin_sink_stdBasis_zero {n : ℕ} (Q : TreeQuiver.FinQuiver n)
    (k : Fin n) (hks : TreeQuiver.isSink Q k) (c : ℤ) (v : Fin n → ℤ) (hvk : v k = 0) :
    TreeQuiver.bilin Q (fun i => c * TreeQuiver.stdBasis k i) v = 0 := by
  have h1 : TreeQuiver.bilin Q (fun i => c * TreeQuiver.stdBasis k i) v =
      c * TreeQuiver.bilin Q (TreeQuiver.stdBasis k) v := by
    dsimp only [TreeQuiver.bilin]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [h1, TreeQuiver.bilin_sink_left Q k hks, hvk]; ring

private lemma split_sink_fork {f : ℕ} (hf : 0 < f) (o : ℕ → Bool)
    {S : Finset (Fin (f + 2))} (k : Fin (f + 2)) (hk : k ∈ S) (hkf : f ≤ k.val)
    (hks : TreeQuiver.isSink (QuiverSys.restrictQ S (QuiverSys.typeDQ f o)) k)
    (w : QuiverSys.SubRoot f S) (hwpos : 0 < PosRoots.vecD w.val k)
    (hwne : w ≠ QuiverSys.simpleSubRoot k hk) :
    ∃ L : List (QuiverSys.SubRoot f (S.erase k)),
      ∀ y : QuiverSys.SubRoot f S, PosRoots.vecD y.val k = 0 →
        subEul (QuiverSys.restrictQ S (QuiverSys.typeDQ f o)) w y =
          (L.map (fun r₀ => subEul (QuiverSys.restrictQ S (QuiverSys.typeDQ f o))
            (inclSubRoot k r₀) y)).sum ∧
        (subEul (QuiverSys.restrictQ S (QuiverSys.typeDQ f o)) w y ≤ 0 →
          ∀ r₀ ∈ L, subEul (QuiverSys.restrictQ S (QuiverSys.typeDQ f o))
            (inclSubRoot k r₀) y ≤ 0) := by
  let Q := QuiverSys.restrictQ S (QuiverSys.typeDQ f o)
  let Q₀ := QuiverSys.typeDQ f o
  have hk_lt := k.isLt
  have ha_lt : w.val.a.val < w.val.b.val := w.val.lt
  have hb_lt := w.val.b.isLt
  have heul_Q₀ : ∀ (u : PosRoots.RootD' f), (∀ m ∉ S, PosRoots.vecD u m = 0) →
      ∀ (y : QuiverSys.SubRoot f S),
        TreeQuiver.bilin Q (PosRoots.vecD u) (PosRoots.vecD y.val) =
          TreeQuiver.bilin Q₀ (PosRoots.vecD u) (PosRoots.vecD y.val) := by
    intro u hu y
    dsimp only [Q, Q₀, TreeQuiver.bilin, TreeQuiver.eulMat, QuiverSys.restrictQ]
    apply Finset.sum_congr rfl; intro i _
    by_cases hi : i ∈ S
    · apply Finset.sum_congr rfl; intro j _
      by_cases hj : j ∈ S
      · simp [hi, hj]
      · simp [y.property j hj]
    · simp [hu i hi]
  by_cases hbf1 : w.val.b.val = f + 1
  · have haf : w.val.a.val < f := by
      by_contra hge
      have haf_eq : w.val.a.val = f := by omega
      apply hwne; apply Subtype.ext
      rw [PosRoots.RootD'.ext_iff]
      dsimp only [QuiverSys.simpleSubRoot, PosRoots.simpleD]
      rw [dif_neg (by omega : ¬(k.val < f))]
      have hpos' := hwpos
      rw [PosRoots.vecD_flat, if_neg (by omega : ¬(w.val.b.val ≤ f)), haf_eq] at hpos'
      by_cases hkeq : k.val = f
      · rw [if_pos hkeq]
        cases hnb : w.val.negB
        · exact ⟨Fin.ext haf_eq, Fin.ext hbf1, rfl⟩
        · rw [hnb, if_pos rfl] at hpos'; split_ifs at hpos' <;> omega
      · rw [if_neg hkeq]
        cases hnb : w.val.negB
        · rw [hnb, if_neg Bool.false_ne_true] at hpos'; split_ifs at hpos' <;> omega
        · exact ⟨Fin.ext haf_eq, Fin.ext hbf1, rfl⟩
    let r₀_raw : PosRoots.RootD' f := ⟨w.val.a, ⟨f, by omega⟩, haf, true⟩
    have hr₀_mem : ∀ m ∉ S.erase k, PosRoots.vecD r₀_raw m = 0 := by
      intro m hm
      by_cases hmk : m = k
      · subst hmk; dsimp only [r₀_raw]; rw [PosRoots.vecD_mk_flat]; simp; omega
      · have hmS : m ∉ S := fun h => hm (Finset.mem_erase.mpr ⟨hmk, h⟩)
        have hwm := w.property m hmS
        dsimp only [r₀_raw]; rw [PosRoots.vecD_mk_flat]
        rw [PosRoots.vecD_flat, if_neg (by omega : ¬(w.val.b.val ≤ f))] at hwm
        dsimp only at hwm ⊢
        rw [if_pos (le_refl f), if_pos rfl]
        cases hnb : w.val.negB
        · rw [hnb, if_neg Bool.false_ne_true] at hwm; split_ifs at hwm ⊢ <;> omega
        · rw [hnb, if_pos rfl] at hwm; split_ifs at hwm ⊢ <;> omega
    let r₀ : QuiverSys.SubRoot f (S.erase k) := ⟨r₀_raw, hr₀_mem⟩
    refine ⟨[r₀], fun y hyk => ?_⟩
    have hvec : PosRoots.vecD w.val =
        fun i => (1 : ℤ) * TreeQuiver.stdBasis k i + PosRoots.vecD r₀_raw i := by
      funext i
      dsimp only [TreeQuiver.stdBasis, r₀_raw]
      have hpos' := hwpos
      rw [PosRoots.vecD_flat, if_neg (by omega : ¬(w.val.b.val ≤ f))] at hpos' ⊢
      rw [PosRoots.vecD_mk_flat]
      dsimp only at hpos' ⊢
      cases hnb : w.val.negB
      · rw [hnb] at hpos'
        simp only [le_refl, Fin.ext_iff, Bool.false_eq_true, ite_true, ite_false] at hpos' ⊢
        split_ifs at hpos' ⊢ <;> omega
      · rw [hnb] at hpos'
        simp only [le_refl, Fin.ext_iff, ite_true] at hpos' ⊢
        split_ifs at hpos' ⊢ <;> omega
    have heq : subEul Q w y = subEul Q (inclSubRoot k r₀) y := by
      dsimp only [subEul, inclSubRoot]
      rw [hvec, bilin_add_left, bilin_sink_stdBasis_zero Q k hks 1 _ hyk, zero_add]
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, List.mem_singleton]
    exact ⟨heq, fun hle _ hr => by rw [hr, ← heq]; exact hle⟩
  · by_cases hbf0 : w.val.b.val = f
    · have hnb_f : w.val.negB = false := by
        cases hnb : w.val.negB
        · rfl
        · exfalso
          have hpos' := hwpos
          rw [PosRoots.vecD_flat, if_pos (by omega : w.val.b.val ≤ f), hnb, if_pos rfl] at hpos'
          split_ifs at hpos' <;> omega
      let r₀_raw : PosRoots.RootD' f :=
        ⟨w.val.a, ⟨f + 1, by omega⟩, by change w.val.a.val < f + 1; omega, decide (k.val = f)⟩
      have hr₀_mem : ∀ m ∉ S.erase k, PosRoots.vecD r₀_raw m = 0 := by
        intro m hm
        by_cases hmk : m = k
        · subst hmk; dsimp only [r₀_raw]; rw [PosRoots.vecD_mk_flat]; dsimp only
          by_cases hkeq : m.val = f
          · simp only [hkeq, decide_true, ite_true]; split_ifs <;> omega
          · simp only [hkeq, decide_false, Bool.false_eq_true, ite_false]; split_ifs <;> omega
        · have hmS : m ∉ S := fun h => hm (Finset.mem_erase.mpr ⟨hmk, h⟩)
          have hwm := w.property m hmS
          have hne_mk : m.val ≠ k.val := fun e => hmk (Fin.ext e)
          dsimp only [r₀_raw]; rw [PosRoots.vecD_mk_flat]; dsimp only
          rw [PosRoots.vecD_flat, if_pos (by omega : w.val.b.val ≤ f), hnb_f,
              if_neg Bool.false_ne_true, hbf0] at hwm
          by_cases hkeq : k.val = f
          · simp only [hkeq, decide_true, ite_true]; split_ifs at hwm ⊢ <;> omega
          · simp only [hkeq, decide_false, Bool.false_eq_true, ite_false]; split_ifs at hwm ⊢ <;> omega
      let r₀ : QuiverSys.SubRoot f (S.erase k) := ⟨r₀_raw, hr₀_mem⟩
      refine ⟨[r₀], fun y hyk => ?_⟩
      have hvec : PosRoots.vecD w.val =
          fun i => (1 : ℤ) * TreeQuiver.stdBasis k i + PosRoots.vecD r₀_raw i := by
        funext i
        dsimp only [TreeQuiver.stdBasis, r₀_raw]
        rw [PosRoots.vecD_flat, if_pos (by omega : w.val.b.val ≤ f), hnb_f,
            if_neg Bool.false_ne_true, hbf0, PosRoots.vecD_mk_flat]
        dsimp only
        by_cases hkeq : k.val = f
        · simp only [Fin.ext_iff, hkeq, decide_true, ite_true]; split_ifs <;> omega
        · simp only [Fin.ext_iff, hkeq, decide_false, Bool.false_eq_true, ite_false]; split_ifs <;> omega
      have heq : subEul Q w y = subEul Q (inclSubRoot k r₀) y := by
        dsimp only [subEul, inclSubRoot]
        rw [hvec, bilin_add_left, bilin_sink_stdBasis_zero Q k hks 1 _ hyk, zero_add]
      simp only [List.map, List.sum_cons, List.sum_nil, add_zero, List.mem_singleton]
      exact ⟨heq, fun hle _ hr => by rw [hr, ← heq]; exact hle⟩
    · have hbf_lt : w.val.b.val < f := by omega
      have hnb_f : w.val.negB = false := by
        cases hnb : w.val.negB
        · rfl
        · exfalso
          have hpos' := hwpos
          rw [PosRoots.vecD_flat, if_pos (by omega : w.val.b.val ≤ f), hnb, if_pos rfl] at hpos'
          split_ifs at hpos' <;> omega
      have hfm1_S : (⟨f - 1, by omega⟩ : Fin (f + 2)) ∈ S := by
        by_contra hns
        have h0 := w.property ⟨f - 1, by omega⟩ hns
        rw [PosRoots.vecD_flat, if_pos (by omega : w.val.b.val ≤ f), hnb_f,
            if_neg Bool.false_ne_true] at h0
        dsimp only at h0; split_ifs at h0 <;> omega
      have hosink : if k.val = f then o (f + 1) = false else o f = false := by
        have h0 := hks ⟨f - 1, by omega⟩
        dsimp only [Q, QuiverSys.restrictQ, QuiverSys.typeDQ, PosRoots.typeDQArr] at h0
        rw [if_pos ⟨hk, hfm1_S⟩] at h0
        by_cases hkeq : k.val = f
        · rw [if_pos hkeq]
          rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hkeq, by omega⟩] at h0
          exact h0
        · rw [if_neg hkeq]
          have hk1 : k.val = f + 1 := by omega
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_pos ⟨hk1, by omega⟩] at h0
          exact h0
      let nb_other : Bool := decide (k.val = f)
      let sel : Bool := if k.val = f then decide (o w.val.b.val = o f) else decide (o w.val.b.val = o (f + 1))
      let r₁_raw : PosRoots.RootD' f :=
        if sel then ⟨w.val.a, ⟨f + 1, by omega⟩, by change w.val.a.val < f + 1; omega, nb_other⟩
        else ⟨w.val.b, ⟨f + 1, by omega⟩, by change w.val.b.val < f + 1; omega, nb_other⟩
      let r₂_raw : PosRoots.RootD' f :=
        if sel then ⟨w.val.b, ⟨f, by omega⟩, hbf_lt, true⟩
        else ⟨w.val.a, ⟨f, by omega⟩, by change w.val.a.val < f; omega, true⟩
      have hsupp_sub : ∀ (u : PosRoots.RootD' f),
          (∀ i : Fin (f + 2), i = k → PosRoots.vecD u i = 0) →
          (∀ i : Fin (f + 2), PosRoots.vecD u i ≠ 0 → PosRoots.vecD w.val i ≠ 0) →
          ∀ m ∉ S.erase k, PosRoots.vecD u m = 0 := by
        intro u huk huw m hm
        by_cases hmk : m = k
        · exact huk m hmk
        · by_contra hne0
          exact huw m hne0 (w.property m (fun h => hm (Finset.mem_erase.mpr ⟨hmk, h⟩)))
      have hr₁_mem : ∀ m ∉ S.erase k, PosRoots.vecD r₁_raw m = 0 := by
        apply hsupp_sub
        · intro i hik; subst hik
          dsimp only [r₁_raw, nb_other]
          cases sel
          · simp only [Bool.false_eq_true, ite_false]; rw [PosRoots.vecD_mk_flat]; dsimp only
            by_cases hkeq : i.val = f
            · simp only [hkeq, decide_true, ite_true]; split_ifs <;> omega
            · simp only [hkeq, decide_false, Bool.false_eq_true, ite_false]; split_ifs <;> omega
          · simp only [ite_true]; rw [PosRoots.vecD_mk_flat]; dsimp only
            by_cases hkeq : i.val = f
            · simp only [hkeq, decide_true, ite_true]; split_ifs <;> omega
            · simp only [hkeq, decide_false, Bool.false_eq_true, ite_false]; split_ifs <;> omega
        · intro i hi
          dsimp only [r₁_raw, nb_other] at hi
          rw [PosRoots.vecD_flat, if_pos (by omega : w.val.b.val ≤ f), hnb_f, if_neg Bool.false_ne_true]
          by_cases hs : sel = true
          · rw [if_pos hs, PosRoots.vecD_mk_flat] at hi; dsimp only at hi
            by_cases hkeq : k.val = f
            · simp only [hkeq, decide_true, ite_true] at hi; split_ifs at hi ⊢ <;> omega
            · simp only [hkeq, decide_false, Bool.false_eq_true, ite_false] at hi; split_ifs at hi ⊢ <;> omega
          · rw [if_neg hs, PosRoots.vecD_mk_flat] at hi; dsimp only at hi
            by_cases hkeq : k.val = f
            · simp only [hkeq, decide_true, ite_true] at hi; split_ifs at hi ⊢ <;> omega
            · simp only [hkeq, decide_false, Bool.false_eq_true, ite_false] at hi; split_ifs at hi ⊢ <;> omega
      have hr₂_mem : ∀ m ∉ S.erase k, PosRoots.vecD r₂_raw m = 0 := by
        apply hsupp_sub
        · intro i hik; subst hik
          dsimp only [r₂_raw]
          by_cases hs : sel = true
          · rw [if_pos hs, PosRoots.vecD_mk_flat]; dsimp only
            rw [if_pos (le_refl f), if_pos rfl]; split_ifs <;> omega
          · rw [if_neg hs, PosRoots.vecD_mk_flat]; dsimp only
            rw [if_pos (le_refl f), if_pos rfl]; split_ifs <;> omega
        · intro i hi
          dsimp only [r₂_raw] at hi
          rw [PosRoots.vecD_flat, if_pos (by omega : w.val.b.val ≤ f), hnb_f, if_neg Bool.false_ne_true]
          by_cases hs : sel = true
          · rw [if_pos hs, PosRoots.vecD_mk_flat] at hi; dsimp only at hi
            rw [if_pos (le_refl f), if_pos rfl] at hi; split_ifs at hi ⊢ <;> omega
          · rw [if_neg hs, PosRoots.vecD_mk_flat] at hi; dsimp only at hi
            rw [if_pos (le_refl f), if_pos rfl] at hi; split_ifs at hi ⊢ <;> omega
      let r₁ : QuiverSys.SubRoot f (S.erase k) := ⟨r₁_raw, hr₁_mem⟩
      let r₂ : QuiverSys.SubRoot f (S.erase k) := ⟨r₂_raw, hr₂_mem⟩
      refine ⟨[r₁, r₂], fun y hyk => ?_⟩
      have hw_eq : w.val = ⟨w.val.a, w.val.b, w.val.lt, false⟩ := by
        cases w with | mk wr hwp =>
        cases wr with | mk a b lt nb =>
        dsimp only at hnb_f; subst hnb_f; rfl
      have hsf := sign_fork_two hf o k hkf hosink w.val.a w.val.b w.val.lt hbf_lt y.val hyk
      simp only [List.map, List.sum_cons, List.sum_nil, add_zero, List.mem_cons, List.not_mem_nil, or_false]
      change TreeQuiver.bilin Q (PosRoots.vecD w.val) (PosRoots.vecD y.val) =
          TreeQuiver.bilin Q (PosRoots.vecD r₁_raw) (PosRoots.vecD y.val) +
          TreeQuiver.bilin Q (PosRoots.vecD r₂_raw) (PosRoots.vecD y.val) ∧
        (TreeQuiver.bilin Q (PosRoots.vecD w.val) (PosRoots.vecD y.val) ≤ 0 →
          ∀ r₀, r₀ = r₁ ∨ r₀ = r₂ →
            TreeQuiver.bilin Q (PosRoots.vecD (inclSubRoot k r₀).val) (PosRoots.vecD y.val) ≤ 0)
      rw [heul_Q₀ w.val w.property y,
          heul_Q₀ r₁_raw (inclSubRoot k r₁).property y,
          heul_Q₀ r₂_raw (inclSubRoot k r₂).property y, hw_eq]
      refine ⟨hsf.1, fun hle r₀ hr₀ => ?_⟩
      rcases hr₀ with rfl | rfl
      · rw [show (inclSubRoot k r₁).val = r₁_raw from rfl,
            heul_Q₀ r₁_raw (inclSubRoot k r₁).property y]
        exact (hsf.2 hle).1
      · rw [show (inclSubRoot k r₂).val = r₂_raw from rfl,
            heul_Q₀ r₂_raw (inclSubRoot k r₂).property y]
        exact (hsf.2 hle).2

private lemma split_sink_stem {f : ℕ} (hf : 0 < f) (o : ℕ → Bool)
    {S : Finset (Fin (f + 2))} (k : Fin (f + 2)) (hk : k ∈ S) (hkf : k.val < f)
    (hks : TreeQuiver.isSink (QuiverSys.restrictQ S (QuiverSys.typeDQ f o)) k)
    (w : QuiverSys.SubRoot f S) (hwpos : 0 < PosRoots.vecD w.val k)
    (_hwne : w ≠ QuiverSys.simpleSubRoot k hk) :
    ∃ L : List (QuiverSys.SubRoot f (S.erase k)),
      ∀ y : QuiverSys.SubRoot f S, PosRoots.vecD y.val k = 0 →
        subEul (QuiverSys.restrictQ S (QuiverSys.typeDQ f o)) w y =
          (L.map (fun r₀ => subEul (QuiverSys.restrictQ S (QuiverSys.typeDQ f o))
            (inclSubRoot k r₀) y)).sum ∧
        (subEul (QuiverSys.restrictQ S (QuiverSys.typeDQ f o)) w y ≤ 0 →
          ∀ r₀ ∈ L, subEul (QuiverSys.restrictQ S (QuiverSys.typeDQ f o))
            (inclSubRoot k r₀) y ≤ 0) := by
  let Q := QuiverSys.restrictQ S (QuiverSys.typeDQ f o)
  let Q₀ := QuiverSys.typeDQ f o
  have hk_lt := k.isLt
  have ha_lt : w.val.a.val < w.val.b.val := w.val.lt
  have hb_lt := w.val.b.isLt
  have heul_Q₀ : ∀ (u : PosRoots.RootD' f), (∀ m ∉ S, PosRoots.vecD u m = 0) →
      ∀ (y : QuiverSys.SubRoot f S),
        TreeQuiver.bilin Q (PosRoots.vecD u) (PosRoots.vecD y.val) =
          TreeQuiver.bilin Q₀ (PosRoots.vecD u) (PosRoots.vecD y.val) := by
    intro u hu y
    dsimp only [Q, Q₀, TreeQuiver.bilin, TreeQuiver.eulMat, QuiverSys.restrictQ]
    apply Finset.sum_congr rfl; intro i _
    by_cases hi : i ∈ S
    · apply Finset.sum_congr rfl; intro j _
      by_cases hj : j ∈ S
      · simp [hi, hj]
      · simp [y.property j hj]
    · simp [hu i hi]
  have hsupp_sub : ∀ (u : PosRoots.RootD' f),
      (∀ i : Fin (f + 2), i = k → PosRoots.vecD u i = 0) →
      (∀ i : Fin (f + 2), PosRoots.vecD u i ≠ 0 → PosRoots.vecD w.val i ≠ 0) →
      ∀ m ∉ S.erase k, PosRoots.vecD u m = 0 := by
    intro u huk huw m hm
    by_cases hmk : m = k
    · exact huk m hmk
    · by_contra hne0
      exact huw m hne0 (w.property m (fun h => hm (Finset.mem_erase.mpr ⟨hmk, h⟩)))
  have hy_cases : ∀ y : QuiverSys.SubRoot f S, PosRoots.vecD y.val k = 0 →
      (y.val.b.val ≤ k.val ∧ y.val.negB = true) ∨ k.val < y.val.a.val := by
    intro y hyk
    have hya_lt : y.val.a.val < y.val.b.val := y.val.lt
    rw [PosRoots.vecD_flat] at hyk
    by_cases h1 : y.val.b.val ≤ f <;> cases hnb : y.val.negB
    · rw [if_pos h1, hnb, if_neg Bool.false_ne_true] at hyk; split_ifs at hyk <;> omega
    · rw [if_pos h1, hnb, if_pos rfl] at hyk
      by_cases h2 : y.val.a.val ≤ k.val
      · left; refine ⟨?_, rfl⟩; split_ifs at hyk <;> omega
      · right; omega
    · rw [if_neg h1, hnb, if_neg Bool.false_ne_true] at hyk; split_ifs at hyk <;> omega
    · rw [if_neg h1, hnb, if_pos rfl] at hyk; split_ifs at hyk <;> omega
  have hex_left : ∃ LL : List (QuiverSys.SubRoot f (S.erase k)),
      (∀ r ∈ LL, r.val.b.val ≤ k.val ∧ r.val.negB = true) ∧
      (∀ i : Fin (f + 2), (LL.map (fun r => PosRoots.vecD r.val i)).sum =
        if i.val < k.val then PosRoots.vecD w.val i else 0) ∧
      (∀ y : QuiverSys.SubRoot f S, y.val.b.val ≤ k.val ∧ y.val.negB = true →
        (LL.map (fun r => subEul Q (inclSubRoot k r) y)).sum ≤ 0 →
        ∀ r ∈ LL, subEul Q (inclSubRoot k r) y ≤ 0) := by
    by_cases h1 : w.val.a < k
    · have ha_k : w.val.a.val < k.val := h1
      let rL₁_raw : PosRoots.RootD' f := ⟨w.val.a, k, h1, true⟩
      have hrL₁_mem : ∀ m ∉ S.erase k, PosRoots.vecD rL₁_raw m = 0 := by
        apply hsupp_sub
        · intro i hik; rw [hik]; dsimp only [rL₁_raw]; rw [PosRoots.vecD_mk_flat]
          rw [if_pos (by omega : k.val ≤ f), if_pos rfl]; split_ifs <;> omega
        · intro i hi; dsimp only [rL₁_raw] at hi
          have hi_lt := i.isLt
          rw [PosRoots.vecD_mk_flat, if_pos (by omega : k.val ≤ f), if_pos rfl] at hi
          have hpos' := hwpos; rw [PosRoots.vecD_flat] at hpos' ⊢
          cases hnb : w.val.negB <;> by_cases hbf : w.val.b.val ≤ f <;>
            (rw [hnb] at hpos';
             simp only [hbf, Bool.false_eq_true, ite_true, ite_false] at hpos' hi ⊢;
             split_ifs at hpos' hi ⊢ <;> omega)
      let rL₁ : QuiverSys.SubRoot f (S.erase k) := ⟨rL₁_raw, hrL₁_mem⟩
      by_cases h2 : w.val.b < k ∧ w.val.negB = false
      · have hb_k : w.val.b.val < k.val := h2.1
        let rL₂_raw : PosRoots.RootD' f := ⟨w.val.b, k, h2.1, true⟩
        have hrL₂_mem : ∀ m ∉ S.erase k, PosRoots.vecD rL₂_raw m = 0 := by
          apply hsupp_sub
          · intro i hik; rw [hik]; dsimp only [rL₂_raw]; rw [PosRoots.vecD_mk_flat]
            rw [if_pos (by omega : k.val ≤ f), if_pos rfl]; split_ifs <;> omega
          · intro i hi; dsimp only [rL₂_raw] at hi
            rw [PosRoots.vecD_mk_flat, if_pos (by omega : k.val ≤ f), if_pos rfl] at hi
            rw [PosRoots.vecD_flat, if_pos (by omega : w.val.b.val ≤ f), h2.2, if_neg Bool.false_ne_true]
            split_ifs at hi ⊢ <;> omega
        let rL₂ : QuiverSys.SubRoot f (S.erase k) := ⟨rL₂_raw, hrL₂_mem⟩
        have hkm1_S : (⟨k.val - 1, by omega⟩ : Fin (f + 2)) ∈ S := by
          by_contra hns
          have h0 := w.property ⟨k.val - 1, by omega⟩ hns
          rw [PosRoots.vecD_flat, if_pos (by omega : w.val.b.val ≤ f), h2.2,
              if_neg Bool.false_ne_true] at h0
          dsimp only at h0; split_ifs at h0 <;> omega
        have hok : o k.val = false := by
          have h0 := hks ⟨k.val - 1, by omega⟩
          dsimp only [Q, QuiverSys.restrictQ, QuiverSys.typeDQ, PosRoots.typeDQArr] at h0
          rw [if_pos ⟨hk, hkm1_S⟩, if_pos ⟨by omega, hkf⟩] at h0
          exact h0
        refine ⟨[rL₁, rL₂], ?_, ?_, ?_⟩
        · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> exact ⟨le_rfl, rfl⟩
        · intro i; simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
          dsimp only [rL₁, rL₂, rL₁_raw, rL₂_raw]
          rw [PosRoots.vecD_mk_flat, PosRoots.vecD_mk_flat, PosRoots.vecD_flat,
              if_pos (by omega : k.val ≤ f), if_pos (by omega : w.val.b.val ≤ f), h2.2]
          simp only [Bool.false_eq_true, ite_true, ite_false]
          split_ifs <;> omega
        · intro y hy hsum r hr
          simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hsum
          dsimp only [subEul, inclSubRoot] at hsum ⊢
          rw [heul_Q₀ rL₁_raw (inclSubRoot k rL₁).property y,
              heul_Q₀ rL₂_raw (inclSubRoot k rL₂).property y] at hsum
          have hsl := sign_left_two hf o k hkf hok w.val.a w.val.b w.val.lt h2.1 y.val hy hsum
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · rw [heul_Q₀ rL₁_raw (inclSubRoot k rL₁).property y]; exact hsl.1
          · rw [heul_Q₀ rL₂_raw (inclSubRoot k rL₂).property y]; exact hsl.2
      · refine ⟨[rL₁], ?_, ?_, ?_⟩
        · intro r hr; rw [List.mem_singleton.mp hr]; exact ⟨le_rfl, rfl⟩
        · intro i; simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
          dsimp only [rL₁, rL₁_raw]
          have hpos' := hwpos
          rw [PosRoots.vecD_mk_flat, if_pos (by omega : k.val ≤ f), if_pos rfl]
          rw [PosRoots.vecD_flat] at hpos' ⊢
          have hbk : k.val ≤ w.val.b.val := by
            by_cases hlt_bk : w.val.b < k
            · have hnbt : w.val.negB = true := by
                cases hnb : w.val.negB
                · exact absurd ⟨hlt_bk, hnb⟩ h2
                · rfl
              rw [if_pos (by omega : w.val.b.val ≤ f), hnbt, if_pos rfl] at hpos'
              have : w.val.b.val < k.val := hlt_bk
              split_ifs at hpos' <;> omega
            · change ¬(w.val.b.val < k.val) at hlt_bk; omega
          by_cases hbf : w.val.b.val ≤ f <;> cases hnb : w.val.negB <;>
            (simp only [hbf, Bool.false_eq_true, eq_self, ite_true, ite_false];
             split_ifs <;> omega)
        · intro _ _ hsum r hr
          simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hsum
          rw [List.mem_singleton.mp hr]; exact hsum
    · refine ⟨[], fun _ h => absurd h List.not_mem_nil, fun i => ?_,
        fun _ _ _ _ h => absurd h List.not_mem_nil⟩
      simp only [List.map, List.sum_nil]
      change ¬(w.val.a.val < k.val) at h1
      by_cases hik : i.val < k.val
      · rw [if_pos hik, PosRoots.vecD_flat]
        by_cases hbf : w.val.b.val ≤ f <;> cases w.val.negB <;>
          (simp only [hbf, Bool.false_eq_true, eq_self, ite_true, ite_false]; split_ifs <;> omega)
      · rw [if_neg hik]
  obtain ⟨LL, hLL_prop, hLL_vec, hLL_sign⟩ := hex_left
  have hex_right : ∃ LR : List (QuiverSys.SubRoot f (S.erase k)),
      (∀ r ∈ LR, k.val < r.val.a.val) ∧
      (∀ i : Fin (f + 2), (LR.map (fun r => PosRoots.vecD r.val i)).sum =
        if k.val < i.val then PosRoots.vecD w.val i else 0) ∧
      (∀ y : QuiverSys.SubRoot f S, k.val < y.val.a.val →
        (LR.map (fun r => subEul Q (inclSubRoot k r) y)).sum ≤ 0 →
        ∀ r ∈ LR, subEul Q (inclSubRoot k r) y ≤ 0) := by
    by_cases hR1 : k.val + 1 < w.val.b.val
    · let rR₁_raw : PosRoots.RootD' f := ⟨⟨k.val + 1, by omega⟩, w.val.b, hR1, w.val.negB⟩
      have hrR₁_mem : ∀ m ∉ S.erase k, PosRoots.vecD rR₁_raw m = 0 := by
        apply hsupp_sub
        · intro i hik; rw [hik]; dsimp only [rR₁_raw]; rw [PosRoots.vecD_mk_flat]; dsimp only
          by_cases hbf : w.val.b.val ≤ f
          · rw [if_pos hbf]; cases w.val.negB
            · simp only [Bool.false_eq_true, ite_false]; split_ifs <;> omega
            · simp only [ite_true]; split_ifs <;> omega
          · rw [if_neg hbf]; cases w.val.negB
            · simp only [Bool.false_eq_true, ite_false]; split_ifs <;> omega
            · simp only [ite_true]; split_ifs <;> omega
        · intro i hi; dsimp only [rR₁_raw] at hi
          have hi_lt := i.isLt
          have hpos' := hwpos; rw [PosRoots.vecD_flat] at hpos' ⊢
          rw [PosRoots.vecD_mk_flat] at hi; dsimp only at hi
          have ha_le_k : w.val.a.val ≤ k.val := by
            by_cases hbf : w.val.b.val ≤ f <;> cases hnb : w.val.negB <;>
              (rw [hnb] at hpos';
               simp only [hbf, Bool.false_eq_true, ite_true, ite_false] at hpos';
               split_ifs at hpos' <;> omega)
          by_cases hbf : w.val.b.val ≤ f
          · rw [if_pos hbf] at hi ⊢; cases hnb : w.val.negB
            · rw [hnb] at hi; simp only [Bool.false_eq_true, ite_false] at hi ⊢; split_ifs at hi ⊢ <;> omega
            · rw [hnb] at hi; simp only [ite_true] at hi ⊢; split_ifs at hi ⊢ <;> omega
          · rw [if_neg hbf] at hi ⊢; cases hnb : w.val.negB
            · rw [hnb] at hi; simp only [Bool.false_eq_true, ite_false] at hi ⊢; split_ifs at hi ⊢ <;> omega
            · rw [hnb] at hi; simp only [ite_true] at hi ⊢; split_ifs at hi ⊢ <;> omega
      let rR₁ : QuiverSys.SubRoot f (S.erase k) := ⟨rR₁_raw, hrR₁_mem⟩
      refine ⟨[rR₁], ?_, ?_, ?_⟩
      · intro r hr; rw [List.mem_singleton.mp hr]; dsimp only [rR₁, rR₁_raw]; omega
      · intro i; simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
        have hi_lt := i.isLt
        dsimp only [rR₁, rR₁_raw]
        have hpos' := hwpos
        have ha_le_k : w.val.a.val ≤ k.val := by
          rw [PosRoots.vecD_flat] at hpos'
          by_cases hbf : w.val.b.val ≤ f <;> cases hnb : w.val.negB <;>
            (rw [hnb] at hpos';
             simp only [hbf, Bool.false_eq_true, ite_true, ite_false] at hpos';
             split_ifs at hpos' <;> omega)
        rw [PosRoots.vecD_mk_flat, PosRoots.vecD_flat]; dsimp only
        by_cases hbf : w.val.b.val ≤ f
        · rw [if_pos hbf]; cases w.val.negB
          · simp only [Bool.false_eq_true, ite_false]; split_ifs <;> omega
          · simp only [ite_true]; split_ifs <;> omega
        · rw [if_neg hbf]; cases w.val.negB
          · simp only [Bool.false_eq_true, ite_false]; split_ifs <;> omega
          · simp only [ite_true]; split_ifs <;> omega
      · intro _ _ hsum r hr
        simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hsum
        rw [List.mem_singleton.mp hr]; exact hsum
    · by_cases hR2 : w.val.negB = false
      · have hbf : w.val.b.val ≤ f := by omega
        have ha_le_k : w.val.a.val ≤ k.val := by
          have hpos' := hwpos
          rw [PosRoots.vecD_flat, if_pos hbf, hR2, if_neg Bool.false_ne_true] at hpos'
          split_ifs at hpos' <;> omega
        have hf_S : (⟨f, by omega⟩ : Fin (f + 2)) ∈ S := by
          by_contra hns
          have h0 := w.property ⟨f, by omega⟩ hns
          rw [PosRoots.vecD_flat, if_pos hbf, hR2, if_neg Bool.false_ne_true] at h0
          dsimp only at h0; split_ifs at h0 <;> omega
        have hf1_S : (⟨f + 1, by omega⟩ : Fin (f + 2)) ∈ S := by
          by_contra hns
          have h0 := w.property ⟨f + 1, by omega⟩ hns
          rw [PosRoots.vecD_flat, if_pos hbf, hR2, if_neg Bool.false_ne_true] at h0
          dsimp only at h0; split_ifs at h0 <;> omega
        let iso : Fin (f + 2) := ⟨TypeDBridge.isolated' f (f + 1) o, by
          dsimp only [TypeDBridge.isolated']; split_ifs <;> omega⟩
        have hiso_gt : k.val + 1 < iso.val := by
          dsimp only [iso, TypeDBridge.isolated']
          by_cases hk1f : k.val + 1 < f
          · split_ifs <;> omega
          · have hkeq : k.val + 1 = f := by omega
            have h0f := hks ⟨f, by omega⟩
            have h0l := hks ⟨f + 1, by omega⟩
            dsimp only [Q, QuiverSys.restrictQ, QuiverSys.typeDQ, PosRoots.typeDQArr] at h0f h0l
            rw [if_pos ⟨hk, hf_S⟩] at h0f
            rw [if_pos ⟨hk, hf1_S⟩] at h0l
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_pos ⟨hkeq, by omega⟩] at h0f
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_neg (by omega), if_pos ⟨hkeq, by omega⟩] at h0l
            have hof : o f = true := by simpa using h0l
            have hol : o (f + 1) = true := by simpa using h0f
            rw [if_pos (hof.trans hol.symm)]; omega
        let p : Fin (f + 2) := ⟨k.val + 1, by omega⟩
        have hpv : p.val = k.val + 1 := rfl
        have hlt_p : p < iso := hiso_gt
        let rR₁_raw : PosRoots.RootD' f := ⟨p, iso, hlt_p, false⟩
        let rR₂_raw : PosRoots.RootD' f := ⟨p, iso, hlt_p, true⟩
        have hiso_cases : iso.val = f ∨ iso.val = f + 1 := by
          dsimp only [iso, TypeDBridge.isolated']; split_ifs <;> omega
        have hrR₁_mem : ∀ m ∉ S.erase k, PosRoots.vecD rR₁_raw m = 0 := by
          apply hsupp_sub
          · intro i hik; rw [hik]; dsimp only [rR₁_raw]; rw [PosRoots.vecD_mk_flat, hpv]
            rcases hiso_cases with hi0 | hi1
            · rw [hi0, if_pos (le_refl f), if_neg Bool.false_ne_true]; split_ifs <;> omega
            · rw [hi1, if_neg (by omega : ¬(f + 1 ≤ f)), if_neg Bool.false_ne_true]; split_ifs <;> omega
          · intro i hi; dsimp only [rR₁_raw] at hi
            rw [PosRoots.vecD_mk_flat, hpv] at hi
            rw [PosRoots.vecD_flat, if_pos hbf, hR2, if_neg Bool.false_ne_true]
            rcases hiso_cases with hi0 | hi1
            · rw [hi0, if_pos (le_refl f), if_neg Bool.false_ne_true] at hi; split_ifs at hi ⊢ <;> omega
            · rw [hi1, if_neg (by omega : ¬(f + 1 ≤ f)), if_neg Bool.false_ne_true] at hi; split_ifs at hi ⊢ <;> omega
        have hrR₂_mem : ∀ m ∉ S.erase k, PosRoots.vecD rR₂_raw m = 0 := by
          apply hsupp_sub
          · intro i hik; rw [hik]; dsimp only [rR₂_raw]; rw [PosRoots.vecD_mk_flat, hpv]
            rcases hiso_cases with hi0 | hi1
            · rw [hi0, if_pos (le_refl f), if_pos rfl]; split_ifs <;> omega
            · rw [hi1, if_neg (by omega : ¬(f + 1 ≤ f)), if_pos rfl]; split_ifs <;> omega
          · intro i hi; dsimp only [rR₂_raw] at hi
            have hi_lt := i.isLt
            rw [PosRoots.vecD_mk_flat, hpv] at hi
            rw [PosRoots.vecD_flat, if_pos hbf, hR2, if_neg Bool.false_ne_true]
            rcases hiso_cases with hi0 | hi1
            · rw [hi0, if_pos (le_refl f), if_pos rfl] at hi; split_ifs at hi ⊢ <;> omega
            · rw [hi1, if_neg (by omega : ¬(f + 1 ≤ f)), if_pos rfl] at hi; split_ifs at hi ⊢ <;> omega
        let rR₁ : QuiverSys.SubRoot f (S.erase k) := ⟨rR₁_raw, hrR₁_mem⟩
        let rR₂ : QuiverSys.SubRoot f (S.erase k) := ⟨rR₂_raw, hrR₂_mem⟩
        refine ⟨[rR₁, rR₂], ?_, ?_, ?_⟩
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (dsimp only [rR₁, rR₂, rR₁_raw, rR₂_raw]; rw [hpv]; omega)
        · intro i; simp only [List.map, List.sum_cons, List.sum_nil, add_zero]
          have hi_lt := i.isLt
          dsimp only [rR₁, rR₂, rR₁_raw, rR₂_raw]
          rw [PosRoots.vecD_mk_flat, PosRoots.vecD_mk_flat, PosRoots.vecD_flat,
              hpv, if_pos hbf, hR2]
          rcases hiso_cases with hi0 | hi1
          · rw [hi0, if_pos (le_refl f)]; simp only [Bool.false_eq_true, ite_true, ite_false]; split_ifs <;> omega
          · rw [hi1, if_neg (by omega : ¬(f + 1 ≤ f))]; simp only [Bool.false_eq_true, ite_true, ite_false]; split_ifs <;> omega
        · intro y _ hsum r hr
          simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at hsum
          dsimp only [subEul, inclSubRoot] at hsum ⊢
          rw [heul_Q₀ rR₁_raw (inclSubRoot k rR₁).property y,
              heul_Q₀ rR₂_raw (inclSubRoot k rR₂).property y] at hsum
          have hsi := sign_iso_pair hf o p iso hlt_p rfl y.val hsum
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · rw [heul_Q₀ rR₁_raw (inclSubRoot k rR₁).property y]; exact hsi.1
          · rw [heul_Q₀ rR₂_raw (inclSubRoot k rR₂).property y]; exact hsi.2
      · have hnbt : w.val.negB = true := Bool.eq_true_of_not_eq_false hR2
        have hbf : w.val.b.val ≤ f := by omega
        refine ⟨[], fun _ h => absurd h List.not_mem_nil, fun i => ?_,
          fun _ _ _ _ h => absurd h List.not_mem_nil⟩
        simp only [List.map, List.sum_nil]
        rw [PosRoots.vecD_flat, if_pos hbf, hnbt, if_pos rfl]
        split_ifs <;> omega
  obtain ⟨LR, hLR_prop, hLR_vec, hLR_sign⟩ := hex_right
  refine ⟨LL ++ LR, fun y hyk => ?_⟩
  have hlist_bilin : ∀ (L : List (QuiverSys.SubRoot f (S.erase k))),
      (L.map (fun r₀ => subEul Q (inclSubRoot k r₀) y)).sum =
        TreeQuiver.bilin Q (fun i => (L.map (fun r₀ => PosRoots.vecD r₀.val i)).sum) (PosRoots.vecD y.val) := by
    intro L
    induction L with
    | nil =>
      simp only [List.map, List.sum_nil, TreeQuiver.bilin, zero_mul, Finset.sum_const_zero]
    | cons hd tl ih =>
      simp only [List.map, List.sum_cons]
      rw [bilin_add_left, ← ih]; rfl
  have hw_decomp : PosRoots.vecD w.val = fun i =>
      (PosRoots.vecD w.val k) * TreeQuiver.stdBasis k i +
      ((LL.map (fun r => PosRoots.vecD r.val i)).sum +
       (LR.map (fun r => PosRoots.vecD r.val i)).sum) := by
    funext i
    rw [hLL_vec i, hLR_vec i]
    dsimp only [TreeQuiver.stdBasis]
    by_cases hik : i = k
    · subst hik; simp
    · have hne : i.val ≠ k.val := fun e => hik (Fin.ext e)
      rw [if_neg hik]; split_ifs <;> omega
  have heq : subEul Q w y =
      (LL.map (fun r₀ => subEul Q (inclSubRoot k r₀) y)).sum +
      (LR.map (fun r₀ => subEul Q (inclSubRoot k r₀) y)).sum := by
    rw [hlist_bilin LL, hlist_bilin LR]
    dsimp only [subEul]
    rw [hw_decomp, bilin_add_left, bilin_sink_stdBasis_zero Q k hks _ _ hyk, zero_add, bilin_add_left]
  rw [List.map_append, List.sum_append]
  refine ⟨heq, fun hle r₀ hr₀ => ?_⟩
  rw [heq] at hle
  rcases hy_cases y hyk with hyL | hyR
  · have hR0 : ∀ r ∈ LR, subEul Q (inclSubRoot k r) y = 0 := by
      intro r hr
      dsimp only [subEul, inclSubRoot]
      rw [heul_Q₀ r.val (inclSubRoot k r).property y]
      exact (bilin_sep_stem hf o k.val hkf y.val r.val hyL (hLR_prop r hr)).2
    have hRsum : (LR.map (fun r => subEul Q (inclSubRoot k r) y)).sum = 0 := by
      apply List.sum_eq_zero; intro z hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      exact hR0 r hr
    rw [hRsum, add_zero] at hle
    rcases List.mem_append.mp hr₀ with hrL | hrR
    · exact hLL_sign y hyL hle r₀ hrL
    · rw [hR0 r₀ hrR]
  · have hL0 : ∀ r ∈ LL, subEul Q (inclSubRoot k r) y = 0 := by
      intro r hr
      dsimp only [subEul, inclSubRoot]
      rw [heul_Q₀ r.val (inclSubRoot k r).property y]
      exact (bilin_sep_stem hf o k.val hkf r.val y.val (hLL_prop r hr) hyR).1
    have hLsum : (LL.map (fun r => subEul Q (inclSubRoot k r) y)).sum = 0 := by
      apply List.sum_eq_zero; intro z hz
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
      exact hL0 r hr
    rw [hLsum, zero_add] at hle
    rcases List.mem_append.mp hr₀ with hrL | hrR
    · rw [hL0 r₀ hrL]
    · exact hLR_sign y hyR hle r₀ hrR

lemma split_sink_root {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k)
    (w : QuiverSys.SubRoot f S) (hwpos : 0 < PosRoots.vecD w.val k)
    (hwne : w ≠ QuiverSys.simpleSubRoot k hk) :
    ∃ L : List (QuiverSys.SubRoot f (S.erase k)),
      ∀ y : QuiverSys.SubRoot f S, PosRoots.vecD y.val k = 0 →
        subEul Q w y = (L.map (fun r₀ => subEul Q (inclSubRoot k r₀) y)).sum ∧
        (subEul Q w y ≤ 0 → ∀ r₀ ∈ L, subEul Q (inclSubRoot k r₀) y ≤ 0) := by
  obtain ⟨o, rfl⟩ := exists_o_of_exactAdjD hf hQ
  by_cases hkf : k.val < f
  · exact split_sink_stem hf o k hk hkf hks w hwpos hwne
  · exact split_sink_fork hf o k hk (by omega) hks w hwpos hwne

lemma sink_restrict_closed {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (_hQ : QuiverSys.exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k)
    {X : Set (QuiverSys.SubRoot f S)}
    (hX : TypeDTilting.Torsion.Closed (subH Q) X)
    (hmem : QuiverSys.simpleSubRoot k hk ∈ X) :
    TypeDTilting.Torsion.Closed (subH (QuiverSys.restrictQ (S.erase k) Q))
      (inclSubRoot k ⁻¹' X) := by
  let _ := hf
  let Q_er := QuiverSys.restrictQ (S.erase k) Q
  ext u₀
  constructor
  · intro hu₀
    change inclSubRoot k u₀ ∈ X
    rw [← hX]
    intro b hb
    have hbk : PosRoots.vecD b.val k = 0 := by
      have h1 : ¬ subH Q (QuiverSys.simpleSubRoot k hk) b := hb _ hmem
      dsimp only [subH] at h1
      rw [subEul_sink_simple_left k hk hks b] at h1
      have := QuiverSys.vecD_nonneg b.val k
      omega
    let b₀ : QuiverSys.SubRoot f (S.erase k) := ⟨b.val, fun m hm => by
      by_cases hmk : m = k
      · subst hmk; exact hbk
      · exact b.property m (fun h => hm (Finset.mem_erase.mpr ⟨hmk, h⟩))⟩
    have hb_eq : b = inclSubRoot k b₀ := Subtype.ext rfl
    have hb₀_right : b₀ ∈ TypeDTilting.Torsion.right (subH Q_er) (inclSubRoot k ⁻¹' X) := by
      intro a₀ ha₀
      dsimp only [subH]
      rw [subEul_incl_eq k a₀ b₀, ← hb_eq]
      exact hb (inclSubRoot k a₀) ha₀
    dsimp only [subH]
    rw [hb_eq, ← subEul_incl_eq k u₀ b₀]
    exact hu₀ b₀ hb₀_right
  · intro hu₀ b₀ hb₀
    exact hb₀ u₀ hu₀

lemma sink_restrict_reflect_subset {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k)
    {X₁ X₂ : Set (QuiverSys.SubRoot f S)}
    (hX₁ : TypeDTilting.Torsion.Closed (subH Q) X₁)
    (hX₂ : TypeDTilting.Torsion.Closed (subH Q) X₂)
    (hm₁ : QuiverSys.simpleSubRoot k hk ∈ X₁)
    (hm₂ : QuiverSys.simpleSubRoot k hk ∈ X₂)
    (hsub : inclSubRoot k ⁻¹' X₁ ⊆ inclSubRoot k ⁻¹' X₂) :
    X₁ ⊆ X₂ := by
  intro w hw₁
  by_cases hw_sk : w = QuiverSys.simpleSubRoot k hk
  · subst hw_sk; exact hm₂
  · by_cases hwk0 : PosRoots.vecD w.val k = 0
    · let w₀ : QuiverSys.SubRoot f (S.erase k) := ⟨w.val, fun m hm => by
        by_cases hmk : m = k
        · subst hmk; exact hwk0
        · exact w.property m (fun h => hm (Finset.mem_erase.mpr ⟨hmk, h⟩))⟩
      have hw_eq : w = inclSubRoot k w₀ := Subtype.ext rfl
      rw [hw_eq] at hw₁ ⊢
      exact hsub hw₁
    · have hwpos : 0 < PosRoots.vecD w.val k := by
        have := QuiverSys.vecD_nonneg w.val k; omega
      obtain ⟨L, hL⟩ := split_sink_root hf hQ k hk hks w hwpos hw_sk
      have hL_in_X₁ : ∀ r₀ ∈ L, inclSubRoot k r₀ ∈ X₁ := by
        intro r₀ hr₀
        rw [← hX₁]
        intro b hb
        have hbk : PosRoots.vecD b.val k = 0 := by
          have h1 := hb _ hm₁
          dsimp only [subH] at h1
          rw [subEul_sink_simple_left k hk hks b] at h1
          have := QuiverSys.vecD_nonneg b.val k; omega
        have hwb : subEul Q w b ≤ 0 := by
          have := hb w hw₁; dsimp only [subH] at this; omega
        have hrb := (hL b hbk).2 hwb r₀ hr₀
        dsimp only [subH]; omega
      have hL_in_X₂ : ∀ r₀ ∈ L, inclSubRoot k r₀ ∈ X₂ :=
        fun r₀ hr₀ => hsub (hL_in_X₁ r₀ hr₀)
      rw [← hX₂]
      intro y hy
      have hyk : PosRoots.vecD y.val k = 0 := by
        have h1 := hy _ hm₂
        dsimp only [subH] at h1
        rw [subEul_sink_simple_left k hk hks y] at h1
        have := QuiverSys.vecD_nonneg y.val k; omega
      have hsum := (hL y hyk).1
      have Hall : ∀ z ∈ L.map (fun r₀ => subEul Q (inclSubRoot k r₀) y), z ≤ 0 := by
        intro z hz
        obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hz
        have := hy (inclSubRoot k r₀) (hL_in_X₂ r₀ hr₀)
        dsimp only [subH] at this; omega
      have hlist_nonpos : ∀ (l : List ℤ), (∀ z ∈ l, z ≤ 0) → l.sum ≤ 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.sum_cons]
          have h1 := hl hd List.mem_cons_self
          have h2 := ih (fun z hz => hl z (List.mem_cons_of_mem hd hz))
          omega
      have hsum_le := hlist_nonpos _ Hall
      dsimp only [subH]
      omega

def liftSinkVertex {f : ℕ} {S : Finset (Fin (f + 2))} (k : Fin (f + 2)) (hk : k ∈ S) :
    QuiverSys.SubVertex f (S.erase k) → QuiverSys.SubVertex f S
  | .inl r₀ => .inl (QuiverSys.reflSubRoot k hk (inclSubRoot k r₀))
  | .inr j₀ => .inr ⟨j₀.val, Finset.mem_of_mem_erase j₀.property⟩

lemma inclSubRoot_ne_simple {f : ℕ} {S : Finset (Fin (f + 2))} (k : Fin (f + 2)) (hk : k ∈ S)
    (r₀ : QuiverSys.SubRoot f (S.erase k)) :
    inclSubRoot k r₀ ≠ QuiverSys.simpleSubRoot k hk := by
  intro hc
  have h1 := congrArg (fun r : QuiverSys.SubRoot f S => PosRoots.vecD r.val k) hc
  dsimp only [inclSubRoot, QuiverSys.simpleSubRoot] at h1
  rw [r₀.property k (Finset.notMem_erase k S), PosRoots.vecD_simpleD, if_pos rfl] at h1
  omega

lemma liftSinkVertex_injective {f : ℕ} {S : Finset (Fin (f + 2))} (k : Fin (f + 2)) (hk : k ∈ S) :
    Function.Injective (liftSinkVertex (f := f) (S := S) k hk) := by
  intro u v h
  rcases u with r₁ | j₁ <;> rcases v with r₂ | j₂
  · have h1 := Sum.inl.inj h
    have h2 : inclSubRoot k r₁ = inclSubRoot k r₂ := by
      rw [← reflSubRoot_invol k hk (inclSubRoot_ne_simple k hk r₁),
          ← reflSubRoot_invol k hk (inclSubRoot_ne_simple k hk r₂), h1]
    exact congrArg Sum.inl (inclSubRoot_injective k h2)
  · cases h
  · cases h
  · dsimp only [liftSinkVertex] at h
    exact congrArg Sum.inr (Subtype.ext (congrArg (fun x : {m // m ∈ S} => x.val) (Sum.inr.inj h)))

lemma subEul_refl_incl_eq {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k)
    (r₀ y₀ : QuiverSys.SubRoot f (S.erase k)) :
    subEul Q (QuiverSys.reflSubRoot k hk (inclSubRoot k r₀)) (inclSubRoot k y₀) =
      subEul (QuiverSys.restrictQ (S.erase k) Q) r₀ y₀ := by
  have hne_r := inclSubRoot_ne_simple k hk r₀
  have hne_y := inclSubRoot_ne_simple k hk y₀
  have hne_rr := reflSubRoot_ne_simple k hk hne_r
  rw [← subEul_refl_refl hf hQ k hk hks hne_rr hne_y, reflSubRoot_invol k hk hne_r]
  have hsrc : TreeQuiver.isSource (TreeQuiver.flipAt k Q) k :=
    TreeQuiver.isSource_flipAt_of_isSink Q k hks
  have hy_v : (inclSubRoot k y₀).val ≠ PosRoots.simpleD f k := fun e => hne_y (Subtype.ext e)
  have hvec := QuiverSys.vecD_reflRootD_of_exactAdjD hf hQ k hk (inclSubRoot k y₀) hy_v
  dsimp only [subEul, QuiverSys.reflSubRoot, inclSubRoot, TreeQuiver.bilin]
  apply Finset.sum_congr rfl; intro i _
  by_cases hi : i ∈ S.erase k
  · have hik : i ≠ k := Finset.ne_of_mem_erase hi
    apply Finset.sum_congr rfl; intro j _
    by_cases hj : j ∈ S.erase k
    · have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      have hjv := congrFun hvec j
      dsimp only [inclSubRoot, TreeQuiver.reflVec] at hjv
      rw [if_neg hjk] at hjv
      rw [hjv]
      dsimp only [TreeQuiver.eulMat, TreeQuiver.flipAt, QuiverSys.restrictQ]
      simp [hi, hj, hik, hjk]
    · by_cases hjk : j = k
      · subst hjk
        dsimp only [TreeQuiver.eulMat, QuiverSys.restrictQ]
        rw [if_neg hik, hsrc i, y₀.property j hj]; simp
      · have hjv := congrFun hvec j
        dsimp only [inclSubRoot, TreeQuiver.reflVec] at hjv
        rw [if_neg hjk] at hjv
        rw [hjv, y₀.property j hj]; simp
  · simp [r₀.property i hi]

noncomputable def liftSinkCluster {f : ℕ} {S : Finset (Fin (f + 2))}
    (k : Fin (f + 2)) (hk : k ∈ S)
    (F₀ : Finset (QuiverSys.SubVertex f (S.erase k))) :
    Finset (QuiverSys.SubVertex f S) :=
  insert (.inl (QuiverSys.simpleSubRoot k hk))
    (F₀.map ⟨liftSinkVertex k hk, liftSinkVertex_injective k hk⟩)

lemma liftSinkCluster_cluster {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k)
    {F₀ : Finset (QuiverSys.SubVertex f (S.erase k))}
    (hF₀ : (QuiverSys.SubSys f (S.erase k) (QuiverSys.restrictQ (S.erase k) Q)).cluster
      (S.erase k).card F₀) :
    (QuiverSys.SubSys f S Q).cluster S.card (liftSinkCluster k hk F₀) := by
  let sk := QuiverSys.simpleSubRoot k hk
  let emb : QuiverSys.SubVertex f (S.erase k) ↪ QuiverSys.SubVertex f S :=
    ⟨liftSinkVertex k hk, liftSinkVertex_injective k hk⟩
  have hnot_mem : (.inl sk : QuiverSys.SubVertex f S) ∉ F₀.map emb := by
    intro hc
    obtain ⟨v₀, _, hveq⟩ := Finset.mem_map.mp hc
    rcases v₀ with r₀ | j₀
    · exact reflSubRoot_ne_simple k hk (inclSubRoot_ne_simple k hk r₀) (Sum.inl.inj hveq)
    · cases hveq
  have hcard : (liftSinkCluster k hk F₀).card = S.card := by
    dsimp only [liftSinkCluster]
    rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_map, hF₀.1]
    exact Finset.card_erase_add_one hk
  have hrel_sk : ∀ v₀ : QuiverSys.SubVertex f (S.erase k),
      (QuiverSys.SubSys f S Q).rel (.inl sk) (liftSinkVertex k hk v₀) := by
    intro v₀
    rcases v₀ with r₀ | j₀
    · have hne_r := inclSubRoot_ne_simple k hk r₀
      have hne_rr := reflSubRoot_ne_simple k hk hne_r
      dsimp only [liftSinkVertex, QuiverSys.SubSys]
      have h1 : 0 ≤ TreeQuiver.bilin Q (PosRoots.vecD sk.val)
          (PosRoots.vecD (QuiverSys.reflSubRoot k hk (inclSubRoot k r₀)).val) := by
        change 0 ≤ subEul Q sk (QuiverSys.reflSubRoot k hk (inclSubRoot k r₀))
        rw [subEul_sink_simple_left k hk hks]
        have := QuiverSys.vecD_nonneg (QuiverSys.reflSubRoot k hk (inclSubRoot k r₀)).val k
        omega
      have h2 : 0 ≤ TreeQuiver.bilin Q
          (PosRoots.vecD (QuiverSys.reflSubRoot k hk (inclSubRoot k r₀)).val)
          (PosRoots.vecD sk.val) := by
        change 0 ≤ subEul Q (QuiverSys.reflSubRoot k hk (inclSubRoot k r₀)) sk
        rw [subEul_sink_simple_right hf hQ k hk hks hne_rr,
            reflSubRoot_invol k hk hne_r]
        have h0 : PosRoots.vecD (inclSubRoot k r₀).val k = 0 :=
          r₀.property k (Finset.notMem_erase k S)
        rw [h0]; omega
      exact ⟨h1, h2⟩
    · dsimp only [liftSinkVertex, QuiverSys.SubSys, sk, QuiverSys.simpleSubRoot]
      rw [PosRoots.vecD_simpleD, if_neg (Finset.ne_of_mem_erase j₀.property)]
  have hrel_pair : ∀ u₀ v₀ : QuiverSys.SubVertex f (S.erase k),
      (QuiverSys.SubSys f (S.erase k) (QuiverSys.restrictQ (S.erase k) Q)).rel u₀ v₀ →
      (QuiverSys.SubSys f S Q).rel (liftSinkVertex k hk u₀) (liftSinkVertex k hk v₀) := by
    intro u₀ v₀ huv
    rcases u₀ with r₁ | j₁ <;> rcases v₀ with r₂ | j₂
    · have hne1 := inclSubRoot_ne_simple k hk r₁
      have hne2 := inclSubRoot_ne_simple k hk r₂
      have hne1' := reflSubRoot_ne_simple k hk hne1
      have hne2' := reflSubRoot_ne_simple k hk hne2
      dsimp only [liftSinkVertex, QuiverSys.SubSys] at huv ⊢
      change 0 ≤ subEul Q _ _ ∧ 0 ≤ subEul Q _ _
      rw [← subEul_refl_refl hf hQ k hk hks hne1' hne2',
          ← subEul_refl_refl hf hQ k hk hks hne2' hne1',
          reflSubRoot_invol k hk hne1, reflSubRoot_invol k hk hne2]
      have heq : ∀ a₀ b₀ : QuiverSys.SubRoot f (S.erase k),
          subEul (TreeQuiver.flipAt k Q) (inclSubRoot k a₀) (inclSubRoot k b₀) =
            subEul (QuiverSys.restrictQ (S.erase k) Q) a₀ b₀ := by
        intro a₀ b₀
        dsimp only [subEul, inclSubRoot, TreeQuiver.bilin, TreeQuiver.eulMat,
          TreeQuiver.flipAt, QuiverSys.restrictQ]
        apply Finset.sum_congr rfl; intro i _
        by_cases hi : i ∈ S.erase k
        · have hik : i ≠ k := Finset.ne_of_mem_erase hi
          apply Finset.sum_congr rfl; intro j _
          by_cases hj : j ∈ S.erase k
          · have hjk : j ≠ k := Finset.ne_of_mem_erase hj
            simp [hi, hj, hik, hjk]
          · simp [b₀.property j hj]
        · simp [a₀.property i hi]
      rw [heq r₁ r₂, heq r₂ r₁]
      exact huv
    · have hne1 : (inclSubRoot k r₁).val ≠ PosRoots.simpleD f k :=
        fun e => inclSubRoot_ne_simple k hk r₁ (Subtype.ext e)
      have hjne : j₂.val ≠ k := Finset.ne_of_mem_erase j₂.property
      dsimp only [liftSinkVertex, QuiverSys.SubSys, QuiverSys.reflSubRoot] at huv ⊢
      have hv := congrFun (QuiverSys.vecD_reflRootD_of_exactAdjD hf hQ k hk (inclSubRoot k r₁) hne1) j₂.val
      rw [hv]; dsimp only [TreeQuiver.reflVec, inclSubRoot]; rw [if_neg hjne]; exact huv
    · have hne2 : (inclSubRoot k r₂).val ≠ PosRoots.simpleD f k :=
        fun e => inclSubRoot_ne_simple k hk r₂ (Subtype.ext e)
      have hjne : j₁.val ≠ k := Finset.ne_of_mem_erase j₁.property
      dsimp only [liftSinkVertex, QuiverSys.SubSys, QuiverSys.reflSubRoot] at huv ⊢
      have hv := congrFun (QuiverSys.vecD_reflRootD_of_exactAdjD hf hQ k hk (inclSubRoot k r₂) hne2) j₁.val
      rw [hv]; dsimp only [TreeQuiver.reflVec, inclSubRoot]; rw [if_neg hjne]; exact huv
    · trivial
  refine ⟨hcard, fun a ha b hb => ?_⟩
  rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
  · dsimp only [QuiverSys.SubSys]
    rw [QuiverSys.bilin_root_self hf hQ sk]; omega
  · obtain ⟨v₀, _, rfl⟩ := Finset.mem_map.mp hb'
    exact hrel_sk v₀
  · obtain ⟨u₀, _, rfl⟩ := Finset.mem_map.mp ha'
    exact (QuiverSys.SubSys_rel_symm _ _).mp (hrel_sk u₀)
  · obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_map.mp ha'
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_map.mp hb'
    exact hrel_pair u₀ v₀ (hF₀.2 u₀ hu₀ v₀ hv₀)

lemma torsionSet_liftSinkCluster {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k)
    (F₀ : Finset (QuiverSys.SubVertex f (S.erase k))) :
    QuiverSys.simpleSubRoot k hk ∈ torsionSet Q (liftSinkCluster k hk F₀) ∧
    inclSubRoot k ⁻¹' (torsionSet Q (liftSinkCluster k hk F₀)) =
      torsionSet (QuiverSys.restrictQ (S.erase k) Q) F₀ := by
  let sk := QuiverSys.simpleSubRoot k hk
  let emb : QuiverSys.SubVertex f (S.erase k) ↪ QuiverSys.SubVertex f S :=
    ⟨liftSinkVertex k hk, liftSinkVertex_injective k hk⟩
  constructor
  · refine ⟨fun x hx => ?_, fun j hj => ?_⟩
    · rcases Finset.mem_insert.mp hx with h1 | hx'
      · rw [Sum.inl.inj h1]; dsimp only [subEul]
        rw [QuiverSys.bilin_root_self hf hQ sk]; omega
      · obtain ⟨v₀, _, hveq⟩ := Finset.mem_map.mp hx'
        rcases v₀ with r₀ | j₀
        · have hx_eq := (Sum.inl.inj hveq).symm
          rw [hx_eq]
          have hne_r := inclSubRoot_ne_simple k hk r₀
          rw [subEul_sink_simple_right hf hQ k hk hks (reflSubRoot_ne_simple k hk hne_r),
              reflSubRoot_invol k hk hne_r]
          have h0 : PosRoots.vecD (inclSubRoot k r₀).val k = 0 :=
            r₀.property k (Finset.notMem_erase k S)
          rw [h0]; omega
        · cases hveq
    · rcases Finset.mem_insert.mp hj with h1 | hj'
      · cases h1
      · obtain ⟨v₀, _, hveq⟩ := Finset.mem_map.mp hj'
        rcases v₀ with r₀ | j₀
        · cases hveq
        · have hj_eq : j.val = j₀.val := congrArg Subtype.val (Sum.inr.inj hveq).symm
          dsimp only [sk, QuiverSys.simpleSubRoot]
          rw [PosRoots.vecD_simpleD, hj_eq, if_neg (Finset.ne_of_mem_erase j₀.property)]
  · ext y₀
    change inclSubRoot k y₀ ∈ torsionSet Q (liftSinkCluster k hk F₀) ↔ _
    constructor
    · intro hy
      refine ⟨fun r₀ hr₀ => ?_, fun j₀ hj₀ => ?_⟩
      · have hmem : (.inl (QuiverSys.reflSubRoot k hk (inclSubRoot k r₀)) : QuiverSys.SubVertex f S) ∈
            liftSinkCluster k hk F₀ :=
          Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨.inl r₀, hr₀, rfl⟩)
        have h1 := hy.1 _ hmem
        rwa [subEul_refl_incl_eq hf hQ k hk hks r₀ y₀] at h1
      · have hmem : (.inr ⟨j₀.val, Finset.mem_of_mem_erase j₀.property⟩ : QuiverSys.SubVertex f S) ∈
            liftSinkCluster k hk F₀ :=
          Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨.inr j₀, hj₀, rfl⟩)
        exact hy.2 _ hmem
    · intro hy₀
      refine ⟨fun x hx => ?_, fun j hj => ?_⟩
      · rcases Finset.mem_insert.mp hx with h1 | hx'
        · rw [Sum.inl.inj h1, subEul_sink_simple_left k hk hks]
          have h0 : PosRoots.vecD (inclSubRoot k y₀).val k = 0 :=
            y₀.property k (Finset.notMem_erase k S)
          rw [h0]; omega
        · obtain ⟨v₀, hv₀, hveq⟩ := Finset.mem_map.mp hx'
          rcases v₀ with r₀ | j₀
          · rw [← Sum.inl.inj hveq, subEul_refl_incl_eq hf hQ k hk hks r₀ y₀]
            exact hy₀.1 r₀ hv₀
          · cases hveq
      · rcases Finset.mem_insert.mp hj with h1 | hj'
        · cases h1
        · obtain ⟨v₀, hv₀, hveq⟩ := Finset.mem_map.mp hj'
          rcases v₀ with r₀ | j₀
          · cases hveq
          · have hj_eq : j.val = j₀.val := congrArg Subtype.val (Sum.inr.inj hveq).symm
            rw [hj_eq]; exact hy₀.2 j₀ hv₀

lemma torsionSet_surjective {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    {X : Set (QuiverSys.SubRoot f S)}
    (hX : TypeDTilting.Torsion.Closed (subH Q) X) :
    ∃ F : Finset (QuiverSys.SubVertex f S),
      (QuiverSys.SubSys f S Q).cluster S.card F ∧ torsionSet Q F = X := by
  have outer : ∀ (c : ℕ) (S : Finset (Fin (f + 2))), S.card = c →
      ∀ (Q : TreeQuiver.FinQuiver (f + 2)), QuiverSys.exactAdjD f S Q →
      ∀ (X : Set (QuiverSys.SubRoot f S)), TypeDTilting.Torsion.Closed (subH Q) X →
        ∃ F : Finset (QuiverSys.SubVertex f S),
          (QuiverSys.SubSys f S Q).cluster S.card F ∧ torsionSet Q F = X := by
    intro c
    induction c with
    | zero =>
      intro S hSc Q hQ X _
      have hSe : S = ∅ := Finset.card_eq_zero.mp hSc
      subst hSe
      have hempty : IsEmpty (QuiverSys.SubRoot f ∅) := by
        refine ⟨fun r => ?_⟩
        have hself := QuiverSys.bilin_root_self hf hQ r
        have h0 : TreeQuiver.bilin Q (PosRoots.vecD r.val) (PosRoots.vecD r.val) = 0 := by
          dsimp only [TreeQuiver.bilin]
          apply Finset.sum_eq_zero; intro i _
          rw [r.property i (Finset.notMem_empty i)]
          simp
        omega
      refine ⟨∅, ⟨by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩, ?_⟩
      ext r; exact hempty.elim r
    | succ c ih_c =>
      intro S hSc
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      have inner : ∀ (d : ℕ) (Q : TreeQuiver.FinQuiver (f + 2)), QuiverSys.exactAdjD f S Q →
          ∀ (X : Set (QuiverSys.SubRoot f S)), TypeDTilting.Torsion.Closed (subH Q) X →
          Fintype.card (QuiverSys.SubRoot f S) - (Set.toFinset X).card ≤ d →
          ∃ F : Finset (QuiverSys.SubVertex f S),
            (QuiverSys.SubSys f S Q).cluster S.card F ∧ torsionSet Q F = X := by
        intro d
        induction d with
        | zero =>
          intro Q hQ X hX hd
          obtain ⟨k, hk, hks_S⟩ := QuiverSys.subAdjD_acyc hf (QuiverSys.subAdjD_of_exactAdjD hQ) S hSne
          have hks : TreeQuiver.isSink Q k := by
            intro j
            by_cases hj : j ∈ S
            · exact hks_S j hj
            · cases h : Q.arr k j
              · rfl
              · exact absurd (hQ.1 k j h).2 hj
          have hmem : QuiverSys.simpleSubRoot k hk ∈ X := by
            have hcard_eq : (Set.toFinset X).card = Fintype.card (QuiverSys.SubRoot f S) := by
              have hle := Finset.card_le_univ (Set.toFinset X)
              omega
            have huniv : Set.toFinset X = Finset.univ :=
              Finset.eq_univ_of_card (Set.toFinset X) hcard_eq
            exact Set.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ _)
          let Q_er := QuiverSys.restrictQ (S.erase k) Q
          have hQ_er : QuiverSys.exactAdjD f (S.erase k) Q_er :=
            exactAdjD_restrict_subset (Finset.erase_subset k S) hQ
          have hSc' : (S.erase k).card = c := by
            have := Finset.card_erase_add_one hk; omega
          obtain ⟨F₀, hF₀_cl, hF₀_eq⟩ := ih_c (S.erase k) hSc' Q_er hQ_er
            (inclSubRoot k ⁻¹' X) (sink_restrict_closed hf hQ k hk hks hX hmem)
          refine ⟨liftSinkCluster k hk F₀, liftSinkCluster_cluster hf hQ k hk hks hF₀_cl, ?_⟩
          obtain ⟨hsk_F, hpre_F⟩ := torsionSet_liftSinkCluster hf hQ k hk hks F₀
          have hF_closed := torsionSet_closed hf hQ (liftSinkCluster k hk F₀)
          rw [hF₀_eq] at hpre_F
          exact Set.Subset.antisymm
            (sink_restrict_reflect_subset hf hQ k hk hks hF_closed hX hsk_F hmem hpre_F.le)
            (sink_restrict_reflect_subset hf hQ k hk hks hX hF_closed hmem hsk_F hpre_F.ge)
        | succ d ih_d =>
          intro Q hQ X hX hd
          obtain ⟨k, hk, hks_S⟩ := QuiverSys.subAdjD_acyc hf (QuiverSys.subAdjD_of_exactAdjD hQ) S hSne
          have hks : TreeQuiver.isSink Q k := by
            intro j
            by_cases hj : j ∈ S
            · exact hks_S j hj
            · cases h : Q.arr k j
              · rfl
              · exact absurd (hQ.1 k j h).2 hj
          by_cases hmem : QuiverSys.simpleSubRoot k hk ∈ X
          · let Q_er := QuiverSys.restrictQ (S.erase k) Q
            have hQ_er : QuiverSys.exactAdjD f (S.erase k) Q_er :=
              exactAdjD_restrict_subset (Finset.erase_subset k S) hQ
            have hSc' : (S.erase k).card = c := by
              have := Finset.card_erase_add_one hk; omega
            obtain ⟨F₀, hF₀_cl, hF₀_eq⟩ := ih_c (S.erase k) hSc' Q_er hQ_er
              (inclSubRoot k ⁻¹' X) (sink_restrict_closed hf hQ k hk hks hX hmem)
            refine ⟨liftSinkCluster k hk F₀, liftSinkCluster_cluster hf hQ k hk hks hF₀_cl, ?_⟩
            obtain ⟨hsk_F, hpre_F⟩ := torsionSet_liftSinkCluster hf hQ k hk hks F₀
            have hF_closed := torsionSet_closed hf hQ (liftSinkCluster k hk F₀)
            rw [hF₀_eq] at hpre_F
            exact Set.Subset.antisymm
              (sink_restrict_reflect_subset hf hQ k hk hks hF_closed hX hsk_F hmem hpre_F.le)
              (sink_restrict_reflect_subset hf hQ k hk hks hX hF_closed hmem hsk_F hpre_F.ge)
          · let sk := QuiverSys.simpleSubRoot k hk
            let Q' := TreeQuiver.flipAt k Q
            let X' := phiSink k hk X
            have hQ' := QuiverSys.exactAdjD_flipAt k hQ
            have hX' := phiSink_closed hf hQ k hk hks hX hmem
            have hcard_X' : (Set.toFinset X').card = (Set.toFinset X).card + 1 := by
              have hto : Set.toFinset X' =
                  insert sk ((Set.toFinset X).image (QuiverSys.reflSubRoot k hk)) := by
                ext r
                simp only [Finset.mem_insert, Finset.mem_image, Set.mem_toFinset]
                dsimp only [X', sk, phiSink]
                simp only [Set.mem_insert_iff, Set.mem_image]
              have hnot_img : sk ∉ (Set.toFinset X).image (QuiverSys.reflSubRoot k hk) := by
                intro hc
                obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hc
                have hnea : a ≠ sk := fun e => hmem (by
                  dsimp only [sk] at e; rw [← e]; exact Set.mem_toFinset.mp ha)
                exact reflSubRoot_ne_simple k hk hnea haeq
              have hinj : Set.InjOn (QuiverSys.reflSubRoot k hk) (Set.toFinset X : Set (QuiverSys.SubRoot f S)) := by
                intro a ha b hb hab
                have hnea : a ≠ sk := fun e => hmem (by
                  dsimp only [sk] at e; rw [← e]; exact Set.mem_toFinset.mp ha)
                have hneb : b ≠ sk := fun e => hmem (by
                  dsimp only [sk] at e; rw [← e]; exact Set.mem_toFinset.mp hb)
                rw [← reflSubRoot_invol k hk hnea, ← reflSubRoot_invol k hk hneb, hab]
              rw [hto, Finset.card_insert_of_notMem hnot_img, Finset.card_image_of_injOn hinj]
            have hle_univ := Finset.card_le_univ (Set.toFinset X')
            obtain ⟨F', hF'_cl, hF'_eq⟩ := ih_d Q' hQ' X' hX' (by omega)
            let se := QuiverSys.sinkRelEquiv hf hQ k hk hks
            let F := F'.map se.equiv.toEmbedding
            have hF_map : F.map se.equiv.toEmbedding = F' := by
              ext v
              simp only [F, Finset.mem_map, Equiv.coe_toEmbedding]
              constructor
              · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
                have : se.equiv (se.equiv w) = w := QuiverSys.sinkMap_invol k hk w
                rwa [this]
              · intro hv
                exact ⟨se.equiv v, ⟨v, hv, rfl⟩, QuiverSys.sinkMap_invol k hk v⟩
            have hF_cl : (QuiverSys.SubSys f S Q).cluster S.card F :=
              (se.map_cluster S.card F).mp (by rw [hF_map]; exact hF'_cl)
            have hnot_F : (.inl sk : QuiverSys.SubVertex f S) ∉ F := by
              intro hc
              have hinr : (.inr ⟨k, hk⟩ : QuiverSys.SubVertex f S) ∈ F' := by
                rw [← hF_map]
                refine Finset.mem_map.mpr ⟨.inl sk, hc, ?_⟩
                change QuiverSys.sinkMap k hk (.inl sk) = .inr ⟨k, hk⟩
                simp [QuiverSys.sinkMap, sk, QuiverSys.simpleSubRoot]
              have hsk_X' : sk ∈ torsionSet Q' F' := by rw [hF'_eq]; exact Or.inl rfl
              have h0 := hsk_X'.2 ⟨k, hk⟩ hinr
              dsimp only [sk, QuiverSys.simpleSubRoot] at h0
              rw [PosRoots.vecD_simpleD, if_pos rfl] at h0; omega
            have hnot_TF : sk ∉ torsionSet Q F := by
              intro hsk_TF
              apply hnot_F
              rw [← incSet_torsionSet_eq hf hQ hF_cl]
              simp only [incSet, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨hsk_TF, fun y _ => ?_⟩
              rw [subEul_sink_simple_left k hk hks y]
              have := QuiverSys.vecD_nonneg y.val k; omega
            have hflip := torsionSet_flipAt_sink hf hQ k hk hks hnot_F
            change torsionSet Q' (F.map se.equiv.toEmbedding) = phiSink k hk (torsionSet Q F) at hflip
            rw [hF_map, hF'_eq] at hflip
            refine ⟨F, hF_cl, ?_⟩
            rw [← psiSink_phiSink k hk hnot_TF, ← hflip, psiSink_phiSink k hk hmem]
      exact fun Q hQ X hX => inner (Fintype.card (QuiverSys.SubRoot f S) - (Set.toFinset X).card)
        Q hQ X hX le_rfl
  exact outer S.card S rfl Q hQ X hX

lemma nat_card_split2 {α : Type*} [Finite α] (P P₁ P₂ : α → Prop)
    (hiff : ∀ x, P x ↔ P₁ x ∨ P₂ x) (hdisj : ∀ x, ¬ (P₁ x ∧ P₂ x)) :
    Nat.card {x : α // P x} = Nat.card {x : α // P₁ x} + Nat.card {x : α // P₂ x} := by
  rw [← Nat.card_sum]
  apply Nat.card_congr
  exact
    { toFun := fun ⟨x, hx⟩ =>
        if h1 : P₁ x then .inl ⟨x, h1⟩
        else .inr ⟨x, ((hiff x).mp hx).resolve_left h1⟩
      invFun := fun s =>
        match s with
        | .inl ⟨x, h1⟩ => ⟨x, (hiff x).mpr (Or.inl h1)⟩
        | .inr ⟨x, h2⟩ => ⟨x, (hiff x).mpr (Or.inr h2)⟩
      left_inv := fun ⟨x, _⟩ => by
        dsimp only; split_ifs <;> rfl
      right_inv := fun s => by
        rcases s with ⟨x, h1⟩ | ⟨x, h2⟩
        · dsimp only; rw [dif_pos h1]
        · dsimp only; rw [dif_neg (fun h1 => hdisj x ⟨h1, h2⟩)] }

lemma nat_card_of_isEmpty {α : Type*} (h : IsEmpty α) : Nat.card α = 0 := by
  have e : α ≃ Fin 0 :=
    { toFun := fun x => h.elim x
      invFun := fun i => Fin.elim0 i
      left_inv := fun x => h.elim x
      right_inv := fun i => Fin.elim0 i }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma nat_card_finset_sum {α ι : Type*} [Finite α] [DecidableEq ι]
    (s : Finset ι) (P : α → Prop) (F : ι → α → Prop)
    (hiff : ∀ x, P x ↔ ∃ i ∈ s, F i x)
    (hdisj : ∀ i₁ ∈ s, ∀ i₂ ∈ s, i₁ ≠ i₂ → ∀ x, ¬ (F i₁ x ∧ F i₂ x)) :
    Nat.card {x : α // P x} = ∑ i ∈ s, Nat.card {x : α // F i x} := by
  induction s using Finset.cons_induction generalizing P with
  | empty =>
    rw [Finset.sum_empty]
    exact nat_card_of_isEmpty ⟨fun ⟨x, hx⟩ => by
      obtain ⟨_, hi, _⟩ := (hiff x).mp hx
      exact Finset.notMem_empty _ hi⟩
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    have hsplit := nat_card_split2 P (F a) (fun x => ∃ i ∈ s, F i x)
      (fun x => by
        rw [hiff x]
        exact ⟨fun ⟨i, hi, hF⟩ => (Finset.mem_cons.mp hi).elim (fun e => Or.inl (e ▸ hF))
                 (fun his => Or.inr ⟨i, his, hF⟩),
               fun h => h.elim (fun hFa => ⟨a, Finset.mem_cons_self a s, hFa⟩)
                 (fun ⟨i, his, hF⟩ => ⟨i, Finset.mem_cons_of_mem his, hF⟩)⟩)
      (fun x ⟨hFa, i, his, hFi⟩ =>
        hdisj a (Finset.mem_cons_self a s) i (Finset.mem_cons_of_mem his)
          (fun e => ha (e ▸ his)) x ⟨hFa, hFi⟩)
    rw [hsplit, ih (fun x => ∃ i ∈ s, F i x) (fun _ => Iff.rfl)
      (fun i₁ h₁ i₂ h₂ hne => hdisj i₁ (Finset.mem_cons_of_mem h₁) i₂ (Finset.mem_cons_of_mem h₂) hne)]

lemma nat_card_pair_split3 {β : Type*} [Finite β] [DecidableEq β]
    (P : Finset β × Finset β → Prop) (hsub : ∀ p, P p → p.1 ⊆ p.2) (s : β) :
    Nat.card {p : Finset β × Finset β // P p} =
      Nat.card {p : Finset β × Finset β // P p ∧ s ∈ p.1 ∧ s ∈ p.2} +
      Nat.card {p : Finset β × Finset β // P p ∧ s ∉ p.1 ∧ s ∉ p.2} +
      Nat.card {p : Finset β × Finset β // P p ∧ s ∉ p.1 ∧ s ∈ p.2} := by
  have h1 := nat_card_split2 P
    (fun p => P p ∧ ((s ∈ p.1 ∧ s ∈ p.2) ∨ (s ∉ p.1 ∧ s ∉ p.2)))
    (fun p => P p ∧ s ∉ p.1 ∧ s ∈ p.2)
    (fun p => by
      constructor
      · intro hp
        by_cases hs1 : s ∈ p.1
        · exact Or.inl ⟨hp, Or.inl ⟨hs1, hsub p hp hs1⟩⟩
        · by_cases hs2 : s ∈ p.2
          · exact Or.inr ⟨hp, hs1, hs2⟩
          · exact Or.inl ⟨hp, Or.inr ⟨hs1, hs2⟩⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp)
    (fun p ⟨⟨_, h12⟩, ⟨_, hn1, hm2⟩⟩ => h12.elim (fun h => hn1 h.1) (fun h => h.2 hm2))
  have h2 := nat_card_split2
    (fun p => P p ∧ ((s ∈ p.1 ∧ s ∈ p.2) ∨ (s ∉ p.1 ∧ s ∉ p.2)))
    (fun p => P p ∧ s ∈ p.1 ∧ s ∈ p.2)
    (fun p => P p ∧ s ∉ p.1 ∧ s ∉ p.2)
    (fun p => ⟨fun ⟨hp, h⟩ => h.elim (fun h1 => Or.inl ⟨hp, h1⟩) (fun h2 => Or.inr ⟨hp, h2⟩),
               fun h => h.elim (fun ⟨hp, h1⟩ => ⟨hp, Or.inl h1⟩) (fun ⟨hp, h2⟩ => ⟨hp, Or.inr h2⟩)⟩)
    (fun _ ⟨⟨_, hm1, _⟩, ⟨_, hn1, _⟩⟩ => hn1 hm1)
  rw [h1, h2]

lemma torsion_subset_close {α : Type*} (H : α → α → Prop) (U : Set α) :
    U ⊆ TypeDTilting.Torsion.close H U :=
  fun u hu _ hb => hb u hu

lemma torsion_close_mono {α : Type*} (H : α → α → Prop) {U₁ U₂ : Set α} (h : U₁ ⊆ U₂) :
    TypeDTilting.Torsion.close H U₁ ⊆ TypeDTilting.Torsion.close H U₂ :=
  fun _ hu b hb => hu b (fun a ha => hb a (h ha))

lemma torsion_closed_close {α : Type*} (H : α → α → Prop) (U : Set α) :
    TypeDTilting.Torsion.Closed H (TypeDTilting.Torsion.close H U) := by
  ext u
  exact ⟨fun hu b hb => hu b (fun x hx => hx b hb), fun hu => torsion_subset_close H _ hu⟩

lemma torsion_closed_inter {α : Type*} (H : α → α → Prop) {A B : Set α}
    (hA : TypeDTilting.Torsion.Closed H A) (hB : TypeDTilting.Torsion.Closed H B) :
    TypeDTilting.Torsion.Closed H (A ∩ B) := by
  apply Set.Subset.antisymm
  · intro u hu
    exact ⟨hA ▸ torsion_close_mono H Set.inter_subset_left hu,
           hB ▸ torsion_close_mono H Set.inter_subset_right hu⟩
  · exact torsion_subset_close H (A ∩ B)

def isClosedFin (f : ℕ) (S : Finset (Fin (f + 2))) (Q : TreeQuiver.FinQuiver (f + 2))
    (X : Finset (QuiverSys.SubRoot f S)) : Prop :=
  TypeDTilting.Torsion.Closed (subH Q) (X : Set (QuiverSys.SubRoot f S))

def isLinFin (f : ℕ) (S : Finset (Fin (f + 2))) (Q : TreeQuiver.FinQuiver (f + 2))
    (X₁ X₂ : Finset (QuiverSys.SubRoot f S)) : Prop :=
  isClosedFin f S Q X₁ ∧ isClosedFin f S Q X₂ ∧ X₁ ⊆ X₂ ∧
  ∀ ZA ZB : Finset (QuiverSys.SubRoot f S),
    isClosedFin f S Q ZA → isClosedFin f S Q ZB →
    X₁ ⊆ ZA → ZA ⊆ X₂ → X₁ ⊆ ZB → ZB ⊆ X₂ →
    ZA ⊆ ZB ∨ ZB ⊆ ZA

def suppFin {f : ℕ} (S : Finset (Fin (f + 2)))
    (X : Finset (QuiverSys.SubRoot f S)) : Finset (Fin (f + 2)) :=
  S.filter (fun j => ∃ r ∈ X, PosRoots.vecD r.val j ≠ 0)

lemma suppFin_mono {f : ℕ} {S : Finset (Fin (f + 2))}
    {X₁ X₂ : Finset (QuiverSys.SubRoot f S)} (h : X₁ ⊆ X₂) :
    suppFin S X₁ ⊆ suppFin S X₂ := by
  intro j hj
  obtain ⟨hjS, r, hr, hne⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hjS, r, h hr, hne⟩

noncomputable def clusterClosedEquiv {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q) :
    {F : Finset (QuiverSys.SubVertex f S) // (QuiverSys.SubSys f S Q).cluster S.card F} ≃
      {X : Finset (QuiverSys.SubRoot f S) // isClosedFin f S Q X} where
  toFun F := ⟨Set.toFinset (torsionSet Q F.val), by
    dsimp only [isClosedFin]; rw [Set.coe_toFinset]; exact torsionSet_closed hf hQ F.val⟩
  invFun X := ⟨incSet Q (X.val : Set (QuiverSys.SubRoot f S)), by
    have hcl : TypeDTilting.Torsion.Closed (subH Q) (X.val : Set (QuiverSys.SubRoot f S)) := X.property
    obtain ⟨F, hF, heq⟩ := torsionSet_surjective hf hQ hcl
    have hinc : incSet Q (X.val : Set (QuiverSys.SubRoot f S)) = F := by
      rw [← heq]; exact incSet_torsionSet_eq hf hQ hF
    rw [hinc]; exact hF⟩
  left_inv F := Subtype.ext (by
    dsimp only; rw [Set.coe_toFinset]; exact incSet_torsionSet_eq hf hQ F.property)
  right_inv X := Subtype.ext (by
    have hcl : TypeDTilting.Torsion.Closed (subH Q) (X.val : Set (QuiverSys.SubRoot f S)) := X.property
    obtain ⟨F, hF, heq⟩ := torsionSet_surjective hf hQ hcl
    have hinc : incSet Q (X.val : Set (QuiverSys.SubRoot f S)) = F := by
      rw [← heq]; exact incSet_torsionSet_eq hf hQ hF
    apply Finset.coe_inj.mp
    dsimp only
    rw [Set.coe_toFinset, hinc, heq])

lemma markCount_zero_iff_suppFin_eq {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (F : {F : Finset (QuiverSys.SubVertex f S) // (QuiverSys.SubSys f S Q).cluster S.card F}) :
    (QuiverSys.SubSys f S Q).markCount F.val = 0 ↔
      suppFin S (clusterClosedEquiv hf hQ F).val = S := by
  dsimp only [SysIso.Sys.markCount]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro hnomark
    apply Finset.Subset.antisymm (Finset.filter_subset _ S)
    intro j hjS
    rw [Finset.mem_filter]
    refine ⟨hjS, ?_⟩
    by_contra hall
    have hinr : (.inr ⟨j, hjS⟩ : QuiverSys.SubVertex f S) ∈ F.val := by
      rw [← incSet_torsionSet_eq hf hQ F.property]
      simp only [incSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro y hy
      by_contra hney
      exact hall ⟨y, Set.mem_toFinset.mpr hy, hney⟩
    exact hnomark hinr trivial
  · intro hsupp v hv hmv
    rcases v with _ | ⟨j, hjS⟩
    · exact absurd hmv (by simp [QuiverSys.SubSys])
    · have hj : j ∈ suppFin S (clusterClosedEquiv hf hQ F).val := hsupp.symm ▸ hjS
      obtain ⟨_, r, hr, hne⟩ := Finset.mem_filter.mp hj
      exact hne ((Set.mem_toFinset.mp hr).2 ⟨j, hjS⟩ hv)

noncomputable def rootDToUnivVertex (f : ℕ) :
    TypeDTilting.Cross.RootD f ↪ QuiverSys.SubVertex f Finset.univ where
  toFun x := .inl ⟨QuiverSys.rootDEquiv f x, fun _ hm => absurd (Finset.mem_univ _) hm⟩
  inj' _a _b h := (QuiverSys.rootDEquiv f).injective (congrArg Subtype.val (Sum.inl.inj h))

noncomputable def tiltToCluster {f : ℕ} (hf : 0 < f) (o : ℕ → Bool)
    (M : TypeDTilting.Cross.ActualTilt (f := f) o) :
    {F : Finset (QuiverSys.SubVertex f Finset.univ) //
      (QuiverSys.SubSys f Finset.univ (QuiverSys.typeDQ f o)).cluster
        (Finset.univ : Finset (Fin (f + 2))).card F ∧
      (QuiverSys.SubSys f Finset.univ (QuiverSys.typeDQ f o)).markCount F = 0} :=
  ⟨M.val.map (rootDToUnivVertex f), by
    have hcard : (M.val.map (rootDToUnivVertex f)).card =
        (Finset.univ : Finset (Fin (f + 2))).card := by
      rw [Finset.card_map, M.property.1]; simp
    refine ⟨⟨hcard, fun a ha b hb => ?_⟩, ?_⟩
    · obtain ⟨xa, hxa, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨xb, hxb, rfl⟩ := Finset.mem_map.mp hb
      change 0 ≤ TreeQuiver.bilin (QuiverSys.typeDQ f o)
          (PosRoots.vecD (QuiverSys.rootDEquiv f xa))
          (PosRoots.vecD (QuiverSys.rootDEquiv f xb)) ∧
        0 ≤ TreeQuiver.bilin (QuiverSys.typeDQ f o)
          (PosRoots.vecD (QuiverSys.rootDEquiv f xb))
          (PosRoots.vecD (QuiverSys.rootDEquiv f xa))
      rw [← QuiverSys.eul_eq_bilin hf o xa xb, ← QuiverSys.eul_eq_bilin hf o xb xa]
      exact ⟨M.property.2 xa hxa xb hxb, M.property.2 xb hxb xa hxa⟩
    · dsimp only [SysIso.Sys.markCount]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
      change ¬ False
      exact not_false⟩

noncomputable def clusterToTilt {f : ℕ} (hf : 0 < f) (o : ℕ → Bool)
    (F : {F : Finset (QuiverSys.SubVertex f Finset.univ) //
      (QuiverSys.SubSys f Finset.univ (QuiverSys.typeDQ f o)).cluster
        (Finset.univ : Finset (Fin (f + 2))).card F ∧
      (QuiverSys.SubSys f Finset.univ (QuiverSys.typeDQ f o)).markCount F = 0}) :
    TypeDTilting.Cross.ActualTilt (f := f) o :=
  let M₀ : Finset (PosRoots.RootD' f) :=
    Finset.univ.filter (fun r =>
      (.inl ⟨r, fun _ hm => absurd (Finset.mem_univ _) hm⟩ :
        QuiverSys.SubVertex f Finset.univ) ∈ F.val)
  ⟨M₀.map (QuiverSys.rootDEquiv f).symm.toEmbedding, by
    have hmap : (M₀.map (QuiverSys.rootDEquiv f).symm.toEmbedding).map
        (rootDToUnivVertex f) = F.val := by
      ext v
      simp only [M₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        change (.inl ⟨QuiverSys.rootDEquiv f ((QuiverSys.rootDEquiv f).symm r), _⟩ :
          QuiverSys.SubVertex f Finset.univ) ∈ F.val
        have heq : (⟨QuiverSys.rootDEquiv f ((QuiverSys.rootDEquiv f).symm r),
            fun _ hm => absurd (Finset.mem_univ _) hm⟩ : QuiverSys.SubRoot f Finset.univ) =
            ⟨r, fun _ hm => absurd (Finset.mem_univ _) hm⟩ :=
          Subtype.ext ((QuiverSys.rootDEquiv f).apply_symm_apply r)
        rwa [heq]
      · intro hv
        rcases v with r | j
        · refine ⟨(QuiverSys.rootDEquiv f).symm r.val, ⟨r.val, hv, rfl⟩, ?_⟩
          exact congrArg Sum.inl (Subtype.ext ((QuiverSys.rootDEquiv f).apply_symm_apply r.val))
        · have hm0 := F.property.2
          dsimp only [SysIso.Sys.markCount] at hm0
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hm0
          exact absurd (show (QuiverSys.SubSys f Finset.univ (QuiverSys.typeDQ f o)).mark (.inr j)
            by trivial) (hm0 hv)
    refine ⟨?_, fun x hx y hy => ?_⟩
    · have hc := congrArg Finset.card hmap
      rw [Finset.card_map, F.property.1.1] at hc
      simpa using hc
    · have hxF : rootDToUnivVertex f x ∈ F.val := by
        rw [← hmap]; exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
      have hyF : rootDToUnivVertex f y ∈ F.val := by
        rw [← hmap]; exact Finset.mem_map.mpr ⟨y, hy, rfl⟩
      have hrel := F.property.1.2 _ hxF _ hyF
      change 0 ≤ TreeQuiver.bilin (QuiverSys.typeDQ f o)
          (PosRoots.vecD (QuiverSys.rootDEquiv f x))
          (PosRoots.vecD (QuiverSys.rootDEquiv f y)) ∧ _ at hrel
      rw [QuiverSys.eul_eq_bilin hf o x y]
      exact hrel.1⟩

noncomputable def actualTiltEquiv {f : ℕ} (hf : 0 < f) (o : ℕ → Bool) :
    TypeDTilting.Cross.ActualTilt (f := f) o ≃
      {F : Finset (QuiverSys.SubVertex f Finset.univ) //
        (QuiverSys.SubSys f Finset.univ (QuiverSys.typeDQ f o)).cluster
          (Finset.univ : Finset (Fin (f + 2))).card F ∧
        (QuiverSys.SubSys f Finset.univ (QuiverSys.typeDQ f o)).markCount F = 0} where
  toFun := tiltToCluster hf o
  invFun := clusterToTilt hf o
  left_inv M := by
    apply Subtype.ext
    ext x
    simp only [clusterToTilt, tiltToCluster, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨r, ⟨y, hy, hyeq⟩, rfl⟩
      have h1 : QuiverSys.rootDEquiv f y = r := congrArg Subtype.val (Sum.inl.inj hyeq)
      rw [← h1, (QuiverSys.rootDEquiv f).symm_apply_apply]; exact hy
    · intro hx
      exact ⟨QuiverSys.rootDEquiv f x, ⟨x, hx, rfl⟩, (QuiverSys.rootDEquiv f).symm_apply_apply x⟩
  right_inv F := by
    apply Subtype.ext
    ext v
    simp only [tiltToCluster, clusterToTilt, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      have hr' := (Finset.mem_filter.mp hr).2
      have heq : rootDToUnivVertex f ((QuiverSys.rootDEquiv f).symm r) =
          (.inl ⟨r, fun _ hm => absurd (Finset.mem_univ _) hm⟩ :
            QuiverSys.SubVertex f Finset.univ) :=
        congrArg Sum.inl (Subtype.ext ((QuiverSys.rootDEquiv f).apply_symm_apply r))
      rwa [heq]
    · intro hv
      rcases v with r | j
      · refine ⟨(QuiverSys.rootDEquiv f).symm r.val,
          ⟨r.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩, ?_⟩
        exact congrArg Sum.inl (Subtype.ext ((QuiverSys.rootDEquiv f).apply_symm_apply r.val))
      · have hm0 := F.property.2
        dsimp only [SysIso.Sys.markCount] at hm0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hm0
        exact absurd (show (QuiverSys.SubSys f Finset.univ (QuiverSys.typeDQ f o)).mark (.inr j)
          by trivial) (hm0 hv)

noncomputable def actualTiltClosedEquiv {f : ℕ} (hf : 0 < f) (o : ℕ → Bool) :
    TypeDTilting.Cross.ActualTilt (f := f) o ≃
      {X : Finset (QuiverSys.SubRoot f Finset.univ) //
        isClosedFin f Finset.univ (QuiverSys.typeDQ f o) X ∧
        suppFin Finset.univ X = Finset.univ} :=
  let Q₀ := QuiverSys.typeDQ f o
  have hQ₀ : QuiverSys.exactAdjD f Finset.univ Q₀ := QuiverSys.exactAdjD_typeDQ f o
  let ce := clusterClosedEquiv hf hQ₀
  (actualTiltEquiv hf o).trans
    { toFun := fun F =>
        ⟨(ce ⟨F.val, F.property.1⟩).val,
         (ce ⟨F.val, F.property.1⟩).property,
         (markCount_zero_iff_suppFin_eq hf hQ₀ ⟨F.val, F.property.1⟩).mp F.property.2⟩
      invFun := fun X =>
        let F₀ := ce.symm ⟨X.val, X.property.1⟩
        ⟨F₀.val, F₀.property,
         (markCount_zero_iff_suppFin_eq hf hQ₀ F₀).mpr (by
           rw [congrArg Subtype.val (ce.apply_symm_apply ⟨X.val, X.property.1⟩)]
           exact X.property.2)⟩
      left_inv := fun F => by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val (ce.symm_apply_apply ⟨F.val, F.property.1⟩)
      right_inv := fun X => by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val (ce.apply_symm_apply ⟨X.val, X.property.1⟩) }

lemma tiltBelow_iff_closed_subset {f : ℕ} (hf : 0 < f) (o : ℕ → Bool)
    (M N : TypeDTilting.Cross.ActualTilt (f := f) o) :
    TypeDTilting.Cross.tiltBelow o M N ↔
      (actualTiltClosedEquiv hf o M).val ⊆ (actualTiltClosedEquiv hf o N).val := by
  have hmem : ∀ (T : TypeDTilting.Cross.ActualTilt (f := f) o) (y : TypeDTilting.Cross.RootD f),
      y ∈ TypeDTilting.Cross.generated o T.val ↔
        (⟨QuiverSys.rootDEquiv f y, fun _ hm => absurd (Finset.mem_univ _) hm⟩ :
          QuiverSys.SubRoot f Finset.univ) ∈ (actualTiltClosedEquiv hf o T).val := by
    intro T y
    rw [show (actualTiltClosedEquiv hf o T).val =
        Set.toFinset (torsionSet (QuiverSys.typeDQ f o) (tiltToCluster hf o T).val) from rfl,
      Set.mem_toFinset]
    constructor
    · intro hy
      refine ⟨fun r hr => ?_, fun j hj => ?_⟩
      · obtain ⟨x, hx, hxeq⟩ := Finset.mem_map.mp hr
        have hrx : r.val = QuiverSys.rootDEquiv f x :=
          (congrArg Subtype.val (Sum.inl.inj hxeq)).symm
        dsimp only [subEul]
        rw [hrx, ← QuiverSys.eul_eq_bilin hf o x y]
        exact hy x hx
      · obtain ⟨_, _, hxeq⟩ := Finset.mem_map.mp hj
        cases hxeq
    · intro hy x hx
      rw [QuiverSys.eul_eq_bilin hf o x y]
      exact hy.1 ⟨QuiverSys.rootDEquiv f x, fun _ hm => absurd (Finset.mem_univ _) hm⟩
        (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
  constructor
  · intro hsub r hr
    let y := (QuiverSys.rootDEquiv f).symm r.val
    have hry : r = ⟨QuiverSys.rootDEquiv f y, fun _ hm => absurd (Finset.mem_univ _) hm⟩ :=
      Subtype.ext ((QuiverSys.rootDEquiv f).apply_symm_apply r.val).symm
    rw [hry] at hr ⊢
    exact (hmem N y).mp (hsub ((hmem M y).mpr hr))
  · intro hsub y hy
    exact (hmem N y).mpr (hsub ((hmem M y).mp hy))

noncomputable def linZero (f : ℕ) (S : Finset (Fin (f + 2)))
    (Q : TreeQuiver.FinQuiver (f + 2)) : ℕ :=
  Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
    isLinFin f S Q p.1 p.2 ∧ suppFin S p.1 = S ∧ suppFin S p.2 = S}

lemma linearIntervals_card_eq_linZero {f : ℕ} (hf : 0 < f) (o : ℕ → Bool) :
    Nat.card (TypeDTilting.Cross.LinearIntervals (f := f) o) =
      linZero f Finset.univ (QuiverSys.typeDQ f o) := by
  have hsub_te := tiltBelow_iff_closed_subset hf o
  generalize hte_eq : actualTiltClosedEquiv hf o = te at hsub_te
  have hlin_iff : ∀ M N : TypeDTilting.Cross.ActualTilt (f := f) o,
      TypeDTilting.Cross.linearTilt o M N ↔
        isLinFin f Finset.univ (QuiverSys.typeDQ f o) (te M).val (te N).val := by
    intro M N
    constructor
    · rintro ⟨hMN, hcomp⟩
      refine ⟨(te M).property.1, (te N).property.1,
        (hsub_te M N).mp hMN, fun ZA ZB hZA hZB h1A hA2 h1B hB2 => ?_⟩
      have hsA : suppFin Finset.univ ZA = Finset.univ := by
        apply Finset.Subset.antisymm (Finset.filter_subset _ _)
        have hm := suppFin_mono h1A
        rw [(te M).property.2] at hm
        exact hm
      have hsB : suppFin Finset.univ ZB = Finset.univ := by
        apply Finset.Subset.antisymm (Finset.filter_subset _ _)
        have hm := suppFin_mono h1B
        rw [(te M).property.2] at hm
        exact hm
      let TA := te.symm ⟨ZA, hZA, hsA⟩
      let TB := te.symm ⟨ZB, hZB, hsB⟩
      have hTA : (te TA).val = ZA := congrArg Subtype.val (te.apply_symm_apply _)
      have hTB : (te TB).val = ZB := congrArg Subtype.val (te.apply_symm_apply _)
      rcases hcomp TA ⟨(hsub_te M TA).mpr (by rw [hTA]; exact h1A),
                       (hsub_te TA N).mpr (by rw [hTA]; exact hA2)⟩
                   TB ⟨(hsub_te M TB).mpr (by rw [hTB]; exact h1B),
                       (hsub_te TB N).mpr (by rw [hTB]; exact hB2)⟩ with h | h
      · left; have h' := (hsub_te TA TB).mp h; rwa [hTA, hTB] at h'
      · right; have h' := (hsub_te TB TA).mp h; rwa [hTB, hTA] at h'
    · rintro ⟨_, _, h12, hcomp⟩
      refine ⟨(hsub_te M N).mpr h12, fun XA hXA XB hXB => ?_⟩
      rcases hcomp (te XA).val (te XB).val (te XA).property.1 (te XB).property.1
        ((hsub_te M XA).mp hXA.1) ((hsub_te XA N).mp hXA.2)
        ((hsub_te M XB).mp hXB.1) ((hsub_te XB N).mp hXB.2) with h | h
      · exact Or.inl ((hsub_te XA XB).mpr h)
      · exact Or.inr ((hsub_te XB XA).mpr h)
  dsimp only [linZero]
  apply Nat.card_congr
  exact
    { toFun := fun v =>
        ⟨((te v.val.1).val, (te v.val.2).val),
         (hlin_iff v.val.1 v.val.2).mp v.property,
         (te v.val.1).property.2, (te v.val.2).property.2⟩
      invFun := fun p =>
        let M := te.symm ⟨p.val.1, p.property.1.1, p.property.2.1⟩
        let N := te.symm ⟨p.val.2, p.property.1.2.1, p.property.2.2⟩
        ⟨(M, N), (hlin_iff M N).mpr (by
          have h1 : (te M).val = p.val.1 := congrArg Subtype.val (te.apply_symm_apply _)
          have h2 : (te N).val = p.val.2 := congrArg Subtype.val (te.apply_symm_apply _)
          rw [h1, h2]; exact p.property.1)⟩
      left_inv := fun ⟨⟨M, N⟩, _⟩ =>
        Subtype.ext (Prod.ext (te.symm_apply_apply M) (te.symm_apply_apply N))
      right_inv := fun ⟨⟨X₁, X₂⟩, _⟩ =>
        Subtype.ext (Prod.ext (congrArg Subtype.val (te.apply_symm_apply _))
                              (congrArg Subtype.val (te.apply_symm_apply _))) }

def inclSubRootSet {f : ℕ} {T S : Finset (Fin (f + 2))} (hTS : T ⊆ S) :
    QuiverSys.SubRoot f T ↪ QuiverSys.SubRoot f S where
  toFun r := ⟨r.val, fun m hm => r.property m (fun h => hm (hTS h))⟩
  inj' _a _b h := Subtype.ext (congrArg (Subtype.val : QuiverSys.SubRoot f S → _) h)

lemma subEul_inclSubRootSet {f : ℕ} {T S : Finset (Fin (f + 2))} (hTS : T ⊆ S)
    (Q : TreeQuiver.FinQuiver (f + 2)) (a b : QuiverSys.SubRoot f T) :
    subEul Q (inclSubRootSet hTS a) (inclSubRootSet hTS b) =
      subEul (QuiverSys.restrictQ T Q) a b :=
  (QuiverSys.bilin_restrictQ_eq T Q a.property b.property).symm

lemma vecD_zero_of_suppFin_sub {f : ℕ} {T S : Finset (Fin (f + 2))}
    {X : Finset (QuiverSys.SubRoot f S)} (hsub : suppFin S X ⊆ T)
    {r : QuiverSys.SubRoot f S} (hr : r ∈ X) {m : Fin (f + 2)} (hm : m ∉ T) :
    PosRoots.vecD r.val m = 0 := by
  by_cases hmS : m ∈ S
  · by_contra hne
    exact hm (hsub (Finset.mem_filter.mpr ⟨hmS, r, hr, hne⟩))
  · exact r.property m hmS

lemma isClosedFin_map_inclSet {f : ℕ} (hf : 0 < f) {T S : Finset (Fin (f + 2))}
    (hTS : T ⊆ S) {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    {X₀ : Finset (QuiverSys.SubRoot f T)}
    (hX₀ : isClosedFin f T (QuiverSys.restrictQ T Q) X₀) :
    isClosedFin f S Q (X₀.map (inclSubRootSet hTS)) := by
  let Q_T := QuiverSys.restrictQ T Q
  have hQ_T := exactAdjD_restrict_subset hTS hQ
  obtain ⟨F₀, _, hF₀_eq⟩ := torsionSet_surjective hf hQ_T hX₀
  let F : Finset (QuiverSys.SubVertex f S) :=
    Finset.univ.filter (fun v =>
      match v with
      | .inl r => ∃ r₀ : QuiverSys.SubRoot f T, .inl r₀ ∈ F₀ ∧ inclSubRootSet hTS r₀ = r
      | .inr j => if h : j.val ∈ T then .inr ⟨j.val, h⟩ ∈ F₀ else true)
  have heq : torsionSet Q F =
      ((X₀.map (inclSubRootSet hTS) : Finset (QuiverSys.SubRoot f S)) :
        Set (QuiverSys.SubRoot f S)) := by
    ext y
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe]
    constructor
    · intro hy
      have hyT : ∀ m ∉ T, PosRoots.vecD y.val m = 0 := by
        intro m hm
        by_cases hmS : m ∈ S
        · have hmem : (.inr ⟨m, hmS⟩ : QuiverSys.SubVertex f S) ∈ F :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hm]⟩
          exact hy.2 ⟨m, hmS⟩ hmem
        · exact y.property m hmS
      let y₀ : QuiverSys.SubRoot f T := ⟨y.val, hyT⟩
      have hy_eq : inclSubRootSet hTS y₀ = y := Subtype.ext rfl
      have hy₀ : y₀ ∈ (X₀ : Set (QuiverSys.SubRoot f T)) := by
        rw [← hF₀_eq]
        refine ⟨fun r₀ hr₀ => ?_, fun j₀ hj₀ => ?_⟩
        · rw [← subEul_inclSubRootSet hTS Q r₀ y₀, hy_eq]
          exact hy.1 (inclSubRootSet hTS r₀)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r₀, hr₀, rfl⟩)
        · have hmem : (.inr ⟨j₀.val, hTS j₀.property⟩ : QuiverSys.SubVertex f S) ∈ F :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [j₀.property, hj₀]⟩
          exact hy.2 ⟨j₀.val, hTS j₀.property⟩ hmem
      exact ⟨y₀, hy₀, hy_eq⟩
    · rintro ⟨y₀, hy₀, rfl⟩
      have hy₀F : y₀ ∈ torsionSet Q_T F₀ := by rw [hF₀_eq]; exact hy₀
      refine ⟨fun x hx => ?_, fun j hj => ?_⟩
      · have hx' := (Finset.mem_filter.mp hx).2
        dsimp only at hx'
        obtain ⟨r₀, hr₀, rfl⟩ := hx'
        rw [subEul_inclSubRootSet hTS Q r₀ y₀]
        exact hy₀F.1 r₀ hr₀
      · have hj' := (Finset.mem_filter.mp hj).2
        dsimp only at hj'
        by_cases hjT : j.val ∈ T
        · rw [dif_pos hjT] at hj'
          exact hy₀F.2 ⟨j.val, hjT⟩ hj'
        · exact y₀.property j.val hjT
  dsimp only [isClosedFin]
  rw [← heq]
  exact torsionSet_closed hf hQ F

lemma isClosedFin_preimage_inclSet {f : ℕ} (hf : 0 < f) {T S : Finset (Fin (f + 2))}
    (hTS : T ⊆ S) {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    {X : Finset (QuiverSys.SubRoot f S)}
    (hX : isClosedFin f S Q X) (hsub : suppFin S X ⊆ T) :
    let X₀ := Finset.univ.filter (fun r₀ : QuiverSys.SubRoot f T => inclSubRootSet hTS r₀ ∈ X)
    isClosedFin f T (QuiverSys.restrictQ T Q) X₀ ∧
    X₀.map (inclSubRootSet hTS) = X ∧
    suppFin T X₀ = suppFin S X := by
  intro X₀
  let Q_T := QuiverSys.restrictQ T Q
  have hQ_T := exactAdjD_restrict_subset hTS hQ
  have hmap : X₀.map (inclSubRootSet hTS) = X := by
    ext r
    simp only [X₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r₀, hr₀, rfl⟩; exact hr₀
    · intro hr
      let r₀ : QuiverSys.SubRoot f T := ⟨r.val, fun m hm => vecD_zero_of_suppFin_sub hsub hr hm⟩
      exact ⟨r₀, hr, Subtype.ext rfl⟩
  have hsupp : suppFin T X₀ = suppFin S X := by
    ext j
    simp only [suppFin, Finset.mem_filter]
    constructor
    · rintro ⟨hjT, r₀, hr₀, hne⟩
      exact ⟨hTS hjT, inclSubRootSet hTS r₀, (Finset.mem_filter.mp hr₀).2, hne⟩
    · rintro ⟨hjS, r, hr, hne⟩
      have hjT : j ∈ T := hsub (Finset.mem_filter.mpr ⟨hjS, r, hr, hne⟩)
      rw [← hmap] at hr
      obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_map.mp hr
      exact ⟨hjT, r₀, hr₀, hne⟩
  obtain ⟨F, hF_cl, hF_eq⟩ := torsionSet_surjective hf hQ hX
  let F₀ : Finset (QuiverSys.SubVertex f T) :=
    Finset.univ.filter (fun v₀ =>
      match v₀ with
      | .inl r₀ => .inl (inclSubRootSet hTS r₀) ∈ F
      | .inr j₀ => .inr ⟨j₀.val, hTS j₀.property⟩ ∈ F)
  have heq₀ : torsionSet Q_T F₀ = (X₀ : Set (QuiverSys.SubRoot f T)) := by
    ext y₀
    rw [Finset.mem_coe]
    simp only [X₀, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Finset.mem_coe, ← hF_eq]
    constructor
    · intro hy₀
      refine ⟨fun x hxF => ?_, fun j hjF => ?_⟩
      · have hxX : x ∈ X := by
          have hinc := subset_incSet_torsionSet hF_cl.2 hxF
          simp only [incSet, Finset.mem_filter, Finset.mem_univ, true_and] at hinc
          rw [hF_eq] at hinc
          exact hinc.1
        rw [← hmap] at hxX
        obtain ⟨x₀, _, rfl⟩ := Finset.mem_map.mp hxX
        rw [subEul_inclSubRootSet hTS Q x₀ y₀]
        exact hy₀.1 x₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxF⟩)
      · by_cases hjT : j.val ∈ T
        · exact hy₀.2 ⟨j.val, hjT⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjF⟩)
        · exact y₀.property j.val hjT
    · intro hy
      refine ⟨fun r₀ hr₀ => ?_, fun j₀ hj₀ => ?_⟩
      · rw [← subEul_inclSubRootSet hTS Q r₀ y₀]
        exact hy.1 _ (Finset.mem_filter.mp hr₀).2
      · exact hy.2 _ (Finset.mem_filter.mp hj₀).2
  refine ⟨?_, hmap, hsupp⟩
  dsimp only [isClosedFin]
  rw [← heq₀]
  exact torsionSet_closed hf hQ_T F₀

lemma suppFin_map_inclSet {f : ℕ} {T S : Finset (Fin (f + 2))} (hTS : T ⊆ S)
    (X₀ : Finset (QuiverSys.SubRoot f T)) :
    suppFin S (X₀.map (inclSubRootSet hTS)) = suppFin T X₀ := by
  ext j
  simp only [suppFin, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨_, _, ⟨r₀, hr₀, rfl⟩, hne⟩
    refine ⟨?_, r₀, hr₀, hne⟩
    by_contra hjT
    exact hne (r₀.property j hjT)
  · rintro ⟨hjT, r₀, hr₀, hne⟩
    exact ⟨hTS hjT, inclSubRootSet hTS r₀, ⟨r₀, hr₀, rfl⟩, hne⟩

noncomputable def linSame (f : ℕ) (S : Finset (Fin (f + 2)))
    (Q : TreeQuiver.FinQuiver (f + 2)) : ℕ :=
  Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
    isLinFin f S Q p.1 p.2 ∧ suppFin S p.1 = suppFin S p.2}

lemma linSame_eq_sum_powerset {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q) :
    linSame f S Q = ∑ T ∈ S.powerset, linZero f T (QuiverSys.restrictQ T Q) := by
  dsimp only [linSame]
  rw [nat_card_finset_sum S.powerset
    (fun p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) =>
      isLinFin f S Q p.1 p.2 ∧ suppFin S p.1 = suppFin S p.2)
    (fun T p => isLinFin f S Q p.1 p.2 ∧ suppFin S p.1 = T ∧ suppFin S p.2 = T)
    (fun p => ⟨fun ⟨hlin, heq⟩ =>
      ⟨suppFin S p.1, Finset.mem_powerset.mpr (Finset.filter_subset _ S), hlin, rfl, heq.symm⟩,
      fun ⟨_, _, hlin, h1, h2⟩ => ⟨hlin, h1.trans h2.symm⟩⟩)
    (fun _ _ _ _ hne _ ⟨h1, h2⟩ => hne (h1.2.1.symm.trans h2.2.1))]
  apply Finset.sum_congr rfl
  intro T hT
  have hTS : T ⊆ S := Finset.mem_powerset.mp hT
  dsimp only [linZero]
  apply Nat.card_congr
  exact
    { toFun := fun p =>
        let X₁₀ : Finset (QuiverSys.SubRoot f T) :=
          Finset.univ.filter (fun r₀ => inclSubRootSet hTS r₀ ∈ p.val.1)
        let X₂₀ : Finset (QuiverSys.SubRoot f T) :=
          Finset.univ.filter (fun r₀ => inclSubRootSet hTS r₀ ∈ p.val.2)
        ⟨(X₁₀, X₂₀), by
          obtain ⟨⟨hc1, hc2, h12, hcomp⟩, hs1, hs2⟩ := p.property
          obtain ⟨hc1₀, hmap1, hsupp1⟩ := isClosedFin_preimage_inclSet hf hTS hQ hc1 hs1.le
          obtain ⟨hc2₀, hmap2, hsupp2⟩ := isClosedFin_preimage_inclSet hf hTS hQ hc2 hs2.le
          change isClosedFin f T _ X₁₀ at hc1₀
          change isClosedFin f T _ X₂₀ at hc2₀
          change X₁₀.map (inclSubRootSet hTS) = p.val.1 at hmap1
          change X₂₀.map (inclSubRootSet hTS) = p.val.2 at hmap2
          change suppFin T X₁₀ = suppFin S p.val.1 at hsupp1
          change suppFin T X₂₀ = suppFin S p.val.2 at hsupp2
          refine ⟨⟨hc1₀, hc2₀, Finset.map_subset_map.mp (by rw [hmap1, hmap2]; exact h12), ?_⟩,
            hsupp1.trans hs1, hsupp2.trans hs2⟩
          intro ZA₀ ZB₀ hZA₀ hZB₀ h1A hA2 h1B hB2
          rcases hcomp (ZA₀.map (inclSubRootSet hTS)) (ZB₀.map (inclSubRootSet hTS))
            (isClosedFin_map_inclSet hf hTS hQ hZA₀) (isClosedFin_map_inclSet hf hTS hQ hZB₀)
            (hmap1 ▸ Finset.map_subset_map.mpr h1A) (hmap2 ▸ Finset.map_subset_map.mpr hA2)
            (hmap1 ▸ Finset.map_subset_map.mpr h1B) (hmap2 ▸ Finset.map_subset_map.mpr hB2) with h | h
          · exact Or.inl (Finset.map_subset_map.mp h)
          · exact Or.inr (Finset.map_subset_map.mp h)⟩
      invFun := fun p₀ =>
        ⟨(p₀.val.1.map (inclSubRootSet hTS), p₀.val.2.map (inclSubRootSet hTS)), by
          obtain ⟨⟨hc1, hc2, h12, hcomp⟩, hs1, hs2⟩ := p₀.property
          refine ⟨⟨isClosedFin_map_inclSet hf hTS hQ hc1, isClosedFin_map_inclSet hf hTS hQ hc2,
            Finset.map_subset_map.mpr h12, ?_⟩,
            (suppFin_map_inclSet hTS p₀.val.1).trans hs1,
            (suppFin_map_inclSet hTS p₀.val.2).trans hs2⟩
          intro ZA ZB hZA hZB h1A hA2 h1B hB2
          have hsA : suppFin S ZA ⊆ T :=
            (suppFin_mono hA2).trans ((suppFin_map_inclSet hTS p₀.val.2).trans hs2).le
          have hsB : suppFin S ZB ⊆ T :=
            (suppFin_mono hB2).trans ((suppFin_map_inclSet hTS p₀.val.2).trans hs2).le
          obtain ⟨hZA₀, hmapA, _⟩ := isClosedFin_preimage_inclSet hf hTS hQ hZA hsA
          obtain ⟨hZB₀, hmapB, _⟩ := isClosedFin_preimage_inclSet hf hTS hQ hZB hsB
          rcases hcomp _ _ hZA₀ hZB₀
            (Finset.map_subset_map.mp (hmapA.symm ▸ h1A))
            (Finset.map_subset_map.mp (hmapA.symm ▸ hA2))
            (Finset.map_subset_map.mp (hmapB.symm ▸ h1B))
            (Finset.map_subset_map.mp (hmapB.symm ▸ hB2)) with h | h
          · exact Or.inl (hmapA ▸ hmapB ▸ Finset.map_subset_map.mpr h)
          · exact Or.inr (hmapA ▸ hmapB ▸ Finset.map_subset_map.mpr h)⟩
      left_inv := fun p => by
        obtain ⟨⟨hc1, hc2, _, _⟩, hs1, hs2⟩ := p.property
        obtain ⟨_, hmap1, _⟩ := isClosedFin_preimage_inclSet hf hTS hQ hc1 hs1.le
        obtain ⟨_, hmap2, _⟩ := isClosedFin_preimage_inclSet hf hTS hQ hc2 hs2.le
        exact Subtype.ext (Prod.ext hmap1 hmap2)
      right_inv := fun ⟨⟨A₀, B₀⟩, _⟩ => by
        apply Subtype.ext; apply Prod.ext <;> (ext r₀; simp) }

lemma exists_min_finset_of_total {α : Type*} [DecidableEq α]
    (U : Finset (Finset α)) (hne : U.Nonempty)
    (htot : ∀ A ∈ U, ∀ B ∈ U, A ⊆ B ∨ B ⊆ A) :
    ∃ M ∈ U, ∀ Z ∈ U, M ⊆ Z := by
  induction U using Finset.cons_induction with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | cons a s _ ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨M₀, hM₀, hmin₀⟩ := ih hs (fun A hA B hB =>
        htot A (Finset.mem_cons_of_mem hA) B (Finset.mem_cons_of_mem hB))
      rcases htot a (Finset.mem_cons_self a s) M₀ (Finset.mem_cons_of_mem hM₀) with haM | hMa
      · refine ⟨a, Finset.mem_cons_self a s, fun Z hZ => ?_⟩
        rcases Finset.mem_cons.mp hZ with rfl | hZs
        · exact Finset.Subset.refl _
        · exact haM.trans (hmin₀ Z hZs)
      · refine ⟨M₀, Finset.mem_cons_of_mem hM₀, fun Z hZ => ?_⟩
        rcases Finset.mem_cons.mp hZ with rfl | hZs
        · exact hMa
        · exact hmin₀ Z hZs
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hse
      refine ⟨a, Finset.mem_cons_self a ∅, fun Z hZ => ?_⟩
      rcases Finset.mem_cons.mp hZ with rfl | hZ'
      · exact Finset.Subset.refl _
      · exact absurd hZ' (Finset.notMem_empty Z)

noncomputable def atomFin {f : ℕ} {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)}
    {X₁ X₂ : Finset (QuiverSys.SubRoot f S)}
    (hlin : isLinFin f S Q X₁ X₂) (hne : X₁ ≠ X₂) :
    Finset (QuiverSys.SubRoot f S) :=
  let U := X₂.powerset.filter (fun Z : Finset (QuiverSys.SubRoot f S) =>
    isClosedFin f S Q Z ∧ X₁ ⊆ Z ∧ Z ≠ X₁)
  have hU_ne : U.Nonempty := ⟨X₂, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl X₂), hlin.2.1, hlin.2.2.1, hne.symm⟩⟩
  have htot : ∀ A ∈ U, ∀ B ∈ U, A ⊆ B ∨ B ⊆ A := fun A hA B hB => by
    obtain ⟨hA2, hcA, h1A, _⟩ := Finset.mem_filter.mp hA
    obtain ⟨hB2, hcB, h1B, _⟩ := Finset.mem_filter.mp hB
    exact hlin.2.2.2 A B hcA hcB h1A (Finset.mem_powerset.mp hA2) h1B (Finset.mem_powerset.mp hB2)
  Classical.choose (exists_min_finset_of_total U hU_ne htot)

lemma atomFin_spec {f : ℕ} {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)}
    {X₁ X₂ : Finset (QuiverSys.SubRoot f S)}
    (hlin : isLinFin f S Q X₁ X₂) (hne : X₁ ≠ X₂) :
    let Z₁ := atomFin hlin hne
    isClosedFin f S Q Z₁ ∧ X₁ ⊆ Z₁ ∧ Z₁ ⊆ X₂ ∧ Z₁ ≠ X₁ ∧
    ∀ Z : Finset (QuiverSys.SubRoot f S),
      isClosedFin f S Q Z → X₁ ⊆ Z → Z ⊆ X₂ → Z ≠ X₁ → Z₁ ⊆ Z := by
  let U := X₂.powerset.filter (fun Z : Finset (QuiverSys.SubRoot f S) =>
    isClosedFin f S Q Z ∧ X₁ ⊆ Z ∧ Z ≠ X₁)
  have hU_ne : U.Nonempty := ⟨X₂, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl X₂), hlin.2.1, hlin.2.2.1, hne.symm⟩⟩
  have htot : ∀ A ∈ U, ∀ B ∈ U, A ⊆ B ∨ B ⊆ A := fun A hA B hB => by
    obtain ⟨hA2, hcA, h1A, _⟩ := Finset.mem_filter.mp hA
    obtain ⟨hB2, hcB, h1B, _⟩ := Finset.mem_filter.mp hB
    exact hlin.2.2.2 A B hcA hcB h1A (Finset.mem_powerset.mp hA2) h1B (Finset.mem_powerset.mp hB2)
  have hspec := Classical.choose_spec (exists_min_finset_of_total U hU_ne htot)
  obtain ⟨h2, hc, h1, hne1⟩ := Finset.mem_filter.mp hspec.1
  exact ⟨hc, h1, Finset.mem_powerset.mp h2, hne1, fun Z hcZ h1Z hZ2 hneZ =>
    hspec.2 Z (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hZ2, hcZ, h1Z, hneZ⟩)⟩

lemma atomFin_eq {f : ℕ} {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)}
    {X₁ X₂ : Finset (QuiverSys.SubRoot f S)}
    (hlin : isLinFin f S Q X₁ X₂) (hne : X₁ ≠ X₂)
    {Z : Finset (QuiverSys.SubRoot f S)}
    (hc : isClosedFin f S Q Z) (h1 : X₁ ⊆ Z) (h2 : Z ⊆ X₂) (hne1 : Z ≠ X₁)
    (hmin : ∀ W, isClosedFin f S Q W → X₁ ⊆ W → W ⊆ X₂ → W ≠ X₁ → Z ⊆ W) :
    atomFin hlin hne = Z := by
  have hs := atomFin_spec hlin hne
  exact Finset.Subset.antisymm (hs.2.2.2.2 Z hc h1 h2 hne1)
    (hmin _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1)

lemma inj_coord_zero_or {f : ℕ} (hf : 0 < f) {T : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f T Q)
    {j₁ j₂ : Fin (f + 2)} (hj₁ : j₁ ∈ T) (hj₂ : j₂ ∈ T) (hne : j₁ ≠ j₂)
    (q₁ q₂ : QuiverSys.SubRoot f T)
    (hq₁ : ∀ y : Fin (f + 2) → ℤ, (∀ i ∉ T, y i = 0) →
      TreeQuiver.bilin Q y (PosRoots.vecD q₁.val) = 2 * y j₁)
    (hq₂ : ∀ y : Fin (f + 2) → ℤ, (∀ i ∉ T, y i = 0) →
      TreeQuiver.bilin Q y (PosRoots.vecD q₂.val) = 2 * y j₂) :
    PosRoots.vecD q₁.val j₂ = 0 ∨ PosRoots.vecD q₂.val j₁ = 0 := by
  have aux : ∀ (c : ℕ) (R : Finset (Fin (f + 2))), R.card = c →
      ∀ (QR : TreeQuiver.FinQuiver (f + 2)) (hQR : QuiverSys.exactAdjD f R QR)
        (i₁ i₂ : Fin (f + 2)) (hi₁ : i₁ ∈ R) (hi₂ : i₂ ∈ R) (hine : i₁ ≠ i₂)
        (p₁ p₂ : QuiverSys.SubRoot f R),
        (∀ y : Fin (f + 2) → ℤ, (∀ i ∉ R, y i = 0) →
          TreeQuiver.bilin QR y (PosRoots.vecD p₁.val) = 2 * y i₁) →
        (∀ y : Fin (f + 2) → ℤ, (∀ i ∉ R, y i = 0) →
          TreeQuiver.bilin QR y (PosRoots.vecD p₂.val) = 2 * y i₂) →
        PosRoots.vecD p₁.val i₂ = 0 ∨ PosRoots.vecD p₂.val i₁ = 0 := by
    intro c
    induction c with
    | zero =>
      intro R hRc _ _ i₁ _ hi₁
      rw [Finset.card_eq_zero.mp hRc] at hi₁
      exact absurd hi₁ (Finset.notMem_empty _)
    | succ c ih =>
      intro R hRc QR hQR i₁ i₂ hi₁ hi₂ hine p₁ p₂ hp₁ hp₂
      obtain ⟨m, hmR, hms_R⟩ :=
        QuiverSys.subAdjD_acyc hf (QuiverSys.subAdjD_of_exactAdjD hQR) R ⟨i₁, hi₁⟩
      have hms : TreeQuiver.isSink QR m := by
        intro j
        by_cases hj : j ∈ R
        · exact hms_R j hj
        · cases h : QR.arr m j
          · rfl
          · exact absurd (hQR.1 m j h).2 hj
      have hstd_supp : ∀ i ∉ R, TreeQuiver.stdBasis m i = 0 := fun i hi => by
        dsimp only [TreeQuiver.stdBasis]
        rw [if_neg (fun (e : i = m) => hi (e.symm ▸ hmR))]
      have hzero_at_m : ∀ (p : QuiverSys.SubRoot f R) (j : Fin (f + 2)), j ≠ m →
          (∀ y : Fin (f + 2) → ℤ, (∀ i ∉ R, y i = 0) →
            TreeQuiver.bilin QR y (PosRoots.vecD p.val) = 2 * y j) →
          PosRoots.vecD p.val m = 0 := by
        intro p j hjm hp
        have h1 := hp (TreeQuiver.stdBasis m) hstd_supp
        rw [TreeQuiver.bilin_sink_left QR m hms (PosRoots.vecD p.val)] at h1
        dsimp only [TreeQuiver.stdBasis] at h1
        rw [if_neg hjm] at h1
        omega
      by_cases h1m : i₁ = m
      · exact Or.inr (h1m ▸ hzero_at_m p₂ i₂ (h1m ▸ hine.symm) hp₂)
      · by_cases h2m : i₂ = m
        · exact Or.inl (h2m ▸ hzero_at_m p₁ i₁ (h2m ▸ hine) hp₁)
        · have hz1 := hzero_at_m p₁ i₁ h1m hp₁
          have hz2 := hzero_at_m p₂ i₂ h2m hp₂
          let p₁' : QuiverSys.SubRoot f (R.erase m) := ⟨p₁.val, fun i hi =>
            if him : i = m then him ▸ hz1
            else p₁.property i (fun h => hi (Finset.mem_erase.mpr ⟨him, h⟩))⟩
          let p₂' : QuiverSys.SubRoot f (R.erase m) := ⟨p₂.val, fun i hi =>
            if him : i = m then him ▸ hz2
            else p₂.property i (fun h => hi (Finset.mem_erase.mpr ⟨him, h⟩))⟩
          have hRc' : (R.erase m).card = c := by
            have := Finset.card_erase_add_one hmR; omega
          exact ih (R.erase m) hRc' (QuiverSys.restrictQ (R.erase m) QR)
            (exactAdjD_restrict_subset (Finset.erase_subset m R) hQR)
            i₁ i₂ (Finset.mem_erase.mpr ⟨h1m, hi₁⟩) (Finset.mem_erase.mpr ⟨h2m, hi₂⟩) hine
            p₁' p₂'
            (fun y hy => by
              rw [QuiverSys.bilin_restrictQ_eq (R.erase m) QR hy p₁'.property]
              exact hp₁ y (fun i hi => hy i (fun hc => hi (Finset.mem_of_mem_erase hc))))
            (fun y hy => by
              rw [QuiverSys.bilin_restrictQ_eq (R.erase m) QR hy p₂'.property]
              exact hp₂ y (fun i hi => hy i (fun hc => hi (Finset.mem_of_mem_erase hc))))
  exact aux T.card T rfl Q hQ j₁ j₂ hj₁ hj₂ hne q₁ q₂ hq₁ hq₂

lemma exists_inj_in_closed {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    {Y : Finset (QuiverSys.SubRoot f S)} (hY : isClosedFin f S Q Y)
    {j : Fin (f + 2)} (hj : j ∈ suppFin S Y) :
    let T := suppFin S Y
    let hTS : T ⊆ S := Finset.filter_subset _ S
    ∃ q : QuiverSys.SubRoot f T,
      (∀ v : Fin (f + 2) → ℤ, (∀ m ∉ T, v m = 0) →
        TreeQuiver.bilin (QuiverSys.restrictQ T Q) v (PosRoots.vecD q.val) = 2 * v j) ∧
      PosRoots.vecD q.val j = 1 ∧
      inclSubRootSet hTS q ∈ Y ∧
      ∀ x ∈ Y, 0 ≤ subEul Q x (inclSubRootSet hTS q) := by
  let T := suppFin S Y
  have hTS : T ⊆ S := Finset.filter_subset _ S
  let Q_T := QuiverSys.restrictQ T Q
  have hQ_T := exactAdjD_restrict_subset hTS hQ
  obtain ⟨q, hq⟩ := exists_inj_on hf hQ_T j hj
  have hqj : PosRoots.vecD q.val j = 1 := by
    have hself := QuiverSys.bilin_root_self hf hQ_T q
    have h1 := hq (PosRoots.vecD q.val) q.property
    omega
  have heul : ∀ x ∈ Y, 0 ≤ subEul Q x (inclSubRootSet hTS q) := by
    intro x hx
    have hxT : ∀ m ∉ T, PosRoots.vecD x.val m = 0 :=
      fun m hm => vecD_zero_of_suppFin_sub (Finset.Subset.refl T) hx hm
    change 0 ≤ TreeQuiver.bilin Q (PosRoots.vecD x.val) (PosRoots.vecD q.val)
    rw [← QuiverSys.bilin_restrictQ_eq T Q hxT q.property, hq _ hxT]
    have := QuiverSys.vecD_nonneg x.val j
    omega
  obtain ⟨F, hF_cl, hF_eq⟩ := torsionSet_surjective hf hQ hY
  have hqY : inclSubRootSet hTS q ∈ Y := by
    rw [← Finset.mem_coe, ← hF_eq]
    refine ⟨fun x hxF => ?_, fun i hiF => ?_⟩
    · have hxY : x ∈ Y := by
        have hinc := subset_incSet_torsionSet hF_cl.2 hxF
        simp only [incSet, Finset.mem_filter, Finset.mem_univ, true_and] at hinc
        rw [hF_eq] at hinc
        exact hinc.1
      exact heul x hxY
    · have hi_not : i.val ∉ T := by
        intro hiT
        obtain ⟨_, r, hrY, hne⟩ := Finset.mem_filter.mp hiT
        have hrF : r ∈ torsionSet Q F := by rw [hF_eq]; exact hrY
        exact hne (hrF.2 i hiF)
      exact q.property i.val hi_not
  exact ⟨q, hq, hqj, hqY, heul⟩

lemma supp_eq_of_atom_supp_eq {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    {X₁ X₂ : Finset (QuiverSys.SubRoot f S)}
    (hlin : isLinFin f S Q X₁ X₂) (hne : X₁ ≠ X₂)
    (heq : suppFin S X₁ = suppFin S (atomFin hlin hne)) :
    suppFin S X₁ = suppFin S X₂ := by
  apply Finset.Subset.antisymm (suppFin_mono hlin.2.2.1)
  intro j hj2
  by_contra hj1
  obtain ⟨q, _, hqj, hqX₂, hq_eul⟩ := exists_inj_in_closed hf hQ hlin.2.1 hj2
  have hTS : suppFin S X₂ ⊆ S := Finset.filter_subset _ S
  obtain ⟨F₁, hF₁_cl, hF₁_eq⟩ := torsionSet_surjective hf hQ hlin.1
  let F₁_r := F₁.filter (fun v => match v with | .inl _ => true | .inr _ => false)
  let W := Set.toFinset (torsionSet Q F₁_r ∩ (X₂ : Set (QuiverSys.SubRoot f S)))
  have hWc : isClosedFin f S Q W := by
    dsimp only [isClosedFin, W]
    rw [Set.coe_toFinset]
    exact torsion_closed_inter (subH Q) (torsionSet_closed hf hQ F₁_r) hlin.2.1
  have h1W : X₁ ⊆ W := by
    intro r hr
    have hrF : r ∈ torsionSet Q F₁ := by rw [hF₁_eq]; exact hr
    exact Set.mem_toFinset.mpr ⟨⟨fun x hx => hrF.1 x (Finset.mem_of_mem_filter _ hx),
      fun i hi => absurd (Finset.mem_filter.mp hi).2 Bool.false_ne_true⟩, hlin.2.2.1 hr⟩
  have hW2 : W ⊆ X₂ := fun r hr => (Set.mem_toFinset.mp hr).2
  have hqW : inclSubRootSet hTS q ∈ W := by
    refine Set.mem_toFinset.mpr ⟨⟨fun x hx => ?_, fun i hi =>
      absurd (Finset.mem_filter.mp hi).2 Bool.false_ne_true⟩, hqX₂⟩
    have hxX₁ : x ∈ X₁ := by
      have hinc := subset_incSet_torsionSet hF₁_cl.2 (Finset.mem_of_mem_filter _ hx)
      simp only [incSet, Finset.mem_filter, Finset.mem_univ, true_and] at hinc
      rw [hF₁_eq] at hinc; exact hinc.1
    exact hq_eul x (hlin.2.2.1 hxX₁)
  have hq_not1 : inclSubRootSet hTS q ∉ X₁ := fun hc => by
    have := vecD_zero_of_suppFin_sub (Finset.Subset.refl (suppFin S X₁)) hc hj1
    change PosRoots.vecD q.val j = 0 at this; omega
  have hWne : W ≠ X₁ := fun e => hq_not1 (e ▸ hqW)
  have hspec := atomFin_spec hlin hne
  have hZW : atomFin hlin hne ⊆ W := hspec.2.2.2.2 W hWc h1W hW2 hWne
  apply hspec.2.2.2.1
  apply Finset.Subset.antisymm _ hspec.2.1
  intro z hz
  rw [← Finset.mem_coe, ← hF₁_eq]
  have hzW := (Set.mem_toFinset.mp (hZW hz)).1
  refine ⟨fun x hxF => hzW.1 x (Finset.mem_filter.mpr ⟨hxF, rfl⟩), fun i hiF => ?_⟩
  have hi_not : i.val ∉ suppFin S X₁ := by
    intro hiS
    obtain ⟨_, r, hr1, hne0⟩ := Finset.mem_filter.mp hiS
    have hrF : r ∈ torsionSet Q F₁ := by rw [hF₁_eq]; exact hr1
    exact hne0 (hrF.2 i hiF)
  rw [heq] at hi_not
  exact vecD_zero_of_suppFin_sub (Finset.Subset.refl _) hz hi_not

lemma card_atom_supp_sdiff_le_one {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    {X₁ X₂ : Finset (QuiverSys.SubRoot f S)}
    (hlin : isLinFin f S Q X₁ X₂) (hne : X₁ ≠ X₂) :
    (suppFin S (atomFin hlin hne) \ suppFin S X₁).card ≤ 1 := by
  let Z₁ := atomFin hlin hne
  have hspec := atomFin_spec hlin hne
  have hsep : ∀ (a b : Fin (f + 2)),
      a ∈ suppFin S Z₁ \ suppFin S X₁ → b ∈ suppFin S Z₁ \ suppFin S X₁ →
      (q : QuiverSys.SubRoot f (suppFin S Z₁)) →
      PosRoots.vecD q.val a = 1 → PosRoots.vecD q.val b = 0 →
      inclSubRootSet (Finset.filter_subset _ S) q ∈ Z₁ →
      (∀ x ∈ Z₁, 0 ≤ subEul Q x (inclSubRootSet (Finset.filter_subset _ S) q)) → False := by
    intro a b ha hb q hqa hqb hqZ hq_eul
    obtain ⟨_, ha1⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbZ, hb1⟩ := Finset.mem_sdiff.mp hb
    have hbS : b ∈ S := (Finset.mem_filter.mp hbZ).1
    obtain ⟨F₁, hF₁_cl, hF₁_eq⟩ := torsionSet_surjective hf hQ hlin.1
    let F₁_b : Finset (QuiverSys.SubVertex f S) :=
      insert (.inr ⟨b, hbS⟩) (F₁.filter (fun v => match v with | .inl _ => true | .inr _ => false))
    let W := Set.toFinset (torsionSet Q F₁_b ∩ (Z₁ : Set (QuiverSys.SubRoot f S)))
    have hWc : isClosedFin f S Q W := by
      dsimp only [isClosedFin, W]; rw [Set.coe_toFinset]
      exact torsion_closed_inter (subH Q) (torsionSet_closed hf hQ F₁_b) hspec.1
    have h1W : X₁ ⊆ W := by
      intro r hr
      have hrF : r ∈ torsionSet Q F₁ := by rw [hF₁_eq]; exact hr
      refine Set.mem_toFinset.mpr ⟨⟨fun x hx => ?_, fun i hi => ?_⟩, hspec.2.1 hr⟩
      · rcases Finset.mem_insert.mp hx with h | hx'
        · cases h
        · exact hrF.1 x (Finset.mem_of_mem_filter _ hx')
      · rcases Finset.mem_insert.mp hi with h | hi'
        · rw [congrArg Subtype.val (Sum.inr.inj h)]
          exact vecD_zero_of_suppFin_sub (Finset.Subset.refl _) hr hb1
        · exact absurd (Finset.mem_filter.mp hi').2 Bool.false_ne_true
    have hWZ : W ⊆ Z₁ := fun r hr => (Set.mem_toFinset.mp hr).2
    have hTS : suppFin S Z₁ ⊆ S := Finset.filter_subset _ S
    have hqW : inclSubRootSet hTS q ∈ W := by
      refine Set.mem_toFinset.mpr ⟨⟨fun x hx => ?_, fun i hi => ?_⟩, hqZ⟩
      · rcases Finset.mem_insert.mp hx with h | hx'
        · cases h
        · have hxX₁ : x ∈ X₁ := by
            have hinc := subset_incSet_torsionSet hF₁_cl.2 (Finset.mem_of_mem_filter _ hx')
            simp only [incSet, Finset.mem_filter, Finset.mem_univ, true_and] at hinc
            rw [hF₁_eq] at hinc; exact hinc.1
          exact hq_eul x (hspec.2.1 hxX₁)
      · rcases Finset.mem_insert.mp hi with h | hi'
        · rw [congrArg Subtype.val (Sum.inr.inj h)]; exact hqb
        · exact absurd (Finset.mem_filter.mp hi').2 Bool.false_ne_true
    have hq_not1 : inclSubRootSet hTS q ∉ X₁ := fun hc => by
      have := vecD_zero_of_suppFin_sub (Finset.Subset.refl _) hc ha1
      change PosRoots.vecD q.val a = 0 at this; omega
    have hZW : Z₁ ⊆ W := hspec.2.2.2.2 W hWc h1W (hWZ.trans hspec.2.2.1) (fun e => hq_not1 (e ▸ hqW))
    obtain ⟨_, r, hrZ, hne0⟩ := Finset.mem_filter.mp hbZ
    exact hne0 ((Set.mem_toFinset.mp (hZW hrZ)).1.2 ⟨b, hbS⟩ (Finset.mem_insert_self _ _))
  rw [Finset.card_le_one]
  intro j₁ hj₁ j₂ hj₂
  by_contra hne12
  obtain ⟨q₁, hq₁, hq₁j, hq₁Z, hq₁_eul⟩ :=
    exists_inj_in_closed hf hQ hspec.1 (Finset.mem_sdiff.mp hj₁).1
  obtain ⟨q₂, hq₂, hq₂j, hq₂Z, hq₂_eul⟩ :=
    exists_inj_in_closed hf hQ hspec.1 (Finset.mem_sdiff.mp hj₂).1
  rcases inj_coord_zero_or hf (exactAdjD_restrict_subset (Finset.filter_subset _ S) hQ)
      (Finset.mem_sdiff.mp hj₁).1 (Finset.mem_sdiff.mp hj₂).1 hne12 q₁ q₂ hq₁ hq₂ with hz1 | hz2
  · exact hsep j₁ j₂ hj₁ hj₂ q₁ hq₁j hz1 hq₁Z hq₁_eul
  · exact hsep j₂ j₁ hj₂ hj₁ q₂ hq₂j hz2 hq₂Z hq₂_eul

noncomputable def linAll (f : ℕ) (S : Finset (Fin (f + 2)))
    (Q : TreeQuiver.FinQuiver (f + 2)) : ℕ :=
  Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
    isLinFin f S Q p.1 p.2}

def BotPred (f : ℕ) (S : Finset (Fin (f + 2)))
    (Q : TreeQuiver.FinQuiver (f + 2)) (j : Fin (f + 2))
    (p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S)) : Prop :=
  ∃ (hlin : isLinFin f S Q p.1 p.2) (hne : p.1 ≠ p.2),
    j ∉ suppFin S p.1 ∧ j ∈ suppFin S (atomFin hlin hne)

noncomputable def botJ (f : ℕ) (S : Finset (Fin (f + 2)))
    (Q : TreeQuiver.FinQuiver (f + 2)) (j : Fin (f + 2)) : ℕ :=
  Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
    BotPred f S Q j p}

lemma linAll_eq_linSame_add_sum_botJ {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q) :
    linAll f S Q = linSame f S Q + ∑ j ∈ S, botJ f S Q j := by
  have h1 := nat_card_split2
    (fun p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) =>
      isLinFin f S Q p.1 p.2)
    (fun p => isLinFin f S Q p.1 p.2 ∧ suppFin S p.1 = suppFin S p.2)
    (fun p => ∃ j ∈ S, BotPred f S Q j p)
    (fun p => by
      constructor
      · intro hlin
        by_cases heq : suppFin S p.1 = suppFin S p.2
        · exact Or.inl ⟨hlin, heq⟩
        · right
          have hne : p.1 ≠ p.2 := fun e => heq (e ▸ rfl)
          have hne_atom : suppFin S p.1 ≠ suppFin S (atomFin hlin hne) :=
            fun e => heq (supp_eq_of_atom_supp_eq hf hQ hlin hne e)
          have hsub : suppFin S p.1 ⊆ suppFin S (atomFin hlin hne) :=
            suppFin_mono (atomFin_spec hlin hne).2.1
          have hsdiff_ne : (suppFin S (atomFin hlin hne) \ suppFin S p.1).Nonempty := by
            by_contra hem
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
            exact hne_atom (Finset.Subset.antisymm hsub hem)
          obtain ⟨j, hj⟩ := hsdiff_ne
          obtain ⟨hj_in, hj_not⟩ := Finset.mem_sdiff.mp hj
          exact ⟨j, (Finset.mem_filter.mp hj_in).1, hlin, hne, hj_not, hj_in⟩
      · rintro (⟨hlin, _⟩ | ⟨_, _, hlin, _, _, _⟩) <;> exact hlin)
    (fun p ⟨⟨_, heq⟩, ⟨j, _, hlin, hne, hj_not, hj_in⟩⟩ =>
      hj_not (heq.symm ▸ suppFin_mono (atomFin_spec hlin hne).2.2.1 hj_in))
  have h2 := nat_card_finset_sum S
    (fun p => ∃ j ∈ S, BotPred f S Q j p)
    (fun j p => BotPred f S Q j p)
    (fun _ => Iff.rfl)
    (fun j₁ _ j₂ _ hne12 _ ⟨⟨hlin₁, hne₁, hj₁_not, hj₁_in⟩, ⟨_, _, hj₂_not, hj₂_in⟩⟩ => by
      have hle1 := card_atom_supp_sdiff_le_one hf hQ hlin₁ hne₁
      rw [Finset.card_le_one] at hle1
      exact hne12 (hle1 j₁ (Finset.mem_sdiff.mpr ⟨hj₁_in, hj₁_not⟩)
        j₂ (Finset.mem_sdiff.mpr ⟨hj₂_in, hj₂_not⟩)))
  dsimp only [linAll, linSame, botJ]
  rw [h1, h2]

lemma poset_piece_congr {f : ℕ}
    {S₁ S₂ : Finset (Fin (f + 2))}
    {Q₁ Q₂ : TreeQuiver.FinQuiver (f + 2)}
    (P₁ : Finset (QuiverSys.SubRoot f S₁) → Prop)
    (P₂ : Finset (QuiverSys.SubRoot f S₂) → Prop)
    (hP₁_cl : ∀ X, P₁ X → isClosedFin f S₁ Q₁ X)
    (hP₂_cl : ∀ Y, P₂ Y → isClosedFin f S₂ Q₂ Y)
    (hP₁_iv : ∀ X₁ X₂ Z, P₁ X₁ → P₁ X₂ → isClosedFin f S₁ Q₁ Z → X₁ ⊆ Z → Z ⊆ X₂ → P₁ Z)
    (hP₂_iv : ∀ Y₁ Y₂ W, P₂ Y₁ → P₂ Y₂ → isClosedFin f S₂ Q₂ W → Y₁ ⊆ W → W ⊆ Y₂ → P₂ W)
    (fwd : Finset (QuiverSys.SubRoot f S₁) → Finset (QuiverSys.SubRoot f S₂))
    (bwd : Finset (QuiverSys.SubRoot f S₂) → Finset (QuiverSys.SubRoot f S₁))
    (hfwd : ∀ X, P₁ X → P₂ (fwd X) ∧ bwd (fwd X) = X)
    (hbwd : ∀ Y, P₂ Y → P₁ (bwd Y) ∧ fwd (bwd Y) = Y)
    (hmono : ∀ X A, P₁ X → P₁ A → (X ⊆ A ↔ fwd X ⊆ fwd A)) :
    Nat.card {p : Finset (QuiverSys.SubRoot f S₁) × Finset (QuiverSys.SubRoot f S₁) //
      isLinFin f S₁ Q₁ p.1 p.2 ∧ P₁ p.1 ∧ P₁ p.2} =
    Nat.card {q : Finset (QuiverSys.SubRoot f S₂) × Finset (QuiverSys.SubRoot f S₂) //
      isLinFin f S₂ Q₂ q.1 q.2 ∧ P₂ q.1 ∧ P₂ q.2} ∧
    ∀ (j : Fin (f + 2)),
      (∀ X, P₁ X → (j ∈ suppFin S₁ X ↔ j ∈ suppFin S₂ (fwd X))) →
      Nat.card {p : Finset (QuiverSys.SubRoot f S₁) × Finset (QuiverSys.SubRoot f S₁) //
        (∃ (hlin : isLinFin f S₁ Q₁ p.1 p.2) (hne : p.1 ≠ p.2),
          j ∉ suppFin S₁ p.1 ∧ j ∈ suppFin S₁ (atomFin hlin hne)) ∧ P₁ p.1 ∧ P₁ p.2} =
      Nat.card {q : Finset (QuiverSys.SubRoot f S₂) × Finset (QuiverSys.SubRoot f S₂) //
        (∃ (hlin : isLinFin f S₂ Q₂ q.1 q.2) (hne : q.1 ≠ q.2),
          j ∉ suppFin S₂ q.1 ∧ j ∈ suppFin S₂ (atomFin hlin hne)) ∧ P₂ q.1 ∧ P₂ q.2} := by
  have hmono2 : ∀ Y B, P₂ Y → P₂ B → (Y ⊆ B ↔ bwd Y ⊆ bwd B) := by
    intro Y B hY hB
    rw [hmono (bwd Y) (bwd B) (hbwd Y hY).1 (hbwd B hB).1, (hbwd Y hY).2, (hbwd B hB).2]
  have hlin_iff : ∀ X₁ X₂, P₁ X₁ → P₁ X₂ →
      (isLinFin f S₁ Q₁ X₁ X₂ ↔ isLinFin f S₂ Q₂ (fwd X₁) (fwd X₂)) := by
    intro X₁ X₂ h1 h2
    constructor
    · rintro ⟨_, _, h12, hcomp⟩
      refine ⟨hP₂_cl _ (hfwd X₁ h1).1, hP₂_cl _ (hfwd X₂ h2).1, (hmono X₁ X₂ h1 h2).mp h12, ?_⟩
      intro WA WB hcWA hcWB h1A hA2 h1B hB2
      have hPWA := hP₂_iv _ _ WA (hfwd X₁ h1).1 (hfwd X₂ h2).1 hcWA h1A hA2
      have hPWB := hP₂_iv _ _ WB (hfwd X₁ h1).1 (hfwd X₂ h2).1 hcWB h1B hB2
      rcases hcomp (bwd WA) (bwd WB) (hP₁_cl _ (hbwd WA hPWA).1) (hP₁_cl _ (hbwd WB hPWB).1)
        ((hfwd X₁ h1).2 ▸ (hmono2 _ _ (hfwd X₁ h1).1 hPWA).mp h1A)
        ((hfwd X₂ h2).2 ▸ (hmono2 _ _ hPWA (hfwd X₂ h2).1).mp hA2)
        ((hfwd X₁ h1).2 ▸ (hmono2 _ _ (hfwd X₁ h1).1 hPWB).mp h1B)
        ((hfwd X₂ h2).2 ▸ (hmono2 _ _ hPWB (hfwd X₂ h2).1).mp hB2) with h | h
      · exact Or.inl ((hmono2 WA WB hPWA hPWB).mpr h)
      · exact Or.inr ((hmono2 WB WA hPWB hPWA).mpr h)
    · rintro ⟨_, _, h12, hcomp⟩
      refine ⟨hP₁_cl _ h1, hP₁_cl _ h2, (hmono X₁ X₂ h1 h2).mpr h12, ?_⟩
      intro ZA ZB hcZA hcZB h1A hA2 h1B hB2
      have hPZA := hP₁_iv X₁ X₂ ZA h1 h2 hcZA h1A hA2
      have hPZB := hP₁_iv X₁ X₂ ZB h1 h2 hcZB h1B hB2
      rcases hcomp (fwd ZA) (fwd ZB) (hP₂_cl _ (hfwd ZA hPZA).1) (hP₂_cl _ (hfwd ZB hPZB).1)
        ((hmono X₁ ZA h1 hPZA).mp h1A) ((hmono ZA X₂ hPZA h2).mp hA2)
        ((hmono X₁ ZB h1 hPZB).mp h1B) ((hmono ZB X₂ hPZB h2).mp hB2) with h | h
      · exact Or.inl ((hmono ZA ZB hPZA hPZB).mpr h)
      · exact Or.inr ((hmono ZB ZA hPZB hPZA).mpr h)
  have hatom_eq : ∀ (X₁ X₂ : Finset (QuiverSys.SubRoot f S₁)) (h1 : P₁ X₁) (h2 : P₁ X₂)
      (hlin₁ : isLinFin f S₁ Q₁ X₁ X₂) (hne₁ : X₁ ≠ X₂)
      (hlin₂ : isLinFin f S₂ Q₂ (fwd X₁) (fwd X₂)) (hne₂ : fwd X₁ ≠ fwd X₂),
      atomFin hlin₂ hne₂ = fwd (atomFin hlin₁ hne₁) := by
    intro X₁ X₂ h1 h2 hlin₁ hne₁ hlin₂ hne₂
    have hs := atomFin_spec hlin₁ hne₁
    have hPZ := hP₁_iv X₁ X₂ _ h1 h2 hs.1 hs.2.1 hs.2.2.1
    apply atomFin_eq hlin₂ hne₂ (hP₂_cl _ (hfwd _ hPZ).1)
      ((hmono X₁ _ h1 hPZ).mp hs.2.1) ((hmono _ X₂ hPZ h2).mp hs.2.2.1)
      (fun e => hs.2.2.2.1 (by
        have := congrArg bwd e
        rwa [(hfwd _ hPZ).2, (hfwd X₁ h1).2] at this))
    intro W hcW h1W hW2 hWne
    have hPW := hP₂_iv _ _ W (hfwd X₁ h1).1 (hfwd X₂ h2).1 hcW h1W hW2
    have hZ_sub := hs.2.2.2.2 (bwd W) (hP₁_cl _ (hbwd W hPW).1)
      ((hfwd X₁ h1).2 ▸ (hmono2 _ W (hfwd X₁ h1).1 hPW).mp h1W)
      ((hfwd X₂ h2).2 ▸ (hmono2 W _ hPW (hfwd X₂ h2).1).mp hW2)
      (fun e => hWne (by
        have := congrArg fwd e
        rwa [(hbwd W hPW).2] at this))
    rw [← (hbwd W hPW).2]
    exact (hmono _ (bwd W) hPZ (hbwd W hPW).1).mp hZ_sub
  have hat_congr : ∀ {U₁ U₂ V₁ V₂ : Finset (QuiverSys.SubRoot f S₂)}
      (e₁ : U₁ = V₁) (e₂ : U₂ = V₂)
      (hlU : isLinFin f S₂ Q₂ U₁ U₂) (hnU : U₁ ≠ U₂)
      (hlV : isLinFin f S₂ Q₂ V₁ V₂) (hnV : V₁ ≠ V₂),
      atomFin hlU hnU = atomFin hlV hnV := by
    intro _ _ _ _ e₁ e₂ _ _ _ _; subst e₁; subst e₂; rfl
  refine ⟨Nat.card_congr
    { toFun := fun ⟨⟨X₁, X₂⟩, hlin, h1, h2⟩ =>
        ⟨(fwd X₁, fwd X₂), (hlin_iff X₁ X₂ h1 h2).mp hlin, (hfwd X₁ h1).1, (hfwd X₂ h2).1⟩
      invFun := fun ⟨⟨Y₁, Y₂⟩, hlin, h1, h2⟩ =>
        ⟨(bwd Y₁, bwd Y₂),
         (hlin_iff (bwd Y₁) (bwd Y₂) (hbwd Y₁ h1).1 (hbwd Y₂ h2).1).mpr
           (by rwa [(hbwd Y₁ h1).2, (hbwd Y₂ h2).2]),
         (hbwd Y₁ h1).1, (hbwd Y₂ h2).1⟩
      left_inv := fun ⟨⟨X₁, X₂⟩, _, h1, h2⟩ =>
        Subtype.ext (Prod.ext (hfwd X₁ h1).2 (hfwd X₂ h2).2)
      right_inv := fun ⟨⟨Y₁, Y₂⟩, _, h1, h2⟩ =>
        Subtype.ext (Prod.ext (hbwd Y₁ h1).2 (hbwd Y₂ h2).2) },
    fun j hj_supp => Nat.card_congr
      { toFun := fun ⟨⟨X₁, X₂⟩, hbot, h1, h2⟩ =>
          ⟨(fwd X₁, fwd X₂), by
            rcases hbot with ⟨hlin₁, hne₁, hj_not, hj_in⟩
            have hlin₂ := (hlin_iff X₁ X₂ h1 h2).mp hlin₁
            have hne₂ : fwd X₁ ≠ fwd X₂ := fun e => hne₁ (by
              have := congrArg bwd e; rwa [(hfwd X₁ h1).2, (hfwd X₂ h2).2] at this)
            refine ⟨hlin₂, hne₂, fun hc => hj_not ((hj_supp X₁ h1).mpr hc), ?_⟩
            have hs := atomFin_spec hlin₁ hne₁
            have hPZ := hP₁_iv X₁ X₂ _ h1 h2 hs.1 hs.2.1 hs.2.2.1
            rw [hatom_eq X₁ X₂ h1 h2 hlin₁ hne₁ hlin₂ hne₂]
            exact (hj_supp _ hPZ).mp hj_in,
           (hfwd X₁ h1).1, (hfwd X₂ h2).1⟩
        invFun := fun ⟨⟨Y₁, Y₂⟩, hbot, h1, h2⟩ =>
          ⟨(bwd Y₁, bwd Y₂), by
            rcases hbot with ⟨hlin₂, hne₂, hj_not, hj_in⟩
            have hP1 := (hbwd Y₁ h1).1
            have hP2 := (hbwd Y₂ h2).1
            have hlin₁ := (hlin_iff (bwd Y₁) (bwd Y₂) hP1 hP2).mpr
              (by rwa [(hbwd Y₁ h1).2, (hbwd Y₂ h2).2])
            have hne₁ : bwd Y₁ ≠ bwd Y₂ := fun e => hne₂ (by
              have := congrArg fwd e; rwa [(hbwd Y₁ h1).2, (hbwd Y₂ h2).2] at this)
            refine ⟨hlin₁, hne₁,
              fun hc => hj_not ((hbwd Y₁ h1).2 ▸ (hj_supp _ hP1).mp hc), ?_⟩
            have hlin₂' := (hlin_iff (bwd Y₁) (bwd Y₂) hP1 hP2).mp hlin₁
            have hne₂' : fwd (bwd Y₁) ≠ fwd (bwd Y₂) := by
              rw [(hbwd Y₁ h1).2, (hbwd Y₂ h2).2]; exact hne₂
            have hs := atomFin_spec hlin₁ hne₁
            have hPZ := hP₁_iv _ _ _ hP1 hP2 hs.1 hs.2.1 hs.2.2.1
            have hat_eq : fwd (atomFin hlin₁ hne₁) = atomFin hlin₂ hne₂ :=
              (hatom_eq (bwd Y₁) (bwd Y₂) hP1 hP2 hlin₁ hne₁ hlin₂' hne₂').symm.trans
                (hat_congr (hbwd Y₁ h1).2 (hbwd Y₂ h2).2 hlin₂' hne₂' hlin₂ hne₂)
            apply (hj_supp _ hPZ).mpr
            rwa [hat_eq],
           (hbwd Y₁ h1).1, (hbwd Y₂ h2).1⟩
        left_inv := fun ⟨⟨X₁, X₂⟩, _, h1, h2⟩ =>
          Subtype.ext (Prod.ext (hfwd X₁ h1).2 (hfwd X₂ h2).2)
        right_inv := fun ⟨⟨Y₁, Y₂⟩, _, h1, h2⟩ =>
          Subtype.ext (Prod.ext (hbwd Y₁ h1).2 (hbwd Y₂ h2).2) }⟩

lemma piece1_sink_congr {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (u : Fin (f + 2)) (hu : u ∈ S) (hus : TreeQuiver.isSink Q u) :
    let su := QuiverSys.simpleSubRoot u hu
    let Q_er := QuiverSys.restrictQ (S.erase u) Q
    Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      isLinFin f S Q p.1 p.2 ∧ su ∈ p.1 ∧ su ∈ p.2} = linAll f (S.erase u) Q_er ∧
    ∀ j : Fin (f + 2), j ≠ u →
      Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
        (∃ (hlin : isLinFin f S Q p.1 p.2) (hne : p.1 ≠ p.2),
          j ∉ suppFin S p.1 ∧ j ∈ suppFin S (atomFin hlin hne)) ∧ su ∈ p.1 ∧ su ∈ p.2} =
      botJ f (S.erase u) Q_er j := by
  let su := QuiverSys.simpleSubRoot u hu
  let Q_er := QuiverSys.restrictQ (S.erase u) Q
  have hQ_er := exactAdjD_restrict_subset (Finset.erase_subset u S) hQ
  let P₁ (X : Finset (QuiverSys.SubRoot f S)) : Prop := isClosedFin f S Q X ∧ su ∈ X
  let P₀ (X₀ : Finset (QuiverSys.SubRoot f (S.erase u))) : Prop := isClosedFin f (S.erase u) Q_er X₀
  let fwd (X : Finset (QuiverSys.SubRoot f S)) : Finset (QuiverSys.SubRoot f (S.erase u)) :=
    Finset.univ.filter (fun r₀ => inclSubRoot u r₀ ∈ X)
  let bwd (X₀ : Finset (QuiverSys.SubRoot f (S.erase u))) : Finset (QuiverSys.SubRoot f S) :=
    Set.toFinset (torsionSet Q (liftSinkCluster u hu
      (incSet Q_er (X₀ : Set (QuiverSys.SubRoot f (S.erase u))))))
  have hfwd_coe : ∀ X : Finset (QuiverSys.SubRoot f S),
      ((fwd X : Finset (QuiverSys.SubRoot f (S.erase u))) :
        Set (QuiverSys.SubRoot f (S.erase u))) =
        inclSubRoot u ⁻¹' (X : Set (QuiverSys.SubRoot f S)) := by
    intro X; ext r₀; simp [fwd]
  have hfwd_cl : ∀ X, P₁ X → P₀ (fwd X) := fun X hX => by
    dsimp only [P₀, isClosedFin]; rw [hfwd_coe]
    exact sink_restrict_closed hf hQ u hu hus hX.1 hX.2
  have hbwd_prop : ∀ X₀, P₀ X₀ → P₁ (bwd X₀) ∧ fwd (bwd X₀) = X₀ := by
    intro X₀ hX₀
    obtain ⟨F₀, hF₀_cl, hF₀_eq⟩ := torsionSet_surjective hf hQ_er hX₀
    have hinc : incSet Q_er (X₀ : Set (QuiverSys.SubRoot f (S.erase u))) = F₀ := by
      rw [← hF₀_eq]; exact incSet_torsionSet_eq hf hQ_er hF₀_cl
    obtain ⟨hsu_in, hpre⟩ := torsionSet_liftSinkCluster hf hQ u hu hus F₀
    have hP1 : P₁ (bwd X₀) := by
      refine ⟨?_, ?_⟩
      · dsimp only [isClosedFin, bwd]; rw [Set.coe_toFinset]; exact torsionSet_closed hf hQ _
      · dsimp only [bwd]; rw [hinc]; exact Set.mem_toFinset.mpr hsu_in
    refine ⟨hP1, Finset.coe_inj.mp ?_⟩
    rw [hfwd_coe, Set.coe_toFinset, hinc, hpre, hF₀_eq]
  have hmono : ∀ X A, P₁ X → P₁ A → (X ⊆ A ↔ fwd X ⊆ fwd A) := by
    intro X A hX hA
    constructor
    · intro h r₀ hr₀
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hr₀).2⟩
    · intro h
      rw [← Finset.coe_subset]
      apply sink_restrict_reflect_subset hf hQ u hu hus hX.1 hA.1 hX.2 hA.2
      rw [← hfwd_coe, ← hfwd_coe]
      exact Finset.coe_subset.mpr h
  have hfwd_prop : ∀ X, P₁ X → P₀ (fwd X) ∧ bwd (fwd X) = X := by
    intro X hX
    have h0 := hfwd_cl X hX
    obtain ⟨hP1_bf, hfb⟩ := hbwd_prop (fwd X) h0
    exact ⟨h0, Finset.Subset.antisymm ((hmono _ X hP1_bf hX).mpr hfb.le)
      ((hmono X _ hX hP1_bf).mpr hfb.ge)⟩
  have hcongr := poset_piece_congr P₁ P₀
    (fun _ h => h.1) (fun _ h => h)
    (fun _ _ _ h1 _ hcZ h1Z _ => ⟨hcZ, h1Z h1.2⟩)
    (fun _ _ _ _ _ hcW _ _ => hcW)
    fwd bwd hfwd_prop hbwd_prop hmono
  have hlhs_all : Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      isLinFin f S Q p.1 p.2 ∧ su ∈ p.1 ∧ su ∈ p.2} =
      Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
        isLinFin f S Q p.1 p.2 ∧ P₁ p.1 ∧ P₁ p.2} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ =>
      ⟨fun ⟨hl, h1, h2⟩ => ⟨hl, ⟨hl.1, h1⟩, ⟨hl.2.1, h2⟩⟩,
       fun ⟨hl, h1, h2⟩ => ⟨hl, h1.2, h2.2⟩⟩))
  have hrhs_all : Nat.card {q : Finset (QuiverSys.SubRoot f (S.erase u)) ×
      Finset (QuiverSys.SubRoot f (S.erase u)) //
      isLinFin f (S.erase u) Q_er q.1 q.2 ∧ P₀ q.1 ∧ P₀ q.2} = linAll f (S.erase u) Q_er :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ =>
      ⟨fun h => h.1, fun h => ⟨h, h.1, h.2.1⟩⟩))
  have hlhs_bot : ∀ j, Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      (∃ (hlin : isLinFin f S Q p.1 p.2) (hne : p.1 ≠ p.2),
        j ∉ suppFin S p.1 ∧ j ∈ suppFin S (atomFin hlin hne)) ∧ su ∈ p.1 ∧ su ∈ p.2} =
      Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
        (∃ (hlin : isLinFin f S Q p.1 p.2) (hne : p.1 ≠ p.2),
          j ∉ suppFin S p.1 ∧ j ∈ suppFin S (atomFin hlin hne)) ∧ P₁ p.1 ∧ P₁ p.2} :=
    fun _ => Nat.card_congr (Equiv.subtypeEquivRight (fun _ =>
      ⟨fun ⟨⟨hl, r⟩, h1, h2⟩ => ⟨⟨hl, r⟩, ⟨hl.1, h1⟩, ⟨hl.2.1, h2⟩⟩,
       fun ⟨hr, h1, h2⟩ => ⟨hr, h1.2, h2.2⟩⟩))
  have hrhs_bot : ∀ j, Nat.card {q : Finset (QuiverSys.SubRoot f (S.erase u)) ×
      Finset (QuiverSys.SubRoot f (S.erase u)) //
      (∃ (hlin : isLinFin f (S.erase u) Q_er q.1 q.2) (hne : q.1 ≠ q.2),
        j ∉ suppFin (S.erase u) q.1 ∧ j ∈ suppFin (S.erase u) (atomFin hlin hne)) ∧
      P₀ q.1 ∧ P₀ q.2} = botJ f (S.erase u) Q_er j :=
    fun _ => Nat.card_congr (Equiv.subtypeEquivRight (fun _ =>
      ⟨fun h => h.1, fun ⟨hl, r⟩ => ⟨⟨hl, r⟩, hl.1, hl.2.1⟩⟩))
  refine ⟨hlhs_all.trans (hcongr.1.trans hrhs_all), fun j hju => ?_⟩
  rw [hlhs_bot j, ← hrhs_bot j]
  apply hcongr.2 j
  intro X hX
  constructor
  · intro hj
    obtain ⟨hjS, w, hwX, hne⟩ := Finset.mem_filter.mp hj
    have hj_er : j ∈ S.erase u := Finset.mem_erase.mpr ⟨hju, hjS⟩
    by_contra hj_not
    have h0 := hfwd_cl X hX
    obtain ⟨F₀, hF₀_cl, hF₀_eq⟩ := torsionSet_surjective hf hQ_er h0
    have hinc : incSet Q_er ((fwd X : Finset _) : Set _) = F₀ := by
      rw [← hF₀_eq]; exact incSet_torsionSet_eq hf hQ_er hF₀_cl
    have hinr₀ : (.inr ⟨j, hj_er⟩ : QuiverSys.SubVertex f (S.erase u)) ∈ F₀ := by
      rw [← hinc]
      simp only [incSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro y₀ hy₀
      by_contra hney
      exact hj_not (Finset.mem_filter.mpr ⟨hj_er, y₀, hy₀, hney⟩)
    have hinr : (.inr ⟨j, hjS⟩ : QuiverSys.SubVertex f S) ∈ liftSinkCluster u hu F₀ :=
      Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨.inr ⟨j, hj_er⟩, hinr₀, rfl⟩)
    have hw_bf : w ∈ bwd (fwd X) := by rw [(hfwd_prop X hX).2]; exact hwX
    dsimp only [bwd] at hw_bf
    rw [hinc] at hw_bf
    exact hne ((Set.mem_toFinset.mp hw_bf).2 ⟨j, hjS⟩ hinr)
  · intro hj
    obtain ⟨hj_er, r₀, hr₀, hne⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hj_er, inclSubRoot u r₀,
      (Finset.mem_filter.mp hr₀).2, hne⟩

lemma isSink_flipAt_of_isSource {n : ℕ} (Q : TreeQuiver.FinQuiver n) (u : Fin n)
    (hsrc : TreeQuiver.isSource Q u) : TreeQuiver.isSink (TreeQuiver.flipAt u Q) u := by
  intro j
  dsimp only [TreeQuiver.flipAt]
  rw [if_pos (Or.inl rfl)]
  exact hsrc j

lemma not_simple_iff_supp_sub_erase_source {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q_src : TreeQuiver.FinQuiver (f + 2)} (hQ_src : QuiverSys.exactAdjD f S Q_src)
    (u : Fin (f + 2)) (hu : u ∈ S) (hsrc : TreeQuiver.isSource Q_src u)
    {X' : Finset (QuiverSys.SubRoot f S)} (hX' : isClosedFin f S Q_src X') :
    QuiverSys.simpleSubRoot u hu ∉ X' ↔ suppFin S X' ⊆ S.erase u := by
  let su := QuiverSys.simpleSubRoot u hu
  constructor
  · intro hnot
    obtain ⟨F', _, hF'_eq⟩ := torsionSet_surjective hf hQ_src hX'
    have hinr : (.inr ⟨u, hu⟩ : QuiverSys.SubVertex f S) ∈ F' := by
      by_contra hninr
      let Q_sk := TreeQuiver.flipAt u Q_src
      have hQ_sk := QuiverSys.exactAdjD_flipAt u hQ_src
      have hus := isSink_flipAt_of_isSource Q_src u hsrc
      let se := QuiverSys.sinkEquiv u hu
      let F := F'.map se.toEmbedding
      have hnot_F : (.inl su : QuiverSys.SubVertex f S) ∉ F := by
        intro hc
        obtain ⟨v, hv, hveq⟩ := Finset.mem_map.mp hc
        change se v = .inl su at hveq
        have hv_eq : v = .inr ⟨u, hu⟩ := by
          rw [← QuiverSys.sinkMap_invol u hu v]
          change se (se v) = _
          rw [hveq]
          change QuiverSys.sinkMap u hu (.inl su) = .inr ⟨u, hu⟩
          simp [QuiverSys.sinkMap, su, QuiverSys.simpleSubRoot]
        exact hninr (hv_eq ▸ hv)
      have hF_map : F.map se.toEmbedding = F' := by
        ext v; simp only [F, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          have : se (se w) = w := QuiverSys.sinkMap_invol u hu w
          rwa [this]
        · intro hv
          exact ⟨se v, ⟨v, hv, rfl⟩, QuiverSys.sinkMap_invol u hu v⟩
      have hflip := torsionSet_flipAt_sink hf hQ_sk u hu hus hnot_F
      rw [TreeQuiver.flipAt_invol, hF_map, hF'_eq] at hflip
      have hsu_mem : su ∈ (X' : Set (QuiverSys.SubRoot f S)) := by
        rw [hflip]; exact Or.inl rfl
      exact hnot hsu_mem
    intro j hj
    obtain ⟨hjS, r, hr, hne⟩ := Finset.mem_filter.mp hj
    have hrF : r ∈ torsionSet Q_src F' := by rw [hF'_eq]; exact hr
    refine Finset.mem_erase.mpr ⟨fun e => hne (e ▸ hrF.2 ⟨u, hu⟩ hinr), hjS⟩
  · intro hsub hmem
    have hu_in : u ∈ suppFin S X' := Finset.mem_filter.mpr ⟨hu, su, hmem, by
      dsimp only [su, QuiverSys.simpleSubRoot]; rw [PosRoots.vecD_simpleD, if_pos rfl]; omega⟩
    exact (Finset.notMem_erase u S) (hsub hu_in)

lemma piece1_source_congr {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q_src : TreeQuiver.FinQuiver (f + 2)} (hQ_src : QuiverSys.exactAdjD f S Q_src)
    (u : Fin (f + 2)) (hu : u ∈ S) (hsrc : TreeQuiver.isSource Q_src u) :
    let su := QuiverSys.simpleSubRoot u hu
    let Q_er := QuiverSys.restrictQ (S.erase u) Q_src
    Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      isLinFin f S Q_src p.1 p.2 ∧ su ∉ p.1 ∧ su ∉ p.2} = linAll f (S.erase u) Q_er ∧
    ∀ j : Fin (f + 2),
      Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
        (∃ (hlin : isLinFin f S Q_src p.1 p.2) (hne : p.1 ≠ p.2),
          j ∉ suppFin S p.1 ∧ j ∈ suppFin S (atomFin hlin hne)) ∧ su ∉ p.1 ∧ su ∉ p.2} =
      botJ f (S.erase u) Q_er j := by
  let su := QuiverSys.simpleSubRoot u hu
  let Q_er := QuiverSys.restrictQ (S.erase u) Q_src
  have hTS : S.erase u ⊆ S := Finset.erase_subset u S
  let P₂ (X' : Finset (QuiverSys.SubRoot f S)) : Prop := isClosedFin f S Q_src X' ∧ su ∉ X'
  let P₀ (X₀ : Finset (QuiverSys.SubRoot f (S.erase u))) : Prop := isClosedFin f (S.erase u) Q_er X₀
  let fwd (X' : Finset (QuiverSys.SubRoot f S)) : Finset (QuiverSys.SubRoot f (S.erase u)) :=
    Finset.univ.filter (fun r₀ => inclSubRootSet hTS r₀ ∈ X')
  let bwd (X₀ : Finset (QuiverSys.SubRoot f (S.erase u))) : Finset (QuiverSys.SubRoot f S) :=
    X₀.map (inclSubRootSet hTS)
  have hfwd_prop : ∀ X', P₂ X' → P₀ (fwd X') ∧ bwd (fwd X') = X' := by
    intro X' hX'
    have hsub := (not_simple_iff_supp_sub_erase_source hf hQ_src u hu hsrc hX'.1).mp hX'.2
    obtain ⟨hc₀, hmap, _⟩ := isClosedFin_preimage_inclSet hf hTS hQ_src hX'.1 hsub
    exact ⟨hc₀, hmap⟩
  have hbwd_prop : ∀ X₀, P₀ X₀ → P₂ (bwd X₀) ∧ fwd (bwd X₀) = X₀ := by
    intro X₀ hX₀
    have hc := isClosedFin_map_inclSet hf hTS hQ_src hX₀
    have hs : suppFin S (bwd X₀) ⊆ S.erase u := by
      rw [suppFin_map_inclSet hTS X₀]; exact Finset.filter_subset _ _
    refine ⟨⟨hc, (not_simple_iff_supp_sub_erase_source hf hQ_src u hu hsrc hc).mpr hs⟩, ?_⟩
    ext r₀; simp [fwd, bwd]
  have hmono : ∀ X' A', P₂ X' → P₂ A' → (X' ⊆ A' ↔ fwd X' ⊆ fwd A') := by
    intro X' A' hX' hA'
    constructor
    · intro h r₀ hr₀
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hr₀).2⟩
    · intro h
      rw [← (hfwd_prop X' hX').2, ← (hfwd_prop A' hA').2]
      exact Finset.map_subset_map.mpr h
  have hcongr := poset_piece_congr P₂ P₀
    (fun _ h => h.1) (fun _ h => h)
    (fun _ _ _ _ h2 hcZ _ hZ2 => ⟨hcZ, fun hc => h2.2 (hZ2 hc)⟩)
    (fun _ _ _ _ _ hcW _ _ => hcW)
    fwd bwd hfwd_prop hbwd_prop hmono
  have hlhs_all : Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      isLinFin f S Q_src p.1 p.2 ∧ su ∉ p.1 ∧ su ∉ p.2} =
      Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
        isLinFin f S Q_src p.1 p.2 ∧ P₂ p.1 ∧ P₂ p.2} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ =>
      ⟨fun ⟨hl, h1, h2⟩ => ⟨hl, ⟨hl.1, h1⟩, ⟨hl.2.1, h2⟩⟩,
       fun ⟨hl, h1, h2⟩ => ⟨hl, h1.2, h2.2⟩⟩))
  have hrhs_all : Nat.card {q : Finset (QuiverSys.SubRoot f (S.erase u)) ×
      Finset (QuiverSys.SubRoot f (S.erase u)) //
      isLinFin f (S.erase u) Q_er q.1 q.2 ∧ P₀ q.1 ∧ P₀ q.2} = linAll f (S.erase u) Q_er :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ =>
      ⟨fun h => h.1, fun h => ⟨h, h.1, h.2.1⟩⟩))
  have hlhs_bot : ∀ j, Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      (∃ (hlin : isLinFin f S Q_src p.1 p.2) (hne : p.1 ≠ p.2),
        j ∉ suppFin S p.1 ∧ j ∈ suppFin S (atomFin hlin hne)) ∧ su ∉ p.1 ∧ su ∉ p.2} =
      Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
        (∃ (hlin : isLinFin f S Q_src p.1 p.2) (hne : p.1 ≠ p.2),
          j ∉ suppFin S p.1 ∧ j ∈ suppFin S (atomFin hlin hne)) ∧ P₂ p.1 ∧ P₂ p.2} :=
    fun _ => Nat.card_congr (Equiv.subtypeEquivRight (fun _ =>
      ⟨fun ⟨⟨hl, r⟩, h1, h2⟩ => ⟨⟨hl, r⟩, ⟨hl.1, h1⟩, ⟨hl.2.1, h2⟩⟩,
       fun ⟨hr, h1, h2⟩ => ⟨hr, h1.2, h2.2⟩⟩))
  have hrhs_bot : ∀ j, Nat.card {q : Finset (QuiverSys.SubRoot f (S.erase u)) ×
      Finset (QuiverSys.SubRoot f (S.erase u)) //
      (∃ (hlin : isLinFin f (S.erase u) Q_er q.1 q.2) (hne : q.1 ≠ q.2),
        j ∉ suppFin (S.erase u) q.1 ∧ j ∈ suppFin (S.erase u) (atomFin hlin hne)) ∧
      P₀ q.1 ∧ P₀ q.2} = botJ f (S.erase u) Q_er j :=
    fun _ => Nat.card_congr (Equiv.subtypeEquivRight (fun _ =>
      ⟨fun h => h.1, fun ⟨hl, r⟩ => ⟨⟨hl, r⟩, hl.1, hl.2.1⟩⟩))
  refine ⟨hlhs_all.trans (hcongr.1.trans hrhs_all), fun j => ?_⟩
  rw [hlhs_bot j, ← hrhs_bot j]
  apply hcongr.2 j
  intro X' hX'
  conv_lhs => rw [← (hfwd_prop X' hX').2]
  rw [suppFin_map_inclSet hTS (fwd X')]

def phiSinkFin {f : ℕ} {S : Finset (Fin (f + 2))} (u : Fin (f + 2)) (hu : u ∈ S)
    (X : Finset (QuiverSys.SubRoot f S)) : Finset (QuiverSys.SubRoot f S) :=
  insert (QuiverSys.simpleSubRoot u hu) (X.image (QuiverSys.reflSubRoot u hu))

def psiSinkFin {f : ℕ} {S : Finset (Fin (f + 2))} (u : Fin (f + 2)) (hu : u ∈ S)
    (X' : Finset (QuiverSys.SubRoot f S)) : Finset (QuiverSys.SubRoot f S) :=
  (X'.erase (QuiverSys.simpleSubRoot u hu)).image (QuiverSys.reflSubRoot u hu)

lemma coe_phiSinkFin {f : ℕ} {S : Finset (Fin (f + 2))} (u : Fin (f + 2)) (hu : u ∈ S)
    (X : Finset (QuiverSys.SubRoot f S)) :
    (phiSinkFin u hu X : Set (QuiverSys.SubRoot f S)) =
      phiSink u hu (X : Set (QuiverSys.SubRoot f S)) := by
  ext r
  simp only [phiSinkFin, phiSink, Finset.mem_coe, Finset.mem_insert, Finset.mem_image,
    Set.mem_insert_iff, Set.mem_image]

lemma coe_psiSinkFin {f : ℕ} {S : Finset (Fin (f + 2))} (u : Fin (f + 2)) (hu : u ∈ S)
    (X' : Finset (QuiverSys.SubRoot f S)) :
    (psiSinkFin u hu X' : Set (QuiverSys.SubRoot f S)) =
      psiSink u hu (X' : Set (QuiverSys.SubRoot f S)) := by
  ext r
  simp only [psiSinkFin, psiSink, Finset.mem_coe, Finset.mem_image, Finset.mem_erase,
    Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, ⟨hne, hy⟩, rfl⟩; exact ⟨y, ⟨hy, hne⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hne⟩, rfl⟩; exact ⟨y, ⟨hne, hy⟩, rfl⟩

lemma phiSinkFin_prop {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (u : Fin (f + 2)) (hu : u ∈ S) (hus : TreeQuiver.isSink Q u)
    {X : Finset (QuiverSys.SubRoot f S)}
    (hXc : isClosedFin f S Q X) (hXnot : QuiverSys.simpleSubRoot u hu ∉ X) :
    (isClosedFin f S (TreeQuiver.flipAt u Q) (phiSinkFin u hu X) ∧
      QuiverSys.simpleSubRoot u hu ∈ phiSinkFin u hu X) ∧
    psiSinkFin u hu (phiSinkFin u hu X) = X := by
  refine ⟨⟨?_, Finset.mem_insert_self _ _⟩, Finset.coe_inj.mp ?_⟩
  · dsimp only [isClosedFin]; rw [coe_phiSinkFin]
    exact phiSink_closed hf hQ u hu hus hXc hXnot
  · rw [coe_psiSinkFin, coe_phiSinkFin]
    exact psiSink_phiSink u hu hXnot

lemma psiSinkFin_prop {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (u : Fin (f + 2)) (hu : u ∈ S) (hus : TreeQuiver.isSink Q u)
    {X' : Finset (QuiverSys.SubRoot f S)}
    (hX'c : isClosedFin f S (TreeQuiver.flipAt u Q) X')
    (hX'in : QuiverSys.simpleSubRoot u hu ∈ X') :
    (isClosedFin f S Q (psiSinkFin u hu X') ∧
      QuiverSys.simpleSubRoot u hu ∉ psiSinkFin u hu X') ∧
    phiSinkFin u hu (psiSinkFin u hu X') = X' := by
  have hnot_bwd : QuiverSys.simpleSubRoot u hu ∉ psiSinkFin u hu X' := by
    intro hc
    obtain ⟨y', hy', hyeq⟩ := Finset.mem_image.mp hc
    exact reflSubRoot_ne_simple u hu (Finset.mem_erase.mp hy').1 hyeq
  refine ⟨⟨?_, hnot_bwd⟩, Finset.coe_inj.mp ?_⟩
  · dsimp only [isClosedFin]; rw [coe_psiSinkFin]
    exact psiSink_closed hf hQ u hu hus hX'c hX'in
  · rw [coe_phiSinkFin, coe_psiSinkFin]
    exact phiSink_psiSink u hu hX'in

lemma phiSinkFin_mono {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (u : Fin (f + 2)) (hu : u ∈ S) (hus : TreeQuiver.isSink Q u)
    {X A : Finset (QuiverSys.SubRoot f S)}
    (hXc : isClosedFin f S Q X) (hXnot : QuiverSys.simpleSubRoot u hu ∉ X)
    (hAc : isClosedFin f S Q A) (hAnot : QuiverSys.simpleSubRoot u hu ∉ A) :
    X ⊆ A ↔ phiSinkFin u hu X ⊆ phiSinkFin u hu A := by
  constructor
  · intro h
    exact Finset.insert_subset_insert _ (Finset.image_subset_image h)
  · intro h
    rw [← (phiSinkFin_prop hf hQ u hu hus hXc hXnot).2,
        ← (phiSinkFin_prop hf hQ u hu hus hAc hAnot).2]
    exact Finset.image_subset_image (Finset.erase_subset_erase _ h)

lemma mem_suppFin_phiSinkFin {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (u : Fin (f + 2)) (hu : u ∈ S) (j : Fin (f + 2)) (hju : j ≠ u)
    {X : Finset (QuiverSys.SubRoot f S)} (hXnot : QuiverSys.simpleSubRoot u hu ∉ X) :
    j ∈ suppFin S X ↔ j ∈ suppFin S (phiSinkFin u hu X) := by
  simp only [suppFin, Finset.mem_filter]
  constructor
  · rintro ⟨hjS, r, hr, hne⟩
    have hne_r : r.val ≠ PosRoots.simpleD f u := fun e =>
      hXnot ((Subtype.ext e : r = QuiverSys.simpleSubRoot u hu) ▸ hr)
    refine ⟨hjS, QuiverSys.reflSubRoot u hu r,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr), ?_⟩
    have hv := congrFun (QuiverSys.vecD_reflRootD_of_exactAdjD hf hQ u hu r hne_r) j
    dsimp only [QuiverSys.reflSubRoot]; rw [hv]
    dsimp only [TreeQuiver.reflVec]; rwa [if_neg hju]
  · rintro ⟨hjS, r', hr', hne⟩
    rcases Finset.mem_insert.mp hr' with rfl | hr'img
    · dsimp only [QuiverSys.simpleSubRoot] at hne
      rw [PosRoots.vecD_simpleD, if_neg hju] at hne; exact absurd rfl hne
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'img
      have hne_r : r.val ≠ PosRoots.simpleD f u := fun e =>
        hXnot ((Subtype.ext e : r = QuiverSys.simpleSubRoot u hu) ▸ hr)
      have hv := congrFun (QuiverSys.vecD_reflRootD_of_exactAdjD hf hQ u hu r hne_r) j
      dsimp only [QuiverSys.reflSubRoot] at hne; rw [hv] at hne
      dsimp only [TreeQuiver.reflVec] at hne; rw [if_neg hju] at hne
      exact ⟨hjS, r, hr, hne⟩

lemma piece2_refl_congr {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (u : Fin (f + 2)) (hu : u ∈ S) (hus : TreeQuiver.isSink Q u) :
    let su := QuiverSys.simpleSubRoot u hu
    let Q' := TreeQuiver.flipAt u Q
    Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      isLinFin f S Q p.1 p.2 ∧ su ∉ p.1 ∧ su ∉ p.2} =
    Nat.card {q : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      isLinFin f S Q' q.1 q.2 ∧ su ∈ q.1 ∧ su ∈ q.2} ∧
    ∀ j : Fin (f + 2), j ≠ u →
      Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
        (∃ (hlin : isLinFin f S Q p.1 p.2) (hne : p.1 ≠ p.2),
          j ∉ suppFin S p.1 ∧ j ∈ suppFin S (atomFin hlin hne)) ∧ su ∉ p.1 ∧ su ∉ p.2} =
      Nat.card {q : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
        (∃ (hlin : isLinFin f S Q' q.1 q.2) (hne : q.1 ≠ q.2),
          j ∉ suppFin S q.1 ∧ j ∈ suppFin S (atomFin hlin hne)) ∧ su ∈ q.1 ∧ su ∈ q.2} := by
  let su := QuiverSys.simpleSubRoot u hu
  let Q' := TreeQuiver.flipAt u Q
  let P₁ (X : Finset (QuiverSys.SubRoot f S)) : Prop := isClosedFin f S Q X ∧ su ∉ X
  let P₂ (X' : Finset (QuiverSys.SubRoot f S)) : Prop := isClosedFin f S Q' X' ∧ su ∈ X'
  have hcongr := poset_piece_congr P₁ P₂
    (fun _ h => h.1) (fun _ h => h.1)
    (fun _ _ _ _ h2 hcZ _ hZ2 => ⟨hcZ, fun hc => h2.2 (hZ2 hc)⟩)
    (fun _ _ _ h1 _ hcW h1W _ => ⟨hcW, h1W h1.2⟩)
    (phiSinkFin u hu) (psiSinkFin u hu)
    (fun _ hX => phiSinkFin_prop hf hQ u hu hus hX.1 hX.2)
    (fun _ hX' => psiSinkFin_prop hf hQ u hu hus hX'.1 hX'.2)
    (fun _ _ hX hA => phiSinkFin_mono hf hQ u hu hus hX.1 hX.2 hA.1 hA.2)
  have hl_all : Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      isLinFin f S Q p.1 p.2 ∧ su ∉ p.1 ∧ su ∉ p.2} =
      Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
        isLinFin f S Q p.1 p.2 ∧ P₁ p.1 ∧ P₁ p.2} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ =>
      ⟨fun ⟨hl, h1, h2⟩ => ⟨hl, ⟨hl.1, h1⟩, ⟨hl.2.1, h2⟩⟩,
       fun ⟨hl, h1, h2⟩ => ⟨hl, h1.2, h2.2⟩⟩))
  have hr_all : Nat.card {q : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      isLinFin f S Q' q.1 q.2 ∧ P₂ q.1 ∧ P₂ q.2} =
      Nat.card {q : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
        isLinFin f S Q' q.1 q.2 ∧ su ∈ q.1 ∧ su ∈ q.2} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ =>
      ⟨fun ⟨hl, h1, h2⟩ => ⟨hl, h1.2, h2.2⟩,
       fun ⟨hl, h1, h2⟩ => ⟨hl, ⟨hl.1, h1⟩, ⟨hl.2.1, h2⟩⟩⟩))
  have hl_bot : ∀ j, Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      (∃ (hlin : isLinFin f S Q p.1 p.2) (hne : p.1 ≠ p.2),
        j ∉ suppFin S p.1 ∧ j ∈ suppFin S (atomFin hlin hne)) ∧ su ∉ p.1 ∧ su ∉ p.2} =
      Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
        (∃ (hlin : isLinFin f S Q p.1 p.2) (hne : p.1 ≠ p.2),
          j ∉ suppFin S p.1 ∧ j ∈ suppFin S (atomFin hlin hne)) ∧ P₁ p.1 ∧ P₁ p.2} :=
    fun _ => Nat.card_congr (Equiv.subtypeEquivRight (fun _ =>
      ⟨fun ⟨⟨hl, r⟩, h1, h2⟩ => ⟨⟨hl, r⟩, ⟨hl.1, h1⟩, ⟨hl.2.1, h2⟩⟩,
       fun ⟨hr, h1, h2⟩ => ⟨hr, h1.2, h2.2⟩⟩))
  have hr_bot : ∀ j, Nat.card {q : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      (∃ (hlin : isLinFin f S Q' q.1 q.2) (hne : q.1 ≠ q.2),
        j ∉ suppFin S q.1 ∧ j ∈ suppFin S (atomFin hlin hne)) ∧ P₂ q.1 ∧ P₂ q.2} =
      Nat.card {q : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
        (∃ (hlin : isLinFin f S Q' q.1 q.2) (hne : q.1 ≠ q.2),
          j ∉ suppFin S q.1 ∧ j ∈ suppFin S (atomFin hlin hne)) ∧ su ∈ q.1 ∧ su ∈ q.2} :=
    fun _ => Nat.card_congr (Equiv.subtypeEquivRight (fun _ =>
      ⟨fun ⟨hr, h1, h2⟩ => ⟨hr, h1.2, h2.2⟩,
       fun ⟨⟨hl, r⟩, h1, h2⟩ => ⟨⟨hl, r⟩, ⟨hl.1, h1⟩, ⟨hl.2.1, h2⟩⟩⟩))
  exact ⟨hl_all.trans (hcongr.1.trans hr_all),
    fun j hju => (hl_bot j).trans
      ((hcongr.2 j (fun _ hX => mem_suppFin_phiSinkFin hf hQ u hu j hju hX.2)).trans (hr_bot j))⟩

lemma piece3_no_botJ_ne {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q₀ : TreeQuiver.FinQuiver (f + 2)} (hQ₀ : QuiverSys.exactAdjD f S Q₀)
    (u : Fin (f + 2)) (hu : u ∈ S) (j : Fin (f + 2)) (hjS : j ∈ S) (hju : j ≠ u)
    {X₁ X₂ : Finset (QuiverSys.SubRoot f S)}
    (hlin : isLinFin f S Q₀ X₁ X₂) (hne : X₁ ≠ X₂)
    (h1 : QuiverSys.simpleSubRoot u hu ∉ X₁) (h2 : QuiverSys.simpleSubRoot u hu ∈ X₂) :
    ¬ (j ∉ suppFin S X₁ ∧ j ∈ suppFin S (atomFin hlin hne)) := by
  rintro ⟨hj_not, hj_in⟩
  let su := QuiverSys.simpleSubRoot u hu
  let W := Set.toFinset (TypeDTilting.Torsion.close (subH Q₀)
    (insert su (X₁ : Set (QuiverSys.SubRoot f S))))
  have hWc : isClosedFin f S Q₀ W := by
    dsimp only [isClosedFin, W]; rw [Set.coe_toFinset]; exact torsion_closed_close _ _
  have h1W : X₁ ⊆ W := fun r hr =>
    Set.mem_toFinset.mpr (torsion_subset_close _ _ (Set.mem_insert_of_mem su hr))
  have hW2 : W ⊆ X₂ := by
    rw [← Finset.coe_subset]; dsimp only [W]; rw [Set.coe_toFinset]
    have hins : insert su (X₁ : Set (QuiverSys.SubRoot f S)) ⊆ (X₂ : Set (QuiverSys.SubRoot f S)) :=
      Set.insert_subset h2 (Finset.coe_subset.mpr hlin.2.2.1)
    exact (torsion_close_mono (subH Q₀) hins).trans hlin.2.1.le
  have hsuW : su ∈ W :=
    Set.mem_toFinset.mpr (torsion_subset_close _ _ (Set.mem_insert su _))
  have hZW : atomFin hlin hne ⊆ W :=
    (atomFin_spec hlin hne).2.2.2.2 W hWc h1W hW2 (fun e => h1 (e ▸ hsuW))
  let Mj := torsionSet Q₀ {(.inr ⟨j, hjS⟩ : QuiverSys.SubVertex f S)}
  have hMj_cl : TypeDTilting.Torsion.Closed (subH Q₀) Mj := torsionSet_closed hf hQ₀ _
  have hins_Mj : insert su (X₁ : Set (QuiverSys.SubRoot f S)) ⊆ Mj := by
    rintro r (rfl | hr)
    · refine ⟨fun _ hx => by simp at hx, fun i hi => ?_⟩
      rw [congrArg Subtype.val (Sum.inr.inj (Finset.mem_singleton.mp hi))]
      dsimp only [su, QuiverSys.simpleSubRoot]; rw [PosRoots.vecD_simpleD, if_neg hju]
    · refine ⟨fun _ hx => by simp at hx, fun i hi => ?_⟩
      rw [congrArg Subtype.val (Sum.inr.inj (Finset.mem_singleton.mp hi))]
      exact vecD_zero_of_suppFin_sub (Finset.Subset.refl _) hr hj_not
  have hW_Mj : (W : Set (QuiverSys.SubRoot f S)) ⊆ Mj := by
    dsimp only [W]; rw [Set.coe_toFinset]
    exact (torsion_close_mono (subH Q₀) hins_Mj).trans hMj_cl.le
  obtain ⟨_, z, hz, hnez⟩ := Finset.mem_filter.mp hj_in
  exact hnez ((hW_Mj (hZW hz)).2 ⟨j, hjS⟩ (Finset.mem_singleton_self _))

lemma restrictQ_erase_flipAt {n : ℕ} (S : Finset (Fin n)) (u : Fin n)
    (Q : TreeQuiver.FinQuiver n) :
    QuiverSys.restrictQ (S.erase u) (TreeQuiver.flipAt u Q) =
      QuiverSys.restrictQ (S.erase u) Q := by
  cases Q
  simp only [QuiverSys.restrictQ, TreeQuiver.flipAt, TreeQuiver.FinQuiver.mk.injEq]
  funext i j
  by_cases h : i ∈ S.erase u ∧ j ∈ S.erase u
  · simp [h, Finset.ne_of_mem_erase h.1, Finset.ne_of_mem_erase h.2]
  · rw [if_neg h, if_neg h]

lemma botJ_flipAt_ne {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (u : Fin (f + 2)) (hu : u ∈ S) (hus : TreeQuiver.isSink Q u)
    (j : Fin (f + 2)) (hjS : j ∈ S) (hju : j ≠ u) :
    botJ f S Q j = botJ f S (TreeQuiver.flipAt u Q) j := by
  let su := QuiverSys.simpleSubRoot u hu
  let Q' := TreeQuiver.flipAt u Q
  have hQ' := QuiverSys.exactAdjD_flipAt u hQ
  have hsrc : TreeQuiver.isSource Q' u := TreeQuiver.isSource_flipAt_of_isSink Q u hus
  have hsQ := nat_card_pair_split3
    (fun p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) =>
      ∃ (hlin : isLinFin f S Q p.1 p.2) (hne : p.1 ≠ p.2),
        j ∉ suppFin S p.1 ∧ j ∈ suppFin S (atomFin hlin hne))
    (fun _ ⟨hlin, _⟩ => hlin.2.2.1) su
  have hsQ' := nat_card_pair_split3
    (fun p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) =>
      ∃ (hlin : isLinFin f S Q' p.1 p.2) (hne : p.1 ≠ p.2),
        j ∉ suppFin S p.1 ∧ j ∈ suppFin S (atomFin hlin hne))
    (fun _ ⟨hlin, _⟩ => hlin.2.2.1) su
  have h1a := (piece1_sink_congr hf hQ u hu hus).2 j hju
  have h1b := ((piece1_source_congr hf hQ' u hu hsrc).2 j).trans
    (by rw [restrictQ_erase_flipAt])
  have h2 := (piece2_refl_congr hf hQ u hu hus).2 j hju
  have h3a : Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      (∃ (hlin : isLinFin f S Q p.1 p.2) (hne : p.1 ≠ p.2),
        j ∉ suppFin S p.1 ∧ j ∈ suppFin S (atomFin hlin hne)) ∧ su ∉ p.1 ∧ su ∈ p.2} = 0 :=
    nat_card_of_isEmpty ⟨fun ⟨_, ⟨hlin, hne, hj_not, hj_in⟩, hn1, hm2⟩ =>
      piece3_no_botJ_ne hf hQ u hu j hjS hju hlin hne hn1 hm2 ⟨hj_not, hj_in⟩⟩
  have h3b : Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      (∃ (hlin : isLinFin f S Q' p.1 p.2) (hne : p.1 ≠ p.2),
        j ∉ suppFin S p.1 ∧ j ∈ suppFin S (atomFin hlin hne)) ∧ su ∉ p.1 ∧ su ∈ p.2} = 0 :=
    nat_card_of_isEmpty ⟨fun ⟨_, ⟨hlin, hne, hj_not, hj_in⟩, hn1, hm2⟩ =>
      piece3_no_botJ_ne hf hQ' u hu j hjS hju hlin hne hn1 hm2 ⟨hj_not, hj_in⟩⟩
  dsimp only [Q', su] at hsQ hsQ' h1a h1b h2 h3a h3b
  dsimp only [botJ, BotPred]
  rw [hsQ, hsQ', h1a, h1b, h2, h3a, h3b]
  omega

lemma applyFlipSeq_append_one {n : ℕ} (l : List (Fin n)) (k : Fin n)
    (R : TreeQuiver.FinQuiver n) :
    QuiverSys.applyFlipSeq (l ++ [k]) R = TreeQuiver.flipAt k (QuiverSys.applyFlipSeq l R) := by
  induction l generalizing R with
  | nil => rfl
  | cons u l ih => exact ih (TreeQuiver.flipAt u R)

lemma botJ_flipAt_self {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k) :
    botJ f S Q k = botJ f S (TreeQuiver.flipAt k Q) k := by
  let Q' := TreeQuiver.flipAt k Q
  have hQ' := QuiverSys.exactAdjD_flipAt k hQ
  have hsrc : TreeQuiver.isSource Q' k := TreeQuiver.isSource_flipAt_of_isSink Q k hks
  obtain ⟨ks, hnd, hmem, hval⟩ := QuiverSys.exists_flipSeq_ending_at_source hf hQ' k hk hsrc
  have hk_not : k ∉ ks := fun hc =>
    (List.nodup_append.mp hnd).2.2 k hc k (List.mem_singleton.mpr rfl) rfl
  have hv_ks : QuiverSys.validFlipSeqOn S ks Q' := (validFlipSeqOn_split hval).1
  have hperm : QuiverSys.applyFlipSeq (ks ++ [k]) Q' = Q' :=
    QuiverSys.applyFlipSeq_perm_on (ks ++ [k]) hnd hmem Q' hQ'.1
  rw [applyFlipSeq_append_one] at hperm
  have hend : QuiverSys.applyFlipSeq ks Q' = Q := by
    have := congrArg (TreeQuiver.flipAt k) hperm
    rwa [TreeQuiver.flipAt_invol, TreeQuiver.flipAt_invol] at this
  have hseq : ∀ (l : List (Fin (f + 2))) (R : TreeQuiver.FinQuiver (f + 2)),
      QuiverSys.exactAdjD f S R → QuiverSys.validFlipSeqOn S l R → k ∉ l →
      botJ f S R k = botJ f S (QuiverSys.applyFlipSeq l R) k := by
    intro l
    induction l with
    | nil => intro _ _ _ _; rfl
    | cons u l ih =>
      intro R hR ⟨huS, hus, hv'⟩ hkn
      have hku : k ≠ u := fun e => hkn (e ▸ List.mem_cons_self)
      have hkn' : k ∉ l := fun hc => hkn (List.mem_cons_of_mem u hc)
      exact (botJ_flipAt_ne hf hR u huS hus k hk hku).trans
        (ih (TreeQuiver.flipAt u R) (QuiverSys.exactAdjD_flipAt u hR) hv' hkn')
  have h := hseq ks Q' hQ' hv_ks hk_not
  rw [hend] at h
  exact h.symm

lemma botJ_sinkReachOn {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q₁ Q₂ : TreeQuiver.FinQuiver (f + 2)}
    (hreach : QuiverSys.SinkReachOn S Q₁ Q₂) (hQ₁ : QuiverSys.exactAdjD f S Q₁)
    (j : Fin (f + 2)) (hjS : j ∈ S) :
    botJ f S Q₁ j = botJ f S Q₂ j := by
  induction hreach with
  | refl _ => rfl
  | @step Q_a _ u hu hus _ ih =>
    have hstep : botJ f S Q_a j = botJ f S (TreeQuiver.flipAt u Q_a) j := by
      by_cases hju : j = u
      · subst hju; exact botJ_flipAt_self hf hQ₁ j hjS hus
      · exact botJ_flipAt_ne hf hQ₁ u hu hus j hjS hju
    exact hstep.trans (ih (QuiverSys.exactAdjD_flipAt u hQ₁))

lemma p3_source_eq_botJ {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q_src : TreeQuiver.FinQuiver (f + 2)} (hQ_src : QuiverSys.exactAdjD f S Q_src)
    (k : Fin (f + 2)) (hk : k ∈ S) (hsrc : TreeQuiver.isSource Q_src k) :
    let sk := QuiverSys.simpleSubRoot k hk
    Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      isLinFin f S Q_src p.1 p.2 ∧ sk ∉ p.1 ∧ sk ∈ p.2} =
    botJ f S Q_src k := by
  let sk := QuiverSys.simpleSubRoot k hk
  have hTS : S.erase k ⊆ S := Finset.erase_subset k S
  have hsu_nonpos : ∀ b₀ : QuiverSys.SubRoot f (S.erase k),
      subEul Q_src sk (inclSubRootSet hTS b₀) ≤ 0 := by
    intro b₀
    dsimp only [subEul, sk, QuiverSys.simpleSubRoot]
    rw [QuiverSys.vecD_eq_stdBasis_simpleD]
    dsimp only [TreeQuiver.bilin, TreeQuiver.stdBasis]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have h0 : ∑ i ∈ Finset.univ.erase k,
        ∑ j : Fin (f + 2), (if i = k then (1 : ℤ) else 0) *
          PosRoots.vecD (inclSubRootSet hTS b₀).val j * TreeQuiver.eulMat Q_src i j = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      simp [Finset.ne_of_mem_erase hi]
    rw [h0, add_zero]
    simp only [↓reduceIte, one_mul]
    apply Finset.sum_nonpos
    intro j _
    by_cases hjk : j = k
    · subst hjk
      have hzk : PosRoots.vecD (inclSubRootSet hTS b₀).val j = 0 :=
        b₀.property j (Finset.notMem_erase j S)
      rw [hzk]; simp
    · dsimp only [TreeQuiver.eulMat]
      rw [if_neg (Ne.symm hjk)]
      have hnn := QuiverSys.vecD_nonneg (inclSubRootSet hTS b₀).val j
      split_ifs <;> omega
  dsimp only [botJ, BotPred]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  rintro ⟨X₁, X₂⟩
  dsimp only
  constructor
  · rintro ⟨hlin, hnot1, hin2⟩
    have hne : X₁ ≠ X₂ := fun e => hnot1 (e ▸ hin2)
    have hsub1 := (not_simple_iff_supp_sub_erase_source hf hQ_src k hk hsrc hlin.1).mp hnot1
    have hk_not1 : k ∉ suppFin S X₁ := fun hc => (Finset.notMem_erase k S) (hsub1 hc)
    refine ⟨hlin, hne, hk_not1, ?_⟩
    by_contra hk_notZ
    let Z₁ := atomFin hlin hne
    have hspec := atomFin_spec hlin hne
    let U₁ : Set (QuiverSys.SubRoot f S) := insert sk (X₁ : Set (QuiverSys.SubRoot f S))
    let B := Set.toFinset (TypeDTilting.Torsion.close (subH Q_src) U₁)
    have hBc : isClosedFin f S Q_src B := by
      dsimp only [isClosedFin, B]; rw [Set.coe_toFinset]; exact torsion_closed_close _ _
    have h1B : X₁ ⊆ B := fun r hr =>
      Set.mem_toFinset.mpr (torsion_subset_close (subH Q_src) U₁ (Set.mem_insert_of_mem sk hr))
    have hB2 : B ⊆ X₂ := by
      rw [← Finset.coe_subset]; dsimp only [B]; rw [Set.coe_toFinset]
      exact (torsion_close_mono (subH Q_src)
        (Set.insert_subset hin2 (Finset.coe_subset.mpr hlin.2.2.1))).trans hlin.2.1.le
    have hskB : sk ∈ B :=
      Set.mem_toFinset.mpr (torsion_subset_close (subH Q_src) U₁ (Set.mem_insert sk _))
    have hZB : Z₁ ⊆ B := hspec.2.2.2.2 B hBc h1B hB2 (fun e => hnot1 (e ▸ hskB))
    obtain ⟨hc1₀, hmap1, _⟩ := isClosedFin_preimage_inclSet hf hTS hQ_src hlin.1 hsub1
    apply hspec.2.2.2.1
    apply Finset.Subset.antisymm _ hspec.2.1
    intro z hz
    have hzk : PosRoots.vecD z.val k = 0 :=
      vecD_zero_of_suppFin_sub (Finset.Subset.refl _) hz hk_notZ
    let z₀ : QuiverSys.SubRoot f (S.erase k) := ⟨z.val, fun m hm =>
      if hmk : m = k then hmk ▸ hzk
      else z.property m (fun h => hm (Finset.mem_erase.mpr ⟨hmk, h⟩))⟩
    have hz_eq : inclSubRootSet hTS z₀ = z := Subtype.ext rfl
    let X₁₀ : Finset (QuiverSys.SubRoot f (S.erase k)) :=
      Finset.univ.filter (fun r₀ => inclSubRootSet hTS r₀ ∈ X₁)
    have hz₀ : z₀ ∈ X₁₀ := by
      have hcl : TypeDTilting.Torsion.Closed (subH (QuiverSys.restrictQ (S.erase k) Q_src))
          (X₁₀ : Set (QuiverSys.SubRoot f (S.erase k))) := hc1₀
      rw [← Finset.mem_coe, ← hcl]
      intro b₀ hb₀
      have hb'_right : inclSubRootSet hTS b₀ ∈
          TypeDTilting.Torsion.right (subH Q_src) U₁ := by
        rintro a (rfl | ha)
        · dsimp only [subH]; have := hsu_nonpos b₀; omega
        · rw [← hmap1] at ha
          obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp ha
          dsimp only [subH]
          rw [subEul_inclSubRootSet hTS Q_src a₀ b₀]
          exact hb₀ a₀ ha₀
      have hzB := Set.mem_toFinset.mp (hZB hz)
      dsimp only [subH]
      rw [← subEul_inclSubRootSet hTS Q_src z₀ b₀, hz_eq]
      exact hzB _ hb'_right
    rw [← hz_eq, ← hmap1]
    exact Finset.mem_map.mpr ⟨z₀, hz₀, rfl⟩
  · rintro ⟨hlin, hne, hk_not1, hk_inZ⟩
    have hnot1 : sk ∉ X₁ := fun hc => hk_not1 (Finset.mem_filter.mpr ⟨hk, sk, hc, by
      dsimp only [sk, QuiverSys.simpleSubRoot]; rw [PosRoots.vecD_simpleD, if_pos rfl]; omega⟩)
    have hspec := atomFin_spec hlin hne
    have hinZ : sk ∈ atomFin hlin hne := by
      by_contra hnotZ
      have hsubZ := (not_simple_iff_supp_sub_erase_source hf hQ_src k hk hsrc hspec.1).mp hnotZ
      exact (Finset.notMem_erase k S) (hsubZ hk_inZ)
    exact ⟨hlin, hnot1, hspec.2.2.1 hinZ⟩

lemma oppQ_invol {n : ℕ} (Q : TreeQuiver.FinQuiver n) : oppQ (oppQ Q) = Q := by
  cases Q; rfl

noncomputable def oppRightFin {f : ℕ} {S : Finset (Fin (f + 2))}
    (Q : TreeQuiver.FinQuiver (f + 2))
    (X : Finset (QuiverSys.SubRoot f S)) : Finset (QuiverSys.SubRoot f S) :=
  Set.toFinset (TypeDTilting.Torsion.right (subH Q) (X : Set (QuiverSys.SubRoot f S)))

lemma coe_oppRightFin {f : ℕ} {S : Finset (Fin (f + 2))}
    (Q : TreeQuiver.FinQuiver (f + 2)) (X : Finset (QuiverSys.SubRoot f S)) :
    (oppRightFin Q X : Set (QuiverSys.SubRoot f S)) =
      TypeDTilting.Torsion.right (subH Q) (X : Set (QuiverSys.SubRoot f S)) :=
  Set.coe_toFinset _

lemma mem_oppRightFin {f : ℕ} {S : Finset (Fin (f + 2))}
    (Q : TreeQuiver.FinQuiver (f + 2)) (X : Finset (QuiverSys.SubRoot f S))
    (r : QuiverSys.SubRoot f S) :
    r ∈ oppRightFin Q X ↔
      r ∈ TypeDTilting.Torsion.right (subH Q) (X : Set (QuiverSys.SubRoot f S)) :=
  Set.mem_toFinset

lemma oppRightFin_prop {f : ℕ} {S : Finset (Fin (f + 2))}
    (Q : TreeQuiver.FinQuiver (f + 2)) {X : Finset (QuiverSys.SubRoot f S)}
    (hX : isClosedFin f S Q X) :
    isClosedFin f S (oppQ Q) (oppRightFin Q X) ∧ oppRightFin (oppQ Q) (oppRightFin Q X) = X := by
  have hc := closed_right_oppQ Q hX
  refine ⟨?_, Finset.coe_inj.mp ?_⟩
  · dsimp only [isClosedFin]; rw [coe_oppRightFin]; exact hc.1
  · rw [coe_oppRightFin, coe_oppRightFin]; exact hc.2

lemma oppRightFin_anti {f : ℕ} {S : Finset (Fin (f + 2))}
    (Q : TreeQuiver.FinQuiver (f + 2)) {X A : Finset (QuiverSys.SubRoot f S)}
    (h : X ⊆ A) : oppRightFin Q A ⊆ oppRightFin Q X := fun r hr =>
  (mem_oppRightFin Q X r).mpr (fun a ha => (mem_oppRightFin Q A r).mp hr a (h ha))

lemma oppRightFin_isLinFin {f : ℕ} {S : Finset (Fin (f + 2))}
    (Q : TreeQuiver.FinQuiver (f + 2)) {X₁ X₂ : Finset (QuiverSys.SubRoot f S)}
    (hlin : isLinFin f S Q X₁ X₂) :
    isLinFin f S (oppQ Q) (oppRightFin Q X₂) (oppRightFin Q X₁) := by
  rcases hlin with ⟨hc1, hc2, h12, hcomp⟩
  refine ⟨(oppRightFin_prop Q hc2).1, (oppRightFin_prop Q hc1).1, oppRightFin_anti Q h12, ?_⟩
  intro WA WB hcWA hcWB h2A hA1 h2B hB1
  have e1 := (oppRightFin_prop Q hc1).2
  have e2 := (oppRightFin_prop Q hc2).2
  have hWA := oppRightFin_prop (oppQ Q) hcWA
  have hWB := oppRightFin_prop (oppQ Q) hcWB
  rw [oppQ_invol] at hWA hWB
  rcases hcomp (oppRightFin (oppQ Q) WB) (oppRightFin (oppQ Q) WA) hWB.1 hWA.1
    (by rw [← e1]; exact oppRightFin_anti (oppQ Q) hB1)
    (by rw [← e2]; exact oppRightFin_anti (oppQ Q) h2B)
    (by rw [← e1]; exact oppRightFin_anti (oppQ Q) hA1)
    (by rw [← e2]; exact oppRightFin_anti (oppQ Q) h2A) with h | h
  · left; have h' := oppRightFin_anti Q h; rwa [hWA.2, hWB.2] at h'
  · right; have h' := oppRightFin_anti Q h; rwa [hWA.2, hWB.2] at h'

lemma p3_sink_eq_opp_source {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k) :
    let sk := QuiverSys.simpleSubRoot k hk
    Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      isLinFin f S Q p.1 p.2 ∧ sk ∉ p.1 ∧ sk ∈ p.2} =
    Nat.card {q : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      isLinFin f S (oppQ Q) q.1 q.2 ∧ sk ∉ q.1 ∧ sk ∈ q.2} := by
  let sk := QuiverSys.simpleSubRoot k hk
  have hQ_opp := exactAdjD_oppQ hQ
  have hsrc_opp : TreeQuiver.isSource (oppQ Q) k := fun i => hks i
  have hInv_prop : ∀ Y, isClosedFin f S (oppQ Q) Y →
      isClosedFin f S Q (oppRightFin (oppQ Q) Y) ∧ oppRightFin Q (oppRightFin (oppQ Q) Y) = Y := by
    intro Y hY
    have h := oppRightFin_prop (oppQ Q) hY
    rwa [oppQ_invol] at h
  have hlin_inv : ∀ Y₁ Y₂, isLinFin f S (oppQ Q) Y₁ Y₂ →
      isLinFin f S Q (oppRightFin (oppQ Q) Y₂) (oppRightFin (oppQ Q) Y₁) := by
    intro Y₁ Y₂ hlin
    have h := oppRightFin_isLinFin (oppQ Q) hlin
    rwa [oppQ_invol] at h
  have hsk_iff : ∀ X, isClosedFin f S Q X → (sk ∈ X ↔ sk ∉ oppRightFin Q X) := by
    intro X hX
    have hcl_opp := (oppRightFin_prop Q hX).1
    rw [not_simple_iff_supp_sub_erase_source hf hQ_opp k hk hsrc_opp hcl_opp]
    have hX_eq : (X : Set (QuiverSys.SubRoot f S)) =
        TypeDTilting.Torsion.left (subH Q)
          ((oppRightFin Q X : Finset (QuiverSys.SubRoot f S)) : Set (QuiverSys.SubRoot f S)) := by
      rw [coe_oppRightFin]; exact hX.symm
    constructor
    · intro hsk j hj
      obtain ⟨hjS, b, hb, hneb⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_erase.mpr ⟨fun e => hneb ?_, hjS⟩
      rw [e]
      have hsk' : sk ∈ (X : Set (QuiverSys.SubRoot f S)) := hsk
      rw [hX_eq] at hsk'
      have hnb : ¬ subH Q sk b := hsk' b hb
      dsimp only [subH] at hnb
      rw [subEul_sink_simple_left k hk hks b] at hnb
      have := QuiverSys.vecD_nonneg b.val k
      omega
    · intro hsub
      change sk ∈ (X : Set (QuiverSys.SubRoot f S))
      rw [hX_eq]
      intro b hb
      have hbk : PosRoots.vecD b.val k = 0 :=
        vecD_zero_of_suppFin_sub hsub hb (Finset.notMem_erase k S)
      dsimp only [subH]
      rw [subEul_sink_simple_left k hk hks b, hbk]
      omega
  apply Nat.card_congr
  exact
    { toFun := fun ⟨⟨X₁, X₂⟩, hlin, hn1, hm2⟩ =>
        ⟨(oppRightFin Q X₂, oppRightFin Q X₁), oppRightFin_isLinFin Q hlin,
         (hsk_iff X₂ hlin.2.1).mp hm2,
         by
           by_contra hc
           exact hn1 ((hsk_iff X₁ hlin.1).mpr hc)⟩
      invFun := fun ⟨⟨Y₁, Y₂⟩, hlin, hn1, hm2⟩ =>
        ⟨(oppRightFin (oppQ Q) Y₂, oppRightFin (oppQ Q) Y₁), hlin_inv Y₁ Y₂ hlin,
         fun hc => by
           have h1 := (hsk_iff (oppRightFin (oppQ Q) Y₂) (hInv_prop Y₂ hlin.2.1).1).mp hc
           rw [(hInv_prop Y₂ hlin.2.1).2] at h1
           exact h1 hm2,
         by
           have h1 := (hsk_iff (oppRightFin (oppQ Q) Y₁) (hInv_prop Y₁ hlin.1).1).mpr
           rw [(hInv_prop Y₁ hlin.1).2] at h1
           exact h1 hn1⟩
      left_inv := fun ⟨⟨X₁, X₂⟩, hlin, _, _⟩ =>
        Subtype.ext (Prod.ext (oppRightFin_prop Q hlin.1).2 (oppRightFin_prop Q hlin.2.1).2)
      right_inv := fun ⟨⟨Y₁, Y₂⟩, hlin, _, _⟩ =>
        Subtype.ext (Prod.ext (hInv_prop Y₁ hlin.1).2 (hInv_prop Y₂ hlin.2.1).2) }

lemma linAll_flipAt {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k) :
    linAll f S Q = linAll f S (TreeQuiver.flipAt k Q) := by
  let sk := QuiverSys.simpleSubRoot k hk
  let Q' := TreeQuiver.flipAt k Q
  have hQ' := QuiverSys.exactAdjD_flipAt k hQ
  have hsrc : TreeQuiver.isSource Q' k := TreeQuiver.isSource_flipAt_of_isSink Q k hks
  have hsQ := nat_card_pair_split3
    (fun p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) =>
      isLinFin f S Q p.1 p.2)
    (fun _ hl => hl.2.2.1) sk
  have hsQ' := nat_card_pair_split3
    (fun p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) =>
      isLinFin f S Q' p.1 p.2)
    (fun _ hl => hl.2.2.1) sk
  have h1a := (piece1_sink_congr hf hQ k hk hks).1
  have h1b := (piece1_source_congr hf hQ' k hk hsrc).1.trans
    (by rw [restrictQ_erase_flipAt])
  have h2 := (piece2_refl_congr hf hQ k hk hks).1
  have hQ_opp := exactAdjD_oppQ hQ
  obtain ⟨o₁, ho₁⟩ := exists_o_of_exactAdjD hf hQ_opp
  obtain ⟨o₂, ho₂⟩ := exists_o_of_exactAdjD hf hQ'
  have hreach : QuiverSys.SinkReachOn S (oppQ Q) Q' := by
    dsimp only [Q']; rw [ho₁, ho₂]; exact QuiverSys.sinkReachOn_restrict_typeDQ hf S o₁ o₂
  have h3 : Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
      isLinFin f S Q p.1 p.2 ∧ sk ∉ p.1 ∧ sk ∈ p.2} =
      Nat.card {p : Finset (QuiverSys.SubRoot f S) × Finset (QuiverSys.SubRoot f S) //
        isLinFin f S Q' p.1 p.2 ∧ sk ∉ p.1 ∧ sk ∈ p.2} := by
    rw [p3_sink_eq_opp_source hf hQ k hk hks,
        p3_source_eq_botJ hf hQ_opp k hk (fun i => hks i),
        p3_source_eq_botJ hf hQ' k hk hsrc]
    exact botJ_sinkReachOn hf hreach hQ_opp k hk
  dsimp only [Q', sk] at hsQ hsQ' h1a h1b h2 h3
  dsimp only [linAll]
  rw [hsQ, hsQ', h1a, h1b, h2, h3]
  omega

lemma linSame_flipAt {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q : TreeQuiver.FinQuiver (f + 2)} (hQ : QuiverSys.exactAdjD f S Q)
    (k : Fin (f + 2)) (hk : k ∈ S) (hks : TreeQuiver.isSink Q k) :
    linSame f S Q = linSame f S (TreeQuiver.flipAt k Q) := by
  have h1 := linAll_eq_linSame_add_sum_botJ hf hQ
  have h2 := linAll_eq_linSame_add_sum_botJ hf (QuiverSys.exactAdjD_flipAt k hQ)
  have hall := linAll_flipAt hf hQ k hk hks
  have hsum : ∑ j ∈ S, botJ f S Q j = ∑ j ∈ S, botJ f S (TreeQuiver.flipAt k Q) j := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hjk : j = k
    · subst hjk; exact botJ_flipAt_self hf hQ j hj hks
    · exact botJ_flipAt_ne hf hQ k hk hks j hj hjk
  omega

lemma linSame_sinkReachOn {f : ℕ} (hf : 0 < f) {S : Finset (Fin (f + 2))}
    {Q₁ Q₂ : TreeQuiver.FinQuiver (f + 2)}
    (hreach : QuiverSys.SinkReachOn S Q₁ Q₂) (hQ₁ : QuiverSys.exactAdjD f S Q₁) :
    linSame f S Q₁ = linSame f S Q₂ := by
  induction hreach with
  | refl _ => rfl
  | @step _ _ k hk hks _ ih =>
    exact (linSame_flipAt hf hQ₁ k hk hks).trans (ih (QuiverSys.exactAdjD_flipAt k hQ₁))

lemma linZero_indep {f : ℕ} (hf : 0 < f) (S : Finset (Fin (f + 2)))
    (o o' : ℕ → Bool) :
    linZero f S (QuiverSys.restrictQ S (QuiverSys.typeDQ f o)) =
      linZero f S (QuiverSys.restrictQ S (QuiverSys.typeDQ f o')) := by
  have aux : ∀ (c : ℕ) (R : Finset (Fin (f + 2))), R.card = c →
      linZero f R (QuiverSys.restrictQ R (QuiverSys.typeDQ f o)) =
        linZero f R (QuiverSys.restrictQ R (QuiverSys.typeDQ f o')) := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro R hRc
      have hQR := QuiverSys.exactAdjD_restrict_typeDQ f o R
      have hQR' := QuiverSys.exactAdjD_restrict_typeDQ f o' R
      have hsame := linSame_sinkReachOn hf
        (QuiverSys.sinkReachOn_restrict_typeDQ hf R o o') hQR
      rw [linSame_eq_sum_powerset hf hQR, linSame_eq_sum_powerset hf hQR'] at hsame
      have hR_mem : R ∈ R.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl R)
      rw [← Finset.add_sum_erase R.powerset _ hR_mem,
          ← Finset.add_sum_erase R.powerset _ hR_mem] at hsame
      have hrest : ∑ T ∈ R.powerset.erase R,
            linZero f T (QuiverSys.restrictQ T (QuiverSys.restrictQ R (QuiverSys.typeDQ f o))) =
          ∑ T ∈ R.powerset.erase R,
            linZero f T (QuiverSys.restrictQ T (QuiverSys.restrictQ R (QuiverSys.typeDQ f o'))) := by
        apply Finset.sum_congr rfl
        intro T hT
        have hTR : T ⊆ R := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
        have hTne : T ≠ R := Finset.ne_of_mem_erase hT
        have hTlt : T.card < c := hRc ▸ Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hTR, hTne⟩)
        rw [QuiverSys.restrictQ_of_subset hTR, QuiverSys.restrictQ_of_subset hTR]
        exact ih T.card hTlt T rfl
      rw [QuiverSys.restrictQ_of_subset (Finset.Subset.refl R),
          QuiverSys.restrictQ_of_subset (Finset.Subset.refl R)] at hsame
      omega
  exact aux S.card S rfl

theorem h1_main : ∀ f : ℕ, 0 < f → ∀ o o' : ℕ → Bool,
    Nat.card (TypeDTilting.Cross.LinearIntervals (f := f) o) =
      Nat.card (TypeDTilting.Cross.LinearIntervals (f := f) o') := by
  intro f hf o o'
  rw [linearIntervals_card_eq_linZero hf o, linearIntervals_card_eq_linZero hf o']
  have hid : ∀ o₁ : ℕ → Bool,
      QuiverSys.restrictQ Finset.univ (QuiverSys.typeDQ f o₁) = QuiverSys.typeDQ f o₁ := by
    intro o₁; apply QuiverSys.finQuiver_ext; funext i j; simp [QuiverSys.restrictQ]
  have h := linZero_indep hf Finset.univ o o'
  rwa [hid o, hid o'] at h

end IntervalCount

theorem OMA.solution : OMA.R_oeis_a344728_R2.H1 := IntervalCount.h1_main
