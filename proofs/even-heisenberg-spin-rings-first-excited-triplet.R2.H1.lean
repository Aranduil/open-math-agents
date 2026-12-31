import OMAReductions.R_even_heisenberg_spin_rings_first_excited_triplet_R2
import Mathlib

/-!
The first excited level of the antiferromagnetic Heisenberg ring with six sites

For six sites and every local dimension d ≥ 2, that is, every spin s = (d−1)/2,
the ring has a second lowest level. Its eigenspace has dimension three and
every vector in it satisfies S² v = 2 v, so its total spin is one.

Scope
This proves H1. It does not settle H2, the even rings with at least eight
sites, and so it does not settle the full conjecture.

Credit
J. Schnack, Unexpected properties of the first excited state of non-bipartite
Heisenberg spin rings (2000, arXiv cond-mat/0006317, Section II), states the
conjecture. Table I there gives the degeneracy three and total spin one for
six sites with s = 1/2, 1, 3/2 and 2, from numerical work. D. Kouzoudis (1998) treated
the energy levels of the ring of six spins 1/2 exactly.
W. Marshall, Antiferromagnetism (1955), found the sign rule, and E. H. Lieb and
D. C. Mattis, Ordering energy levels of interacting spin systems (1962), proved
that the lowest energies at total spin 0, 1, 2, … increase for such systems.
Their order does not compare the second singlet with the lowest triplet.
The parts of these results used here are proved below for six sites.
No priority is claimed.

Outline
Write A and B for the total spins of the two sublattices and L = 3s for their
largest value. The ring is the complete bipartite graph minus three diagonals.
In each weight sector the matrix with Marshall signs is connected, so its
lowest state is unique; overlap with an explicit state gives its total spin.
The spin-one state built from maximal A and B has energy −6s² − 2s + 2/3.
A singlet with zero coordinate at the alternating product state has no part
with maximal A or B. For it, a square for each diagonal and a three-site
estimate give energy at least −6s² − 2s + 5/6. Two singlet levels at or below
the lowest triplet would have a combination of this kind, which is impossible.
-/

namespace SixRing

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet Matrix ComplexConjugate

section Part1

section Sites

variable {N d : ℕ}

lemma site_row (i : Fin N) (A : Matrix (Fin d) (Fin d) ℂ)
    (x : Fin N → Fin d) (v : (Fin N → Fin d) → ℂ) :
    (atSite i A *ᵥ v) x = ∑ b, A (x i) b * v (Function.update x i b) := by
  unfold mulVec dotProduct
  have hu (y : Fin N → Fin d) : (∀ k, k ≠ i → x k = y k) ↔
      Function.update x i (y i) = y := by
    constructor
    · intro hg
      funext k
      by_cases hk : k = i
      · simp [hk]
      · simpa [hk] using hg k hk
    · intro hg k hk
      simpa [hk] using congrFun hg k
  simp only [atSite, of_apply, hu, ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_bij (fun y _ => y i) (fun y _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb he
    exact (Finset.mem_filter.mp ha).2.symm.trans
      ((congrArg (Function.update x i) he).trans (Finset.mem_filter.mp hb).2)
  · intro b _
    exact ⟨Function.update x i b, by simp, by simp⟩
  · intro y hy
    rw [(Finset.mem_filter.mp hy).2]

lemma site_prod (i : Fin N) (A B : Matrix (Fin d) (Fin d) ℂ) :
    atSite i A * atSite i B = atSite i (A * B) := by
  ext x y
  change (atSite i A *ᵥ (fun z => atSite i B z y)) x = _
  rw [site_row]
  have ht (b : Fin d) : (∀ k, k ≠ i → Function.update x i b k = y k) ↔
      (∀ k, k ≠ i → x k = y k) := by
    constructor <;> intro h k hk <;> simpa [hk] using h k hk
  simp only [atSite, of_apply, ht, Function.update_self, Matrix.mul_apply]
  split_ifs <;> simp_all

lemma site_other (i j : Fin N) (h : i ≠ j) (A B : Matrix (Fin d) (Fin d) ℂ)
    (x y : Fin N → Fin d) :
    (atSite i A * atSite j B) x y =
    if ∀ k, k ≠ i → k ≠ j → x k = y k then A (x i) (y i) * B (x j) (y j) else 0 := by
  change (atSite i A *ᵥ (fun z => atSite j B z y)) x = _
  rw [site_row, Finset.sum_eq_single (y i)]
  · have ht : (∀ k, k ≠ j → Function.update x i (y i) k = y k) ↔
        (∀ k, k ≠ i → k ≠ j → x k = y k) := by
      constructor
      · intro hu k hi hj
        simpa [hi] using hu k hj
      · intro hu k hj
        by_cases hi : k = i
        · simp [hi]
        · simpa [hi] using hu k hi hj
    simp only [atSite, of_apply, ht, Function.update_of_ne h.symm]
    split <;> simp
  · intro b _ hb
    have hn : ¬ ∀ k, k ≠ j → Function.update x i b k = y k := fun hu =>
      hb (by simpa using hu i h)
    simp [atSite, hn]
  · simp

lemma site_comm (i j : Fin N) (h : i ≠ j) (A B : Matrix (Fin d) (Fin d) ℂ) :
    atSite i A * atSite j B = atSite j B * atSite i A := by
  ext x y
  rw [site_other i j h, site_other j i h.symm, mul_comm]
  have ht : (∀ k, k ≠ i → k ≠ j → x k = y k) ↔ (∀ k, k ≠ j → k ≠ i → x k = y k) :=
    ⟨fun H k a b => H k b a, fun H k a b => H k b a⟩
  simp only [ht]

lemma site_star (i : Fin N) (A : Matrix (Fin d) (Fin d) ℂ) :
    (atSite i A)ᴴ = atSite i Aᴴ := by
  ext x y
  simp only [conjTranspose_apply, atSite, of_apply]
  have ht : (∀ k, k ≠ i → y k = x k) ↔ (∀ k, k ≠ i → x k = y k) :=
    ⟨fun H k h => (H k h).symm, fun H k h => (H k h).symm⟩
  simp only [ht]
  split <;> simp

lemma site_diag (i : Fin N) (f : Fin d → ℂ) :
    atSite i (diagonal f) = diagonal (fun x => f (x i)) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [atSite]
  simp only [atSite, of_apply, diagonal_apply, if_neg h]
  split
  next he =>
    exact if_neg (fun hh => h (funext fun k => by
      by_cases hk : k = i
      · simpa [hk] using hh
      · exact he k hk))
  next => rfl

lemma sp_sq (d : ℕ) : sm d * sp d =
    diagonal (fun a : Fin d => (a.val : ℂ) * (d - (a.val : ℂ))) := by
  ext a b
  simp only [Matrix.mul_apply, sm, conjTranspose_apply, sp, of_apply, diagonal_apply]
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl]
    by_cases ha : a.val = 0
    · simp [ha]
    let c : Fin d := ⟨a.val - 1, by omega⟩
    rw [Finset.sum_eq_single c]
    · rw [if_pos (show a.val = c.val + 1 by dsimp [c]; omega)]
      have he := Real.sq_sqrt (show 0 ≤ (a.val : ℝ) * (d - (a.val : ℝ)) from
        mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast a.isLt.le)))
      rw [Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, he]
      push_cast
      rfl
    · intro x _ hx
      have he : a.val ≠ x.val + 1 := fun h => hx (Fin.ext (by dsimp [c]; omega))
      simp [he]
    · simp
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs <;> simp
    omega

lemma sm_sq (d : ℕ) : sp d * sm d =
    diagonal (fun a : Fin d => ((a.val : ℂ) + 1) * (d - 1 - (a.val : ℂ))) := by
  ext a b
  simp only [Matrix.mul_apply, sm, conjTranspose_apply, sp, of_apply, diagonal_apply]
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl]
    by_cases ha : a.val + 1 < d
    · let c : Fin d := ⟨a.val + 1, ha⟩
      rw [Finset.sum_eq_single c]
      · rw [if_pos (show c.val = a.val + 1 from rfl)]
        have he := Real.sq_sqrt (show 0 ≤ (c.val : ℝ) * (d - (c.val : ℝ)) from
          mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast c.isLt.le)))
        rw [Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, he]
        dsimp [c]
        push_cast
        ring
      · intro x _ hx
        have he : x.val ≠ a.val + 1 := fun h => hx (Fin.ext h)
        simp [he]
      · simp
    · have he : ∀ x : Fin d, x.val ≠ a.val + 1 := by intro x; omega
      have h : (d : ℂ) = a.val + 1 := by exact_mod_cast (show d = a.val + 1 by omega)
      simp [he, h]
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs <;> simp
    omega

end Sites

section Forms

variable {ι : Type} [Fintype ι]

noncomputable def mass (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

noncomputable def pair (v w : ι → ℂ) : ℝ := (star v ⬝ᵥ w).re

lemma mass_eq (v : ι → ℂ) : pair v v = mass v := by
  simp [mass, pair, dotProduct, Complex.re_sum, Complex.normSq_apply]

lemma mass_pos {v : ι → ℂ} (h : v ≠ 0) : 0 < mass v := by
  have he : ∃ i, v i ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  obtain ⟨i, hi⟩ := he
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

lemma pair_add (v u w : ι → ℂ) : pair v (u + w) = pair v u + pair v w := by
  simp [pair, dotProduct_add]

lemma pair_sub (v u w : ι → ℂ) : pair v (u - w) = pair v u - pair v w := by
  simp [pair, dotProduct_sub]

lemma pair_smul (v w : ι → ℂ) (r : ℝ) : pair v ((r : ℂ) • w) = r * pair v w := by
  simp [pair, dotProduct_smul]

lemma pair_star (v w : ι → ℂ) (A : Matrix ι ι ℂ) :
    pair v (Aᴴ *ᵥ w) = pair (A *ᵥ v) w := by
  simp [pair, dotProduct_mulVec, Matrix.star_mulVec]

lemma pair_diag [DecidableEq ι] (v : ι → ℂ) (f : ι → ℝ) :
    pair v (diagonal (fun i => (f i : ℂ)) *ᵥ v) = ∑ i, f i * Complex.normSq (v i) := by
  simp only [pair, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, mul_comm (conj (v i)), Complex.mul_conj]
  simp

lemma pair_sum {α : Type} [Fintype α] (v : ι → ℂ) (f : α → ι → ℂ) :
    pair v (∑ i, f i) = ∑ i, pair v (f i) := by
  simp [pair, dotProduct_sum, Complex.re_sum]

end Forms

section Spectral

variable {ι : Type} [Fintype ι]

lemma pair_comm (v w : ι → ℂ) : pair v w = pair w v := by
  simp only [pair, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re]
  ring

lemma pair_adj (v w : ι → ℂ) (A : Matrix ι ι ℂ) :
    pair v (A *ᵥ w) = pair (Aᴴ *ᵥ v) w := by
  rw [← pair_star, conjTranspose_conjTranspose]

lemma mass_nonneg (v : ι → ℂ) : 0 ≤ mass v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma mass_add (v w : ι → ℂ) : mass (v + w) = mass v + 2 * pair v w + mass w := by
  rw [← mass_eq, pair_add, pair_comm _ v, pair_comm _ w, pair_add, pair_add, mass_eq, mass_eq,
    pair_comm w v]
  ring

lemma mass_smul (v : ι → ℂ) (r : ℝ) : mass ((r : ℂ) • v) = r ^ 2 * mass v := by
  rw [← mass_eq, pair_smul, pair_comm, pair_smul, mass_eq]
  ring

lemma mass_zero : mass (0 : ι → ℂ) = 0 := by simp [mass]

lemma eq_zero_of_mass {v : ι → ℂ} (h : mass v ≤ 0) : v = 0 := by
  by_contra hn
  exact absurd (mass_pos hn) (not_lt.mpr h)

variable [DecidableEq ι]

lemma unit_mass (V : Matrix ι ι ℂ) (hu : Vᴴ * V = 1) (v : ι → ℂ) :
    mass (V *ᵥ v) = mass v := by
  rw [← mass_eq, ← pair_star, Matrix.mulVec_mulVec, hu, one_mulVec, mass_eq]

lemma exists_diag (H : Matrix ι ι ℂ) (hh : H.IsHermitian) :
    ∃ (V : Matrix ι ι ℂ) (f : ι → ℝ), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      H = Vᴴ * diagonal (fun i => (f i : ℂ)) * V := by
  refine ⟨(hh.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ, hh.eigenvalues, ?_, ?_, ?_⟩
  · rw [conjTranspose_conjTranspose]
    exact hh.eigenvectorUnitary.property.2
  · rw [conjTranspose_conjTranspose]
    exact hh.eigenvectorUnitary.property.1
  · rw [conjTranspose_conjTranspose]
    exact hh.spectral_theorem

/-- The least eigenvalue of a Hermitian matrix bounds its quadratic form. -/
lemma min_eig [Nonempty ι] (H : Matrix ι ι ℂ) (hh : H.IsHermitian) :
    ∃ t : ℝ, (∃ v, v ≠ 0 ∧ H *ᵥ v = (t : ℂ) • v) ∧ ∀ y, t * mass y ≤ pair y (H *ᵥ y) := by
  obtain ⟨V, f, h1, h2, hf⟩ := exists_diag H hh
  obtain ⟨i, hi⟩ := Finite.exists_min f
  refine ⟨f i, ⟨Vᴴ *ᵥ Pi.single i 1, ?_, ?_⟩, fun y => ?_⟩
  · intro h0
    have := congrArg (fun x => V *ᵥ x) h0
    simp only [mulVec_mulVec, h2, one_mulVec, mulVec_zero] at this
    simpa using congrFun this i
  · have hdiag : diagonal (fun k => (f k : ℂ)) *ᵥ Pi.single i 1 =
        (f i : ℂ) • (Pi.single i (1 : ℂ)) := by
      funext k
      by_cases hk : k = i <;> simp [mulVec_diagonal, hk]
    conv_lhs => rw [hf]
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ V, h2, one_mulVec,
      ← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_smul]
  · conv_rhs => rw [hf, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pair_star, pair_diag]
    rw [← unit_mass V h1 y, mass, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hi k) (Complex.normSq_nonneg _)

/-- A vector attaining the lower bound of the form is an eigenvector. -/
lemma eig_of_min (H : Matrix ι ι ℂ) (hh : H.IsHermitian) (t : ℝ)
    (ht : ∀ y, t * mass y ≤ pair y (H *ᵥ y)) (v : ι → ℂ)
    (hv : pair v (H *ᵥ v) ≤ t * mass v) : H *ᵥ v = (t : ℂ) • v := by
  set y := H *ᵥ v - (t : ℂ) • v with hy
  have key (r : ℝ) : 0 ≤ 2 * r * mass y + r ^ 2 * (pair y (H *ᵥ y) - t * mass y) := by
    have h1 := ht (v + (r : ℂ) • y)
    have h2 : pair y (H *ᵥ v) - t * pair y v = mass y := by
      rw [← pair_smul, ← pair_sub, ← hy, mass_eq]
    have h3 : pair v (H *ᵥ y) = pair y (H *ᵥ v) := by
      rw [pair_adj, hh.eq, pair_comm]
    rw [mass_add, mass_smul, pair_smul, mulVec_add, mulVec_smul, pair_add, pair_smul,
      pair_comm (v + _), pair_comm (v + _), pair_add, pair_add, pair_smul, pair_smul,
      pair_comm _ v, pair_comm _ v, pair_comm (H *ᵥ v) y, pair_comm (H *ᵥ y) y, h3,
      pair_comm v y] at h1
    have h4 := congrArg (fun x => 2 * r * x) h2
    linarith
  have hm : mass y ≤ 0 := by
    by_contra! hn
    set c := pair y (H *ᵥ y) - t * mass y
    have hc : 0 ≤ c := sub_nonneg.mpr (ht y)
    have h := key (-mass y / (c + 1))
    have e : 2 * (-mass y / (c + 1)) * mass y + (-mass y / (c + 1)) ^ 2 * c =
        -(mass y ^ 2 * (c + 2)) / (c + 1) ^ 2 := by
      field_simp
      ring
    rw [e] at h
    have : 0 < (mass y ^ 2 * (c + 2)) / (c + 1) ^ 2 := by positivity
    rw [neg_div] at h
    linarith
  exact sub_eq_zero.mp (eq_zero_of_mass hm)

/-- Spectral projection onto one eigenspace, commuting with everything that commutes
with the matrix. -/
lemma exists_proj (C : Matrix ι ι ℂ) (hh : C.IsHermitian) (l : ℝ) :
    ∃ P : Matrix ι ι ℂ, P * P = P ∧ Pᴴ = P ∧ C * P = (l : ℂ) • P ∧
      (∀ x, C *ᵥ x = (l : ℂ) • x → P *ᵥ x = x) ∧ ∀ X, C * X = X * C → P * X = X * P := by
  obtain ⟨V, f, h1, h2, hf⟩ := exists_diag C hh
  let g : ι → ℂ := fun i => if f i = l then 1 else 0
  have cancel (A B : Matrix ι ι ℂ) : (Vᴴ * A * V) * (Vᴴ * B * V) = Vᴴ * (A * B) * V := by
    calc _ = Vᴴ * A * (V * Vᴴ) * B * V := by noncomm_ring
      _ = _ := by rw [h2]; noncomm_ring
  have back (A : Matrix ι ι ℂ) : Vᴴ * (V * A * Vᴴ) * V = A := by
    calc _ = (Vᴴ * V) * A * (Vᴴ * V) := by noncomm_ring
      _ = _ := by rw [h1]; noncomm_ring
  have fwd (A : Matrix ι ι ℂ) : V * (Vᴴ * A * V) * Vᴴ = A := by
    calc _ = (V * Vᴴ) * A * (V * Vᴴ) := by noncomm_ring
      _ = _ := by rw [h2]; noncomm_ring
  refine ⟨Vᴴ * diagonal g * V, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cancel, diagonal_mul_diagonal]
    congr 3
    funext i
    simp only [g]
    split_ifs <;> simp
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose, Matrix.mul_assoc]
    congr 3
    funext i
    simp only [g, Pi.star_apply]
    split_ifs <;> simp
  · rw [hf, cancel, diagonal_mul_diagonal, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    congr 3
    funext i
    simp only [g, Pi.smul_apply, smul_eq_mul]
    split_ifs with h <;> simp [h]
  · intro x hx
    have e : diagonal (fun i => (f i : ℂ)) *ᵥ (V *ᵥ x) = (l : ℂ) • (V *ᵥ x) := by
      rw [← mulVec_smul, ← hx, hf, mulVec_mulVec, mulVec_mulVec]
      congr 1
      calc _ = 1 * diagonal (fun i => (f i : ℂ)) * V := by rw [Matrix.one_mul]
        _ = _ := by rw [← h2]; noncomm_ring
    have e' : diagonal g *ᵥ (V *ᵥ x) = V *ᵥ x := by
      funext i
      have hi := congrFun e i
      rw [mulVec_diagonal] at hi ⊢
      simp only [Pi.smul_apply, smul_eq_mul, g] at hi ⊢
      split_ifs with h
      · rw [one_mul]
      · have : ((f i : ℂ) - l) * (V *ᵥ x) i = 0 := by rw [sub_mul, hi, sub_self]
        rcases mul_eq_zero.mp this with h0 | h0
        · exact absurd (by exact_mod_cast sub_eq_zero.mp h0) h
        · rw [h0, mul_zero]
    rw [← mulVec_mulVec, ← mulVec_mulVec, e', mulVec_mulVec, h1, one_mulVec]
  · intro X hX
    set Y := V * X * Vᴴ with hY
    have hc : diagonal (fun i => (f i : ℂ)) * Y = Y * diagonal (fun i => (f i : ℂ)) := by
      have a := congrArg (fun M => V * M * Vᴴ) hX
      rw [← back X, hf, cancel, cancel, fwd, fwd] at a
      exact a
    have hg : diagonal g * Y = Y * diagonal g := by
      ext i j
      have hij := congrFun (congrFun hc i) j
      rw [diagonal_mul, mul_diagonal] at hij ⊢
      by_cases h : f i = f j
      · simp only [g, h]
        ring
      · have : ((f i : ℂ) - f j) * Y i j = 0 := by rw [sub_mul, hij]; ring
        rcases mul_eq_zero.mp this with h0 | h0
        · exact absurd (by exact_mod_cast sub_eq_zero.mp h0) h
        · rw [h0, mul_zero, zero_mul]
    rw [← back X, cancel, cancel, ← hY, hg]

end Spectral

end Part1

section Part2

section Spin

variable {ι : Type} [Fintype ι]

/-- The commutation and adjoint relations of a spin. -/
structure Spin (Z U D : Matrix ι ι ℂ) : Prop where
  hz : Zᴴ = Z
  hU : Uᴴ = D
  zu : Z * U = U * Z + U
  ud : U * D = D * U + Z + Z

variable {Z U D : Matrix ι ι ℂ}

lemma Spin.hD (h : Spin Z U D) : Dᴴ = U := by rw [← h.hU, conjTranspose_conjTranspose]

lemma Spin.zd (h : Spin Z U D) : Z * D = D * Z - D := by
  have e := congrArg Matrix.conjTranspose h.zu
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, h.hU, h.hz] at e
  rw [e, add_sub_cancel_right]

/-- The Casimir matrix. -/
def cas (Z U D : Matrix ι ι ℂ) : Matrix ι ι ℂ := Z * Z + Z + D * U

lemma Spin.cas_u (h : Spin Z U D) : cas Z U D * U = U * cas Z U D := by
  have e : cas Z U D * U - U * cas Z U D =
      Z * (Z * U - (U * Z + U)) + (Z * U - (U * Z + U)) * Z + (Z * U - (U * Z + U))
        + (Z * U - (U * Z + U))
        - (U * D - (D * U + Z + Z)) * U - (Z * U - (U * Z + U)) - (Z * U - (U * Z + U)) := by
    unfold cas
    noncomm_ring
  rw [h.zu, h.ud] at e
  simpa [sub_eq_zero] using e

lemma Spin.cas_z (h : Spin Z U D) : cas Z U D * Z = Z * cas Z U D := by
  have e : cas Z U D * Z - Z * cas Z U D =
      - (D * (Z * U - (U * Z + U))) - (Z * D - (D * Z - D)) * U := by
    unfold cas
    noncomm_ring
  rw [h.zu, h.zd] at e
  simpa [sub_eq_zero] using e

lemma Spin.cas_h (h : Spin Z U D) : (cas Z U D)ᴴ = cas Z U D := by
  simp only [cas, conjTranspose_add, conjTranspose_mul, h.hz, h.hU, h.hD]

lemma Spin.cas_d (h : Spin Z U D) : cas Z U D * D = D * cas Z U D := by
  have e := congrArg Matrix.conjTranspose h.cas_u
  rw [conjTranspose_mul, conjTranspose_mul, h.hU, h.cas_h] at e
  exact e.symm

lemma Spin.mass_d (h : Spin Z U D) (v : ι → ℂ) :
    mass (D *ᵥ v) = mass (U *ᵥ v) + 2 * pair v (Z *ᵥ v) := by
  rw [← mass_eq, ← mass_eq, ← pair_star, ← pair_star, h.hD, h.hU, mulVec_mulVec, mulVec_mulVec,
    h.ud, add_mulVec, add_mulVec, pair_add, pair_add]
  ring

lemma Spin.pair_cas (h : Spin Z U D) (v : ι → ℂ) :
    pair v (cas Z U D *ᵥ v) = mass (Z *ᵥ v) + (mass (U *ᵥ v) + mass (D *ᵥ v)) / 2 := by
  rw [h.mass_d, cas, add_mulVec, add_mulVec, pair_add, pair_add, ← mulVec_mulVec, ← mulVec_mulVec,
    pair_adj v _ Z, pair_adj v _ D, h.hz, h.hD, mass_eq, mass_eq]
  ring

lemma Spin.up (h : Spin Z U D) {v : ι → ℂ} {a : ℝ} (hv : Z *ᵥ v = (a : ℂ) • v) :
    Z *ᵥ (U *ᵥ v) = ((a + 1 : ℝ) : ℂ) • (U *ᵥ v) := by
  rw [mulVec_mulVec, h.zu, add_mulVec, ← mulVec_mulVec, hv, mulVec_smul]
  push_cast
  rw [add_smul, one_smul]

lemma Spin.down (h : Spin Z U D) {v : ι → ℂ} {a : ℝ} (hv : Z *ᵥ v = (a : ℂ) • v) :
    Z *ᵥ (D *ᵥ v) = ((a - 1 : ℝ) : ℂ) • (D *ᵥ v) := by
  rw [mulVec_mulVec, h.zd, sub_mulVec, ← mulVec_mulVec, hv, mulVec_smul]
  push_cast
  rw [sub_smul, one_smul]

lemma cas_top {v : ι → ℂ} {a : ℝ} (hu : U *ᵥ v = 0) (hv : Z *ᵥ v = (a : ℂ) • v) :
    cas Z U D *ᵥ v = ((a * (a + 1) : ℝ) : ℂ) • v := by
  rw [cas, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hu, mulVec_zero, add_zero,
    hv, mulVec_smul, hv, smul_smul, ← add_smul]
  push_cast
  congr 1
  ring

lemma Spin.top_nonneg (h : Spin Z U D) {v : ι → ℂ} {a : ℝ} (hn : v ≠ 0) (hu : U *ᵥ v = 0)
    (hv : Z *ᵥ v = (a : ℂ) • v) : 0 ≤ a := by
  have e := h.mass_d v
  rw [hu, mass_zero, zero_add, hv, pair_smul, mass_eq] at e
  have := mass_nonneg (D *ᵥ v)
  have := mass_pos hn
  by_contra! hc
  nlinarith

/-- A nonzero invariant subspace contains a vector of top weight. -/
lemma Spin.exists_top (h : Spin Z U D) (L : ℝ)
    (hint : ∀ (v : ι → ℂ) (a : ℂ), v ≠ 0 → Z *ᵥ v = a • v → ∃ k : ℕ, a = ((L - k : ℝ) : ℂ))
    (W : Submodule ℂ (ι → ℂ)) (hne : ∃ x ∈ W, x ≠ 0)
    (hWz : ∀ x ∈ W, Z *ᵥ x ∈ W) (hWu : ∀ x ∈ W, U *ᵥ x ∈ W) :
    ∃ w ∈ W, ∃ k : ℕ, w ≠ 0 ∧ U *ᵥ w = 0 ∧ Z *ᵥ w = ((L - k : ℝ) : ℂ) • w := by
  classical
  obtain ⟨x0, hx0, hx1⟩ := hne
  have : Nontrivial W := ⟨⟨⟨x0, hx0⟩, 0, fun e => hx1 (congrArg Subtype.val e)⟩⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue ((toLin' Z).restrict hWz)
  obtain ⟨x, hx⟩ := ha.exists_hasEigenvector
  have e1 : Z *ᵥ (x : ι → ℂ) = a • (x : ι → ℂ) := congrArg Subtype.val hx.apply_eq_smul
  have e2 : (x : ι → ℂ) ≠ 0 := fun e => hx.2 (Subtype.ext e)
  obtain ⟨k0, hk0⟩ := hint _ _ e2 e1
  have hex : ∃ k : ℕ, ∃ w ∈ W, w ≠ 0 ∧ Z *ᵥ w = ((L - k : ℝ) : ℂ) • w :=
    ⟨k0, x, x.2, e2, by rw [← hk0]; exact e1⟩
  obtain ⟨w, hw, hw0, hwz⟩ := Nat.find_spec hex
  refine ⟨w, hw, Nat.find hex, hw0, ?_, hwz⟩
  by_contra hu
  have hz := h.up hwz
  obtain ⟨j, hj⟩ := hint _ _ hu hz
  have hj' : L - (Nat.find hex : ℕ) + 1 = L - (j : ℝ) := by exact_mod_cast hj
  have hlt : j < Nat.find hex := by
    have : (j : ℝ) < Nat.find hex := by linarith
    exact_mod_cast this
  exact Nat.find_min hex hlt ⟨_, hWu _ hw, hu, by rw [← hj']; exact hz⟩

/-- An upper bound tested on top vectors holds on the whole space. -/
lemma Spin.upper [DecidableEq ι] (h : Spin Z U D) (L c : ℝ)
    (hint : ∀ (v : ι → ℂ) (a : ℂ), v ≠ 0 → Z *ᵥ v = a • v → ∃ k : ℕ, a = ((L - k : ℝ) : ℂ))
    (F : Matrix ι ι ℂ) (hF : Fᴴ = F) (hFu : U * F = F * U) (hFz : Z * F = F * Z)
    (test : ∀ (w : ι → ℂ) (k : ℕ), w ≠ 0 → U *ᵥ w = 0 → Z *ᵥ w = ((L - k : ℝ) : ℂ) • w →
      pair w (F *ᵥ w) ≤ c * mass w) (v : ι → ℂ) :
    pair v (F *ᵥ v) ≤ c * mass v := by
  rcases isEmpty_or_nonempty ι with he | he
  · simp [pair, mass]
  obtain ⟨t, ⟨x, hx0, hx⟩, ht⟩ := min_eig (-F) (by rw [Matrix.IsHermitian, conjTranspose_neg, hF])
  let W := LinearMap.ker (toLin' (-F - (t : ℂ) • 1))
  have hW (y : ι → ℂ) : y ∈ W ↔ (-F) *ᵥ y = (t : ℂ) • y := by
    simp only [W, LinearMap.mem_ker, toLin'_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  have inv (A : Matrix ι ι ℂ) (hA : A * F = F * A) : ∀ y ∈ W, A *ᵥ y ∈ W := by
    intro y hy
    rw [hW] at hy ⊢
    rw [mulVec_mulVec, neg_mul, ← hA, ← mul_neg, ← mulVec_mulVec, hy, mulVec_smul]
  obtain ⟨w, hw, k, hw0, hwu, hwz⟩ := h.exists_top L hint W ⟨x, (hW x).mpr hx, hx0⟩
    (inv Z hFz) (inv U hFu)
  have h1 := test w k hw0 hwu hwz
  have neg (y : ι → ℂ) : pair y ((-F) *ᵥ y) = - pair y (F *ᵥ y) := by
    simp [pair, neg_mulVec, dotProduct_neg]
  have h2 : pair w ((-F) *ᵥ w) = t * mass w := by rw [(hW w).mp hw, pair_smul, mass_eq]
  have h3 := ht v
  rw [neg] at h2 h3
  have h4 := mass_pos hw0
  have h5 : -t ≤ c := by
    by_contra! hc
    nlinarith
  nlinarith [mass_nonneg v]

end Spin

section Escape

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A one-site triple acting as a vector under the total spin. -/
structure Local (Z U D z u e : Matrix ι ι ℂ) : Prop where
  hz : zᴴ = z
  hu : uᴴ = e
  uz : U * z = z * U - u
  uu : U * u = u * U
  ue : U * e = e * U + z + z
  zz : Z * z = z * Z
  zu : Z * u = u * Z + u
  ze : Z * e = e * Z - e

variable {Z U D : Matrix ι ι ℂ} {z u e : Fin 3 → Matrix ι ι ℂ}

/-- Spectral projection data. -/
structure Proj (C P : Matrix ι ι ℂ) (l : ℝ) : Prop where
  sq : P * P = P
  adj : Pᴴ = P
  eig : C * P = (l : ℂ) • P
  fix : ∀ x, C *ᵥ x = (l : ℂ) • x → P *ᵥ x = x
  comm : ∀ X, C * X = X * C → P * X = X * P

lemma Proj.pair_self {C P : Matrix ι ι ℂ} {l : ℝ} (h : Proj C P l) (v : ι → ℂ) :
    pair v (P *ᵥ v) = mass (P *ᵥ v) := by
  rw [← mass_eq, ← pair_star, h.adj, mulVec_mulVec, h.sq]

def esc (P : Matrix ι ι ℂ) (z u e : Fin 3 → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ i, (z i * P * z i + z i * P * z i + e i * P * u i + u i * P * e i)

noncomputable def escMass (P : Matrix ι ι ℂ) (z u e : Fin 3 → Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  ∑ i, (mass (P *ᵥ z i *ᵥ v) + (mass (P *ᵥ u i *ᵥ v) + mass (P *ᵥ e i *ᵥ v)) / 2)

lemma pair_esc {C P : Matrix ι ι ℂ} {l : ℝ} (hP : Proj C P l)
    (hl : ∀ i, Local Z U D (z i) (u i) (e i)) (v : ι → ℂ) :
    pair v (esc P z u e *ᵥ v) = 2 * escMass P z u e v := by
  rw [esc, escMass, Matrix.sum_mulVec, pair_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := hl i
  have he : (e i)ᴴ = u i := by rw [← hh.hu, conjTranspose_conjTranspose]
  simp only [add_mulVec, pair_add, ← mulVec_mulVec]
  rw [pair_adj v _ (z i), pair_adj v _ (e i), pair_adj v _ (u i), hh.hz, he, hh.hu,
    hP.pair_self, hP.pair_self, hP.pair_self]
  ring

lemma esc_u {P : Matrix ι ι ℂ} (hP : P * U = U * P)
    (hl : ∀ i, Local Z U D (z i) (u i) (e i)) : U * esc P z u e = esc P z u e * U := by
  rw [esc, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨_, _, uz, uu, ue, _, _, _⟩ := hl i
  have h1 : U * (z i * P * z i) = z i * P * z i * U - z i * P * u i - u i * P * z i := by
    calc _ = (U * z i) * P * z i := by noncomm_ring
      _ = z i * (U * P) * z i - u i * P * z i := by rw [uz]; noncomm_ring
      _ = z i * P * (U * z i) - u i * P * z i := by rw [← hP]; noncomm_ring
      _ = _ := by rw [uz]; noncomm_ring
  have h2 : U * (e i * P * u i) = e i * P * u i * U + z i * P * u i + z i * P * u i := by
    calc _ = (U * e i) * P * u i := by noncomm_ring
      _ = e i * (U * P) * u i + z i * P * u i + z i * P * u i := by rw [ue]; noncomm_ring
      _ = e i * P * (U * u i) + z i * P * u i + z i * P * u i := by rw [← hP]; noncomm_ring
      _ = _ := by rw [uu]; noncomm_ring
  have h3 : U * (u i * P * e i) = u i * P * e i * U + u i * P * z i + u i * P * z i := by
    calc _ = (U * u i) * P * e i := by noncomm_ring
      _ = u i * (U * P) * e i := by rw [uu]; noncomm_ring
      _ = u i * P * (U * e i) := by rw [← hP]; noncomm_ring
      _ = _ := by rw [ue]; noncomm_ring
  rw [mul_add, mul_add, mul_add, h1, h2, h3]
  noncomm_ring

lemma esc_z {P : Matrix ι ι ℂ} (hP : P * Z = Z * P)
    (hl : ∀ i, Local Z U D (z i) (u i) (e i)) : Z * esc P z u e = esc P z u e * Z := by
  rw [esc, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨_, _, _, _, _, zz, zu, ze⟩ := hl i
  have h1 : Z * (z i * P * z i) = z i * P * z i * Z := by
    calc _ = (Z * z i) * P * z i := by noncomm_ring
      _ = z i * (Z * P) * z i := by rw [zz]; noncomm_ring
      _ = z i * P * (Z * z i) := by rw [← hP]; noncomm_ring
      _ = _ := by rw [zz]; noncomm_ring
  have h2 : Z * (e i * P * u i) = e i * P * u i * Z := by
    calc _ = (Z * e i) * P * u i := by noncomm_ring
      _ = e i * (Z * P) * u i - e i * P * u i := by rw [ze]; noncomm_ring
      _ = e i * P * (Z * u i) - e i * P * u i := by rw [← hP]; noncomm_ring
      _ = _ := by rw [zu]; noncomm_ring
  have h3 : Z * (u i * P * e i) = u i * P * e i * Z := by
    calc _ = (Z * u i) * P * e i := by noncomm_ring
      _ = u i * (Z * P) * e i + u i * P * e i := by rw [zu]; noncomm_ring
      _ = u i * P * (Z * e i) + u i * P * e i := by rw [← hP]; noncomm_ring
      _ = _ := by rw [ze]; noncomm_ring
  rw [mul_add, mul_add, mul_add, h1, h2, h3]
  noncomm_ring

lemma escMass_nonneg (P : Matrix ι ι ℂ) (v : ι → ℂ) : 0 ≤ escMass P z u e v :=
  Finset.sum_nonneg fun _ _ => add_nonneg (mass_nonneg _)
    (div_nonneg (add_nonneg (mass_nonneg _) (mass_nonneg _)) (by norm_num))

/-- For a top vector of weight `L - 1` whose squared norms after `u i` add up as in `cnt`, the quantity
`escMass` is at least `5/6` of the squared norm. -/
lemma esc_one (h : Spin Z U D) (hl : ∀ i, Local Z U D (z i) (u i) (e i)) (n : ℕ) (hn : 1 ≤ n)
    {P : Matrix ι ι ℂ} (hP : Proj (cas Z U D) P (3 * n / 2 * (3 * n / 2 + 1)))
    {w : ι → ℂ} (hu : U *ᵥ w = 0) (hz : Z *ᵥ w = ((3 * n / 2 - 1 : ℝ) : ℂ) • w)
    (cnt : ∑ i, mass (u i *ᵥ w) = n * mass w) :
    5 / 6 * mass w ≤ escMass P z u e w := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have PU : P * U = U * P := hP.comm U h.cas_u
  have PZ : P * Z = Z * P := hP.comm Z h.cas_z
  have term (i : Fin 3) : (1 / (3 * n) + 1 / 2) * mass (u i *ᵥ w) ≤
      mass (P *ᵥ z i *ᵥ w) + (mass (P *ᵥ u i *ᵥ w) + mass (P *ᵥ e i *ᵥ w)) / 2 := by
    obtain ⟨_, _, uz, uu, _, zz, zu, _⟩ := hl i
    have a1 : U *ᵥ (u i *ᵥ w) = 0 := by
      rw [mulVec_mulVec, uu, ← mulVec_mulVec, hu, mulVec_zero]
    have a2 : Z *ᵥ (u i *ᵥ w) = ((3 * n / 2 : ℝ) : ℂ) • (u i *ᵥ w) := by
      rw [mulVec_mulVec, zu, add_mulVec, ← mulVec_mulVec, hz, mulVec_smul]
      push_cast
      module
    have a3 : P *ᵥ (u i *ᵥ w) = u i *ᵥ w := hP.fix _ (cas_top a1 a2)
    set q := P *ᵥ z i *ᵥ w with hq
    have b1 : U *ᵥ q = ((-1 : ℝ) : ℂ) • (u i *ᵥ w) := by
      rw [hq, mulVec_mulVec, ← PU, ← mulVec_mulVec, mulVec_mulVec _ U, uz, sub_mulVec,
        ← mulVec_mulVec, hu, mulVec_zero, zero_sub, mulVec_neg, a3]
      simp
    have b2 : Z *ᵥ q = ((3 * n / 2 - 1 : ℝ) : ℂ) • q := by
      rw [hq, mulVec_mulVec, ← PZ, ← mulVec_mulVec, mulVec_mulVec _ Z, zz, ← mulVec_mulVec, hz,
        mulVec_smul, mulVec_smul]
    have b3 : cas Z U D *ᵥ q = ((3 * n / 2 * (3 * n / 2 + 1) : ℝ) : ℂ) • q := by
      rw [hq, mulVec_mulVec, hP.eig, smul_mulVec]
    have b4 := h.pair_cas q
    rw [h.mass_d q, b1, b2, b3, pair_smul, pair_smul, mass_smul, mass_smul, mass_eq] at b4
    have b5 : mass (u i *ᵥ w) = 3 * n * mass q := by linarith
    rw [a3, b5]
    have := mass_nonneg (P *ᵥ e i *ᵥ w)
    have e : (1 / (3 * (n : ℝ)) + 1 / 2) * (3 * n * mass q) = mass q + 3 * n * mass q / 2 := by
      field_simp
    rw [e]
    linarith
  have s := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => term i
  rw [← Finset.mul_sum, cnt] at s
  refine le_trans ?_ s
  have e : (1 / (3 * (n : ℝ)) + 1 / 2) * (n * mass w) = (1 / 3 + n / 2) * mass w := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) (mass_nonneg w)

/-- The three-site estimate, with any number of spectator sites. -/
theorem escape (h : Spin Z U D) (hl : ∀ i, Local Z U D (z i) (u i) (e i)) (n : ℕ) (hn : 1 ≤ n)
    (hint : ∀ (v : ι → ℂ) (a : ℂ), v ≠ 0 → Z *ᵥ v = a • v →
      ∃ k : ℕ, a = ((3 * n / 2 - k : ℝ) : ℂ))
    (cnt : ∀ w : ι → ℂ, Z *ᵥ w = ((3 * n / 2 - 1 : ℝ) : ℂ) • w →
      ∑ i, mass (u i *ᵥ w) = n * mass w)
    {P : Matrix ι ι ℂ} (hP : Proj (cas Z U D) P (3 * n / 2 * (3 * n / 2 + 1))) (v : ι → ℂ)
    (hv : P *ᵥ v = 0) :
    pair v (cas Z U D *ᵥ v) - 3 * escMass P z u e v ≤
      (3 * n / 2 * (3 * n / 2 - 1) - 5 / 2) * mass v := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have PU : P * U = U * P := hP.comm U h.cas_u
  have PZ : P * Z = Z * P := hP.comm Z h.cas_z
  set K := esc P z u e with hK
  have Kh : Kᴴ = K := by
    rw [hK, esc, conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh := hl i
    have he : (e i)ᴴ = u i := by rw [← hh.hu, conjTranspose_conjTranspose]
    simp only [conjTranspose_add, conjTranspose_mul, hh.hz, hh.hu, he, hP.adj, Matrix.mul_assoc]
  set r : ℝ := 2 * (3 * n + 3) with hr
  let F := cas Z U D + cas Z U D - (K + K + K) - (r : ℂ) • P
  have pF (x : ι → ℂ) : pair x (F *ᵥ x) = 2 * pair x (cas Z U D *ᵥ x) - 6 * escMass P z u e x
      - r * mass (P *ᵥ x) := by
    simp only [F, sub_mulVec, add_mulVec, pair_sub, pair_add, smul_mulVec, pair_smul]
    rw [hK, pair_esc hP hl, hP.pair_self]
    ring
  have key := h.upper (3 * n / 2) (2 * (3 * n / 2 * (3 * n / 2 - 1) - 5 / 2)) hint F
    (by simp only [F, conjTranspose_sub, conjTranspose_add, conjTranspose_smul, h.cas_h, Kh,
          hP.adj, Complex.star_def, Complex.conj_ofReal])
    (by simp only [F, mul_sub, mul_add, sub_mul, add_mul, h.cas_u, hK, esc_u PU hl,
          mul_smul_comm, smul_mul_assoc, PU])
    (by simp only [F, mul_sub, mul_add, sub_mul, add_mul, h.cas_z, hK, esc_z PZ hl,
          mul_smul_comm, smul_mul_assoc, PZ])
    (by
      intro w k hw0 hwu hwz
      have m0 := mass_pos hw0
      have a0 := h.top_nonneg hw0 hwu hwz
      have c0 := cas_top (D := D) hwu hwz
      have K0 := escMass_nonneg (z := z) (u := u) (e := e) P w
      have P0 := mass_nonneg (P *ᵥ w)
      rw [pF, c0, pair_smul, mass_eq]
      rcases Nat.lt_or_ge k 2 with hk | hk
      · interval_cases k
        · have : P *ᵥ w = w := hP.fix _ (by rw [c0]; norm_num)
          rw [this, hr]
          norm_num
          nlinarith
        · have hwz' : Z *ᵥ w = ((3 * n / 2 - 1 : ℝ) : ℂ) • w := by simpa using hwz
          have := esc_one h hl n hn hP hwu hwz' (cnt w hwz')
          have : 0 ≤ r := by rw [hr]; positivity
          push_cast
          nlinarith [mul_nonneg this P0]
      · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
        have hn2 : (2 : ℝ) ≤ n := by
          have : 1 < n := by
            by_contra! hc
            have : (n : ℝ) ≤ 1 := by exact_mod_cast hc
            linarith
          exact_mod_cast this
        have : 0 ≤ r := by rw [hr]; positivity
        have h1 : (3 * (n : ℝ) / 2 - k) * (3 * n / 2 - k + 1) ≤
            (3 * n / 2 * (3 * n / 2 - 1) - 5 / 2) := by nlinarith
        nlinarith [mul_nonneg this P0, mul_le_mul_of_nonneg_right h1 m0.le]) v
  rw [pF, hv, mass_zero] at key
  linarith

end Escape

end Part2

section Part3

section Fam

variable {N d : ℕ} {α : Type} [Fintype α]

/-- The sum of a one-site matrix over a family of sites. -/
noncomputable def fam (g : α → Fin N) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ := ∑ i, atSite (g i) A

/-- The sum of the basis indices over a family of sites. -/
def cnt (g : α → Fin N) (x : Fin N → Fin d) : ℕ := ∑ i, (x (g i)).val

lemma site_add (i : Fin N) (A B : Matrix (Fin d) (Fin d) ℂ) :
    atSite i (A + B) = atSite i A + atSite i B := by
  ext x y
  simp only [atSite, of_apply, Matrix.add_apply]
  split_ifs <;> simp

lemma site_neg (i : Fin N) (A : Matrix (Fin d) (Fin d) ℂ) :
    atSite i (-A) = -atSite i A := by
  ext x y
  simp only [atSite, of_apply, Matrix.neg_apply]
  split_ifs <;> simp

lemma fam_site {g : α → Fin N} (hg : Function.Injective g) (j : α)
    {A B C : Matrix (Fin d) (Fin d) ℂ} (h : A * B = B * A + C) :
    fam g A * atSite (g j) B = atSite (g j) B * fam g A + atSite (g j) C := by
  classical
  rw [fam, Finset.sum_mul, Finset.mul_sum]
  have e (i : α) : atSite (g i) A * atSite (g j) B =
      atSite (g j) B * atSite (g i) A + if i = j then atSite (g j) C else 0 := by
    split_ifs with hij
    · subst hij
      rw [site_prod, site_prod, h, site_add]
    · rw [site_comm _ _ (fun h => hij (hg h)), add_zero]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _)]

lemma fam_far {g : α → Fin N} (k : Fin N) (hk : ∀ i, g i ≠ k)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    fam g A * atSite k B = atSite k B * fam g A := by
  rw [fam, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => site_comm _ _ (hk i) A B

lemma fam_fam {g : α → Fin N} (hg : Function.Injective g)
    {A B C : Matrix (Fin d) (Fin d) ℂ} (h : A * B = B * A + C) :
    fam g A * fam g B = fam g B * fam g A + fam g C := by
  conv_lhs => rw [fam.eq_def g B]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => fam_site hg j h, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  rfl

lemma fam_apart {β : Type} [Fintype β] {g : α → Fin N} {f : β → Fin N} (h : ∀ i j, g i ≠ f j)
    (A B : Matrix (Fin d) (Fin d) ℂ) : fam g A * fam f B = fam f B * fam g A := by
  conv_lhs => rw [fam.eq_def f B]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => fam_far (f j) (fun i => h i j) A B,
    ← Finset.sum_mul]
  rfl

lemma fam_star (g : α → Fin N) (A : Matrix (Fin d) (Fin d) ℂ) : (fam g A)ᴴ = fam g Aᴴ := by
  simp only [fam, conjTranspose_sum, site_star]

lemma sz_star (d : ℕ) : (sz d)ᴴ = sz d := by
  rw [sz, diagonal_conjTranspose]
  congr 1
  funext a
  simp

lemma sm_star (d : ℕ) : (sm d)ᴴ = sp d := by rw [sm, conjTranspose_conjTranspose]

lemma one_zu (d : ℕ) : sz d * sp d = sp d * sz d + sp d := by
  ext a b
  simp only [Matrix.add_apply, sz, diagonal_mul, mul_diagonal, sp, of_apply]
  split_ifs with h
  · rw [h]
    push_cast
    ring
  · ring

lemma one_ud (d : ℕ) : sp d * sm d = sm d * sp d + (sz d + sz d) := by
  rw [sp_sq, sm_sq, sz, diagonal_add, diagonal_add]
  congr 1
  funext a
  ring

lemma one_zd (d : ℕ) : sz d * sm d = sm d * sz d + -sm d := by
  have e := congrArg Matrix.conjTranspose (one_zu d)
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, sz_star] at e
  change sm d * sz d = sz d * sm d + sm d at e
  rw [e, add_neg_cancel_right]

lemma one_uz (d : ℕ) : sp d * sz d = sz d * sp d + -sp d := by
  rw [one_zu, add_neg_cancel_right]

lemma fam_spin {g : α → Fin N} (hg : Function.Injective g) :
    Spin (fam g (sz d)) (fam g (sp d)) (fam g (sm d)) where
  hz := by rw [fam_star, sz_star]
  hU := fam_star _ _
  zu := fam_fam hg (one_zu d)
  ud := by
    rw [fam_fam hg (one_ud d), add_assoc]
    congr 1
    simp only [fam, site_add, Finset.sum_add_distrib]

lemma fam_local {g : α → Fin N} (hg : Function.Injective g) (i : α) :
    Local (fam g (sz d)) (fam g (sp d)) (fam g (sm d))
      (atSite (g i) (sz d)) (atSite (g i) (sp d)) (atSite (g i) (sm d)) where
  hz := by rw [site_star, sz_star]
  hu := site_star _ _
  uz := by rw [fam_site hg i (one_uz d), site_neg, sub_eq_add_neg]
  uu := by
    have h := fam_site hg i (A := sp d) (B := sp d) (C := 0) (by simp)
    have h0 : atSite (g i) (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by ext; simp [atSite]
    rw [h, h0, add_zero]
  ue := by rw [fam_site hg i (one_ud d), site_add, add_assoc]
  zz := by
    have h := fam_site hg i (A := sz d) (B := sz d) (C := 0) (by simp)
    have h0 : atSite (g i) (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by ext; simp [atSite]
    rw [h, h0, add_zero]
  zu := fam_site hg i (one_zu d)
  ze := by rw [fam_site hg i (one_zd d), site_neg, sub_eq_add_neg]

lemma site_spin (i : Fin N) :
    Spin (atSite i (sz d)) (atSite i (sp d)) (atSite i (sm d)) where
  hz := by rw [site_star, sz_star]
  hU := site_star _ _
  zu := by rw [site_prod, site_prod, one_zu, site_add]
  ud := by rw [site_prod, site_prod, one_ud, site_add, site_add, add_assoc]

end Fam

section Count

variable {N n : ℕ} {α : Type} [Fintype α]

lemma site_mass (i : Fin N) (v : (Fin N → Fin (n + 1)) → ℂ) :
    mass (atSite i (sz (n + 1)) *ᵥ v) +
      (mass (atSite i (sp (n + 1)) *ᵥ v) + mass (atSite i (sm (n + 1)) *ᵥ v)) / 2 =
      n / 2 * (n / 2 + 1) * mass v := by
  rw [← (site_spin i).pair_cas v]
  have e : cas (atSite i (sz (n + 1))) (atSite i (sp (n + 1))) (atSite i (sm (n + 1))) =
      diagonal (fun _ => ((n / 2 * (n / 2 + 1) : ℝ) : ℂ)) := by
    rw [cas, site_prod, site_prod, sp_sq, sz, diagonal_mul_diagonal, site_diag, site_diag,
      site_diag, diagonal_add, diagonal_add]
    congr 1
    funext x
    push_cast
    ring
  rw [e, pair_diag, mass, Finset.mul_sum]

lemma z_apply (g : α → Fin N) (v : (Fin N → Fin (n + 1)) → ℂ) (x : Fin N → Fin (n + 1)) :
    (fam g (sz (n + 1)) *ᵥ v) x = ((Fintype.card α * n / 2 - cnt g x : ℝ) : ℂ) * v x := by
  rw [fam, Matrix.sum_mulVec, Finset.sum_apply]
  simp only [sz, site_diag, mulVec_diagonal]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, cnt]
  push_cast
  rw [nsmul_eq_mul]
  ring

lemma z_eig {g : α → Fin N} {v : (Fin N → Fin (n + 1)) → ℂ} {a : ℂ}
    (h : fam g (sz (n + 1)) *ᵥ v = a • v) (x : Fin N → Fin (n + 1)) (hx : v x ≠ 0) :
    a = ((Fintype.card α * n / 2 - cnt g x : ℝ) : ℂ) := by
  have e := congrFun h x
  rw [z_apply, Pi.smul_apply, smul_eq_mul] at e
  exact (mul_right_cancel₀ hx e).symm

lemma z_hint (g : α → Fin N) (v : (Fin N → Fin (n + 1)) → ℂ) (a : ℂ) (hv : v ≠ 0)
    (h : fam g (sz (n + 1)) *ᵥ v = a • v) :
    ∃ k : ℕ, a = ((Fintype.card α * n / 2 - k : ℝ) : ℂ) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hv
  exact ⟨_, z_eig h x hx⟩

lemma one_down (g : Fin 3 → Fin N) (w : (Fin N → Fin (n + 1)) → ℂ)
    (h : fam g (sz (n + 1)) *ᵥ w = ((3 * n / 2 - 1 : ℝ) : ℂ) • w) :
    ∑ i, mass (atSite (g i) (sp (n + 1)) *ᵥ w) = n * mass w := by
  have e (i : Fin 3) : mass (atSite (g i) (sp (n + 1)) *ᵥ w) =
      ∑ x, (((x (g i)).val : ℝ) * (n + 1 - (x (g i)).val)) * Complex.normSq (w x) := by
    rw [← mass_eq, ← pair_star, site_star, mulVec_mulVec]
    change pair w ((atSite (g i) (sm (n + 1)) * atSite (g i) (sp (n + 1))) *ᵥ w) = _
    rw [site_prod, sp_sq, site_diag, ← pair_diag]
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm, mass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul]
  by_cases hx : w x = 0
  · simp [hx]
  congr 1
  have c := z_eig h x hx
  have c' : cnt g x = 1 := by
    have : (3 * n / 2 - 1 : ℝ) = Fintype.card (Fin 3) * n / 2 - cnt g x := by exact_mod_cast c
    rw [Fintype.card_fin] at this
    push_cast at this
    have : (cnt g x : ℝ) = 1 := by linarith
    exact_mod_cast this
  rw [cnt, Fin.sum_univ_three] at c'
  rw [Fin.sum_univ_three]
  have : ((x (g 0)).val = 1 ∧ (x (g 1)).val = 0 ∧ (x (g 2)).val = 0) ∨
      ((x (g 0)).val = 0 ∧ (x (g 1)).val = 1 ∧ (x (g 2)).val = 0) ∨
      ((x (g 0)).val = 0 ∧ (x (g 1)).val = 0 ∧ (x (g 2)).val = 1) := by omega
  rcases this with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c] <;> norm_num

end Count

end Part3

section Part4

section Component

variable {ι : Type} [Fintype ι]

lemma add_pair (u w v : ι → ℂ) : pair (u + w) v = pair u v + pair w v := by
  rw [pair_comm, pair_add, pair_comm v, pair_comm v]

lemma sub_pair (u w v : ι → ℂ) : pair (u - w) v = pair u v - pair w v := by
  rw [pair_comm, pair_sub, pair_comm v, pair_comm v]

lemma smul_pair (u v : ι → ℂ) (r : ℝ) : pair ((r : ℂ) • u) v = r * pair u v := by
  rw [pair_comm, pair_smul, pair_comm v]

/-- One spin component of the energy estimate. -/
lemma component {P Q : Matrix ι ι ℂ} (hP : ∀ v, pair v (P *ᵥ v) = mass (P *ᵥ v))
    (hQ : ∀ v, pair v (Q *ᵥ v) = mass (Q *ᵥ v)) (aP : Pᴴ = P) (aQ : Qᴴ = Q)
    (hPQ : P * Q = Q * P) (x y : Fin 3 → ι → ℂ) (a : ι → ℂ)
    (ha : a = ∑ i, x i) (hb : ∑ i, y i = ((-1 : ℝ) : ℂ) • a)
    (Py : ∀ i, P *ᵥ y i = 0) (Qx : ∀ i, Q *ᵥ x i = 0) :
    pair a (∑ i, y i) - ∑ i, pair (x i) (y i) ≥
      -(1 / 3) * mass a - (1 / 2) * ∑ i, (mass (x i) + mass (y i)) +
        (1 / 2) * ∑ i, (mass (P *ᵥ x i) + mass (Q *ᵥ y i)) := by
  have Pa : P *ᵥ a = 0 := by
    have : P *ᵥ (∑ i, y i) = 0 := by
      rw [Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun i _ => Py i
    rw [hb, mulVec_smul] at this
    simpa using this
  have Qa : Q *ᵥ a = 0 := by
    rw [ha, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun i _ => Qx i
  have z0 (v : ι → ℂ) : pair v 0 = 0 := by simp [pair]
  have term (i : Fin 3) : 0 ≤ mass (x i) + mass (y i) + 4 / 9 * mass a - 2 * pair (x i) (y i)
      - 4 / 3 * pair a (x i) + 4 / 3 * pair a (y i) - mass (P *ᵥ x i) - mass (Q *ᵥ y i) := by
    have h0 := mass_nonneg (x i - y i - ((2 / 3 : ℝ) : ℂ) • a - P *ᵥ x i + Q *ᵥ y i)
    have p1 : pair (P *ᵥ x i) (y i) = 0 := by rw [← pair_star, aP, Py, z0]
    have p2 : pair (P *ᵥ x i) a = 0 := by rw [← pair_star, aP, Pa, z0]
    have p3 : pair (Q *ᵥ y i) (x i) = 0 := by rw [← pair_star, aQ, Qx, z0]
    have p4 : pair (Q *ᵥ y i) a = 0 := by rw [← pair_star, aQ, Qa, z0]
    have p5 : pair (P *ᵥ x i) (Q *ᵥ y i) = 0 := by
      rw [← pair_star, aP, mulVec_mulVec, hPQ, ← mulVec_mulVec, Py, mulVec_zero, z0]
    have p6 := hP (x i)
    have p7 := hQ (y i)
    rw [← mass_eq] at h0
    simp only [pair_add, pair_sub, pair_smul, add_pair, sub_pair, smul_pair] at h0
    simp only [mass_eq] at h0
    linarith [pair_comm (y i) (x i), pair_comm (x i) a, pair_comm (y i) a,
      pair_comm (P *ᵥ x i) (x i), pair_comm (y i) (P *ᵥ x i), pair_comm a (P *ᵥ x i),
      pair_comm (x i) (Q *ᵥ y i), pair_comm (Q *ᵥ y i) (y i), pair_comm a (Q *ᵥ y i),
      pair_comm (Q *ᵥ y i) (P *ᵥ x i)]
  have s := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => term i
  have e1 : ∑ i, pair a (x i) = mass a := by rw [← pair_sum, ← ha, mass_eq]
  have e2 : ∑ i, pair a (y i) = -mass a := by rw [← pair_sum, hb, pair_smul, mass_eq]; ring
  have e3 : pair a (∑ i, y i) = -mass a := by rw [hb, pair_smul, mass_eq]; ring
  rw [e3]
  simp only [Fin.sum_univ_three] at s e1 e2 ⊢
  linarith

end Component

section Six

variable {n : ℕ}

/-- The two sublattices, paired so that partners are opposite sites. -/
def ev : Fin 3 → Fin 6 := ![0, 2, 4]

def od : Fin 3 → Fin 6 := ![3, 5, 1]

lemma ev_inj : Function.Injective ev := by decide

lemma od_inj : Function.Injective od := by decide

lemma ev_od : ∀ i j, ev i ≠ od j := by decide

lemma total (A : Matrix (Fin n) (Fin n) ℂ) : fam (N := 6) id A = fam ev A + fam od A := by
  simp only [fam, Fin.sum_univ_six, Fin.sum_univ_three, ev, od, id]
  simp only [cons_val_zero, cons_val_one, cons_val]
  abel

lemma pair_exchange {N : ℕ} (i j : Fin N) (v : (Fin N → Fin n) → ℂ) :
    pair v (exchange n i j *ᵥ v) = pair (atSite i (sz n) *ᵥ v) (atSite j (sz n) *ᵥ v) +
      (pair (atSite i (sm n) *ᵥ v) (atSite j (sm n) *ᵥ v) +
        pair (atSite i (sp n) *ᵥ v) (atSite j (sp n) *ᵥ v)) / 2 := by
  have e : (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
  rw [exchange, add_mulVec, e, smul_mulVec, add_mulVec, pair_add, pair_smul, pair_add,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, pair_adj v _ (atSite i (sz n)),
    pair_adj v _ (atSite i (sp n)), pair_adj v _ (atSite i (sm n)), site_star, site_star,
    site_star, sz_star, sm_star]
  change _ + _ * (pair (atSite i (sm n) *ᵥ v) _ + _) = _
  ring

lemma exchange_symm {N : ℕ} (i j : Fin N) (v : (Fin N → Fin n) → ℂ) :
    pair v (exchange n i j *ᵥ v) = pair v (exchange n j i *ᵥ v) := by
  rw [pair_exchange, pair_exchange, pair_comm (atSite i _ *ᵥ v), pair_comm (atSite i _ *ᵥ v),
    pair_comm (atSite i _ *ᵥ v)]

/-- The hexagon is the complete bipartite graph on its sublattices without three diagonals. -/
lemma energy (v : (Fin 6 → Fin n) → ℂ) :
    pair v (hamiltonian 6 n *ᵥ v) =
      ∑ i, ∑ j, pair v (exchange n (ev i) (od j) *ᵥ v) -
        ∑ i, pair v (exchange n (ev i) (od i) *ᵥ v) := by
  rw [hamiltonian, Matrix.sum_mulVec, pair_sum]
  simp only [Fin.sum_univ_six, Fin.sum_univ_three, ev, od]
  simp only [cons_val_zero, cons_val_one, cons_val]
  have r0 : finRotate 6 0 = 1 := by decide
  have r1 : finRotate 6 1 = 2 := by decide
  have r2 : finRotate 6 2 = 3 := by decide
  have r3 : finRotate 6 3 = 4 := by decide
  have r4 : finRotate 6 4 = 5 := by decide
  have r5 : finRotate 6 5 = 0 := by decide
  rw [r0, r1, r2, r3, r4, r5, exchange_symm 1 2, exchange_symm 3 4, exchange_symm 5 0]
  ring

/-- Energy as a sum over the three spin components. -/
lemma energy_comp (v : (Fin 6 → Fin n) → ℂ) :
    pair v (hamiltonian 6 n *ᵥ v) =
      (pair (fam ev (sz n) *ᵥ v) (∑ i, atSite (od i) (sz n) *ᵥ v) -
        ∑ i, pair (atSite (ev i) (sz n) *ᵥ v) (atSite (od i) (sz n) *ᵥ v)) +
      ((pair (fam ev (sm n) *ᵥ v) (∑ i, atSite (od i) (sm n) *ᵥ v) -
        ∑ i, pair (atSite (ev i) (sm n) *ᵥ v) (atSite (od i) (sm n) *ᵥ v)) +
      (pair (fam ev (sp n) *ᵥ v) (∑ i, atSite (od i) (sp n) *ᵥ v) -
        ∑ i, pair (atSite (ev i) (sp n) *ᵥ v) (atSite (od i) (sp n) *ᵥ v))) / 2 := by
  have e (M : Matrix (Fin n) (Fin n) ℂ) :
      pair (fam ev M *ᵥ v) (∑ i, atSite (od i) M *ᵥ v) =
        ∑ i, ∑ j, pair (atSite (ev i) M *ᵥ v) (atSite (od j) M *ᵥ v) := by
    rw [fam, Matrix.sum_mulVec, pair_comm, pair_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pair_comm, pair_sum]
  rw [energy, e, e, e]
  simp only [pair_exchange, Finset.sum_add_distrib, ← Finset.sum_div]
  ring

end Six

end Part4

section Part5

variable {n : ℕ}

/-- The alternating product state with the sublattice `ev` at index zero. -/
def neel (n : ℕ) : Fin 6 → Fin (n + 1) := fun k => if k.val % 2 = 0 then 0 else Fin.last n

lemma site_support {N d : ℕ} (i : Fin N) (A : Matrix (Fin d) (Fin d) ℂ) (x y : Fin N → Fin d)
    (h : atSite i A x y ≠ 0) : (∀ k, k ≠ i → x k = y k) ∧ A (x i) (y i) ≠ 0 := by
  simp only [atSite, of_apply] at h
  split_ifs at h with hh
  · exact ⟨hh, h⟩
  · exact absurd rfl h

lemma cnt_far {N d : ℕ} {α : Type} [Fintype α] (g : α → Fin N) (k : Fin N)
    (hk : ∀ i, g i ≠ k) (x y : Fin N → Fin d) (h : ∀ j, j ≠ k → x j = y j) :
    cnt g x = cnt g y :=
  Finset.sum_congr rfl fun i _ => by rw [h _ (hk i)]

lemma cnt_near {N d : ℕ} {α : Type} [Fintype α] {g : α → Fin N} (hg : Function.Injective g)
    (i : α) (x y : Fin N → Fin d) (h : ∀ j, j ≠ g i → x j = y j)
    (hs : (y (g i)).val = (x (g i)).val + 1) : cnt g y = cnt g x + 1 := by
  classical
  rw [cnt, cnt, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => (x (g j)).val) (Finset.mem_univ i), hs]
  have : ∑ j ∈ Finset.univ.erase i, (y (g j)).val = ∑ j ∈ Finset.univ.erase i, (x (g j)).val :=
    Finset.sum_congr rfl fun j hj => by
      rw [h _ (fun e => (Finset.ne_of_mem_erase hj) (hg e))]
  rw [this]
  ring

lemma sp_support {d : ℕ} (a b : Fin d) (h : sp d a b ≠ 0) : b.val = a.val + 1 := by
  simp only [sp, of_apply] at h
  by_contra hn
  rw [if_neg hn] at h
  exact h rfl

/-- Multiplication by a function of the index sum of the sublattice `ev`. -/
noncomputable def cut (f : ℕ → ℂ) : Matrix (Fin 6 → Fin (n + 1)) (Fin 6 → Fin (n + 1)) ℂ :=
  diagonal fun x => f (cnt ev x)

lemma cut_up (f : ℕ → ℂ) :
    fam ev (sp (n + 1)) * cut f = cut (fun k => f (k + 1)) * fam ev (sp (n + 1)) := by
  rw [fam, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext x y
  rw [cut, cut, mul_diagonal, diagonal_mul]
  by_cases h : atSite (ev i) (sp (n + 1)) x y = 0
  · rw [h]; ring
  obtain ⟨h1, h2⟩ := site_support _ _ _ _ h
  rw [cnt_near ev_inj i x y h1 (sp_support _ _ h2)]
  ring

lemma cut_far (f : ℕ → ℂ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    fam od A * cut f = cut f * fam od A := by
  rw [fam, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext x y
  rw [cut, mul_diagonal, diagonal_mul]
  by_cases h : atSite (od i) A x y = 0
  · rw [h]; ring
  obtain ⟨h1, _⟩ := site_support _ _ _ _ h
  rw [cnt_far ev (od i) (fun j => ev_od j i) x y h1]
  ring

lemma z_diag (g : Fin 3 → Fin 6) :
    fam g (sz (n + 1)) = diagonal (fun x => ((3 * n / 2 - cnt g x : ℝ) : ℂ)) := by
  apply Matrix.ext_of_mulVec_single
  intro y
  funext x
  rw [z_apply, mulVec_diagonal, Fintype.card_fin]
  norm_num

lemma cut_cas (f : ℕ → ℂ) (hf : ∀ k, star (f k) = f k) :
    cas (fam ev (sz (n + 1))) (fam ev (sp (n + 1))) (fam ev (sm (n + 1))) * cut f =
      cut f * cas (fam ev (sz (n + 1))) (fam ev (sp (n + 1))) (fam ev (sm (n + 1))) := by
  have hc (f : ℕ → ℂ) (hf : ∀ k, star (f k) = f k) : (cut (n := n) f)ᴴ = cut f := by
    rw [cut, diagonal_conjTranspose]
    congr 1
    funext x
    exact hf _
  have hz : fam ev (sz (n + 1)) * cut f = cut f * fam ev (sz (n + 1)) := by
    rw [z_diag, cut, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext x
    ring
  have hu := cut_up (n := n) f
  have hd := congrArg Matrix.conjTranspose hu
  rw [conjTranspose_mul, conjTranspose_mul, hc _ hf, hc _ (fun k => hf (k + 1)),
    (fam_spin ev_inj).hU] at hd
  obtain ⟨G, hG⟩ : ∃ G, G = cut (n := n) fun k => f (k + 1) := ⟨_, rfl⟩
  rw [← hG] at hu hd
  clear hG
  generalize fam ev (sz (n + 1)) = Z at *
  generalize fam ev (sp (n + 1)) = U at *
  generalize fam ev (sm (n + 1)) = D at *
  generalize cut (n := n) f = E at *
  have h1 : Z * Z * E = E * (Z * Z) := by
    rw [Matrix.mul_assoc, hz, ← Matrix.mul_assoc, hz, Matrix.mul_assoc]
  have h2 : D * U * E = E * (D * U) := by
    rw [Matrix.mul_assoc, hu, ← Matrix.mul_assoc, ← hd, Matrix.mul_assoc]
  rw [cas, add_mul, add_mul, mul_add, mul_add, h1, hz, h2]

/-- A vector killed by the total spin. -/
structure Singlet (v : (Fin 6 → Fin (n + 1)) → ℂ) : Prop where
  z : fam (N := 6) id (sz (n + 1)) *ᵥ v = 0
  u : fam (N := 6) id (sp (n + 1)) *ᵥ v = 0
  d : fam (N := 6) id (sm (n + 1)) *ᵥ v = 0

lemma Singlet.flip {v : (Fin 6 → Fin (n + 1)) → ℂ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (h : fam (N := 6) id A *ᵥ v = 0) : fam od A *ᵥ v = -(fam ev A *ᵥ v) := by
  rw [total, add_mulVec] at h
  exact (neg_eq_of_add_eq_zero_right h).symm

/-- On singlets the two sublattice Casimirs agree. -/
lemma Singlet.cas_eq {v : (Fin 6 → Fin (n + 1)) → ℂ} (h : Singlet v) :
    cas (fam od (sz (n + 1))) (fam od (sp (n + 1))) (fam od (sm (n + 1))) *ᵥ v =
      cas (fam ev (sz (n + 1))) (fam ev (sp (n + 1))) (fam ev (sm (n + 1))) *ᵥ v := by
  have c (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : fam od A * fam ev B = fam ev B * fam od A :=
    fam_apart (fun i j e => ev_od j i e.symm) A B
  have two (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hA : fam (N := 6) id A *ᵥ v = 0)
      (hB : fam (N := 6) id B *ᵥ v = 0) :
      fam od A *ᵥ (fam od B *ᵥ v) = fam ev B *ᵥ (fam ev A *ᵥ v) := by
    rw [Singlet.flip hB, mulVec_neg, mulVec_mulVec, c, ← mulVec_mulVec, Singlet.flip hA,
      mulVec_neg, neg_neg]
  have ud := (fam_spin (d := n + 1) ev_inj).ud
  rw [cas, cas, add_mulVec, add_mulVec, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    two _ _ h.z h.z, two _ _ h.d h.u, Singlet.flip h.z, mulVec_mulVec _ (fam ev (sp (n + 1))), ud,
    add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  module

lemma neel_top : cas (fam ev (sz (n + 1))) (fam ev (sp (n + 1))) (fam ev (sm (n + 1))) *ᵥ
    Pi.single (neel n) 1 =
      ((3 * n / 2 * (3 * n / 2 + 1) : ℝ) : ℂ) • Pi.single (neel n) (1 : ℂ) := by
  have h0 (i : Fin 3) : neel n (ev i) = 0 := by fin_cases i <;> rfl
  apply cas_top
  · rw [fam, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun i _ => ?_
    funext x
    rw [mulVec_single_one]
    change atSite (ev i) (sp (n + 1)) x (neel n) = 0
    by_contra h
    have := sp_support _ _ (site_support _ _ _ _ h).2
    rw [h0] at this
    simp at this
  · rw [z_diag]
    funext x
    rw [mulVec_diagonal]
    by_cases hx : x = neel n
    · subst hx
      simp [cnt, h0]
    · simp [Pi.single_eq_of_ne hx]

/-- A singlet in the largest sublattice multiplet with zero alternating coordinate vanishes. -/
lemma Singlet.zero {w : (Fin 6 → Fin (n + 1)) → ℂ} (h : Singlet w)
    (hc : cas (fam ev (sz (n + 1))) (fam ev (sp (n + 1))) (fam ev (sm (n + 1))) *ᵥ w =
      ((3 * n / 2 * (3 * n / 2 + 1) : ℝ) : ℂ) • w) (h0 : w (neel n) = 0) : w = 0 := by
  classical
  by_contra hw
  obtain ⟨x0, hx0⟩ := Function.ne_iff.mp hw
  have hex : ∃ k, ∃ x, w x ≠ 0 ∧ cnt ev x = k := ⟨_, x0, hx0, rfl⟩
  obtain ⟨x, hx, hk⟩ := Nat.find_spec hex
  set k := Nat.find hex with hkdef
  let f : ℕ → ℂ := fun j => if j = k then 1 else 0
  have hf : ∀ j, star (f j) = f j := by intro j; simp only [f]; split_ifs <;> simp
  let y := cut f *ᵥ w
  have yx : y x = w x := by simp [y, cut, mulVec_diagonal, f, hk]
  have y0 : y ≠ 0 := fun e => hx (by rw [← yx, e]; rfl)
  have low : cut (fun j => f (j + 1)) *ᵥ w = 0 := by
    funext z
    rw [cut, mulVec_diagonal]
    simp only [f, Pi.zero_apply]
    split_ifs with e
    · by_contra hz
      rw [one_mul] at hz
      exact Nat.find_min hex (show cnt ev z < Nat.find hex by omega) ⟨z, hz, rfl⟩
    · rw [zero_mul]
  have yu : fam ev (sp (n + 1)) *ᵥ y = 0 := by
    have e : fam ev (sp (n + 1)) *ᵥ w = -(fam od (sp (n + 1)) *ᵥ w) := by
      rw [Singlet.flip h.u, neg_neg]
    rw [show y = cut f *ᵥ w from rfl, mulVec_mulVec, cut_up, ← mulVec_mulVec, e, mulVec_neg,
      mulVec_mulVec, ← cut_far, ← mulVec_mulVec, low, mulVec_zero, neg_zero]
  have yz : fam ev (sz (n + 1)) *ᵥ y = ((3 * n / 2 - k : ℝ) : ℂ) • y := by
    funext z
    rw [z_diag, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    simp only [y, cut, mulVec_diagonal, f]
    split_ifs with e
    · rw [e]
    · simp
  have yc := cas_top (D := fam ev (sm (n + 1))) yu yz
  rw [show y = cut f *ᵥ w from rfl, mulVec_mulVec, cut_cas f hf, ← mulVec_mulVec, hc,
    mulVec_smul] at yc
  have e := congrFun yc x
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at e
  have e1 := mul_right_cancel₀ (show (cut f *ᵥ w) x ≠ 0 by change y x ≠ 0; rw [yx]; exact hx) e
  have e2 : (3 * n / 2 * (3 * n / 2 + 1) : ℝ) = (3 * n / 2 - k) * (3 * n / 2 - k + 1) := by
    exact_mod_cast e1
  have kle : k ≤ 3 * n := by
    rw [← hk, cnt, Fin.sum_univ_three]
    omega
  have kle' : (k : ℝ) ≤ 3 * n := by exact_mod_cast kle
  have k0 : k = 0 := by
    have : (k : ℝ) * (3 * n + 1 - k) = 0 := by linarith
    rcases mul_eq_zero.mp this with a | a
    · exact_mod_cast a
    · linarith
  rw [k0] at hk
  have tot : cnt (id : Fin 6 → Fin 6) x = 3 * n := by
    have t := z_eig (a := 0) (by rw [h.z, zero_smul]) x hx
    have t' : (0 : ℝ) = Fintype.card (Fin 6) * n / 2 - cnt (id : Fin 6 → Fin 6) x := by
      exact_mod_cast t
    rw [Fintype.card_fin] at t'
    push_cast at t'
    have : (cnt (id : Fin 6 → Fin 6) x : ℝ) = 3 * n := by linarith
    exact_mod_cast this
  have xn : x = neel n := by
    simp only [cnt, Fin.sum_univ_six, Fin.sum_univ_three, ev, id] at hk tot
    simp only [cons_val_zero, cons_val_one, cons_val] at hk
    have b1 := (x 1).isLt
    have b3 := (x 3).isLt
    have b5 := (x 5).isLt
    have e0 : (x 0).val = 0 := by omega
    have e1 : (x 1).val = n := by omega
    have e2 : (x 2).val = 0 := by omega
    have e3 : (x 3).val = n := by omega
    have e4 : (x 4).val = 0 := by omega
    have e5 : (x 5).val = n := by omega
    funext j
    apply Fin.ext
    fin_cases j
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
  exact hx (by rw [xn]; exact h0)

/-- A singlet with zero alternating coordinate has energy at least `-3n²/2 - n + 5/6`, where `n` is twice
the spin. -/
theorem singlet_bound (hn : 1 ≤ n) {v : (Fin 6 → Fin (n + 1)) → ℂ} (h : Singlet v)
    (h0 : v (neel n) = 0) :
    (-(3 * n ^ 2 / 2) - n + 5 / 6 : ℝ) * mass v ≤ pair v (hamiltonian 6 (n + 1) *ᵥ v) := by
  have sA := fam_spin (d := n + 1) ev_inj
  have sB := fam_spin (d := n + 1) od_inj
  have cAB (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
      fam od A * fam ev B = fam ev B * fam od A :=
    fam_apart (fun i j e => ev_od j i e.symm) A B
  set CA := cas (fam ev (sz (n + 1))) (fam ev (sp (n + 1))) (fam ev (sm (n + 1))) with hCA
  set CB := cas (fam od (sz (n + 1))) (fam od (sp (n + 1))) (fam od (sm (n + 1))) with hCB
  have farA (X : Matrix (Fin 6 → Fin (n + 1)) (Fin 6 → Fin (n + 1)) ℂ)
      (hX : ∀ M, fam ev M * X = X * fam ev M) : CA * X = X * CA := by
    rw [hCA, cas, add_mul, add_mul, mul_add, mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [hX]
    simp only [← Matrix.mul_assoc, hX]
  have farB (X : Matrix (Fin 6 → Fin (n + 1)) (Fin 6 → Fin (n + 1)) ℂ)
      (hX : ∀ M, fam od M * X = X * fam od M) : CB * X = X * CB := by
    rw [hCB, cas, add_mul, add_mul, mul_add, mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [hX]
    simp only [← Matrix.mul_assoc, hX]
  have CC : CA * CB = CB * CA := (farB CA fun M => (farA _ fun M' => (cAB M M').symm).symm).symm
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := exists_proj CA sA.cas_h (3 * n / 2 * (3 * n / 2 + 1))
  obtain ⟨Q, q1, q2, q3, q4, q5⟩ := exists_proj CB sB.cas_h (3 * n / 2 * (3 * n / 2 + 1))
  have hP : Proj CA P (3 * n / 2 * (3 * n / 2 + 1)) := ⟨p1, p2, p3, p4, p5⟩
  have hQ : Proj CB Q (3 * n / 2 * (3 * n / 2 + 1)) := ⟨q1, q2, q3, q4, q5⟩
  have PQ : P * Q = Q * P := (q5 P (p5 CB CC).symm).symm
  -- both projections commute with the total spin
  have PT (M) (hM : CA * fam ev M = fam ev M * CA) :
      P * fam (N := 6) id M = fam (N := 6) id M * P := by
    rw [total, mul_add, add_mul, p5 _ hM, p5 _ (farA _ fun M' => (cAB M M').symm)]
  have QT (M) (hM : CB * fam od M = fam od M * CB) :
      Q * fam (N := 6) id M = fam (N := 6) id M * Q := by
    rw [total, mul_add, add_mul, q5 _ hM, q5 _ (farB _ fun M' => cAB M' M)]
  have sing (R : Matrix (Fin 6 → Fin (n + 1)) (Fin 6 → Fin (n + 1)) ℂ)
      (a : R * fam (N := 6) id (sz (n + 1)) = fam (N := 6) id (sz (n + 1)) * R)
      (b : R * fam (N := 6) id (sp (n + 1)) = fam (N := 6) id (sp (n + 1)) * R)
      (c : R * fam (N := 6) id (sm (n + 1)) = fam (N := 6) id (sm (n + 1)) * R) :
      Singlet (R *ᵥ v) :=
    ⟨by rw [mulVec_mulVec, ← a, ← mulVec_mulVec, h.z, mulVec_zero],
      by rw [mulVec_mulVec, ← b, ← mulVec_mulVec, h.u, mulVec_zero],
      by rw [mulVec_mulVec, ← c, ← mulVec_mulVec, h.d, mulVec_zero]⟩
  have Pv : P *ᵥ v = 0 := by
    refine (sing P (PT _ sA.cas_z) (PT _ sA.cas_u) (PT _ sA.cas_d)).zero
      (by rw [mulVec_mulVec, p3, smul_mulVec]) ?_
    have col := p4 _ neel_top
    rw [mulVec_single_one] at col
    have row : ∀ y, P (neel n) y = star ((Pi.single (neel n) (1 : ℂ) : _ → ℂ) y) := by
      intro y
      rw [← col]
      conv_lhs => rw [← p2]
      rfl
    simp only [mulVec, dotProduct, row]
    rw [Finset.sum_eq_single (neel n)]
    · simp [h0]
    · intro y _ hy
      simp [Pi.single_eq_of_ne hy]
    · simp
  have Qv : Q *ᵥ v = 0 := by
    have s := sing Q (QT _ sB.cas_z) (QT _ sB.cas_u) (QT _ sB.cas_d)
    have e := s.cas_eq
    rw [← hCA, ← hCB, mulVec_mulVec, q3, smul_mulVec] at e
    rw [← p4 _ e.symm, mulVec_mulVec, PQ, ← mulVec_mulVec, Pv, mulVec_zero]
  -- the local vectors
  have Py (M) (i) : P *ᵥ (atSite (od i) M *ᵥ v) = 0 := by
    rw [mulVec_mulVec, p5 _ (farA _ fun M' => fam_far _ (fun j => ev_od j i) M' M),
      ← mulVec_mulVec, Pv, mulVec_zero]
  have Qx (M) (i) : Q *ᵥ (atSite (ev i) M *ᵥ v) = 0 := by
    rw [mulVec_mulVec, q5 _ (farB _ fun M' => fam_far _ (fun j => (ev_od i j).symm) M' M),
      ← mulVec_mulVec, Qv, mulVec_zero]
  have comp (M) (hM : fam (N := 6) id M *ᵥ v = 0) :=
    component hP.pair_self hQ.pair_self p2 q2 PQ (fun i => atSite (ev i) M *ᵥ v)
      (fun i => atSite (od i) M *ᵥ v) (fam ev M *ᵥ v) (by rw [fam, Matrix.sum_mulVec])
      (by rw [← Matrix.sum_mulVec]; change fam od M *ᵥ v = _; rw [Singlet.flip hM]; simp)
      (Py M) (Qx M)
  have cz := comp _ h.z
  have cu := comp _ h.u
  have cd := comp _ h.d
  have EA := escape sA (fam_local ev_inj) n hn (by simpa using z_hint (n := n) ev)
    (one_down ev) hP v Pv
  have EB := escape sB (fam_local od_inj) n hn (by simpa using z_hint (n := n) od)
    (one_down od) hQ v Qv
  have CE : pair v (CB *ᵥ v) = pair v (CA *ᵥ v) := by rw [hCA, hCB, h.cas_eq]
  have CV := sA.pair_cas v
  rw [← hCA] at EA CV
  rw [← hCB, CE] at EB
  have m (i : Fin 6) := site_mass (n := n) i v
  have ma0 := m (ev 0)
  have ma1 := m (ev 1)
  have ma2 := m (ev 2)
  have mb0 := m (od 0)
  have mb1 := m (od 1)
  have mb2 := m (od 2)
  rw [energy_comp]
  simp only [escMass] at EA EB
  simp only [Finset.sum_add_distrib, ← Finset.sum_div] at EA EB cz cu cd ⊢
  simp only [Fin.sum_univ_three] at EA EB cz cu cd ma0 ma1 ma2 mb0 mb1 mb2 ⊢
  nlinarith

end Part5

section Part6

section Perron

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The ground state of a connected matrix with a Marshall sign rule. -/
theorem perron [Nonempty κ] (H : Matrix κ κ ℂ) (hh : H.IsHermitian) (s : κ → ℝ)
    (hs : ∀ i, s i * s i = 1)
    (off : ∀ i j, i ≠ j → ∃ r : ℝ, 0 ≤ r ∧ H i j = ((-(s i * s j * r) : ℝ) : ℂ))
    (conn : ∀ S : Set κ, S.Nonempty → (∀ i ∈ S, ∀ j, H i j ≠ 0 → j ∈ S) → S = Set.univ) :
    ∃ t : ℝ, (∀ y, t * mass y ≤ pair y (H *ᵥ y)) ∧ ∃ p : κ → ℝ, (∀ i, 0 < p i) ∧
      (H *ᵥ (fun i => ((s i * p i : ℝ) : ℂ)) = (t : ℂ) • fun i => ((s i * p i : ℝ) : ℂ)) ∧
      ∀ y, H *ᵥ y = (t : ℂ) • y → ∃ c : ℂ, y = c • fun i => ((s i * p i : ℝ) : ℂ) := by
  obtain ⟨t, ⟨v, hv0, hv⟩, ht⟩ := min_eig H hh
  have s1 (i : κ) : |s i| = 1 := by
    have h := hs i
    rcases mul_self_eq_one_iff.mp h with h | h <;> rw [h] <;> norm_num
  have ab (y : κ → ℂ) (hy : H *ᵥ y = (t : ℂ) • y) :
      H *ᵥ (fun i => ((s i * ‖y i‖ : ℝ) : ℂ)) = (t : ℂ) • fun i => ((s i * ‖y i‖ : ℝ) : ℂ) := by
    refine eig_of_min H hh t ht _ ?_
    have hm : mass (fun i => ((s i * ‖y i‖ : ℝ) : ℂ)) = mass y := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]
      linear_combination ‖y i‖ ^ 2 * hs i
    have hp : pair y (H *ᵥ y) = t * mass y := by rw [hy, pair_smul, mass_eq]
    rw [hm, ← hp]
    simp only [pair, dotProduct, mulVec, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij
      apply le_of_eq
      have e1 : ((s i * ‖y i‖ : ℝ) : ℂ) * (H i i * ((s i * ‖y i‖ : ℝ) : ℂ)) =
          ((‖y i‖ ^ 2 : ℝ) : ℂ) * H i i := by
        have : ((s i * ‖y i‖ * (s i * ‖y i‖) : ℝ) : ℂ) = ((‖y i‖ ^ 2 : ℝ) : ℂ) := by
          congr 1
          linear_combination ‖y i‖ ^ 2 * hs i
        rw [← this]
        push_cast
        ring
      have e2 : conj (y i) * (H i i * y i) = ((‖y i‖ ^ 2 : ℝ) : ℂ) * H i i := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        ring
      rw [e1, e2]
    · obtain ⟨r, hr, e⟩ := off i j hij
      rw [e]
      have e1 : ((s i * ‖y i‖ : ℝ) : ℂ) * (((-(s i * s j * r) : ℝ) : ℂ) * ((s j * ‖y j‖ : ℝ) : ℂ)) =
          ((-(r * (‖y i‖ * ‖y j‖)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        linear_combination -(r * ‖y i‖ * ‖y j‖ * (s j * s j)) * hs i - r * ‖y i‖ * ‖y j‖ * hs j
      have e2 : conj (y i) * (((-(s i * s j * r) : ℝ) : ℂ) * y j) =
          ((-(s i * s j * r) : ℝ) : ℂ) * (conj (y i) * y j) := by ring
      rw [e1, e2, Complex.ofReal_re, Complex.re_ofReal_mul]
      have b : |(conj (y i) * y j).re| ≤ ‖y i‖ * ‖y j‖ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj]
      have c : s i * s j * (conj (y i) * y j).re ≤ ‖y i‖ * ‖y j‖ := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, s1, s1, one_mul, one_mul]
        exact b
      nlinarith [mul_le_mul_of_nonneg_left c hr]
  have zero (y : κ → ℂ) (hy : H *ᵥ y = (t : ℂ) • y) (i0 : κ) (h0 : y i0 = 0) : y = 0 := by
    have hu := ab y hy
    have all := conn {i | y i = 0} ⟨i0, h0⟩ (by
      intro i hi j hij
      change y i = 0 at hi
      change y j = 0
      by_contra hj
      have ne : i ≠ j := fun e => hj (e ▸ hi)
      let a : κ → ℝ := fun k => -(s i * (H i k * ((s k * ‖y k‖ : ℝ) : ℂ)).re)
      have ha (k : κ) : 0 ≤ a k ∧ (i ≠ k → ∀ r : ℝ, H i k = ((-(s i * s k * r) : ℝ) : ℂ) →
          a k = r * ‖y k‖) := by
        have form (hk : i ≠ k) (r : ℝ) (e : H i k = ((-(s i * s k * r) : ℝ) : ℂ)) :
            a k = r * ‖y k‖ := by
          simp only [a]
          rw [e, ← Complex.ofReal_mul, Complex.ofReal_re]
          linear_combination r * ‖y k‖ * (s k * s k) * hs i + r * ‖y k‖ * hs k
        refine ⟨?_, form⟩
        by_cases hk : i = k
        · subst hk
          simp [a, hi]
        · obtain ⟨r, hr, e⟩ := off i k hk
          rw [form hk r e]
          positivity
      have sum0 : ∑ k, a k = 0 := by
        have e := congrArg Complex.re (congrFun hu i)
        simp only [mulVec, dotProduct, Complex.re_sum, Pi.smul_apply, hi, norm_zero, mul_zero,
          Complex.ofReal_zero, smul_zero, Complex.zero_re] at e
        simp only [a, Finset.sum_neg_distrib, ← Finset.mul_sum]
        rw [e, mul_zero, neg_zero]
      have z := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => (ha k).1).mp sum0 j (Finset.mem_univ j)
      obtain ⟨r, hr, e⟩ := off i j ne
      rw [(ha j).2 ne r e] at z
      rcases mul_eq_zero.mp z with z | z
      · exact hij (by rw [e, z]; simp)
      · exact hj (norm_eq_zero.mp z))
    funext i
    have : i ∈ {i | y i = 0} := all ▸ Set.mem_univ i
    exact this
  have pos (i : κ) : 0 < ‖v i‖ := norm_pos_iff.mpr fun h => hv0 (zero v hv i h)
  refine ⟨t, ht, fun i => ‖v i‖, pos, ab v hv, fun y hy => ?_⟩
  obtain ⟨i0⟩ := ‹Nonempty κ›
  set u : κ → ℂ := fun i => ((s i * ‖v i‖ : ℝ) : ℂ) with hu
  have u0 : u i0 ≠ 0 := by
    simp only [hu]
    have : s i0 ≠ 0 := fun h => by simpa [h] using hs i0
    exact_mod_cast mul_ne_zero this (pos i0).ne'
  refine ⟨y i0 / u i0, ?_⟩
  have z := zero (y - (y i0 / u i0) • u) (by
    rw [mulVec_sub, mulVec_smul, hy, ab v hv]
    module) i0 (by simp [u0])
  exact sub_eq_zero.mp z

end Perron

end Part6

section Part7

variable {n : ℕ}

lemma exchange_comm {N d : ℕ} (i j : Fin N) (h : i ≠ j) : exchange d i j = exchange d j i := by
  rw [exchange, exchange, site_comm i j h (sz d), site_comm i j h (sp d), site_comm i j h (sm d),
    add_comm (atSite j (sm d) * _)]

lemma sp_real {d : ℕ} (a b : Fin d) : ∃ r : ℝ, 0 ≤ r ∧ sp d a b = r ∧ sm d b a = r ∧
    (b.val = a.val + 1 → 0 < r) := by
  by_cases h : b.val = a.val + 1
  · refine ⟨Real.sqrt ((b.val : ℝ) * ((d : ℝ) - (b.val : ℝ))), Real.sqrt_nonneg _, ?_, ?_, ?_⟩
    · simp only [sp, of_apply, if_pos h]
    · simp only [sm, conjTranspose_apply, sp, of_apply, if_pos h, Complex.star_def,
        Complex.conj_ofReal]
    · intro _
      apply Real.sqrt_pos.mpr
      have h1 : (0 : ℝ) < b.val := by
        have : 0 < b.val := by omega
        exact_mod_cast this
      have h2 : (0 : ℝ) < (d : ℝ) - b.val := sub_pos.mpr (by exact_mod_cast b.isLt)
      exact mul_pos h1 h2
  · exact ⟨0, le_rfl, by simp [sp, h], by simp [sm, sp, h], fun e => absurd e h⟩

/-- The Marshall sign. -/
def sgn (x : Fin 6 → Fin (n + 1)) : ℝ := (-1) ^ cnt ev x

lemma sgn_sq (x : Fin 6 → Fin (n + 1)) : sgn x * sgn x = 1 := by
  rw [sgn, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma hop_even (a b : Fin 3) (x y : Fin 6 → Fin (n + 1)) (h : x ≠ y) :
    ∃ r : ℝ, 0 ≤ r ∧ exchange (n + 1) (ev a) (od b) x y = ((-(sgn x * sgn y * r) : ℝ) : ℂ) := by
  have ne := ev_od a b
  by_cases ag : ∀ k, k ≠ ev a → k ≠ od b → x k = y k
  swap
  · refine ⟨0, le_rfl, ?_⟩
    simp only [exchange, Matrix.add_apply, Matrix.smul_apply, site_other _ _ ne, if_neg ag]
    simp
  obtain ⟨r1, h1, e1, e1', _⟩ := sp_real (x (ev a)) (y (ev a))
  obtain ⟨r2, h2, e2, e2', _⟩ := sp_real (y (ev a)) (x (ev a))
  obtain ⟨r3, h3, e3, e3', _⟩ := sp_real (x (od b)) (y (od b))
  obtain ⟨r4, h4, e4, e4', _⟩ := sp_real (y (od b)) (x (od b))
  have zz : sz (n + 1) (x (ev a)) (y (ev a)) * sz (n + 1) (x (od b)) (y (od b)) = 0 := by
    by_cases ha : x (ev a) = y (ev a)
    · by_cases hb : x (od b) = y (od b)
      · exact absurd (funext fun k => by
          by_cases k1 : k = ev a
          · rw [k1, ha]
          · by_cases k2 : k = od b
            · rw [k2, hb]
            · exact ag k k1 k2) h
      · rw [sz, diagonal_apply_ne _ hb, mul_zero]
    · rw [sz, diagonal_apply_ne _ ha, zero_mul]
  have val : exchange (n + 1) (ev a) (od b) x y = (((r1 * r4 + r2 * r3) / 2 : ℝ) : ℂ) := by
    simp only [exchange, Matrix.add_apply, Matrix.smul_apply, site_other _ _ ne, if_pos ag]
    rw [zz, e1, e4', e2', e3]
    push_cast
    simp only [smul_eq_mul]
    ring
  rw [val]
  have flip : r1 * r4 + r2 * r3 = 0 ∨ sgn x * sgn y = -1 := by
    have cx : ∀ z : Fin 6 → Fin (n + 1), cnt ev z =
        (z (ev a)).val + ∑ j ∈ Finset.univ.erase a, (z (ev j)).val := fun z =>
      (Finset.add_sum_erase _ (fun j => (z (ev j)).val) (Finset.mem_univ a)).symm
    have rest : ∑ j ∈ Finset.univ.erase a, (x (ev j)).val =
        ∑ j ∈ Finset.univ.erase a, (y (ev j)).val :=
      Finset.sum_congr rfl fun j hj => by
        rw [ag _ (fun e => (Finset.ne_of_mem_erase hj) (ev_inj e)) (ev_od j b)]
    by_cases c1 : (y (ev a)).val = (x (ev a)).val + 1
    · right
      have : cnt ev y = cnt ev x + 1 := by rw [cx, cx, rest]; omega
      rw [show sgn y = -sgn x by rw [sgn, this, pow_succ, sgn]; ring, mul_neg, sgn_sq]
    · by_cases c2 : (x (ev a)).val = (y (ev a)).val + 1
      · right
        have : cnt ev x = cnt ev y + 1 := by rw [cx, cx, rest]; omega
        rw [show sgn x = -sgn y by rw [sgn, this, pow_succ, sgn]; ring, neg_mul, sgn_sq]
      · left
        have z1 : r1 = 0 := by
          have : sp (n + 1) (x (ev a)) (y (ev a)) = 0 := by simp [sp, c1]
          rw [e1] at this
          exact_mod_cast this
        have z2 : r2 = 0 := by
          have : sp (n + 1) (y (ev a)) (x (ev a)) = 0 := by simp [sp, c2]
          rw [e2] at this
          exact_mod_cast this
        rw [z1, z2]
        ring
  rcases flip with f | f
  · exact ⟨0, le_rfl, by rw [f]; simp⟩
  · exact ⟨(r1 * r4 + r2 * r3) / 2, by positivity, by rw [f]; congr 1; ring⟩

lemma split_site : ∀ k : Fin 6, (∃ a b, k = ev a ∧ finRotate 6 k = od b) ∨
    ∃ a b, k = od b ∧ finRotate 6 k = ev a := by decide

lemma hop (k : Fin 6) (x y : Fin 6 → Fin (n + 1)) (h : x ≠ y) :
    ∃ r : ℝ, 0 ≤ r ∧
      exchange (n + 1) k (finRotate 6 k) x y = ((-(sgn x * sgn y * r) : ℝ) : ℂ) := by
  rcases split_site k with ⟨a, b, h1, h2⟩ | ⟨a, b, h1, h2⟩
  · rw [h2, h1]
    exact hop_even a b x y h
  · rw [h2, h1, exchange_comm _ _ (ev_od a b).symm]
    exact hop_even a b x y h

lemma ham_off (x y : Fin 6 → Fin (n + 1)) (h : x ≠ y) :
    ∃ r : ℝ, 0 ≤ r ∧ hamiltonian 6 (n + 1) x y = ((-(sgn x * sgn y * r) : ℝ) : ℂ) ∧
      ∀ k, exchange (n + 1) k (finRotate 6 k) x y ≠ 0 → 0 < r := by
  choose r hr e using fun k => hop k x y h
  refine ⟨∑ k, r k, Finset.sum_nonneg fun k _ => hr k, ?_, ?_⟩
  · rw [hamiltonian, Matrix.sum_apply, Finset.sum_congr rfl fun k _ => e k, ← Complex.ofReal_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  · intro k hk
    have : 0 < r k := lt_of_le_of_ne (hr k) fun h0 => hk (by rw [e, ← h0]; simp)
    exact Finset.sum_pos' (fun k _ => hr k) ⟨k, Finset.mem_univ k, this⟩

lemma rot_cast : ∀ k : Fin 5, finRotate 6 k.castSucc = k.succ := by decide

lemma cast_ne : ∀ k : Fin 5, k.castSucc ≠ k.succ := by decide

/-- Moving one unit to the previous site is a nonzero matrix element. -/
lemma move_ne (k : Fin 5) (x y : Fin 6 → Fin (n + 1))
    (h : ∀ j, j ≠ k.castSucc → j ≠ k.succ → x j = y j)
    (h1 : (y k.castSucc).val = (x k.castSucc).val + 1)
    (h2 : (x k.succ).val = (y k.succ).val + 1) :
    exchange (n + 1) k.castSucc (finRotate 6 k.castSucc) x y ≠ 0 := by
  have hr := rot_cast k
  have ne := cast_ne k
  obtain ⟨r1, _, e1, _, p1⟩ := sp_real (x k.castSucc) (y k.castSucc)
  obtain ⟨r4, _, _, e4', p4⟩ := sp_real (y k.succ) (x k.succ)
  have z1 : sz (n + 1) (x k.castSucc) (y k.castSucc) = 0 :=
    diagonal_apply_ne _ fun e => by rw [e] at h1; omega
  have z2 : sm (n + 1) (x k.castSucc) (y k.castSucc) = 0 := by
    simp only [sm, conjTranspose_apply, sp, of_apply]
    rw [if_neg (by omega), star_zero]
  rw [hr]
  simp only [exchange, Matrix.add_apply, Matrix.smul_apply, site_other _ _ ne, if_pos h]
  rw [z1, z2, e1, e4']
  have := mul_pos (p1 h1) (p4 h2)
  have : ((r1 : ℂ) * r4) ≠ 0 := by exact_mod_cast this.ne'
  simpa using this

/-- Configurations with a fixed index sum. -/
abbrev Sector (n q : ℕ) := {x : Fin 6 → Fin (n + 1) // cnt (id : Fin 6 → Fin 6) x = q}

def packed (x : Fin 6 → Fin (n + 1)) : Prop :=
  ∀ k : Fin 5, (x k.castSucc).val = n ∨ (x k.succ).val = 0

lemma packed_eq {x y : Fin 6 → Fin (n + 1)} (hx : packed x) (hy : packed y)
    (h : cnt (id : Fin 6 → Fin 6) x = cnt (id : Fin 6 → Fin 6) y) : x = y := by
  simp only [cnt, Fin.sum_univ_six, id] at h
  have a0 := hx 0; have a1 := hx 1; have a2 := hx 2; have a3 := hx 3; have a4 := hx 4
  have b0 := hy 0; have b1 := hy 1; have b2 := hy 2; have b3 := hy 3; have b4 := hy 4
  change (x 0).val = n ∨ (x 1).val = 0 at a0
  change (x 1).val = n ∨ (x 2).val = 0 at a1
  change (x 2).val = n ∨ (x 3).val = 0 at a2
  change (x 3).val = n ∨ (x 4).val = 0 at a3
  change (x 4).val = n ∨ (x 5).val = 0 at a4
  change (y 0).val = n ∨ (y 1).val = 0 at b0
  change (y 1).val = n ∨ (y 2).val = 0 at b1
  change (y 2).val = n ∨ (y 3).val = 0 at b2
  change (y 3).val = n ∨ (y 4).val = 0 at b3
  change (y 4).val = n ∨ (y 5).val = 0 at b4
  have x0 := (x 0).isLt; have x1 := (x 1).isLt; have x2 := (x 2).isLt
  have x3 := (x 3).isLt; have x4 := (x 4).isLt; have x5 := (x 5).isLt
  have y0 := (y 0).isLt; have y1 := (y 1).isLt; have y2 := (y 2).isLt
  have y3 := (y 3).isLt; have y4 := (y 4).isLt; have y5 := (y 5).isLt
  have c0 : (x 0).val = (y 0).val := by omega
  have c1 : (x 1).val = (y 1).val := by omega
  have c2 : (x 2).val = (y 2).val := by omega
  have c3 : (x 3).val = (y 3).val := by omega
  have c4 : (x 4).val = (y 4).val := by omega
  have c5 : (x 5).val = (y 5).val := by omega
  funext k
  apply Fin.ext
  fin_cases k
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5

def height (x : Fin 6 → Fin (n + 1)) : ℕ :=
  (x 1).val + 2 * (x 2).val + 3 * (x 3).val + 4 * (x 4).val + 5 * (x 5).val

lemma reach_packed {q : ℕ} (S : Set (Sector n q))
    (hS : ∀ x ∈ S, ∀ y : Sector n q, hamiltonian 6 (n + 1) x.1 y.1 ≠ 0 → y ∈ S) (m : ℕ) :
    ∀ x ∈ S, height x.1 = m → ∃ c ∈ S, packed c.1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x hx hm
  by_cases hp : packed x.1
  · exact ⟨x, hx, hp⟩
  simp only [packed, not_forall, not_or] at hp
  obtain ⟨k, k1, k2⟩ := hp
  have b1 := (x.1 k.castSucc).isLt
  have b2 := (x.1 k.succ).isLt
  let y : Fin 6 → Fin (n + 1) := fun j =>
    if j = k.castSucc then ⟨(x.1 k.castSucc).val + 1, by omega⟩ else
      if j = k.succ then ⟨(x.1 k.succ).val - 1, by omega⟩ else x.1 j
  have ne := (cast_ne k).symm
  have y1 : (y k.castSucc).val = (x.1 k.castSucc).val + 1 := by simp [y]
  have y2 : (x.1 k.succ).val = (y k.succ).val + 1 := by
    simp only [y, if_neg ne, if_true]
    omega
  have y3 : ∀ j, j ≠ k.castSucc → j ≠ k.succ → x.1 j = y j := by
    intro j h1 h2
    simp only [y, if_neg h1, if_neg h2]
  have both : cnt (id : Fin 6 → Fin 6) y = cnt (id : Fin 6 → Fin 6) x.1 ∧
      height x.1 = height y + 1 := by
    have y3' : ∀ j, j ≠ k.castSucc → j ≠ k.succ → (x.1 j).val = (y j).val :=
      fun j a b => congrArg Fin.val (y3 j a b)
    clear_value y
    simp only [cnt, Fin.sum_univ_six, id, height]
    have t0 := y3' 0; have t1 := y3' 1; have t2 := y3' 2
    have t3 := y3' 3; have t4 := y3' 4; have t5 := y3' 5
    clear y3 y3' ih hx hS
    fin_cases k
    · change (y 0).val = (x.1 0).val + 1 at y1
      change (x.1 1).val = (y 1).val + 1 at y2
      have := t2 (by decide) (by decide); have := t3 (by decide) (by decide)
      have := t4 (by decide) (by decide); have := t5 (by decide) (by decide)
      omega
    · change (y 1).val = (x.1 1).val + 1 at y1
      change (x.1 2).val = (y 2).val + 1 at y2
      have := t0 (by decide) (by decide); have := t3 (by decide) (by decide)
      have := t4 (by decide) (by decide); have := t5 (by decide) (by decide)
      omega
    · change (y 2).val = (x.1 2).val + 1 at y1
      change (x.1 3).val = (y 3).val + 1 at y2
      have := t0 (by decide) (by decide); have := t1 (by decide) (by decide)
      have := t4 (by decide) (by decide); have := t5 (by decide) (by decide)
      omega
    · change (y 3).val = (x.1 3).val + 1 at y1
      change (x.1 4).val = (y 4).val + 1 at y2
      have := t0 (by decide) (by decide); have := t1 (by decide) (by decide)
      have := t2 (by decide) (by decide); have := t5 (by decide) (by decide)
      omega
    · change (y 4).val = (x.1 4).val + 1 at y1
      change (x.1 5).val = (y 5).val + 1 at y2
      have := t0 (by decide) (by decide); have := t1 (by decide) (by decide)
      have := t2 (by decide) (by decide); have := t3 (by decide) (by decide)
      omega
  have hne : x.1 ≠ y := fun e => by rw [e] at y1; omega
  have hy : hamiltonian 6 (n + 1) x.1 y ≠ 0 := by
    obtain ⟨r, _, e, pos⟩ := ham_off x.1 y hne
    have rp := pos _ (move_ne k x.1 y y3 y1 y2)
    have s1 : sgn x.1 ≠ 0 := fun h => by simpa [h] using sgn_sq x.1
    have s2 : sgn y ≠ 0 := fun h => by simpa [h] using sgn_sq y
    rw [e]
    exact_mod_cast neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero s1 s2) rp.ne')
  exact ih (height y) (by omega) ⟨y, both.1.trans x.2⟩ (hS x hx _ hy) rfl

lemma ham_star : (hamiltonian 6 (n + 1))ᴴ = hamiltonian 6 (n + 1) := by
  have ne : ∀ i : Fin 6, i ≠ finRotate 6 i := by decide
  rw [hamiltonian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (ne i).symm
  have hs : (sp (n + 1))ᴴ = sm (n + 1) := rfl
  simp only [exchange, conjTranspose_add, conjTranspose_mul, conjTranspose_smul,
    site_star, sm_star, sz_star, hs, star_inv₀, star_ofNat]
  rw [site_comm _ _ h (sz _) (sz _), site_comm _ _ h (sp _) (sm _), site_comm _ _ h (sm _) (sp _),
    add_comm (atSite i (sm _) * _)]

/-- The sector ground state. -/
theorem sector_ground (q : ℕ) [Nonempty (Sector n q)] :
    ∃ t : ℝ, (∀ y : Sector n q → ℂ, t * mass y ≤
        pair y ((hamiltonian 6 (n + 1)).submatrix Subtype.val Subtype.val *ᵥ y)) ∧
      ∃ p : Sector n q → ℝ, (∀ i, 0 < p i) ∧
      ((hamiltonian 6 (n + 1)).submatrix Subtype.val Subtype.val *ᵥ
        (fun i => ((sgn i.1 * p i : ℝ) : ℂ)) = (t : ℂ) • fun i => ((sgn i.1 * p i : ℝ) : ℂ)) ∧
      ∀ y, (hamiltonian 6 (n + 1)).submatrix Subtype.val Subtype.val *ᵥ y = (t : ℂ) • y →
        ∃ c : ℂ, y = c • fun i => ((sgn i.1 * p i : ℝ) : ℂ) := by
  have hh : ((hamiltonian 6 (n + 1)).submatrix (Subtype.val : Sector n q → _)
      Subtype.val).IsHermitian := Matrix.IsHermitian.submatrix ham_star _
  refine perron _ hh (fun i => sgn i.1) (fun i => sgn_sq i.1) ?_ ?_
  · intro i j hij
    obtain ⟨r, hr, e, _⟩ := ham_off i.1 j.1 (fun h => hij (Subtype.ext h))
    exact ⟨r, hr, e⟩
  · intro S ⟨x, hx⟩ hS
    by_contra hne
    obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem S).mp hne
    obtain ⟨c, hc, pc⟩ := reach_packed S hS _ x hx rfl
    obtain ⟨c', hc', pc'⟩ := reach_packed Sᶜ (by
      intro a ha b hab hb
      refine ha (hS b hb a ?_)
      change hamiltonian 6 (n + 1) b.1 a.1 ≠ 0
      rw [← ham_star, conjTranspose_apply]
      exact star_ne_zero.mpr hab) _ y hy rfl
    have : c = c' := Subtype.ext (packed_eq pc pc' (c.2.trans c'.2.symm))
    exact hc' (this ▸ hc)

end Part7

section Part8

variable {n : ℕ}

/-- Product of the square roots of the one-site binomial weights. -/
noncomputable def wt (x : Fin 6 → Fin (n + 1)) : ℝ := ∏ k, Real.sqrt (n.choose (x k).val)

lemma wt_pos (x : Fin 6 → Fin (n + 1)) : 0 < wt x :=
  Finset.prod_pos fun k _ => Real.sqrt_pos.mpr
    (by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (x k).isLt))

/-- A weighted vector. -/
noncomputable def tst (F : (Fin 6 → Fin (n + 1)) → ℝ) : (Fin 6 → Fin (n + 1)) → ℂ :=
  fun x => ((F x * wt x : ℝ) : ℂ)

lemma wt_update (x : Fin 6 → Fin (n + 1)) (i : Fin 6) (b : Fin (n + 1)) :
    wt (Function.update x i b) * Real.sqrt (n.choose (x i).val) =
      wt x * Real.sqrt (n.choose b.val) := by
  rw [wt, wt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun k => Real.sqrt (n.choose (x k).val)) (Finset.mem_univ i)]
  have : ∏ k ∈ Finset.univ.erase i, Real.sqrt (n.choose (Function.update x i b k).val) =
      ∏ k ∈ Finset.univ.erase i, Real.sqrt (n.choose (x k).val) :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [this, Function.update_self]
  ring

lemma root_step (a : ℕ) (ha : a < n) :
    Real.sqrt (((a + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - ((a + 1 : ℕ) : ℝ))) *
      Real.sqrt (n.choose (a + 1)) = (n - a) * Real.sqrt (n.choose a) ∧
    Real.sqrt (((a + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - ((a + 1 : ℕ) : ℝ))) *
      Real.sqrt (n.choose a) = (a + 1) * Real.sqrt (n.choose (a + 1)) := by
  have h : (n.choose (a + 1) : ℝ) * (a + 1) = n.choose a * (n - a) := by
    have := Nat.choose_succ_right_eq n a
    have e : ((n - a : ℕ) : ℝ) = n - a := Nat.cast_sub ha.le
    rw [← e]
    exact_mod_cast this
  have h1 : (0 : ℝ) < n - a := sub_pos.mpr (by exact_mod_cast ha)
  have h2 : (0 : ℝ) ≤ n.choose a := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ n.choose (a + 1) := Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - ((a + 1 : ℕ) : ℝ)) := by
    push_cast
    exact mul_nonneg (by positivity) (by linarith)
  constructor
  · rw [← Real.sqrt_mul h0, ← Real.sqrt_sq h1.le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    push_cast
    linear_combination (n - a : ℝ) * h
  · rw [← Real.sqrt_mul h0, ← Real.sqrt_sq (show (0 : ℝ) ≤ a + 1 by positivity),
      ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    push_cast
    linear_combination -(a + 1 : ℝ) * h

lemma site_up (i : Fin 6) (F : (Fin 6 → Fin (n + 1)) → ℝ) (c : ℝ) (x : Fin 6 → Fin (n + 1))
    (h : ∀ y : Fin 6 → Fin (n + 1), (∀ k, k ≠ i → x k = y k) → (y i).val = (x i).val + 1 → F y = c) :
    (atSite i (sp (n + 1)) *ᵥ tst F) x = ((c * (n - (x i).val) * wt x : ℝ) : ℂ) := by
  rw [site_row]
  by_cases hx : (x i).val < n
  · let b : Fin (n + 1) := ⟨(x i).val + 1, by omega⟩
    rw [Finset.sum_eq_single b]
    · have hF := h (Function.update x i b) (fun k hk => by rw [Function.update_of_ne hk])
        (by rw [Function.update_self])
      have s : (0 : ℝ) < Real.sqrt (n.choose (x i).val) :=
        Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hx.le)
      have u := wt_update x i b
      have r := (root_step (x i).val hx).1
      simp only [sp, of_apply, if_pos (show b.val = (x i).val + 1 from rfl), tst, hF]
      rw [← Complex.ofReal_mul]
      congr 1
      apply mul_right_cancel₀ s.ne'
      change _ * (_ * wt (Function.update x i b)) * _ = _
      calc _ = Real.sqrt ((b.val : ℝ) * (((n + 1 : ℕ) : ℝ) - b.val)) * c *
            (wt (Function.update x i b) * Real.sqrt (n.choose (x i).val)) := by ring
        _ = c * wt x * (Real.sqrt ((b.val : ℝ) * (((n + 1 : ℕ) : ℝ) - b.val)) *
            Real.sqrt (n.choose b.val)) := by rw [u]; ring
        _ = _ := by
          change c * wt x * (Real.sqrt ((((x i).val + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) -
            (((x i).val + 1 : ℕ) : ℝ))) * Real.sqrt (n.choose ((x i).val + 1))) = _
          rw [r]; ring
    · intro d _ hd
      have : ¬ d.val = (x i).val + 1 := fun e => hd (Fin.ext e)
      simp [sp, this]
    · simp
  · have e : (x i).val = n := by have := (x i).isLt; omega
    rw [e, sub_self, mul_zero, zero_mul, Complex.ofReal_zero]
    refine Finset.sum_eq_zero fun d _ => ?_
    have : ¬ d.val = (x i).val + 1 := by have := d.isLt; omega
    simp [sp, this]

lemma site_dn (i : Fin 6) (F : (Fin 6 → Fin (n + 1)) → ℝ) (c : ℝ) (x : Fin 6 → Fin (n + 1))
    (h : ∀ y : Fin 6 → Fin (n + 1), (∀ k, k ≠ i → x k = y k) → (x i).val = (y i).val + 1 → F y = c) :
    (atSite i (sm (n + 1)) *ᵥ tst F) x = ((c * (x i).val * wt x : ℝ) : ℂ) := by
  rw [site_row]
  by_cases hx : 0 < (x i).val
  · have lt := (x i).isLt
    let b : Fin (n + 1) := ⟨(x i).val - 1, by omega⟩
    have hb : (x i).val = b.val + 1 := by change _ = (x i).val - 1 + 1; omega
    have hbn : b.val < n := by omega
    rw [Finset.sum_eq_single b]
    · have hF := h (Function.update x i b) (fun k hk => by rw [Function.update_of_ne hk])
        (by rw [Function.update_self]; exact hb)
      have s : (0 : ℝ) < Real.sqrt (n.choose (x i).val) :=
        Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega))
      have u := wt_update x i b
      have r := (root_step b.val hbn).2
      simp only [sm, conjTranspose_apply, sp, of_apply, if_pos hb, tst, hF, Complex.star_def,
        Complex.conj_ofReal]
      rw [← Complex.ofReal_mul]
      congr 1
      apply mul_right_cancel₀ s.ne'
      calc _ = Real.sqrt (((x i).val : ℝ) * (((n + 1 : ℕ) : ℝ) - (x i).val)) * c *
            (wt (Function.update x i b) * Real.sqrt (n.choose (x i).val)) := by ring
        _ = c * wt x * (Real.sqrt (((x i).val : ℝ) * (((n + 1 : ℕ) : ℝ) - (x i).val)) *
            Real.sqrt (n.choose b.val)) := by rw [u]; ring
        _ = _ := by
          rw [hb, r]; push_cast; ring
    · intro d _ hd
      have : ¬ (x i).val = d.val + 1 := fun e => hd (Fin.ext (by omega))
      simp [sm, sp, this]
    · simp
  · have e : (x i).val = 0 := by omega
    rw [e, Nat.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero]
    refine Finset.sum_eq_zero fun d _ => ?_
    have : ¬ (x i).val = d.val + 1 := by omega
    simp [sm, sp, this]

lemma fam_up {g : Fin 3 → Fin 6} (F : (Fin 6 → Fin (n + 1)) → ℝ)
    (c : ℝ) (x : Fin 6 → Fin (n + 1))
    (h : ∀ i, ∀ y : Fin 6 → Fin (n + 1), (∀ k, k ≠ g i → x k = y k) →
      (y (g i)).val = (x (g i)).val + 1 → F y = c) :
    (fam g (sp (n + 1)) *ᵥ tst F) x = ((c * (3 * n - cnt g x) * wt x : ℝ) : ℂ) := by
  rw [fam, Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_congr rfl fun i _ => site_up (g i) F c x (h i),
    ← Complex.ofReal_sum]
  congr 1
  rw [cnt, Fin.sum_univ_three, Fin.sum_univ_three]
  push_cast
  ring

lemma fam_dn {g : Fin 3 → Fin 6} (F : (Fin 6 → Fin (n + 1)) → ℝ)
    (c : ℝ) (x : Fin 6 → Fin (n + 1))
    (h : ∀ i, ∀ y : Fin 6 → Fin (n + 1), (∀ k, k ≠ g i → x k = y k) →
      (x (g i)).val = (y (g i)).val + 1 → F y = c) :
    (fam g (sm (n + 1)) *ᵥ tst F) x = ((c * cnt g x * wt x : ℝ) : ℂ) := by
  rw [fam, Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_congr rfl fun i _ => site_dn (g i) F c x (h i),
    ← Complex.ofReal_sum]
  congr 1
  rw [cnt, Fin.sum_univ_three, Fin.sum_univ_three]
  push_cast
  ring

/-- Vectors given by the site weight `wt` times a function of the two sublattice sums. -/
noncomputable def two (g f : Fin 3 → Fin 6) (G : ℕ → ℕ → ℝ) : (Fin 6 → Fin (n + 1)) → ℂ :=
  tst fun x => G (cnt g x) (cnt f x)

lemma two_up {g f : Fin 3 → Fin 6} (hg : Function.Injective g) (hgf : ∀ i j, g i ≠ f j)
    (G : ℕ → ℕ → ℝ) :
    fam g (sp (n + 1)) *ᵥ two (n := n) g f G = two g f fun a b => G (a + 1) b * (3 * n - a) := by
  funext x
  exact fam_up _ (G (cnt g x + 1) (cnt f x)) x fun i y h1 h2 => by
    rw [cnt_near hg i x y h1 h2, cnt_far f (g i) (fun j => (hgf i j).symm) x y h1]

lemma two_dn {g f : Fin 3 → Fin 6} (hg : Function.Injective g) (hgf : ∀ i j, g i ≠ f j)
    (G : ℕ → ℕ → ℝ) :
    fam g (sm (n + 1)) *ᵥ two (n := n) g f G = two g f fun a b => G (a - 1) b * a := by
  funext x
  exact fam_dn _ (G (cnt g x - 1) (cnt f x)) x fun i y h1 h2 => by
    rw [cnt_near hg i y x (fun k hk => (h1 k hk).symm) h2, Nat.add_sub_cancel,
      cnt_far f (g i) (fun j => (hgf i j).symm) x y h1]

/-- These vectors lie in the largest multiplet of the sublattice. -/
lemma two_cas {g f : Fin 3 → Fin 6} (hg : Function.Injective g) (hgf : ∀ i j, g i ≠ f j)
    (G : ℕ → ℕ → ℝ) :
    cas (fam g (sz (n + 1))) (fam g (sp (n + 1))) (fam g (sm (n + 1))) *ᵥ two (n := n) g f G =
      ((3 * n / 2 * (3 * n / 2 + 1) : ℝ) : ℂ) • two g f G := by
  funext x
  rw [cas, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, two_up hg hgf, two_dn hg hgf]
  simp only [Pi.add_apply, z_diag, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, two, tst]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_add]
  congr 1
  rcases Nat.eq_zero_or_pos (cnt g x) with h | h
  · rw [h]
    push_cast
    ring
  · obtain ⟨a, ha⟩ : ∃ a, cnt g x = a + 1 := ⟨cnt g x - 1, by omega⟩
    rw [ha, Nat.add_sub_cancel]
    push_cast
    ring

/-- Coefficients of the state of total spin `m` and weight `m` in two maximal multiplets. -/
noncomputable def coef (n m : ℕ) (a b : ℕ) : ℝ :=
  if a + b + m = 3 * n then (-1) ^ a * ((a + m).factorial * (3 * n - a).factorial) else 0

noncomputable def wv (n m : ℕ) : (Fin 6 → Fin (n + 1)) → ℂ := two ev od (coef n m)

lemma two_swap (G : ℕ → ℕ → ℝ) : two (n := n) ev od G = two od ev fun b a => G a b := rfl

lemma cnt_total (x : Fin 6 → Fin (n + 1)) :
    cnt (id : Fin 6 → Fin 6) x = cnt ev x + cnt od x := by
  simp only [cnt, Fin.sum_univ_six, Fin.sum_univ_three, ev, od, id]
  simp only [cons_val_zero, cons_val_one, cons_val]
  ring

lemma wv_up (m : ℕ) : fam (N := 6) id (sp (n + 1)) *ᵥ wv n m = 0 := by
  rw [total, add_mulVec, wv, two_up ev_inj ev_od, two_swap (coef n m),
    two_up od_inj (fun i j e => ev_od j i e.symm)]
  funext x
  simp only [Pi.add_apply, two, tst, Pi.zero_apply]
  rw [← Complex.ofReal_add, Complex.ofReal_eq_zero, ← add_mul]
  apply mul_eq_zero_of_left
  set a := cnt ev x
  set b := cnt od x
  simp only [coef]
  by_cases h : a + 1 + b + m = 3 * n
  · rw [if_pos h, if_pos (by omega)]
    obtain ⟨c, hc⟩ : ∃ c, 3 * n - a = c + 1 := ⟨3 * n - a - 1, by omega⟩
    have h1 : 3 * n - (a + 1) = c := by omega
    have r : (3 * n : ℝ) = a + 1 + b + m := by exact_mod_cast h.symm
    have c' : (c : ℝ) = b + m := by
      have : c = b + m := by omega
      exact_mod_cast this
    rw [hc, h1, show a + 1 + m = (a + m) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, r]
    push_cast
    rw [c', pow_succ]
    ring
  · rw [if_neg h, if_neg (by omega)]
    ring

lemma wv_z (m : ℕ) : fam (N := 6) id (sz (n + 1)) *ᵥ wv n m = ((m : ℝ) : ℂ) • wv n m := by
  funext x
  rw [z_apply, Pi.smul_apply, smul_eq_mul, cnt_total, Fintype.card_fin]
  by_cases h : cnt ev x + cnt od x + m = 3 * n
  · congr 2
    have : (cnt ev x + cnt od x + m : ℝ) = 3 * n := by exact_mod_cast h
    push_cast
    linarith
  · simp [wv, two, tst, coef, h]

lemma wv_pos (m : ℕ) (x : Fin 6 → Fin (n + 1)) (h : cnt (id : Fin 6 → Fin 6) x + m = 3 * n) :
    ∃ r : ℝ, 0 < r ∧ wv n m x = (((-1) ^ cnt ev x * r : ℝ) : ℂ) := by
  refine ⟨((cnt ev x + m).factorial * (3 * n - cnt ev x).factorial) * wt x, ?_, ?_⟩
  · have := wt_pos x
    have := Nat.factorial_pos (cnt ev x + m)
    have := Nat.factorial_pos (3 * n - cnt ev x)
    positivity
  · rw [cnt_total] at h
    simp only [wv, two, tst, coef, if_pos h]
    congr 1
    ring

/-- Permuting the sites of a bond. -/
lemma exchange_perm (s : Equiv.Perm (Fin 6)) (i j : Fin 6) (hij : i ≠ j)
    (x y : Fin 6 → Fin (n + 1)) :
    exchange (n + 1) (s i) (s j) x y = exchange (n + 1) i j (x ∘ s) (y ∘ s) := by
  have hs : s i ≠ s j := fun e => hij (s.injective e)
  have ag : (∀ k, k ≠ s i → k ≠ s j → x k = y k) ↔
      (∀ k, k ≠ i → k ≠ j → (x ∘ s) k = (y ∘ s) k) := by
    constructor
    · intro h k h1 h2
      exact h (s k) (fun e => h1 (s.injective e)) (fun e => h2 (s.injective e))
    · intro h k h1 h2
      have := h (s.symm k) (fun e => h1 (by rw [← e]; simp)) (fun e => h2 (by rw [← e]; simp))
      simpa using this
  simp only [exchange, Matrix.add_apply, Matrix.smul_apply, site_other _ _ hs, site_other _ _ hij,
    ag, Function.comp]

lemma pair_perm (s : Equiv.Perm (Fin 6)) (i j : Fin 6) (hij : i ≠ j)
    (v : (Fin 6 → Fin (n + 1)) → ℂ) (hv : ∀ x, v (x ∘ s) = v x) :
    pair v (exchange (n + 1) (s i) (s j) *ᵥ v) = pair v (exchange (n + 1) i j *ᵥ v) := by
  let E : (Fin 6 → Fin (n + 1)) ≃ (Fin 6 → Fin (n + 1)) := Equiv.arrowCongr s.symm (Equiv.refl _)
  have hE (x : Fin 6 → Fin (n + 1)) : E x = x ∘ s := by
    funext k
    simp [E, Equiv.arrowCongr]
  simp only [pair, dotProduct, mulVec, Pi.star_apply]
  refine congrArg Complex.re ?_
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
    (Equiv.sum_comp E fun x => star (v x) * ∑ y, exchange (n + 1) i j x y * v y)
  beta_reduce
  rw [← Equiv.sum_comp E (fun y => exchange (n + 1) i j (E x) y * v y)]
  simp only [hE, hv, exchange_perm s i j hij]

lemma perms : ∀ a b : Fin 3,
    (∀ i, (Equiv.swap (ev 0) (ev a) * Equiv.swap (od 0) (od b)) (ev i) = ev (Equiv.swap 0 a i)) ∧
    (∀ i, (Equiv.swap (ev 0) (ev a) * Equiv.swap (od 0) (od b)) (od i) = od (Equiv.swap 0 b i)) := by
  decide

lemma wv_bond (m : ℕ) (a b : Fin 3) :
    pair (wv n m) (exchange (n + 1) (ev a) (od b) *ᵥ wv n m) =
      pair (wv n m) (exchange (n + 1) (ev 0) (od 0) *ᵥ wv n m) := by
  obtain ⟨h1, h2⟩ := perms a b
  set s := Equiv.swap (ev 0) (ev a) * Equiv.swap (od 0) (od b)
  have inv (x : Fin 6 → Fin (n + 1)) : wv n m (x ∘ s) = wv n m x := by
    have c1 : cnt ev (x ∘ s) = cnt ev x := by
      simp only [cnt, Function.comp, h1]
      exact Equiv.sum_comp (Equiv.swap 0 a) fun i => (x (ev i)).val
    have c2 : cnt od (x ∘ s) = cnt od x := by
      simp only [cnt, Function.comp, h2]
      exact Equiv.sum_comp (Equiv.swap 0 b) fun i => (x (od i)).val
    have c3 : wt (x ∘ s) = wt x := Equiv.prod_comp s fun k => Real.sqrt (n.choose (x k).val)
    simp only [wv, two, tst, c1, c2, c3]
  have := pair_perm s (ev 0) (od 0) (ev_od 0 0) _ inv
  rwa [h1, h2, Equiv.swap_apply_left, Equiv.swap_apply_left] at this

/-- Energy of the trial state of total spin one. -/
theorem trial : pair (wv n 1) (hamiltonian 6 (n + 1) *ᵥ wv n 1) =
    (-(3 * n ^ 2 / 2) - n + 2 / 3 : ℝ) * mass (wv n 1) := by
  set w := wv n 1 with hw
  have sA := (fam_spin (d := n + 1) ev_inj).pair_cas w
  have sB := (fam_spin (d := n + 1) od_inj).pair_cas w
  have sT := (fam_spin (N := 6) (d := n + 1) Function.injective_id).pair_cas w
  rw [hw, wv, two_cas ev_inj ev_od, pair_smul, mass_eq, ← wv, ← hw] at sA
  rw [hw, wv, two_swap, two_cas od_inj (fun i j e => ev_od j i e.symm), pair_smul, mass_eq,
    ← two_swap (coef n 1), ← wv, ← hw] at sB
  rw [hw, cas_top (wv_up 1) (wv_z 1), pair_smul, mass_eq, ← hw] at sT
  rw [total, total, total, add_mulVec, add_mulVec, add_mulVec, mass_add, mass_add, mass_add] at sT
  have cross : ∑ i, ∑ j, pair w (exchange (n + 1) (ev i) (od j) *ᵥ w) =
      pair (fam ev (sz (n + 1)) *ᵥ w) (fam od (sz (n + 1)) *ᵥ w) +
      (pair (fam ev (sm (n + 1)) *ᵥ w) (fam od (sm (n + 1)) *ᵥ w) +
        pair (fam ev (sp (n + 1)) *ᵥ w) (fam od (sp (n + 1)) *ᵥ w)) / 2 := by
    have e (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
        pair (fam ev M *ᵥ w) (fam od M *ᵥ w) =
          ∑ i, ∑ j, pair (atSite (ev i) M *ᵥ w) (atSite (od j) M *ᵥ w) := by
      rw [fam, fam, Matrix.sum_mulVec, Matrix.sum_mulVec, pair_comm, pair_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pair_comm, pair_sum]
    rw [e, e, e]
    simp only [pair_exchange, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [energy, cross]
  simp only [hw, wv_bond] at cross ⊢
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at cross ⊢
  rw [← hw] at cross ⊢
  push_cast at cross sT ⊢
  linarith

end Part8

section Part9

variable {n : ℕ}

section Commute

lemma bond_up (i j : Fin 6) :
    fam (N := 6) id (sp (n + 1)) * exchange (n + 1) i j =
      exchange (n + 1) i j * fam (N := 6) id (sp (n + 1)) := by
  obtain ⟨_, _, uz, uu, ue, _, _, _⟩ :=
    fam_local (N := 6) (d := n + 1) (g := id) Function.injective_id i
  obtain ⟨_, _, uz', uu', ue', _, _, _⟩ :=
    fam_local (N := 6) (d := n + 1) (g := id) Function.injective_id j
  simp only [id] at uz uu ue uz' uu' ue'
  have half : (2 : ℂ)⁻¹ • ((2 : ℂ) • atSite i (sp (n + 1)) * atSite j (sz (n + 1)) +
      (2 : ℂ) • atSite i (sz (n + 1)) * atSite j (sp (n + 1))) =
      atSite i (sp (n + 1)) * atSite j (sz (n + 1)) +
      atSite i (sz (n + 1)) * atSite j (sp (n + 1)) := by
    simp only [smul_mul_assoc]
    module
  set U := fam (N := 6) id (sp (n + 1))
  set z := atSite i (sz (n + 1))
  set u := atSite i (sp (n + 1))
  set e := atSite i (sm (n + 1))
  set z' := atSite j (sz (n + 1))
  set u' := atSite j (sp (n + 1))
  set e' := atSite j (sm (n + 1))
  have h1 : U * (z * z') = z * z' * U - z * u' - u * z' := by
    calc _ = (U * z) * z' := by noncomm_ring
      _ = z * (U * z') - u * z' := by rw [uz]; noncomm_ring
      _ = _ := by rw [uz']; noncomm_ring
  have h2 : U * (u * e') = u * e' * U + (2 : ℂ) • u * z' := by
    calc _ = (U * u) * e' := by noncomm_ring
      _ = u * (U * e') := by rw [uu]; noncomm_ring
      _ = u * e' * U + (u * z' + u * z') := by rw [ue']; noncomm_ring
      _ = _ := by rw [smul_mul_assoc, two_smul]
  have h3 : U * (e * u') = e * u' * U + (2 : ℂ) • z * u' := by
    calc _ = (U * e) * u' := by noncomm_ring
      _ = e * (U * u') + (z * u' + z * u') := by rw [ue]; noncomm_ring
      _ = e * u' * U + (z * u' + z * u') := by rw [uu']; noncomm_ring
      _ = _ := by rw [smul_mul_assoc, two_smul]
  have ex : exchange (n + 1) i j = z * z' + (2 : ℂ)⁻¹ • (u * e' + e * u') := rfl
  rw [ex, mul_add, mul_smul_comm, mul_add, h1, h2, h3, Matrix.add_mul (z * z'),
    smul_mul_assoc (2 : ℂ)⁻¹ (u * e' + e * u') U, Matrix.add_mul (u * e')]
  have : (2 : ℂ)⁻¹ • (u * e' * U + (2 : ℂ) • u * z' + (e * u' * U + (2 : ℂ) • z * u')) =
      (2 : ℂ)⁻¹ • (u * e' * U + e * u' * U) + (u * z' + z * u') := by
    rw [← half, ← smul_add]
    congr 1
    abel
  rw [this]
  abel

lemma ham_up : fam (N := 6) id (sp (n + 1)) * hamiltonian 6 (n + 1) =
    hamiltonian 6 (n + 1) * fam (N := 6) id (sp (n + 1)) := by
  rw [hamiltonian, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => bond_up i _

lemma tot_spin : Spin (fam (N := 6) id (sz (n + 1))) (fam (N := 6) id (sp (n + 1)))
    (fam (N := 6) id (sm (n + 1))) := fam_spin Function.injective_id

lemma ham_down : fam (N := 6) id (sm (n + 1)) * hamiltonian 6 (n + 1) =
    hamiltonian 6 (n + 1) * fam (N := 6) id (sm (n + 1)) := by
  have h := congrArg Matrix.conjTranspose (ham_up (n := n))
  rw [conjTranspose_mul, conjTranspose_mul, ham_star, tot_spin.hU] at h
  exact h.symm

lemma ham_z : fam (N := 6) id (sz (n + 1)) * hamiltonian 6 (n + 1) =
    hamiltonian 6 (n + 1) * fam (N := 6) id (sz (n + 1)) := by
  have ud := (tot_spin (n := n)).ud
  have hu := ham_up (n := n)
  have hd := ham_down (n := n)
  set H := hamiltonian 6 (n + 1)
  set Z := fam (N := 6) id (sz (n + 1))
  set U := fam (N := 6) id (sp (n + 1))
  set D := fam (N := 6) id (sm (n + 1))
  have e : Z + Z = U * D - D * U := by rw [ud]; abel
  have h2 : (Z + Z) * H = H * (Z + Z) := by
    rw [e]
    calc _ = U * (D * H) - D * (U * H) := by noncomm_ring
      _ = U * (H * D) - D * (H * U) := by rw [hu, hd]
      _ = (U * H) * D - (D * H) * U := by noncomm_ring
      _ = (H * U) * D - (H * D) * U := by rw [hu, hd]
      _ = _ := by noncomm_ring
  have h3 : (2 : ℂ) • (Z * H) = (2 : ℂ) • (H * Z) := by
    rw [two_smul, two_smul, ← add_mul, ← mul_add]
    exact h2
  exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h3

end Commute

section Ground

lemma sum_sector (q : ℕ) (f : (Fin 6 → Fin (n + 1)) → ℂ)
    (hf : ∀ x, cnt (id : Fin 6 → Fin 6) x ≠ q → f x = 0) :
    ∑ x, f x = ∑ x : Sector n q, f x.1 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun x => cnt (id : Fin 6 → Fin 6) x = q)
    (by simp) f, Finset.sum_filter_of_ne]
  intro x _ hx
  by_contra h
  exact hx (hf x h)

lemma supp {m q : ℕ} (hq : q + m = 3 * n) {y : (Fin 6 → Fin (n + 1)) → ℂ}
    (hy : fam (N := 6) id (sz (n + 1)) *ᵥ y = ((m : ℝ) : ℂ) • y) (x : Fin 6 → Fin (n + 1))
    (hx : cnt (id : Fin 6 → Fin 6) x ≠ q) : y x = 0 := by
  by_contra h
  have e := z_eig hy x h
  have e' : (m : ℝ) = Fintype.card (Fin 6) * n / 2 - cnt (id : Fin 6 → Fin 6) x := by
    exact_mod_cast e
  rw [Fintype.card_fin] at e'
  have hq' : (q + m : ℝ) = 3 * n := by exact_mod_cast hq
  push_cast at e'
  have : (cnt (id : Fin 6 → Fin 6) x : ℝ) = q := by linarith
  exact hx (by exact_mod_cast this)

/-- The lowest state of weight `m`, for `0 ≤ m ≤ 3n`, is unique up to a factor and has total spin `m`. -/
theorem ground (m : ℕ) (hm : m ≤ 3 * n) :
    ∃ (t : ℝ) (v : (Fin 6 → Fin (n + 1)) → ℂ), v ≠ 0 ∧
      hamiltonian 6 (n + 1) *ᵥ v = (t : ℂ) • v ∧
      fam (N := 6) id (sz (n + 1)) *ᵥ v = ((m : ℝ) : ℂ) • v ∧
      fam (N := 6) id (sp (n + 1)) *ᵥ v = 0 ∧
      (∀ y, fam (N := 6) id (sz (n + 1)) *ᵥ y = ((m : ℝ) : ℂ) • y →
        t * mass y ≤ pair y (hamiltonian 6 (n + 1) *ᵥ y)) ∧
      ∀ y, hamiltonian 6 (n + 1) *ᵥ y = (t : ℂ) • y →
        fam (N := 6) id (sz (n + 1)) *ᵥ y = ((m : ℝ) : ℂ) • y → ∃ c : ℂ, y = c • v := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, q + m = 3 * n := ⟨3 * n - m, by omega⟩
  -- the sector is nonempty
  have hne : Nonempty (Sector n q) := by
    let f : ℕ → Fin (n + 1) := fun r => ⟨min n r, by omega⟩
    refine ⟨⟨![f q, f (q - n), f (q - 2 * n), 0, 0, 0], ?_⟩⟩
    simp only [cnt, Fin.sum_univ_six, id]
    simp only [cons_val_zero, cons_val_one, cons_val, f, Fin.val_zero]
    omega
  obtain ⟨t, ht, p, hp, hv, uniq⟩ := sector_ground (n := n) q
  set S := (hamiltonian 6 (n + 1)).submatrix (Subtype.val : Sector n q → _) Subtype.val
  have res (y : (Fin 6 → Fin (n + 1)) → ℂ)
      (hy : ∀ x, cnt (id : Fin 6 → Fin 6) x ≠ q → y x = 0) (x : Sector n q) :
      (hamiltonian 6 (n + 1) *ᵥ y) x.1 = (S *ᵥ fun z => y z.1) x := by
    simp only [mulVec, dotProduct]
    rw [sum_sector q _ fun z hz => by rw [hy z hz, mul_zero]]
    rfl
  let v : (Fin 6 → Fin (n + 1)) → ℂ := fun x =>
    if h : cnt (id : Fin 6 → Fin 6) x = q then ((sgn x * p ⟨x, h⟩ : ℝ) : ℂ) else 0
  have vr : (fun z : Sector n q => v z.1) = fun i => ((sgn i.1 * p i : ℝ) : ℂ) := by
    funext z
    simp [v, z.2]
  have vs : ∀ x, cnt (id : Fin 6 → Fin 6) x ≠ q → v x = 0 := fun x hx => by simp [v, hx]
  have hq' : (q + m : ℝ) = 3 * n := by exact_mod_cast hq
  have zv (y : (Fin 6 → Fin (n + 1)) → ℂ)
      (hy : ∀ x, cnt (id : Fin 6 → Fin 6) x ≠ q → y x = 0) :
      fam (N := 6) id (sz (n + 1)) *ᵥ y = ((m : ℝ) : ℂ) • y := by
    funext x
    rw [z_apply, Pi.smul_apply, smul_eq_mul, Fintype.card_fin]
    by_cases hx : cnt (id : Fin 6 → Fin 6) x = q
    · rw [hx]
      congr 2
      push_cast
      linarith
    · rw [hy x hx, mul_zero, mul_zero]
  have hz (y : (Fin 6 → Fin (n + 1)) → ℂ)
      (hy : fam (N := 6) id (sz (n + 1)) *ᵥ y = ((m : ℝ) : ℂ) • y) :
      fam (N := 6) id (sz (n + 1)) *ᵥ (hamiltonian 6 (n + 1) *ᵥ y) =
        ((m : ℝ) : ℂ) • (hamiltonian 6 (n + 1) *ᵥ y) := by
    rw [mulVec_mulVec, ham_z, ← mulVec_mulVec, hy, mulVec_smul]
  have Hv : hamiltonian 6 (n + 1) *ᵥ v = (t : ℂ) • v := by
    funext x
    by_cases hx : cnt (id : Fin 6 → Fin 6) x = q
    · rw [res v vs ⟨x, hx⟩, vr, hv, ← vr]
      rfl
    · rw [supp hq (hz v (zv v vs)) x hx, Pi.smul_apply, vs x hx, smul_zero]
  have uniq' (y : (Fin 6 → Fin (n + 1)) → ℂ) (h1 : hamiltonian 6 (n + 1) *ᵥ y = (t : ℂ) • y)
      (h2 : fam (N := 6) id (sz (n + 1)) *ᵥ y = ((m : ℝ) : ℂ) • y) : ∃ c : ℂ, y = c • v := by
    have ys := supp hq h2
    obtain ⟨c, hc⟩ := uniq (fun z => y z.1) (by
      funext z
      rw [← res y ys z, h1]
      rfl)
    refine ⟨c, funext fun x => ?_⟩
    by_cases hx : cnt (id : Fin 6 → Fin 6) x = q
    · have := congrFun hc ⟨x, hx⟩
      rw [← vr] at this
      exact this
    · rw [ys x hx, Pi.smul_apply, vs x hx, smul_zero]
  -- overlap with the explicit state
  have ovl : star (wv n m) ⬝ᵥ v ≠ 0 := by
    simp only [dotProduct]
    rw [sum_sector q _ fun z hz => by rw [vs z hz, mul_zero]]
    have : ∀ z : Sector n q, ∃ r : ℝ, 0 < r ∧ star (wv n m) z.1 * v z.1 = (r : ℂ) := by
      intro z
      obtain ⟨r, hr, e⟩ := wv_pos m z.1 (by rw [z.2]; exact hq)
      refine ⟨r * p z, mul_pos hr (hp z), ?_⟩
      have : v z.1 = ((sgn z.1 * p z : ℝ) : ℂ) := congrFun vr z
      rw [Pi.star_apply, e, this, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      change sgn z.1 * r * (sgn z.1 * p z) = _
      linear_combination r * p z * sgn_sq z.1
    choose r hr e using this
    rw [Finset.sum_congr rfl fun z _ => e z, ← Complex.ofReal_sum]
    exact_mod_cast (Finset.sum_pos (fun z _ => hr z) Finset.univ_nonempty).ne'
  have v0 : v ≠ 0 := fun h => ovl (by rw [h, dotProduct_zero])
  have T := tot_spin (n := n)
  set Z := fam (N := 6) id (sz (n + 1))
  set U := fam (N := 6) id (sp (n + 1))
  set D := fam (N := 6) id (sm (n + 1))
  have CH : cas Z U D * hamiltonian 6 (n + 1) = hamiltonian 6 (n + 1) * cas Z U D := by
    have a := ham_z (n := n)
    have b := ham_up (n := n)
    have c := ham_down (n := n)
    generalize hamiltonian 6 (n + 1) = H at a b c ⊢
    change Z * H = H * Z at a
    change U * H = H * U at b
    change D * H = H * D at c
    have h1 : Z * Z * H = H * (Z * Z) := by
      rw [Matrix.mul_assoc, a, ← Matrix.mul_assoc, a, Matrix.mul_assoc]
    have h2 : D * U * H = H * (D * U) := by
      rw [Matrix.mul_assoc, b, ← Matrix.mul_assoc, c, Matrix.mul_assoc]
    rw [cas, add_mul, add_mul, mul_add, mul_add, h1, a, h2]
  obtain ⟨c, hc⟩ := uniq' (cas Z U D *ᵥ v)
    (by rw [mulVec_mulVec, ← CH, ← mulVec_mulVec, Hv, mulVec_smul])
    (by rw [mulVec_mulVec, ← T.cas_z, ← mulVec_mulVec, zv v vs, mulVec_smul])
  have cval : c = ((m * (m + 1) : ℝ) : ℂ) := by
    have e := congrArg (fun x => star (wv n m) ⬝ᵥ x) hc
    simp only [dotProduct_smul, smul_eq_mul] at e
    rw [dotProduct_mulVec, ← T.cas_h, ← star_mulVec, cas_top (wv_up m) (wv_z m), star_smul,
      smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal] at e
    exact (mul_right_cancel₀ ovl e).symm
  have hu : U *ᵥ v = 0 := by
    apply eq_zero_of_mass
    have e := T.pair_cas v
    rw [T.mass_d, hc, cval, pair_smul, zv v vs, pair_smul, mass_smul, mass_eq] at e
    linarith
  refine ⟨t, v, v0, Hv, zv v vs, hu, fun y hy => ?_, uniq'⟩
  have ys := supp hq hy
  have h1 := ht fun z => y z.1
  have e1 : mass y = mass fun z : Sector n q => y z.1 := by
    have := sum_sector q (fun x => ((Complex.normSq (y x) : ℝ) : ℂ))
      (fun x hx => by simp [ys x hx])
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum] at this
    exact_mod_cast this
  have e2 : pair y (hamiltonian 6 (n + 1) *ᵥ y) =
      pair (fun z : Sector n q => y z.1) (S *ᵥ fun z => y z.1) := by
    simp only [pair, dotProduct]
    rw [sum_sector q _ fun z hz => by rw [Pi.star_apply, ys z hz, star_zero, zero_mul]]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by rw [res y ys z]; rfl
  rw [e1, e2]
  exact h1

end Ground

end Part9

section Part10

variable {n : ℕ}


/-- A nonzero invariant subspace contains a nonzero state of weight one or a nonzero singlet. -/
lemma reach (W : Submodule ℂ ((Fin 6 → Fin (n + 1)) → ℂ)) (hne : ∃ x ∈ W, x ≠ 0)
    (hu : ∀ x ∈ W, fam (N := 6) id (sp (n + 1)) *ᵥ x ∈ W)
    (hd : ∀ x ∈ W, fam (N := 6) id (sm (n + 1)) *ᵥ x ∈ W) :
    ∃ y ∈ W, y ≠ 0 ∧
      (fam (N := 6) id (sz (n + 1)) *ᵥ y = (((1 : ℕ) : ℝ) : ℂ) • y ∨ Singlet y) := by
  have T := tot_spin (n := n)
  have hz : ∀ x ∈ W, fam (N := 6) id (sz (n + 1)) *ᵥ x ∈ W := by
    intro x hx
    have h := W.sub_mem (hu _ (hd x hx)) (hd _ (hu x hx))
    rw [mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, T.ud] at h
    have e : fam (N := 6) id (sm (n + 1)) * fam (N := 6) id (sp (n + 1)) +
        fam (N := 6) id (sz (n + 1)) + fam (N := 6) id (sz (n + 1)) -
        fam (N := 6) id (sm (n + 1)) * fam (N := 6) id (sp (n + 1)) =
        (2 : ℂ) • fam (N := 6) id (sz (n + 1)) := by rw [two_smul]; abel
    rw [e, smul_mulVec] at h
    exact (W.smul_mem_iff (two_ne_zero : (2 : ℂ) ≠ 0)).mp h
  obtain ⟨w, hw, k, w0, wu, wz⟩ := T.exists_top (3 * n)
    (fun v a h1 h2 => by
      obtain ⟨k, hk⟩ := z_hint (n := n) (id : Fin 6 → Fin 6) v a h1 h2
      refine ⟨k, ?_⟩
      rw [hk, Fintype.card_fin]
      congr 1
      push_cast
      ring) W hne hz hu
  have nn := T.top_nonneg w0 wu wz
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (3 * n - k : ℝ) = j := by
    have : k ≤ 3 * n := by
      have : (k : ℝ) ≤ 3 * n := by linarith
      exact_mod_cast this
    exact ⟨3 * n - k, by rw [Nat.cast_sub this]; push_cast; ring⟩
  rw [hj] at wz
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · refine ⟨w, hw, w0, Or.inr ⟨by rw [wz, h0]; simp, wu, ?_⟩⟩
    apply eq_zero_of_mass
    rw [T.mass_d, wu, mass_zero, wz, pair_smul, h0]
    simp
  · have desc : ∀ i : ℕ, ∀ x ∈ W, x ≠ 0 →
        fam (N := 6) id (sz (n + 1)) *ᵥ x = (((i + 1 : ℕ) : ℝ) : ℂ) • x →
        ∃ y ∈ W, y ≠ 0 ∧ fam (N := 6) id (sz (n + 1)) *ᵥ y = (((1 : ℕ) : ℝ) : ℂ) • y := by
      intro i
      induction i with
      | zero => exact fun x h1 h2 h3 => ⟨x, h1, h2, by simpa using h3⟩
      | succ i ih =>
        intro x h1 h2 h3
        refine ih _ (hd x h1) ?_ ?_
        · intro h
          have m := T.mass_d x
          rw [h, mass_zero, h3, pair_smul, mass_eq] at m
          have p := mass_pos h2
          have q := mass_nonneg (fam (N := 6) id (sp (n + 1)) *ᵥ x)
          have : (0 : ℝ) < ((i + 1 + 1 : ℕ) : ℝ) * mass x := mul_pos (by positivity) p
          linarith
        · rw [T.down h3]
          congr 2
          push_cast
          ring
    obtain ⟨y, y1, y2, y3⟩ := desc (j - 1) w hw w0 (by rw [wz]; congr 3; omega)
    exact ⟨y, y1, y2, Or.inl y3⟩

/-- At most one singlet energy lies at or below the least energy of weight one. -/
lemma one_singlet (hn : 1 ≤ n) {t : ℝ}
    (ht : ∀ y, fam (N := 6) id (sz (n + 1)) *ᵥ y = (((1 : ℕ) : ℝ) : ℂ) • y →
      t * mass y ≤ pair y (hamiltonian 6 (n + 1) *ᵥ y))
    {g e : ℝ} {u y : (Fin 6 → Fin (n + 1)) → ℂ} (hu : Singlet u) (hy : Singlet y)
    (u0 : u ≠ 0) (y0 : y ≠ 0) (Hu : hamiltonian 6 (n + 1) *ᵥ u = (g : ℂ) • u)
    (Hy : hamiltonian 6 (n + 1) *ᵥ y = (e : ℂ) • y) (hg : g ≤ t) (he : e ≤ t) : e = g := by
  by_contra hne
  have w0 : 0 < mass (wv n 1) := by
    apply mass_pos
    intro h
    let f : ℕ → Fin (n + 1) := fun r => ⟨min n r, by omega⟩
    obtain ⟨r, hr, e⟩ := wv_pos 1 (![f (3 * n - 1), f (2 * n - 1), f (n - 1), 0, 0, 0] :
        Fin 6 → Fin (n + 1)) (by
      simp only [cnt, Fin.sum_univ_six, id]
      simp only [cons_val_zero, cons_val_one, cons_val, f, Fin.val_zero]
      omega)
    rw [h, Pi.zero_apply] at e
    have : (0 : ℝ) = (-1) ^ cnt ev ![f (3 * n - 1), f (2 * n - 1), f (n - 1), 0, 0, 0] * r := by
      exact_mod_cast e
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hr.ne') this.symm
  have tu : t ≤ -(3 * n ^ 2 / 2) - n + 2 / 3 := by
    have h := ht _ (wv_z 1)
    rw [trial] at h
    exact le_of_mul_le_mul_right h w0
  -- a singlet with zero alternating coordinate and energy at most `t` vanishes
  have key (x : (Fin 6 → Fin (n + 1)) → ℂ) (hx : Singlet x) (x0 : x (neel n) = 0)
      (hE : pair x (hamiltonian 6 (n + 1) *ᵥ x) ≤ t * mass x) : x = 0 := by
    apply eq_zero_of_mass
    have := singlet_bound hn hx x0
    have := mass_nonneg x
    nlinarith
  have smulS (c : ℂ) {x : (Fin 6 → Fin (n + 1)) → ℂ} (hx : Singlet x) : Singlet (c • x) :=
    ⟨by rw [mulVec_smul, hx.z, smul_zero], by rw [mulVec_smul, hx.u, smul_zero],
      by rw [mulVec_smul, hx.d, smul_zero]⟩
  have yN : y (neel n) ≠ 0 := fun h => y0 (key y hy h (by
    rw [Hy, pair_smul, mass_eq]
    exact mul_le_mul_of_nonneg_right he (mass_nonneg y)))
  set a := y (neel n) • u with ha
  set b := (-u (neel n)) • y with hb
  have Ha : hamiltonian 6 (n + 1) *ᵥ a = (g : ℂ) • a := by rw [ha, mulVec_smul, Hu, smul_comm]
  have Hb : hamiltonian 6 (n + 1) *ᵥ b = (e : ℂ) • b := by rw [hb, mulVec_smul, Hy, smul_comm]
  have sa := smulS (y (neel n)) hu
  have sb := smulS (-u (neel n)) hy
  rw [← ha] at sa
  rw [← hb] at sb
  have orth : pair a b = 0 := by
    have h1 : pair a (hamiltonian 6 (n + 1) *ᵥ b) = pair (hamiltonian 6 (n + 1) *ᵥ a) b := by
      rw [pair_adj, ham_star]
    rw [Ha, Hb, pair_smul, smul_pair] at h1
    have : (e - g) * pair a b = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  have z : a + b = 0 := by
    refine key _ ⟨by rw [mulVec_add, sa.z, sb.z, add_zero], by rw [mulVec_add, sa.u, sb.u, add_zero],
      by rw [mulVec_add, sa.d, sb.d, add_zero]⟩ ?_ ?_
    · simp only [ha, hb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [mulVec_add, Ha, Hb, pair_add, pair_smul, pair_smul, pair_comm _ a, pair_comm _ b,
        pair_add, pair_add, mass_add, mass_eq, mass_eq, pair_comm b a, orth]
      have := mul_le_mul_of_nonneg_right hg (mass_nonneg a)
      have := mul_le_mul_of_nonneg_right he (mass_nonneg b)
      linarith
  have ma : mass a = 0 := by
    have h : pair a (a + b) = 0 := by rw [z]; simp [pair]
    rw [pair_add, orth, mass_eq, add_zero] at h
    exact h
  have : a = 0 := eq_zero_of_mass ma.le
  exact (smul_ne_zero yN u0) this

lemma spin_sq : totalSpinSq 6 (n + 1) = cas (fam (N := 6) id (sz (n + 1)))
    (fam (N := 6) id (sp (n + 1))) (fam (N := 6) id (sm (n + 1))) := by
  have ud := (tot_spin (n := n)).ud
  have e : totalSpinSq 6 (n + 1) = fam (N := 6) id (sz (n + 1)) * fam (N := 6) id (sz (n + 1)) +
      (2 : ℂ)⁻¹ • (fam (N := 6) id (sp (n + 1)) * fam (N := 6) id (sm (n + 1)) +
        fam (N := 6) id (sm (n + 1)) * fam (N := 6) id (sp (n + 1))) := by
    simp only [totalSpinSq, exchange, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← Finset.mul_sum, ← Finset.sum_mul, fam, id]
  rw [e, ud, cas]
  module

/-- The lowest level of weight one is a single triplet when no singlet shares its energy. -/
theorem triplet {t : ℝ} {v : (Fin 6 → Fin (n + 1)) → ℂ} (v0 : v ≠ 0)
    (Hv : hamiltonian 6 (n + 1) *ᵥ v = (t : ℂ) • v)
    (vz : fam (N := 6) id (sz (n + 1)) *ᵥ v = (((1 : ℕ) : ℝ) : ℂ) • v)
    (vu : fam (N := 6) id (sp (n + 1)) *ᵥ v = 0)
    (uniq : ∀ y, hamiltonian 6 (n + 1) *ᵥ y = (t : ℂ) • y →
        fam (N := 6) id (sz (n + 1)) *ᵥ y = (((1 : ℕ) : ℝ) : ℂ) • y → ∃ c : ℂ, y = c • v)
    (no : ∀ y, hamiltonian 6 (n + 1) *ᵥ y = (t : ℂ) • y → Singlet y → y = 0) :
    Module.finrank ℂ (Module.End.eigenspace (toLin' (hamiltonian 6 (n + 1))) (t : ℂ)) = 3 ∧
      ∀ y ∈ Module.End.eigenspace (toLin' (hamiltonian 6 (n + 1))) (t : ℂ),
        totalSpinSq 6 (n + 1) *ᵥ y = (2 : ℂ) • y := by
  have T := tot_spin (n := n)
  have hU := ham_up (n := n)
  have hD := ham_down (n := n)
  rw [spin_sq]
  set H := hamiltonian 6 (n + 1)
  set Z := fam (N := 6) id (sz (n + 1))
  set U := fam (N := 6) id (sp (n + 1))
  set D := fam (N := 6) id (sm (n + 1))
  set v1 := D *ᵥ v with hv1
  set v2 := D *ᵥ v1 with hv2
  have keep (A : Matrix _ _ ℂ) (hA : A * H = H * A) {y} (hy : H *ᵥ y = (t : ℂ) • y) :
      H *ᵥ (A *ᵥ y) = (t : ℂ) • (A *ᵥ y) := by
    rw [mulVec_mulVec, ← hA, ← mulVec_mulVec, hy, mulVec_smul]
  have z1 : Z *ᵥ v1 = ((0 : ℝ) : ℂ) • v1 := by
    rw [hv1, T.down vz]; norm_num
  have z2 : Z *ᵥ v2 = ((-1 : ℝ) : ℂ) • v2 := by
    rw [hv2, T.down z1]; norm_num
  have UD (y) : U *ᵥ (D *ᵥ y) = D *ᵥ (U *ᵥ y) + (2 : ℂ) • (Z *ᵥ y) := by
    rw [mulVec_mulVec, T.ud, add_mulVec, add_mulVec, ← mulVec_mulVec, two_smul, add_assoc]
  have u1 : U *ᵥ v1 = (2 : ℂ) • v := by
    rw [hv1, UD, vu, mulVec_zero, zero_add, vz]; simp
  have u2 : U *ᵥ v2 = (2 : ℂ) • v1 := by
    rw [hv2, UD, u1, mulVec_smul, z1, ← hv1]; simp
  have m1 : mass v1 = 2 * mass v := by
    rw [hv1, T.mass_d, vu, mass_zero, vz, pair_smul, mass_eq]
    push_cast; ring
  have two' (y : (Fin 6 → Fin (n + 1)) → ℂ) : mass ((2 : ℂ) • y) = 4 * mass y := by
    have := mass_smul y 2
    push_cast at this
    rw [this]; ring
  have m2 : mass v2 = 4 * mass v := by
    rw [hv2, T.mass_d, u1, two', z1, pair_smul, mass_eq]
    ring
  have d2 : D *ᵥ v2 = 0 := by
    apply eq_zero_of_mass
    rw [T.mass_d, u2, two', z2, pair_smul, mass_eq, m1, m2]
    linarith
  have mv := mass_pos v0
  have n1 : v1 ≠ 0 := fun h => by rw [h, mass_zero] at m1; linarith
  have n2 : v2 ≠ 0 := fun h => by rw [h, mass_zero] at m2; linarith
  have adj (A : Matrix (Fin 6 → Fin (n + 1)) (Fin 6 → Fin (n + 1)) ℂ) (x y) :
      star x ⬝ᵥ (A *ᵥ y) = star (Aᴴ *ᵥ x) ⬝ᵥ y := by
    rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
  have o1 : star v ⬝ᵥ v1 = 0 := by rw [hv1, adj, T.hD, vu, star_zero, zero_dotProduct]
  have o2 : star v ⬝ᵥ v2 = 0 := by rw [hv2, adj, T.hD, vu, star_zero, zero_dotProduct]
  have o3 : star v1 ⬝ᵥ v2 = 0 := by
    rw [hv2, adj, T.hD, u1, star_smul, smul_dotProduct, o1, smul_zero]
  have o1' : star v1 ⬝ᵥ v = 0 := by rw [hv1, ← T.hU, ← adj, vu, dotProduct_zero]
  have o2' : star v2 ⬝ᵥ v = 0 := by rw [hv2, ← T.hU, ← adj, vu, dotProduct_zero]
  have o3' : star v2 ⬝ᵥ v1 = 0 := by
    rw [hv2, ← T.hU, ← adj, u1, dotProduct_smul, o1', smul_zero]
  have nz {x : (Fin 6 → Fin (n + 1)) → ℂ} (hx : x ≠ 0) : star x ⬝ᵥ x ≠ 0 := fun h =>
    (mass_pos hx).ne' (by rw [← mass_eq, pair, h, Complex.zero_re])
  -- the orthogonal complement inside the level is zero
  let K : Submodule ℂ ((Fin 6 → Fin (n + 1)) → ℂ) :=
    { carrier := {y | H *ᵥ y = (t : ℂ) • y ∧ star v ⬝ᵥ y = 0 ∧ star v1 ⬝ᵥ y = 0 ∧ star v2 ⬝ᵥ y = 0}
      zero_mem' := by simp
      add_mem' := by
        rintro a b ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
        exact ⟨by rw [mulVec_add, a0, b0, smul_add], by rw [dotProduct_add, a1, b1, add_zero],
          by rw [dotProduct_add, a2, b2, add_zero], by rw [dotProduct_add, a3, b3, add_zero]⟩
      smul_mem' := by
        rintro c a ⟨a0, a1, a2, a3⟩
        exact ⟨by rw [mulVec_smul, a0, smul_comm], by rw [dotProduct_smul, a1, smul_zero],
          by rw [dotProduct_smul, a2, smul_zero], by rw [dotProduct_smul, a3, smul_zero]⟩ }
  have K0 (y) (hy : y ∈ K) : y = 0 := by
    by_contra hne
    obtain ⟨x, ⟨x0, x1, x2, x3⟩, xn, hx⟩ := reach K ⟨y, hy, hne⟩
      (by
        rintro a ⟨a0, a1, a2, a3⟩
        exact ⟨keep U hU a0, by rw [adj, T.hU]; exact a2, by rw [adj, T.hU]; exact a3,
          by rw [adj, T.hU, d2, star_zero, zero_dotProduct]⟩)
      (by
        rintro a ⟨a0, a1, a2, a3⟩
        exact ⟨keep D hD a0, by rw [adj, T.hD, vu, star_zero, zero_dotProduct],
          by rw [adj, T.hD, u1, star_smul, smul_dotProduct, a1, smul_zero],
          by rw [adj, T.hD, u2, star_smul, smul_dotProduct, a2, smul_zero]⟩)
    rcases hx with hx | hx
    · obtain ⟨c, hc⟩ := uniq x x0 hx
      rw [hc, dotProduct_smul, smul_eq_mul] at x1
      have : c = 0 := (mul_eq_zero.mp x1).resolve_right (nz v0)
      exact xn (by rw [hc, this, zero_smul])
    · exact xn (no x x0 hx)
  let b : Fin 3 → (Fin 6 → Fin (n + 1)) → ℂ := ![v, v1, v2]
  have span (y) (hy : H *ᵥ y = (t : ℂ) • y) : ∃ c0 c1 c2 : ℂ, y = c0 • v + c1 • v1 + c2 • v2 := by
    refine ⟨(star v ⬝ᵥ y) / (star v ⬝ᵥ v), (star v1 ⬝ᵥ y) / (star v1 ⬝ᵥ v1),
      (star v2 ⬝ᵥ y) / (star v2 ⬝ᵥ v2), ?_⟩
    apply sub_eq_zero.mp
    apply K0
    have e0 := keep D hD Hv
    have e1 := keep D hD e0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mulVec_sub, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, hy, Hv, e0, e1]
      module
    · simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, o1, o2]
      field_simp [nz v0]
      ring
    · simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, o1', o3]
      field_simp [nz n1]
      ring
    · simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, o2', o3']
      field_simp [nz n2]
      ring
  have li : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    change c 0 • v + c 1 • v1 + c 2 • v2 = 0 at hc
    have h0 := congrArg (fun x => star v ⬝ᵥ x) hc
    have h1 := congrArg (fun x => star v1 ⬝ᵥ x) hc
    have h2 := congrArg (fun x => star v2 ⬝ᵥ x) hc
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, o1, o2, o3, o1', o2', o3',
      dotProduct_zero, mul_zero, add_zero, zero_add] at h0 h1 h2
    intro i
    fin_cases i
    · exact (mul_eq_zero.mp h0).resolve_right (nz v0)
    · exact (mul_eq_zero.mp h1).resolve_right (nz n1)
    · exact (mul_eq_zero.mp h2).resolve_right (nz n2)
  have eq : Module.End.eigenspace (toLin' H) (t : ℂ) = Submodule.span ℂ (Set.range b) := by
    apply le_antisymm
    · intro y hy
      rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hy
      obtain ⟨c0, c1, c2, e⟩ := span y hy
      rw [e]
      have mem (i : Fin 3) : b i ∈ Submodule.span ℂ (Set.range b) :=
        Submodule.subset_span ⟨i, rfl⟩
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mem 0))
        (Submodule.smul_mem _ _ (mem 1))) (Submodule.smul_mem _ _ (mem 2))
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change b i ∈ Module.End.eigenspace (toLin' H) (t : ℂ)
      rw [Module.End.mem_eigenspace_iff, toLin'_apply]
      fin_cases i
      · exact Hv
      · exact keep D hD Hv
      · exact keep D hD (keep D hD Hv)
  refine ⟨by rw [eq, finrank_span_eq_card li, Fintype.card_fin], ?_⟩
  intro y hy
  rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hy
  obtain ⟨c0, c1, c2, e⟩ := span y hy
  have C0 : cas Z U D *ᵥ v = (2 : ℂ) • v := by
    rw [cas_top vu vz]
    norm_num
  have C1 : cas Z U D *ᵥ v1 = (2 : ℂ) • v1 := by
    rw [hv1, mulVec_mulVec, T.cas_d, ← mulVec_mulVec, C0, mulVec_smul]
  have C2 : cas Z U D *ᵥ v2 = (2 : ℂ) • v2 := by
    rw [hv2, mulVec_mulVec, T.cas_d, ← mulVec_mulVec, C1, mulVec_smul]
  rw [e, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, C0, C1, C2]
  module

/-- The statement for six sites and every spin. -/
theorem hexagon (d : ℕ) (hd : 2 ≤ d) :
    ∃ E₀ E₁ : ℝ, IsLeast (levels 6 d) E₀ ∧ IsLeast {E ∈ levels 6 d | E₀ < E} E₁ ∧
      Module.finrank ℂ
        (Module.End.eigenspace (Matrix.toLin' (hamiltonian 6 d)) (E₁ : ℂ)) = 3 ∧
      ∀ v ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian 6 d)) (E₁ : ℂ),
        (totalSpinSq 6 d).mulVec v = (2 : ℂ) • v := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have T := tot_spin (n := n)
  obtain ⟨t, v, v0, Hv, vz, vu, vmin, vuniq⟩ := ground (n := n) 1 (by omega)
  obtain ⟨g, u, u0, Hu, uz, uu, umin, uuniq⟩ := ground (n := n) 0 (by omega)
  have us : Singlet u := by
    have uz' : fam (N := 6) id (sz (n + 1)) *ᵥ u = 0 := by rw [uz]; simp
    refine ⟨uz', uu, eq_zero_of_mass ?_⟩
    rw [T.mass_d, uu, mass_zero, uz']
    simp [pair]
  -- the lowered triplet state lies in the weight-zero sector
  set w := fam (N := 6) id (sm (n + 1)) *ᵥ v with hw
  have wz : fam (N := 6) id (sz (n + 1)) *ᵥ w = (((0 : ℕ) : ℝ) : ℂ) • w := by
    rw [hw, T.down vz]; norm_num
  have wH : hamiltonian 6 (n + 1) *ᵥ w = (t : ℂ) • w := by
    rw [hw, mulVec_mulVec, ← ham_down, ← mulVec_mulVec, Hv, mulVec_smul]
  have wu : fam (N := 6) id (sp (n + 1)) *ᵥ w = (2 : ℂ) • v := by
    rw [hw, mulVec_mulVec, T.ud, add_mulVec, add_mulVec, ← mulVec_mulVec, vu, mulVec_zero, vz,
      two_smul]
    simp
  have vn : (2 : ℂ) • v ≠ 0 := smul_ne_zero two_ne_zero v0
  have w0 : w ≠ 0 := fun h => vn (by rw [← wu, h, mulVec_zero])
  have gt : g < t := by
    have h := umin w wz
    rw [wH, pair_smul, mass_eq] at h
    refine lt_of_le_of_ne (le_of_mul_le_mul_right h (mass_pos w0)) fun e => ?_
    obtain ⟨c, hc⟩ := uuniq w (by rw [e]; exact wH) wz
    exact vn (by rw [← wu, hc, mulVec_smul, uu, smul_zero])
  have mem {e : ℝ} : e ∈ levels 6 (n + 1) ↔
      ∃ y, y ≠ 0 ∧ hamiltonian 6 (n + 1) *ᵥ y = (e : ℂ) • y := by
    constructor
    · intro h
      obtain ⟨y, hy⟩ := Module.End.HasEigenvalue.exists_hasEigenvector h
      exact ⟨y, hy.2, by simpa using hy.apply_eq_smul⟩
    · rintro ⟨y, h0, hy⟩
      exact Module.End.hasEigenvalue_of_hasEigenvector (x := y)
        ⟨Module.End.mem_eigenspace_iff.mpr (by rw [toLin'_apply, hy]), h0⟩
  have low {e : ℝ} (he : e ∈ levels 6 (n + 1)) : e = g ∨ t ≤ e := by
    obtain ⟨y, y0, hy⟩ := mem.mp he
    let W := Module.End.eigenspace (toLin' (hamiltonian 6 (n + 1))) (e : ℂ)
    have hW (x) : x ∈ W ↔ hamiltonian 6 (n + 1) *ᵥ x = (e : ℂ) • x := by
      rw [Module.End.mem_eigenspace_iff, toLin'_apply]
    obtain ⟨x, xW, x0, hx⟩ := reach W ⟨y, (hW y).mpr hy, y0⟩
      (fun x hx => by
        rw [hW] at hx ⊢
        rw [mulVec_mulVec, ← ham_up, ← mulVec_mulVec, hx, mulVec_smul])
      (fun x hx => by
        rw [hW] at hx ⊢
        rw [mulVec_mulVec, ← ham_down, ← mulVec_mulVec, hx, mulVec_smul])
    rw [hW] at xW
    rcases hx with hx | hx
    · right
      have h := vmin x hx
      rw [xW, pair_smul, mass_eq] at h
      exact le_of_mul_le_mul_right h (mass_pos x0)
    · rcases le_or_gt t e with h | h
      · exact Or.inr h
      · exact Or.inl (one_singlet hn vmin us hx u0 x0 Hu xW gt.le h.le)
  obtain ⟨f1, f2⟩ := triplet v0 Hv vz vu vuniq fun y hy ys => by
    by_contra y0
    exact gt.ne (one_singlet hn vmin us ys u0 y0 Hu hy gt.le le_rfl).symm
  refine ⟨g, t, ⟨mem.mpr ⟨u, u0, Hu⟩, ?_⟩, ⟨⟨mem.mpr ⟨v, v0, Hv⟩, gt⟩, ?_⟩, f1, f2⟩
  · intro e he
    rcases low he with h | h
    · exact h.ge
    · exact gt.le.trans h
  · rintro e ⟨he, hge⟩
    rcases low he with h | h
    · exact absurd h hge.ne'
    · exact h

end Part10

end SixRing

theorem OMA.solution : OMA.R_even_heisenberg_spin_rings_first_excited_triplet_R2.H1 :=
  SixRing.hexagon
