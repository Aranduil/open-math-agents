import OMAReductions.R_even_heisenberg_spin_rings_first_excited_triplet_R3
import Mathlib

/-!
The first excited level of even antiferromagnetic Heisenberg rings with large spin

For every even number N ≥ 6 of sites and every local dimension d ≥ N ^ 28, that is, spin
s = (d−1)/2, the ring has a second lowest level. Its eigenspace has dimension three and every
vector v in it satisfies S² v = 2 v, so its total spin is one.

Scope
This proves H1. It does not settle H2, the even rings with 2 ≤ d < N ^ 28, and so it does not
settle the conjecture. For each fixed N it covers all but finitely many spins. The exponent 28
comes from crude estimates and is far from the values of s that occur in molecules.

Credit
J. Schnack, Unexpected properties of the first excited state of non-bipartite Heisenberg spin
rings (2000, arXiv cond-mat/0006317, Section II), states the conjecture. J. Schnack and M. Luban,
Rotational modes in molecular magnets with antiferromagnetic Heisenberg exchange (2000, arXiv
cond-mat/0009330), give numerical evidence for a rotational band in such systems.
W. Marshall, Antiferromagnetism (1955), found the sign rule, and E. H. Lieb and D. C. Mattis,
Ordering energy levels of interacting spin systems (1962), ordered the lowest energies at given
total spin. Their order does not compare the second singlet with the lowest triplet. The parts of
these results used here are proved below. The frequencies in the proof are, for the ring, the
spin-wave frequencies as in P. W. Anderson, An approximate quantum theory of the antiferromagnetic ground state
(1952). No priority is claimed.

Outline
The ring is joined to the model with equal couplings between all sites of opposite sublattices by
a segment of Hamiltonians H, given by couplings J with row sums two. For each of them the lowest state
of weight one has an energy t, and the lowest singlet energy is at most t.
Let u be a singlet eigenvector with energy at most slightly above t. The square of the spin of
each pair of opposite sites, applied to u, is at most of order s for fixed N, and not s². Hence the second commutator
of H with a site spin acts on u as a linear combination
of the site spins applied to u, up to an error of order s² for fixed N. On the
combination of site spins given by an eigenvector of J with eigenvalue m, this operation is
multiplication by the square of the frequency s √(4 − m²). No state of
weight one lies much below u, so only the positive frequency occurs, and a sum rule
determines the energy of u up to a multiple of √s that depends on N.
So all singlet energies up to s / (2 N) above t lie in a window of width at most s / (4 N). A second singlet
in this window would persist along the segment down to equal couplings. There it is excluded,
since the multiplet with maximal sublattice spins contains one singlet up to a factor.
-/

namespace EvenRingLargeSpin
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

end Count

end Part3

section Part4

section Component

variable {ι : Type} [Fintype ι]

lemma add_pair (u w v : ι → ℂ) : pair (u + w) v = pair u v + pair w v := by
  rw [pair_comm, pair_add, pair_comm v, pair_comm v]

lemma smul_pair (u v : ι → ℂ) (r : ℝ) : pair ((r : ℂ) • u) v = r * pair u v := by
  rw [pair_comm, pair_smul, pair_comm v]

end Component

variable {n : ℕ}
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

end Part4

section Part5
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

end Part5

section Part6

section Perron

variable {κ : Type} [Fintype κ] [DecidableEq κ]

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

end Part7

end EvenRingLargeSpin

namespace EvenRingLargeSpin

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet Matrix ComplexConjugate

section Part8

variable {K n : ℕ}

/-- The even sites. -/
def ev (a : Fin K) : Fin (2 * K) := ⟨2 * a.val, by have := a.isLt; omega⟩

/-- The odd sites. -/
def od (a : Fin K) : Fin (2 * K) := ⟨2 * a.val + 1, by have := a.isLt; omega⟩

lemma ev_inj : Function.Injective (ev (K := K)) := fun a b h => by
  have := congrArg Fin.val h
  simp only [ev] at this
  exact Fin.ext (by omega)

lemma od_inj : Function.Injective (od (K := K)) := fun a b h => by
  have := congrArg Fin.val h
  simp only [od] at this
  exact Fin.ext (by omega)

lemma ev_od (i j : Fin K) : ev i ≠ od j := fun h => by
  have := congrArg Fin.val h
  simp only [ev, od] at this
  omega

lemma ev_or (i : Fin (2 * K)) : (i.val % 2 = 0 ∧ ∃ a, i = ev a) ∨ (i.val % 2 = 1 ∧ ∃ a, i = od a) := by
  have := i.isLt
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h
  · exact Or.inl ⟨h, ⟨i.val / 2, by omega⟩, Fin.ext (by simp only [ev]; omega)⟩
  · exact Or.inr ⟨h, ⟨i.val / 2, by omega⟩, Fin.ext (by simp only [od]; omega)⟩

lemma sum_two {M : Type} [AddCommMonoid M] (f : Fin (2 * K) → M) :
    ∑ i, f i = ∑ a : Fin K, f (ev a) + ∑ a : Fin K, f (od a) := by
  have hb : Function.Bijective (Sum.elim (ev (K := K)) (od (K := K))) := by
    constructor
    · rintro (a | a) (b | b) h
      · rw [ev_inj h]
      · exact absurd h (ev_od a b)
      · exact absurd h.symm (ev_od b a)
      · rw [od_inj h]
    · intro i
      rcases ev_or i with ⟨_, a, h⟩ | ⟨_, a, h⟩
      · exact ⟨Sum.inl a, h.symm⟩
      · exact ⟨Sum.inr a, h.symm⟩
  rw [← (Equiv.ofBijective _ hb).sum_comp, Fintype.sum_sum_type]
  rfl

lemma total {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    fam (N := 2 * K) id A = fam ev A + fam od A := by
  simp only [fam, id]
  exact sum_two _

lemma cnt_total (x : Fin (2 * K) → Fin (n + 1)) :
    cnt (id : Fin (2 * K) → Fin (2 * K)) x = cnt ev x + cnt od x := by
  simp only [cnt, id]
  exact sum_two _

/-- Symmetric nonnegative couplings between the sublattices, positive between sites with consecutive
indices. -/
structure Cpl (J : Fin (2 * K) → Fin (2 * K) → ℝ) : Prop where
  symm : ∀ i j, J i j = J j i
  nonneg : ∀ i j, 0 ≤ J i j
  odd : ∀ i j, i.val % 2 = j.val % 2 → J i j = 0
  link : ∀ i j, j.val = i.val + 1 → 0 < J i j

lemma Cpl.diag {J : Fin (2 * K) → Fin (2 * K) → ℝ} (h : Cpl J) (i) : J i i = 0 := h.odd i i rfl

/-- The Hamiltonian with couplings `J`. -/
noncomputable def hj (n : ℕ) (J : Fin (2 * K) → Fin (2 * K) → ℝ) :
    Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ :=
  (2 : ℂ)⁻¹ • ∑ i, ∑ j, (J i j : ℂ) • exchange (n + 1) i j

variable {J : Fin (2 * K) → Fin (2 * K) → ℝ}

/-- The Marshall sign. -/
def sgn (x : Fin (2 * K) → Fin (n + 1)) : ℝ := (-1) ^ cnt ev x

lemma sgn_sq (x : Fin (2 * K) → Fin (n + 1)) : sgn x * sgn x = 1 := by
  rw [sgn, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma hop_even (a b : Fin K) (x y : Fin (2 * K) → Fin (n + 1)) (h : x ≠ y) :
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
    have cx : ∀ z : Fin (2 * K) → Fin (n + 1), cnt ev z =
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

lemma hop (hJ : Cpl J) (i j : Fin (2 * K)) (x y : Fin (2 * K) → Fin (n + 1)) (h : x ≠ y) :
    ∃ r : ℝ, 0 ≤ r ∧
      (J i j : ℂ) * exchange (n + 1) i j x y = ((-(sgn x * sgn y * (J i j * r)) : ℝ) : ℂ) := by
  have key (r : ℝ) (a b : Fin K) (hr : exchange (n + 1) (ev a) (od b) x y =
      ((-(sgn x * sgn y * r) : ℝ) : ℂ)) (c : ℝ) : (c : ℂ) * exchange (n + 1) (ev a) (od b) x y =
      ((-(sgn x * sgn y * (c * r)) : ℝ) : ℂ) := by
    rw [hr, ← Complex.ofReal_mul]
    congr 1
    ring
  rcases ev_or i with ⟨hi, a, rfl⟩ | ⟨hi, a, rfl⟩ <;> rcases ev_or j with ⟨hj, b, rfl⟩ | ⟨hj, b, rfl⟩
  · exact ⟨0, le_rfl, by rw [hJ.odd _ _ (hi.trans hj.symm)]; simp⟩
  · obtain ⟨r, hr, e⟩ := hop_even a b x y h
    exact ⟨r, hr, key r a b e _⟩
  · obtain ⟨r, hr, e⟩ := hop_even b a x y h
    rw [exchange_comm _ _ (ev_od b a).symm]
    exact ⟨r, hr, key r b a e _⟩
  · exact ⟨0, le_rfl, by rw [hJ.odd _ _ (hi.trans hj.symm)]; simp⟩

lemma ham_off (hJ : Cpl J) (x y : Fin (2 * K) → Fin (n + 1)) (h : x ≠ y) :
    ∃ r : ℝ, 0 ≤ r ∧ hj n J x y = ((-(sgn x * sgn y * r) : ℝ) : ℂ) ∧
      ∀ i j, 0 < J i j → exchange (n + 1) i j x y ≠ 0 → 0 < r := by
  choose r hr e using fun i j => hop hJ i j x y h
  have nn : ∀ i j, 0 ≤ J i j * r i j := fun i j => mul_nonneg (hJ.nonneg i j) (hr i j)
  refine ⟨(∑ i, ∑ j, J i j * r i j) / 2,
    div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => nn i j) two_pos.le, ?_, ?_⟩
  · have : ∑ i, ∑ j, (J i j : ℂ) * exchange (n + 1) i j x y =
        ((-(sgn x * sgn y * ∑ i, ∑ j, J i j * r i j) : ℝ) : ℂ) := by
      simp only [e, ← Complex.ofReal_sum]
      congr 1
      simp only [Finset.mul_sum, Finset.sum_neg_distrib]
    simp only [hj, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [this]
    push_cast
    ring
  · intro i j pj hk
    have : 0 < J i j * r i j := by
      refine lt_of_le_of_ne (nn i j) fun h0 => hk ?_
      have := e i j
      rw [← h0] at this
      simpa [pj.ne'] using this
    refine div_pos ?_ two_pos
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => nn i j) ⟨i, Finset.mem_univ i, ?_⟩
    exact Finset.sum_pos' (fun j _ => nn i j) ⟨j, Finset.mem_univ j, this⟩

lemma move_ne (i j : Fin (2 * K)) (ne : i ≠ j) (x y : Fin (2 * K) → Fin (n + 1))
    (h : ∀ k, k ≠ i → k ≠ j → x k = y k)
    (h1 : (y i).val = (x i).val + 1)
    (h2 : (x j).val = (y j).val + 1) :
    exchange (n + 1) i j x y ≠ 0 := by
  obtain ⟨r1, _, e1, _, p1⟩ := sp_real (x i) (y i)
  obtain ⟨r4, _, _, e4', p4⟩ := sp_real (y j) (x j)
  have z1 : sz (n + 1) (x i) (y i) = 0 :=
    diagonal_apply_ne _ fun e => by rw [e] at h1; omega
  have z2 : sm (n + 1) (x i) (y i) = 0 := by
    simp only [sm, conjTranspose_apply, sp, of_apply]
    rw [if_neg (by omega), star_zero]
  simp only [exchange, Matrix.add_apply, Matrix.smul_apply, site_other _ _ ne, if_pos h]
  rw [z1, z2, e1, e4']
  have := mul_pos (p1 h1) (p4 h2)
  have : ((r1 : ℂ) * r4) ≠ 0 := by exact_mod_cast this.ne'
  simpa using this

/-- Configurations with a fixed index sum. -/
abbrev Sector (K n q : ℕ) :=
  {x : Fin (2 * K) → Fin (n + 1) // cnt (id : Fin (2 * K) → Fin (2 * K)) x = q}

def packed (x : Fin (2 * K) → Fin (n + 1)) : Prop :=
  ∀ i j : Fin (2 * K), j.val = i.val + 1 → (x i).val = n ∨ (x j).val = 0

lemma packed_zero {x : Fin (2 * K) → Fin (n + 1)} (hx : packed x) (i : Fin (2 * K))
    (hi : (x i).val < n) : ∀ m : ℕ, ∀ h : i.val + 1 + m < 2 * K, (x ⟨i.val + 1 + m, h⟩).val = 0 := by
  intro m
  induction m with
  | zero => exact fun h => (hx i ⟨i.val + 1, h⟩ rfl).resolve_left (by omega)
  | succ m ih =>
    intro h
    have h' := ih (by omega)
    exact (hx ⟨i.val + 1 + m, by omega⟩ ⟨i.val + 1 + (m + 1), h⟩ rfl).resolve_left (by omega)

lemma packed_lt {x y : Fin (2 * K) → Fin (n + 1)} (hx : packed x) (i : Fin (2 * K))
    (below : ∀ j, j < i → x j = y j) (hi : (x i).val < (y i).val) :
    cnt (id : Fin (2 * K) → Fin (2 * K)) x < cnt (id : Fin (2 * K) → Fin (2 * K)) y := by
  have hy := (y i).isLt
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, hi⟩
  simp only [id]
  rcases lt_trichotomy j i with h | h | h
  · rw [below j h]
  · rw [h]; exact hi.le
  · have hv : i.val < j.val := h
    have := packed_zero hx i (by omega) (j.val - (i.val + 1)) (by have := j.isLt; omega)
    have e : (⟨i.val + 1 + (j.val - (i.val + 1)), by have := j.isLt; omega⟩ : Fin (2 * K)) = j :=
      Fin.ext (by simp only; omega)
    rw [e] at this
    omega

lemma packed_eq {x y : Fin (2 * K) → Fin (n + 1)} (hx : packed x) (hy : packed y)
    (h : cnt (id : Fin (2 * K) → Fin (2 * K)) x = cnt (id : Fin (2 * K) → Fin (2 * K)) y) :
    x = y := by
  classical
  by_contra hne
  have hex : (Finset.univ.filter fun i => x i ≠ y i).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, by simp [hi]⟩
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image _ id hex
  have hi' : x i ≠ y i := by simpa using hi
  have below : ∀ j, j < i → x j = y j := by
    intro j hj
    by_contra hn
    exact absurd (hm j (by simp [hn])) (not_le.mpr hj)
  rcases lt_or_gt_of_ne (fun e => hi' (Fin.ext e) : (x i).val ≠ (y i).val) with l | l
  · exact absurd h (packed_lt hx i below l).ne
  · exact absurd h (packed_lt hy i (fun j hj => (below j hj).symm) l).ne'

def height (x : Fin (2 * K) → Fin (n + 1)) : ℕ := ∑ i, i.val * (x i).val

lemma move_sum (w : Fin (2 * K) → ℕ) {x y : Fin (2 * K) → Fin (n + 1)} {i j : Fin (2 * K)}
    (ne : i ≠ j) (h : ∀ k, k ≠ i → k ≠ j → x k = y k) (h1 : (y i).val = (x i).val + 1)
    (h2 : (x j).val = (y j).val + 1) :
    ∑ k, w k * (y k).val + w j = ∑ k, w k * (x k).val + w i := by
  classical
  have e1 : w j = ∑ k, if k = j then w k else 0 := by simp
  have e2 : w i = ∑ k, if k = i then w k else 0 := by simp
  rw [e1, e2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hi : k = i
  · subst hi
    rw [if_neg ne, if_pos rfl, h1]
    ring
  · by_cases hj : k = j
    · subst hj
      rw [if_neg hi, if_pos rfl, h2]
      ring
    · rw [if_neg hi, if_neg hj, h k hi hj]

lemma reach_packed (hJ : Cpl J) {q : ℕ} (S : Set (Sector K n q))
    (hS : ∀ x ∈ S, ∀ y : Sector K n q, hj n J x.1 y.1 ≠ 0 → y ∈ S) (m : ℕ) :
    ∀ x ∈ S, height x.1 = m → ∃ c ∈ S, packed c.1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x hx hm
  by_cases hp : packed x.1
  · exact ⟨x, hx, hp⟩
  simp only [packed, not_forall, not_or] at hp
  obtain ⟨i, j, hij, k1, k2⟩ := hp
  have b1 := (x.1 i).isLt
  have b2 := (x.1 j).isLt
  have ne : i ≠ j := fun e => by rw [e] at hij; omega
  let y : Fin (2 * K) → Fin (n + 1) := fun k =>
    if k = i then ⟨(x.1 i).val + 1, by omega⟩ else
      if k = j then ⟨(x.1 j).val - 1, by omega⟩ else x.1 k
  have y1 : (y i).val = (x.1 i).val + 1 := by simp [y]
  have y2 : (x.1 j).val = (y j).val + 1 := by
    simp only [y, if_neg ne.symm, if_true]
    omega
  have y3 : ∀ k, k ≠ i → k ≠ j → x.1 k = y k := by
    intro k h1 h2
    simp only [y, if_neg h1, if_neg h2]
  have c1 : cnt (id : Fin (2 * K) → Fin (2 * K)) y = cnt (id : Fin (2 * K) → Fin (2 * K)) x.1 := by
    have := move_sum (fun _ => 1) ne y3 y1 y2
    simp only [one_mul] at this
    simp only [cnt, id]
    omega
  have c2 : height x.1 = height y + 1 := by
    have := move_sum (fun k => k.val) ne y3 y1 y2
    simp only [height]
    omega
  have hne : x.1 ≠ y := fun e => by rw [e] at y1; omega
  have hy : hj n J x.1 y ≠ 0 := by
    obtain ⟨r, _, e, pos⟩ := ham_off hJ x.1 y hne
    have rp := pos i j (hJ.link i j hij) (move_ne i j ne x.1 y y3 y1 y2)
    have s1 : sgn x.1 ≠ 0 := fun h => by simpa [h] using sgn_sq x.1
    have s2 : sgn y ≠ 0 := fun h => by simpa [h] using sgn_sq y
    rw [e]
    exact_mod_cast neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero s1 s2) rp.ne')
  exact ih (height y) (by omega) ⟨y, c1.trans x.2⟩ (hS x hx _ hy) rfl

lemma exchange_star {N d : ℕ} (i j : Fin N) (h : i ≠ j) : (exchange d i j)ᴴ = exchange d i j := by
  have hs : (sp d)ᴴ = sm d := rfl
  simp only [exchange, conjTranspose_add, conjTranspose_mul, conjTranspose_smul,
    site_star, sm_star, sz_star, hs, star_inv₀, star_ofNat]
  rw [site_comm _ _ h.symm (sz _) (sz _), site_comm _ _ h.symm (sp _) (sm _),
    site_comm _ _ h.symm (sm _) (sp _), add_comm (atSite i (sm _) * _)]

lemma ham_star (hJ : Cpl J) : (hj n J)ᴴ = hj n J := by
  rw [hj, conjTranspose_smul, conjTranspose_sum]
  congr 1
  · simp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  by_cases h : i = j
  · subst h
    rw [hJ.diag]; simp
  · rw [exchange_star i j h]

theorem sector_ground (hJ : Cpl J) (q : ℕ) [Nonempty (Sector K n q)] :
    ∃ t : ℝ, (∀ y : Sector K n q → ℂ, t * mass y ≤
        pair y ((hj n J).submatrix Subtype.val Subtype.val *ᵥ y)) ∧
      ∃ p : Sector K n q → ℝ, (∀ i, 0 < p i) ∧
      ((hj n J).submatrix Subtype.val Subtype.val *ᵥ
        (fun i => ((sgn i.1 * p i : ℝ) : ℂ)) = (t : ℂ) • fun i => ((sgn i.1 * p i : ℝ) : ℂ)) ∧
      ∀ y, (hj n J).submatrix Subtype.val Subtype.val *ᵥ y = (t : ℂ) • y →
        ∃ c : ℂ, y = c • fun i => ((sgn i.1 * p i : ℝ) : ℂ) := by
  have hh : ((hj n J).submatrix (Subtype.val : Sector K n q → _)
      Subtype.val).IsHermitian := Matrix.IsHermitian.submatrix (ham_star hJ) _
  refine perron _ hh (fun i => sgn i.1) (fun i => sgn_sq i.1) ?_ ?_
  · intro i j hij
    obtain ⟨r, hr, e, _⟩ := ham_off hJ i.1 j.1 (fun h => hij (Subtype.ext h))
    exact ⟨r, hr, e⟩
  · intro S ⟨x, hx⟩ hS
    by_contra hne
    obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem S).mp hne
    obtain ⟨c, hc, pc⟩ := reach_packed hJ S hS _ x hx rfl
    obtain ⟨c', hc', pc'⟩ := reach_packed hJ Sᶜ (by
      intro a ha b hab hb
      refine ha (hS b hb a ?_)
      change hj n J b.1 a.1 ≠ 0
      rw [← ham_star hJ, conjTranspose_apply]
      exact star_ne_zero.mpr hab) _ y hy rfl
    have : c = c' := Subtype.ext (packed_eq pc pc' (c.2.trans c'.2.symm))
    exact hc' (this ▸ hc)

end Part8

end EvenRingLargeSpin

namespace EvenRingLargeSpin

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet Matrix ComplexConjugate

section Part8

variable {K n : ℕ} {J : Fin (2 * K) → Fin (2 * K) → ℝ}

lemma z_diag (g : Fin K → Fin (2 * K)) :
    fam g (sz (n + 1)) = diagonal (fun x => ((K * n / 2 - cnt g x : ℝ) : ℂ)) := by
  apply Matrix.ext_of_mulVec_single
  intro y
  funext x
  rw [z_apply, mulVec_diagonal, Fintype.card_fin]
  


/-- Product of the square roots of the one-site binomial weights. -/
noncomputable def wt (x : Fin (2 * K) → Fin (n + 1)) : ℝ := ∏ k, Real.sqrt (n.choose (x k).val)

lemma wt_pos (x : Fin (2 * K) → Fin (n + 1)) : 0 < wt x :=
  Finset.prod_pos fun k _ => Real.sqrt_pos.mpr
    (by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (x k).isLt))

/-- A weighted vector. -/
noncomputable def tst (F : (Fin (2 * K) → Fin (n + 1)) → ℝ) : (Fin (2 * K) → Fin (n + 1)) → ℂ :=
  fun x => ((F x * wt x : ℝ) : ℂ)

lemma wt_update (x : Fin (2 * K) → Fin (n + 1)) (i : Fin (2 * K)) (b : Fin (n + 1)) :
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

lemma site_up (i : Fin (2 * K)) (F : (Fin (2 * K) → Fin (n + 1)) → ℝ) (c : ℝ) (x : Fin (2 * K) → Fin (n + 1))
    (h : ∀ y : Fin (2 * K) → Fin (n + 1), (∀ k, k ≠ i → x k = y k) → (y i).val = (x i).val + 1 → F y = c) :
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

lemma site_dn (i : Fin (2 * K)) (F : (Fin (2 * K) → Fin (n + 1)) → ℝ) (c : ℝ) (x : Fin (2 * K) → Fin (n + 1))
    (h : ∀ y : Fin (2 * K) → Fin (n + 1), (∀ k, k ≠ i → x k = y k) → (x i).val = (y i).val + 1 → F y = c) :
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

lemma fam_up {g : Fin K → Fin (2 * K)} (F : (Fin (2 * K) → Fin (n + 1)) → ℝ)
    (c : ℝ) (x : Fin (2 * K) → Fin (n + 1))
    (h : ∀ i, ∀ y : Fin (2 * K) → Fin (n + 1), (∀ k, k ≠ g i → x k = y k) →
      (y (g i)).val = (x (g i)).val + 1 → F y = c) :
    (fam g (sp (n + 1)) *ᵥ tst F) x = ((c * (K * n - cnt g x) * wt x : ℝ) : ℂ) := by
  rw [fam, Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_congr rfl fun i _ => site_up (g i) F c x (h i),
    ← Complex.ofReal_sum]
  congr 1
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, cnt]
  simp

lemma fam_dn {g : Fin K → Fin (2 * K)} (F : (Fin (2 * K) → Fin (n + 1)) → ℝ)
    (c : ℝ) (x : Fin (2 * K) → Fin (n + 1))
    (h : ∀ i, ∀ y : Fin (2 * K) → Fin (n + 1), (∀ k, k ≠ g i → x k = y k) →
      (x (g i)).val = (y (g i)).val + 1 → F y = c) :
    (fam g (sm (n + 1)) *ᵥ tst F) x = ((c * cnt g x * wt x : ℝ) : ℂ) := by
  rw [fam, Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_congr rfl fun i _ => site_dn (g i) F c x (h i),
    ← Complex.ofReal_sum]
  congr 1
  rw [← Finset.sum_mul, ← Finset.mul_sum, cnt]
  push_cast
  ring

/-- Vectors given by the site weight `wt` times a function of the two sublattice sums. -/
noncomputable def two (g f : Fin K → Fin (2 * K)) (G : ℕ → ℕ → ℝ) : (Fin (2 * K) → Fin (n + 1)) → ℂ :=
  tst fun x => G (cnt g x) (cnt f x)

lemma two_up {g f : Fin K → Fin (2 * K)} (hg : Function.Injective g) (hgf : ∀ i j, g i ≠ f j)
    (G : ℕ → ℕ → ℝ) :
    fam g (sp (n + 1)) *ᵥ two (n := n) g f G = two g f fun a b => G (a + 1) b * (K * n - a) := by
  funext x
  exact fam_up _ (G (cnt g x + 1) (cnt f x)) x fun i y h1 h2 => by
    rw [cnt_near hg i x y h1 h2, cnt_far f (g i) (fun j => (hgf i j).symm) x y h1]

lemma two_dn {g f : Fin K → Fin (2 * K)} (hg : Function.Injective g) (hgf : ∀ i j, g i ≠ f j)
    (G : ℕ → ℕ → ℝ) :
    fam g (sm (n + 1)) *ᵥ two (n := n) g f G = two g f fun a b => G (a - 1) b * a := by
  funext x
  exact fam_dn _ (G (cnt g x - 1) (cnt f x)) x fun i y h1 h2 => by
    rw [cnt_near hg i y x (fun k hk => (h1 k hk).symm) h2, Nat.add_sub_cancel,
      cnt_far f (g i) (fun j => (hgf i j).symm) x y h1]

lemma two_cas {g f : Fin K → Fin (2 * K)} (hg : Function.Injective g) (hgf : ∀ i j, g i ≠ f j)
    (G : ℕ → ℕ → ℝ) :
    cas (fam g (sz (n + 1))) (fam g (sp (n + 1))) (fam g (sm (n + 1))) *ᵥ two (n := n) g f G =
      ((K * n / 2 * (K * n / 2 + 1) : ℝ) : ℂ) • two g f G := by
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

/-- Coefficients, relative to the site weight wt, of an unnormalized state of total spin m and
weight m in two maximal multiplets. -/
noncomputable def coef (K n m : ℕ) (a b : ℕ) : ℝ :=
  if a + b + m = K * n then (-1) ^ a * ((a + m).factorial * (K * n - a).factorial) else 0

noncomputable def wv {K : ℕ} (n m : ℕ) : (Fin (2 * K) → Fin (n + 1)) → ℂ := two ev od (coef K n m)

lemma two_swap (G : ℕ → ℕ → ℝ) : two (n := n) (ev (K := K)) od G = two od ev fun b a => G a b := rfl
lemma wv_up (m : ℕ) : fam (N := 2 * K) id (sp (n + 1)) *ᵥ wv n m = 0 := by
  rw [total, add_mulVec, wv, two_up ev_inj ev_od, two_swap (coef K n m),
    two_up od_inj (fun i j e => ev_od j i e.symm)]
  funext x
  simp only [Pi.add_apply, two, tst, Pi.zero_apply]
  rw [← Complex.ofReal_add, Complex.ofReal_eq_zero, ← add_mul]
  apply mul_eq_zero_of_left
  set a := cnt ev x
  set b := cnt od x
  simp only [coef]
  by_cases h : a + 1 + b + m = K * n
  · rw [if_pos h, if_pos (by omega)]
    obtain ⟨c, hc⟩ : ∃ c, K * n - a = c + 1 := ⟨K * n - a - 1, by omega⟩
    have h1 : K * n - (a + 1) = c := by omega
    have r : (K * n : ℝ) = a + 1 + b + m := by exact_mod_cast h.symm
    have c' : (c : ℝ) = b + m := by
      have : c = b + m := by omega
      exact_mod_cast this
    rw [hc, h1, show a + 1 + m = (a + m) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, r]
    push_cast
    rw [c', pow_succ]
    ring
  · rw [if_neg h, if_neg (by omega)]
    ring

lemma wv_z (m : ℕ) : fam (N := 2 * K) id (sz (n + 1)) *ᵥ wv n m = ((m : ℝ) : ℂ) • wv n m := by
  funext x
  rw [z_apply, Pi.smul_apply, smul_eq_mul, cnt_total, Fintype.card_fin]
  by_cases h : cnt ev x + cnt od x + m = K * n
  · congr 2
    have : (cnt ev x + cnt od x + m : ℝ) = K * n := by exact_mod_cast h
    push_cast
    linarith
  · simp [wv, two, tst, coef, h]

lemma wv_pos (m : ℕ) (x : Fin (2 * K) → Fin (n + 1)) (h : cnt (id : Fin (2 * K) → Fin (2 * K)) x + m = K * n) :
    ∃ r : ℝ, 0 < r ∧ wv n m x = (((-1) ^ cnt ev x * r : ℝ) : ℂ) := by
  refine ⟨((cnt ev x + m).factorial * (K * n - cnt ev x).factorial) * wt x, ?_, ?_⟩
  · have := wt_pos x
    have := Nat.factorial_pos (cnt ev x + m)
    have := Nat.factorial_pos (K * n - cnt ev x)
    positivity
  · rw [cnt_total] at h
    simp only [wv, two, tst, coef, if_pos h]
    congr 1
    ring

lemma exchange_perm (s : Equiv.Perm (Fin (2 * K))) (i j : Fin (2 * K)) (hij : i ≠ j)
    (x y : Fin (2 * K) → Fin (n + 1)) :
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

lemma pair_perm (s : Equiv.Perm (Fin (2 * K))) (i j : Fin (2 * K)) (hij : i ≠ j)
    (v : (Fin (2 * K) → Fin (n + 1)) → ℂ) (hv : ∀ x, v (x ∘ s) = v x) :
    pair v (exchange (n + 1) (s i) (s j) *ᵥ v) = pair v (exchange (n + 1) i j *ᵥ v) := by
  let E : (Fin (2 * K) → Fin (n + 1)) ≃ (Fin (2 * K) → Fin (n + 1)) := Equiv.arrowCongr s.symm (Equiv.refl _)
  have hE (x : Fin (2 * K) → Fin (n + 1)) : E x = x ∘ s := by
    funext k
    simp [E, Equiv.arrowCongr]
  simp only [pair, dotProduct, mulVec, Pi.star_apply]
  refine congrArg Complex.re ?_
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
    (Equiv.sum_comp E fun x => star (v x) * ∑ y, exchange (n + 1) i j x y * v y)
  beta_reduce
  rw [← Equiv.sum_comp E (fun y => exchange (n + 1) i j (E x) y * v y)]
  simp only [hE, hv, exchange_perm s i j hij]

lemma perms (a0 a b0 b : Fin K) :
    (∀ i, (Equiv.swap (ev a0) (ev a) * Equiv.swap (od b0) (od b)) (ev i) = ev (Equiv.swap a0 a i)) ∧
    (∀ i, (Equiv.swap (ev a0) (ev a) * Equiv.swap (od b0) (od b)) (od i) = od (Equiv.swap b0 b i)) := by
  constructor
  · intro i
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (ev_od i b0) (ev_od i b),
      ev_inj.map_swap]
  · intro i
    rw [Equiv.Perm.mul_apply, ← od_inj.map_swap,
      Equiv.swap_apply_of_ne_of_ne (ev_od a0 _).symm (ev_od a _).symm]

lemma wv_bond (m : ℕ) (a0 a b0 b : Fin K) :
    pair (wv (K := K) n m) (exchange (n + 1) (ev a) (od b) *ᵥ wv n m) =
      pair (wv n m) (exchange (n + 1) (ev a0) (od b0) *ᵥ wv n m) := by
  obtain ⟨h1, h2⟩ := perms a0 a b0 b
  set s := Equiv.swap (ev a0) (ev a) * Equiv.swap (od b0) (od b)
  have inv (x : Fin (2 * K) → Fin (n + 1)) : wv n m (x ∘ s) = wv n m x := by
    have c1 : cnt ev (x ∘ s) = cnt ev x := by
      simp only [cnt, Function.comp, h1]
      exact Equiv.sum_comp (Equiv.swap a0 a) fun i => (x (ev i)).val
    have c2 : cnt od (x ∘ s) = cnt od x := by
      simp only [cnt, Function.comp, h2]
      exact Equiv.sum_comp (Equiv.swap b0 b) fun i => (x (od i)).val
    have c3 : wt (x ∘ s) = wt x := Equiv.prod_comp s fun k => Real.sqrt (n.choose (x k).val)
    simp only [wv, two, tst, c1, c2, c3]
  have := pair_perm s (ev a0) (od b0) (ev_od a0 b0) _ inv
  rwa [h1, h2, Equiv.swap_apply_left, Equiv.swap_apply_left] at this

lemma pair_hj (v : (Fin (2 * K) → Fin (n + 1)) → ℂ) :
    pair v (hj n J *ᵥ v) = (∑ i, ∑ j, J i j * pair v (exchange (n + 1) i j *ᵥ v)) / 2 := by
  have e : (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
  simp only [hj, smul_mulVec, Matrix.sum_mulVec]
  rw [e]
  simp only [pair_smul, pair_sum]
  ring

theorem trial (hK : 0 < K) (hJ : Cpl J) (hr : ∀ i, ∑ j, J i j = 2) :
    pair (wv n 1) (hj n J *ᵥ wv n 1) =
    (-(K * n ^ 2 / 2) - n + 2 / K : ℝ) * mass (wv (K := K) n 1) := by
  set w := wv (K := K) n 1 with hw
  have sA := (fam_spin (d := n + 1) (ev_inj (K := K))).pair_cas w
  have sB := (fam_spin (d := n + 1) (od_inj (K := K))).pair_cas w
  have sT := (fam_spin (N := 2 * K) (d := n + 1) Function.injective_id).pair_cas w
  rw [hw, wv, two_cas ev_inj ev_od, pair_smul, mass_eq, ← wv, ← hw] at sA
  rw [hw, wv, two_swap, two_cas od_inj (fun i j e => ev_od j i e.symm), pair_smul, mass_eq,
    ← two_swap (coef K n 1), ← wv, ← hw] at sB
  rw [hw, cas_top (wv_up 1) (wv_z 1), pair_smul, mass_eq, ← hw] at sT
  rw [total, total, total, add_mulVec, add_mulVec, add_mulVec, mass_add, mass_add, mass_add] at sT
  have cross : ∑ i : Fin K, ∑ j : Fin K, pair w (exchange (n + 1) (ev i) (od j) *ᵥ w) =
      pair (fam ev (sz (n + 1)) *ᵥ w) (fam od (sz (n + 1)) *ᵥ w) +
      (pair (fam ev (sm (n + 1)) *ᵥ w) (fam od (sm (n + 1)) *ᵥ w) +
        pair (fam ev (sp (n + 1)) *ᵥ w) (fam od (sp (n + 1)) *ᵥ w)) / 2 := by
    have e (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
        pair (fam ev M *ᵥ w) (fam od M *ᵥ w) =
          ∑ i : Fin K, ∑ j : Fin K, pair (atSite (ev i) M *ᵥ w) (atSite (od j) M *ᵥ w) := by
      rw [fam, fam, Matrix.sum_mulVec, Matrix.sum_mulVec, pair_comm, pair_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pair_comm, pair_sum]
    rw [e, e, e]
    simp only [pair_exchange, Finset.sum_add_distrib, ← Finset.sum_div]
  let o : Fin K := ⟨0, hK⟩
  set b := pair w (exchange (n + 1) (ev o) (od o) *ᵥ w) with hb
  have bond (i j : Fin K) : pair w (exchange (n + 1) (ev i) (od j) *ᵥ w) = b :=
    wv_bond 1 o i o j
  have all (i j : Fin (2 * K)) : J i j * pair w (exchange (n + 1) i j *ᵥ w) = J i j * b := by
    rcases ev_or i with ⟨hi, a, rfl⟩ | ⟨hi, a, rfl⟩ <;> rcases ev_or j with ⟨hj, c, rfl⟩ | ⟨hj, c, rfl⟩
    · rw [hJ.odd _ _ (hi.trans hj.symm)]; simp
    · rw [bond]
    · rw [exchange_comm _ _ (ev_od c a).symm, bond]
    · rw [hJ.odd _ _ (hi.trans hj.symm)]; simp
  rw [pair_hj]
  simp only [all, ← Finset.sum_mul, hr]
  simp only [bond, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at cross ⊢
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have val : (K : ℝ) * (K * b) = (1 - K * n / 2 * (K * n / 2 + 1)) * mass w := by
    push_cast at cross sT ⊢
    linarith
  have : b = (1 - K * n / 2 * (K * n / 2 + 1)) * mass w / (K * K) := by
    field_simp
    linarith
  rw [this]
  push_cast
  field_simp
  ring

end Part8

end EvenRingLargeSpin

namespace EvenRingLargeSpin

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet Matrix ComplexConjugate

section Part9

variable {K n : ℕ} {J : Fin (2 * K) → Fin (2 * K) → ℝ}

section Commute

lemma bond_up {N : ℕ} (i j : Fin N) :
    fam (N := N) id (sp (n + 1)) * exchange (n + 1) i j =
      exchange (n + 1) i j * fam (N := N) id (sp (n + 1)) := by
  obtain ⟨_, _, uz, uu, ue, _, _, _⟩ :=
    fam_local (N := N) (d := n + 1) (g := id) Function.injective_id i
  obtain ⟨_, _, uz', uu', ue', _, _, _⟩ :=
    fam_local (N := N) (d := n + 1) (g := id) Function.injective_id j
  simp only [id] at uz uu ue uz' uu' ue'
  have half : (2 : ℂ)⁻¹ • ((2 : ℂ) • atSite i (sp (n + 1)) * atSite j (sz (n + 1)) +
      (2 : ℂ) • atSite i (sz (n + 1)) * atSite j (sp (n + 1))) =
      atSite i (sp (n + 1)) * atSite j (sz (n + 1)) +
      atSite i (sz (n + 1)) * atSite j (sp (n + 1)) := by
    simp only [smul_mul_assoc]
    module
  set U := fam (N := N) id (sp (n + 1))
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

lemma ham_up : fam (N := 2 * K) id (sp (n + 1)) * hj n J =
    hj n J * fam (N := 2 * K) id (sp (n + 1)) := by
  rw [hj, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, bond_up]

lemma tot_spin : Spin (fam (N := 2 * K) id (sz (n + 1))) (fam (N := 2 * K) id (sp (n + 1)))
    (fam (N := 2 * K) id (sm (n + 1))) := fam_spin Function.injective_id

lemma ham_down (hJ : Cpl J) : fam (N := 2 * K) id (sm (n + 1)) * hj n J =
    hj n J * fam (N := 2 * K) id (sm (n + 1)) := by
  have h := congrArg Matrix.conjTranspose (ham_up (n := n) (J := J))
  rw [conjTranspose_mul, conjTranspose_mul, ham_star hJ, tot_spin.hU] at h
  exact h.symm

lemma ham_z (hJ : Cpl J) : fam (N := 2 * K) id (sz (n + 1)) * hj n J =
    hj n J * fam (N := 2 * K) id (sz (n + 1)) := by
  have ud := (tot_spin (K := K) (n := n)).ud
  have hu := ham_up (n := n) (J := J)
  have hd := ham_down (n := n) hJ
  set H := hj n J
  set Z := fam (N := 2 * K) id (sz (n + 1))
  set U := fam (N := 2 * K) id (sp (n + 1))
  set D := fam (N := 2 * K) id (sm (n + 1))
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

lemma fill (n q m : ℕ) : ∑ i ∈ Finset.range m, min n (q - i * n) = min (m * n) q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, add_mul, one_mul]
    omega

section Ground

lemma sum_sector (q : ℕ) (f : (Fin (2 * K) → Fin (n + 1)) → ℂ)
    (hf : ∀ x, cnt (id : Fin (2 * K) → Fin (2 * K)) x ≠ q → f x = 0) :
    ∑ x, f x = ∑ x : Sector K n q, f x.1 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun x => cnt (id : Fin (2 * K) → Fin (2 * K)) x = q)
    (by simp) f, Finset.sum_filter_of_ne]
  intro x _ hx
  by_contra h
  exact hx (hf x h)

lemma supp {m q : ℕ} (hq : q + m = K * n) {y : (Fin (2 * K) → Fin (n + 1)) → ℂ}
    (hy : fam (N := 2 * K) id (sz (n + 1)) *ᵥ y = ((m : ℝ) : ℂ) • y) (x : Fin (2 * K) → Fin (n + 1))
    (hx : cnt (id : Fin (2 * K) → Fin (2 * K)) x ≠ q) : y x = 0 := by
  by_contra h
  have e := z_eig hy x h
  have e' : (m : ℝ) = Fintype.card (Fin (2 * K)) * n / 2 - cnt (id : Fin (2 * K) → Fin (2 * K)) x := by
    exact_mod_cast e
  rw [Fintype.card_fin] at e'
  have hq' : (q + m : ℝ) = K * n := by exact_mod_cast hq
  push_cast at e'
  have : (cnt (id : Fin (2 * K) → Fin (2 * K)) x : ℝ) = q := by linarith
  exact hx (by exact_mod_cast this)

theorem ground (hJ : Cpl J) (m : ℕ) (hm : m ≤ K * n) :
    ∃ (t : ℝ) (v : (Fin (2 * K) → Fin (n + 1)) → ℂ), v ≠ 0 ∧
      hj n J *ᵥ v = (t : ℂ) • v ∧
      fam (N := 2 * K) id (sz (n + 1)) *ᵥ v = ((m : ℝ) : ℂ) • v ∧
      fam (N := 2 * K) id (sp (n + 1)) *ᵥ v = 0 ∧
      (∀ y, fam (N := 2 * K) id (sz (n + 1)) *ᵥ y = ((m : ℝ) : ℂ) • y →
        t * mass y ≤ pair y (hj n J *ᵥ y)) ∧
      ∀ y, hj n J *ᵥ y = (t : ℂ) • y →
        fam (N := 2 * K) id (sz (n + 1)) *ᵥ y = ((m : ℝ) : ℂ) • y → ∃ c : ℂ, y = c • v := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, q + m = K * n := ⟨K * n - m, by omega⟩
  -- the sector is nonempty
  have hne : Nonempty (Sector K n q) := by
    refine ⟨⟨fun i => ⟨min n (q - i.val * n), by omega⟩, ?_⟩⟩
    simp only [cnt, id]
    rw [Fin.sum_univ_eq_sum_range (fun i => min n (q - i * n)) (2 * K), fill]
    have : 2 * K * n = 2 * (K * n) := by ring
    omega
  obtain ⟨t, ht, p, hp, hv, uniq⟩ := sector_ground (n := n) hJ q
  set S := (hj n J).submatrix (Subtype.val : Sector K n q → _) Subtype.val
  have res (y : (Fin (2 * K) → Fin (n + 1)) → ℂ)
      (hy : ∀ x, cnt (id : Fin (2 * K) → Fin (2 * K)) x ≠ q → y x = 0) (x : Sector K n q) :
      (hj n J *ᵥ y) x.1 = (S *ᵥ fun z => y z.1) x := by
    simp only [mulVec, dotProduct]
    rw [sum_sector q _ fun z hz => by rw [hy z hz, mul_zero]]
    rfl
  let v : (Fin (2 * K) → Fin (n + 1)) → ℂ := fun x =>
    if h : cnt (id : Fin (2 * K) → Fin (2 * K)) x = q then ((sgn x * p ⟨x, h⟩ : ℝ) : ℂ) else 0
  have vr : (fun z : Sector K n q => v z.1) = fun i => ((sgn i.1 * p i : ℝ) : ℂ) := by
    funext z
    simp [v, z.2]
  have vs : ∀ x, cnt (id : Fin (2 * K) → Fin (2 * K)) x ≠ q → v x = 0 := fun x hx => by simp [v, hx]
  have hq' : (q + m : ℝ) = K * n := by exact_mod_cast hq
  have zv (y : (Fin (2 * K) → Fin (n + 1)) → ℂ)
      (hy : ∀ x, cnt (id : Fin (2 * K) → Fin (2 * K)) x ≠ q → y x = 0) :
      fam (N := 2 * K) id (sz (n + 1)) *ᵥ y = ((m : ℝ) : ℂ) • y := by
    funext x
    rw [z_apply, Pi.smul_apply, smul_eq_mul, Fintype.card_fin]
    by_cases hx : cnt (id : Fin (2 * K) → Fin (2 * K)) x = q
    · rw [hx]
      congr 2
      push_cast
      linarith
    · rw [hy x hx, mul_zero, mul_zero]
  have hz (y : (Fin (2 * K) → Fin (n + 1)) → ℂ)
      (hy : fam (N := 2 * K) id (sz (n + 1)) *ᵥ y = ((m : ℝ) : ℂ) • y) :
      fam (N := 2 * K) id (sz (n + 1)) *ᵥ (hj n J *ᵥ y) =
        ((m : ℝ) : ℂ) • (hj n J *ᵥ y) := by
    rw [mulVec_mulVec, ham_z hJ, ← mulVec_mulVec, hy, mulVec_smul]
  have Hv : hj n J *ᵥ v = (t : ℂ) • v := by
    funext x
    by_cases hx : cnt (id : Fin (2 * K) → Fin (2 * K)) x = q
    · rw [res v vs ⟨x, hx⟩, vr, hv, ← vr]
      rfl
    · rw [supp hq (hz v (zv v vs)) x hx, Pi.smul_apply, vs x hx, smul_zero]
  have uniq' (y : (Fin (2 * K) → Fin (n + 1)) → ℂ) (h1 : hj n J *ᵥ y = (t : ℂ) • y)
      (h2 : fam (N := 2 * K) id (sz (n + 1)) *ᵥ y = ((m : ℝ) : ℂ) • y) : ∃ c : ℂ, y = c • v := by
    have ys := supp hq h2
    obtain ⟨c, hc⟩ := uniq (fun z => y z.1) (by
      funext z
      rw [← res y ys z, h1]
      rfl)
    refine ⟨c, funext fun x => ?_⟩
    by_cases hx : cnt (id : Fin (2 * K) → Fin (2 * K)) x = q
    · have := congrFun hc ⟨x, hx⟩
      rw [← vr] at this
      exact this
    · rw [ys x hx, Pi.smul_apply, vs x hx, smul_zero]
  -- overlap with the explicit state
  have ovl : star (wv n m) ⬝ᵥ v ≠ 0 := by
    simp only [dotProduct]
    rw [sum_sector q _ fun z hz => by rw [vs z hz, mul_zero]]
    have : ∀ z : Sector K n q, ∃ r : ℝ, 0 < r ∧ star (wv n m) z.1 * v z.1 = (r : ℂ) := by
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
  have T := tot_spin (K := K) (n := n)
  set Z := fam (N := 2 * K) id (sz (n + 1))
  set U := fam (N := 2 * K) id (sp (n + 1))
  set D := fam (N := 2 * K) id (sm (n + 1))
  have CH : cas Z U D * hj n J = hj n J * cas Z U D := by
    have a := ham_z (n := n) hJ
    have b := ham_up (n := n) (J := J)
    have c := ham_down (n := n) hJ
    generalize hj n J = H at a b c ⊢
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
  have e1 : mass y = mass fun z : Sector K n q => y z.1 := by
    have := sum_sector q (fun x => ((Complex.normSq (y x) : ℝ) : ℂ))
      (fun x hx => by simp [ys x hx])
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum] at this
    exact_mod_cast this
  have e2 : pair y (hj n J *ᵥ y) =
      pair (fun z : Sector K n q => y z.1) (S *ᵥ fun z => y z.1) := by
    simp only [pair, dotProduct]
    rw [sum_sector q _ fun z hz => by rw [Pi.star_apply, ys z hz, star_zero, zero_mul]]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by rw [res y ys z]; rfl
  rw [e1, e2]
  exact h1

end Ground

/-- A vector killed by the total spin. -/
structure Singlet (v : (Fin (2 * K) → Fin (n + 1)) → ℂ) : Prop where
  z : fam (N := 2 * K) id (sz (n + 1)) *ᵥ v = 0
  u : fam (N := 2 * K) id (sp (n + 1)) *ᵥ v = 0
  d : fam (N := 2 * K) id (sm (n + 1)) *ᵥ v = 0


lemma reach (W : Submodule ℂ ((Fin (2 * K) → Fin (n + 1)) → ℂ)) (hne : ∃ x ∈ W, x ≠ 0)
    (hu : ∀ x ∈ W, fam (N := 2 * K) id (sp (n + 1)) *ᵥ x ∈ W)
    (hd : ∀ x ∈ W, fam (N := 2 * K) id (sm (n + 1)) *ᵥ x ∈ W) :
    ∃ y ∈ W, y ≠ 0 ∧
      (fam (N := 2 * K) id (sz (n + 1)) *ᵥ y = (((1 : ℕ) : ℝ) : ℂ) • y ∨ Singlet y) := by
  have T := tot_spin (K := K) (n := n)
  have hz : ∀ x ∈ W, fam (N := 2 * K) id (sz (n + 1)) *ᵥ x ∈ W := by
    intro x hx
    have h := W.sub_mem (hu _ (hd x hx)) (hd _ (hu x hx))
    rw [mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, T.ud] at h
    have e : fam (N := 2 * K) id (sm (n + 1)) * fam (N := 2 * K) id (sp (n + 1)) +
        fam (N := 2 * K) id (sz (n + 1)) + fam (N := 2 * K) id (sz (n + 1)) -
        fam (N := 2 * K) id (sm (n + 1)) * fam (N := 2 * K) id (sp (n + 1)) =
        (2 : ℂ) • fam (N := 2 * K) id (sz (n + 1)) := by rw [two_smul]; abel
    rw [e, smul_mulVec] at h
    exact (W.smul_mem_iff (two_ne_zero : (2 : ℂ) ≠ 0)).mp h
  obtain ⟨w, hw, k, w0, wu, wz⟩ := T.exists_top (K * n)
    (fun v a h1 h2 => by
      obtain ⟨k, hk⟩ := z_hint (n := n) (id : Fin (2 * K) → Fin (2 * K)) v a h1 h2
      refine ⟨k, ?_⟩
      rw [hk, Fintype.card_fin]
      congr 1
      push_cast
      ring) W hne hz hu
  have nn := T.top_nonneg w0 wu wz
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (K * n - k : ℝ) = j := by
    have : k ≤ K * n := by
      have : (k : ℝ) ≤ K * n := by linarith
      exact_mod_cast this
    exact ⟨K * n - k, by rw [Nat.cast_sub this]; push_cast; ring⟩
  rw [hj] at wz
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · refine ⟨w, hw, w0, Or.inr ⟨by rw [wz, h0]; simp, wu, ?_⟩⟩
    apply eq_zero_of_mass
    rw [T.mass_d, wu, mass_zero, wz, pair_smul, h0]
    simp
  · have desc : ∀ i : ℕ, ∀ x ∈ W, x ≠ 0 →
        fam (N := 2 * K) id (sz (n + 1)) *ᵥ x = (((i + 1 : ℕ) : ℝ) : ℂ) • x →
        ∃ y ∈ W, y ≠ 0 ∧ fam (N := 2 * K) id (sz (n + 1)) *ᵥ y = (((1 : ℕ) : ℝ) : ℂ) • y := by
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
          have q := mass_nonneg (fam (N := 2 * K) id (sp (n + 1)) *ᵥ x)
          have : (0 : ℝ) < ((i + 1 + 1 : ℕ) : ℝ) * mass x := mul_pos (by positivity) p
          linarith
        · rw [T.down h3]
          congr 2
          push_cast
          ring
    obtain ⟨y, y1, y2, y3⟩ := desc (j - 1) w hw w0 (by rw [wz]; congr 3; omega)
    exact ⟨y, y1, y2, Or.inl y3⟩

end Part9

end EvenRingLargeSpin

namespace EvenRingLargeSpin

section Words

variable {R : Type} [Ring R]

/-- Commutation rules of one spin. -/
structure Sp (z u d : R) : Prop where
  zu : z * u = u * z + u
  du : d * u = u * d - z - z
  dz : d * z = z * d + d

/-- Two commuting triples. -/
structure Cm (z u d z' u' d' : R) : Prop where
  zz : z' * z = z * z'
  zu : z' * u = u * z'
  zd : z' * d = d * z'
  uz : u' * z = z * u'
  uu : u' * u = u * u'
  ud : u' * d = d * u'
  dz : d' * z = z * d'
  du : d' * u = u * d'
  dd : d' * d = d * d'

lemma ext_mul {a b c : R} (h : a * b = c) (w : R) : a * (b * w) = c * w := by
  rw [← mul_assoc, h]

/-- Twice the exchange. -/
def dbl (z u d z' u' d' : R) : R := z * z' + z * z' + (u * d' + d * u')

variable {z u d z' u' d' y v e : R}

lemma dbl_u (s : Sp z u d) (c : Cm z u d z' u' d') :
    dbl z u d z' u' d' * u - u * dbl z u d z' u' d' =
      (u * z' - z * u') + (u * z' - z * u') := by
  simp only [dbl, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, s.zu, s.du, s.dz, ext_mul s.zu,
    ext_mul s.du, ext_mul s.dz, c.zu, c.uu, c.du]
  abel

lemma dbl_z (s : Sp z u d) (c : Cm z u d z' u' d') :
    dbl z u d z' u' d' * z - z * dbl z u d z' u' d' = d * u' - u * d' := by
  simp only [dbl, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, s.zu, s.du, s.dz, ext_mul s.zu,
    ext_mul s.du, ext_mul s.dz, c.zz, c.uz, c.dz]
  abel

lemma dbl_d (s : Sp z u d) (c : Cm z u d z' u' d') :
    dbl z u d z' u' d' * d - d * dbl z u d z' u' d' =
      (z * d' - d * z') + (z * d' - d * z') := by
  simp only [dbl, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, s.zu, s.du, s.dz, ext_mul s.zu,
    ext_mul s.du, ext_mul s.dz, c.zd, c.ud, c.dd]
  abel

lemma dbl_symm (c : Cm z u d z' u' d') : dbl z' u' d' z u d = dbl z u d z' u' d' := by
  simp only [dbl, c.zz, c.ud, c.du]
  abel

lemma self_term (s : Sp z u d) :
    (z * (d * u' - u * d') + z * (d * u' - u * d')) +
      (d * ((u * z' - z * u') + (u * z' - z * u')) + u * ((z * d' - d * z') + (z * d' - d * z'))) =
      -(dbl z u d z' u' d' + dbl z u d z' u' d') := by
  simp only [dbl, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, s.zu, s.du, s.dz, ext_mul s.zu,
    ext_mul s.du, ext_mul s.dz]
  abel

lemma back_term (s : Sp z u d) (c : Cm z u d z' u' d') :
    (z * (d' * u - u' * d) + z * (d' * u - u' * d)) +
      (d * ((u' * z - z' * u) + (u' * z - z' * u)) + u * ((z' * d - d' * z) + (z' * d - d' * z))) =
      (dbl z u d z' u' d' + dbl z u d z' u' d') := by
  simp only [dbl, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, s.zu, s.du, s.dz, ext_mul s.zu,
    ext_mul s.du, ext_mul s.dz, c.zz, c.zu, c.zd, c.uz, c.uu, c.ud, c.dz, c.du, c.dd]
  abel

lemma first_same (s : Sp z u d) (s' : Sp z' u' d') (c : Cm z u d z' u' d') :
    ((u * z' - z * u') + (u * z' - z * u')) * z' - (d * u' - u * d') * u' =
      u * dbl z' u' d' z' u' d' - u' * dbl z u d z' u' d' := by
  simp only [dbl, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, s.zu, s.du, s.dz, ext_mul s.zu,
    ext_mul s.du, ext_mul s.dz, s'.zu, s'.du, s'.dz, c.zz, c.zu, c.zd, c.uz, c.uu, c.ud, c.dz,
    c.du, c.dd, ext_mul c.zz, ext_mul c.zu, ext_mul c.zd, ext_mul c.uz, ext_mul c.uu,
    ext_mul c.ud, ext_mul c.dz, ext_mul c.du, ext_mul c.dd]
  abel

lemma first_diff (c : Cm z u d z' u' d') (c1 : Cm z u d y v e) (c2 : Cm z' u' d' y v e) :
    (((u * z' - z * u') + (u * z' - z * u')) * y - (d * u' - u * d') * v) +
    (((u * y - z * v) + (u * y - z * v)) * z' - (d * v - u * e) * u') =
      (u * dbl z' u' d' y v e - v * dbl z u d z' u' d') +
      (u * dbl y v e z' u' d' - u' * dbl z u d y v e) := by
  simp only [dbl, mul_add, add_mul, mul_sub, sub_mul, mul_assoc,
    c.zz, c.zu, c.zd, c.uz, c.uu, c.ud, c.dz,
    c.du, c.dd, ext_mul c.zz, ext_mul c.zu, ext_mul c.zd, ext_mul c.uz, ext_mul c.uu,
    ext_mul c.ud, ext_mul c.dz, ext_mul c.du, ext_mul c.dd,
    c1.zz, c1.zu, c1.zd, c1.uz, c1.uu, c1.ud, c1.dz,
    c1.du, c1.dd, ext_mul c1.zz, ext_mul c1.zu, ext_mul c1.zd, ext_mul c1.uz, ext_mul c1.uu,
    ext_mul c1.ud, ext_mul c1.dz, ext_mul c1.du, ext_mul c1.dd,
    c2.zz, c2.zu, c2.zd, c2.uz, c2.uu, c2.ud, c2.dz,
    c2.du, c2.dd, ext_mul c2.zz, ext_mul c2.zu, ext_mul c2.zd, ext_mul c2.uz, ext_mul c2.uu,
    ext_mul c2.ud, ext_mul c2.dz, ext_mul c2.du, ext_mul c2.dd]
  abel

lemma second_same (s : Sp z u d) (c : Cm z u d z' u' d') :
    u * (d' * u - u' * d) - z * ((u' * z - z' * u) + (u' * z - z' * u)) =
      (u * dbl z u d z' u' d' - u' * dbl z u d z u d) + ((u * z' - z * u') + (u * z' - z * u')) := by
  simp only [dbl, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, s.zu, s.du, s.dz, ext_mul s.zu,
    ext_mul s.du, ext_mul s.dz, c.zz, c.zu, c.zd, c.uz, c.uu, c.ud, c.dz,
    c.du, c.dd, ext_mul c.zz, ext_mul c.zu, ext_mul c.zd, ext_mul c.uz, ext_mul c.uu,
    ext_mul c.ud, ext_mul c.dz, ext_mul c.du, ext_mul c.dd]
  abel

lemma second_diff (c : Cm z u d z' u' d') (c1 : Cm z u d y v e) (c2 : Cm z' u' d' y v e) :
    u * (d' * v - u' * e) - z * ((u' * y - z' * v) + (u' * y - z' * v)) =
      v * dbl z u d z' u' d' - u' * dbl z u d y v e := by
  simp only [dbl, mul_add, add_mul, mul_sub, sub_mul, mul_assoc,
    c.zz, c.zu, c.zd, c.uz, c.uu, c.ud, c.dz,
    c.du, c.dd, ext_mul c.zz, ext_mul c.zu, ext_mul c.zd, ext_mul c.uz, ext_mul c.uu,
    ext_mul c.ud, ext_mul c.dz, ext_mul c.du, ext_mul c.dd,
    c1.zz, c1.zu, c1.zd, c1.uz, c1.uu, c1.ud, c1.dz,
    c1.du, c1.dd, ext_mul c1.zz, ext_mul c1.zu, ext_mul c1.zd, ext_mul c1.uz, ext_mul c1.uu,
    ext_mul c1.ud, ext_mul c1.dz, ext_mul c1.du, ext_mul c1.dd,
    c2.zz, c2.zu, c2.zd, c2.uz, c2.uu, c2.ud, c2.dz,
    c2.du, c2.dd, ext_mul c2.zz, ext_mul c2.zu, ext_mul c2.zd, ext_mul c2.uz, ext_mul c2.uu,
    ext_mul c2.ud, ext_mul c2.dz, ext_mul c2.du, ext_mul c2.dd]
  abel

end Words

end EvenRingLargeSpin

namespace EvenRingLargeSpin

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet Matrix ComplexConjugate

section Brackets

variable {N K n : ℕ}

/-- The z matrix of site `i`. -/
noncomputable abbrev sZ (i : Fin N) : Matrix (Fin N → Fin (n + 1)) (Fin N → Fin (n + 1)) ℂ :=
  atSite i (sz (n + 1))

/-- The raising matrix of site `i`. -/
noncomputable abbrev sU (i : Fin N) : Matrix (Fin N → Fin (n + 1)) (Fin N → Fin (n + 1)) ℂ :=
  atSite i (sp (n + 1))

/-- The lowering matrix of site `i`. -/
noncomputable abbrev sD (i : Fin N) : Matrix (Fin N → Fin (n + 1)) (Fin N → Fin (n + 1)) ℂ :=
  atSite i (sm (n + 1))

lemma site_sp (i : Fin N) : Sp (sZ (n := n) i) (sU i) (sD i) := by
  have h := site_spin (d := n + 1) i
  refine ⟨h.zu, ?_, ?_⟩
  · rw [h.ud]; abel
  · rw [h.zd]; abel

lemma site_cm {i j : Fin N} (h : i ≠ j) :
    Cm (sZ (n := n) i) (sU i) (sD i) (sZ j) (sU j) (sD j) := by
  constructor <;> exact site_comm _ _ h.symm _ _

/-- Twice the exchange of two sites. -/
noncomputable abbrev G2 (i j : Fin N) : Matrix (Fin N → Fin (n + 1)) (Fin N → Fin (n + 1)) ℂ :=
  dbl (sZ i) (sU i) (sD i) (sZ j) (sU j) (sD j)

lemma exchange_dbl (i j : Fin N) : exchange (n + 1) i j = (2 : ℂ)⁻¹ • G2 (n := n) i j := by
  simp only [exchange, dbl]
  module

lemma G2_symm {i j : Fin N} (h : i ≠ j) : G2 (n := n) j i = G2 i j := dbl_symm (site_cm h)

lemma G2_far {i a b : Fin N} (ha : i ≠ a) (hb : i ≠ b) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    G2 (n := n) a b * atSite i A = atSite i A * G2 a b := by
  have ca (B) := site_comm a i ha.symm B A
  have cb (B) := site_comm b i hb.symm B A
  simp only [dbl, add_mul, mul_add, Matrix.mul_assoc, cb]
  simp only [← Matrix.mul_assoc, ca]

variable {J : Fin (2 * K) → Fin (2 * K) → ℝ}

lemma hj_dbl : hj n J = (4 : ℂ)⁻¹ • ∑ i, ∑ j, (J i j : ℂ) • G2 (n := n) i j := by
  simp only [hj, exchange_dbl, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  module

lemma ad_site (hJ : Cpl J) (i : Fin (2 * K)) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (B : Fin (2 * K) → Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ)
    (hB : ∀ j, i ≠ j → G2 i j * atSite i A - atSite i A * G2 i j = B j) :
    hj n J * atSite i A - atSite i A * hj n J = (2 : ℂ)⁻¹ • ∑ j, (J i j : ℂ) • B j := by
  have t (a b : Fin (2 * K)) : (J a b : ℂ) • (G2 (n := n) a b * atSite i A - atSite i A * G2 a b) =
      (if a = i then (J i b : ℂ) • B b else 0) + (if b = i then (J i a : ℂ) • B a else 0) := by
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha; subst hb
      rw [hJ.diag]; simp
    · subst ha
      rw [if_pos rfl, if_neg hb, hB b (fun e => hb e.symm), add_zero]
    · subst hb
      rw [if_neg ha, if_pos rfl, G2_symm (fun e => ha e.symm), hB a (fun e => ha e.symm), zero_add,
        hJ.symm]
    · rw [if_neg ha, if_neg hb, G2_far (fun e => ha e.symm) (fun e => hb e.symm)]
      simp
  have e : hj n J * atSite i A - atSite i A * hj n J = (4 : ℂ)⁻¹ • ∑ a, ∑ b,
      (J a b : ℂ) • (G2 (n := n) a b * atSite i A - atSite i A * G2 a b) := by
    rw [hj_dbl, smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [e]
  simp only [t, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have : ∑ a, ∑ b, (if a = i then (J i b : ℂ) • B b else 0) = ∑ b, (J i b : ℂ) • B b := by
    rw [Finset.sum_comm]
    simp
  rw [this]
  module

/-- Brackets on one bond, doubled. -/
noncomputable abbrev bU (i j : Fin N) : Matrix (Fin N → Fin (n + 1)) (Fin N → Fin (n + 1)) ℂ :=
  (sU i * sZ j - sZ i * sU j) + (sU i * sZ j - sZ i * sU j)

noncomputable abbrev bZ (i j : Fin N) : Matrix (Fin N → Fin (n + 1)) (Fin N → Fin (n + 1)) ℂ :=
  sD i * sU j - sU i * sD j

noncomputable abbrev bD (i j : Fin N) : Matrix (Fin N → Fin (n + 1)) (Fin N → Fin (n + 1)) ℂ :=
  (sZ i * sD j - sD i * sZ j) + (sZ i * sD j - sD i * sZ j)

lemma ad_U (hJ : Cpl J) (i : Fin (2 * K)) :
    hj n J * sU i - sU i * hj n J = (2 : ℂ)⁻¹ • ∑ j, (J i j : ℂ) • bU i j :=
  ad_site hJ i _ _ fun _ h => dbl_u (site_sp i) (site_cm h)

lemma ad_Z (hJ : Cpl J) (i : Fin (2 * K)) :
    hj n J * sZ i - sZ i * hj n J = (2 : ℂ)⁻¹ • ∑ j, (J i j : ℂ) • bZ i j :=
  ad_site hJ i _ _ fun _ h => dbl_z (site_sp i) (site_cm h)

lemma ad_D (hJ : Cpl J) (i : Fin (2 * K)) :
    hj n J * sD i - sD i * hj n J = (2 : ℂ)⁻¹ • ∑ j, (J i j : ℂ) • bD i j :=
  ad_site hJ i _ _ fun _ h => dbl_d (site_sp i) (site_cm h)

lemma sum_symm {α M : Type} [Fintype α] [AddCommGroup M] [Module ℂ M] (f g : α → α → M)
    (h : ∀ a b, f a b + f b a = g a b + g b a) : ∑ a, ∑ b, f a b = ∑ a, ∑ b, g a b := by
  have d (f : α → α → M) : (2 : ℂ) • ∑ a, ∑ b, f a b = ∑ a, ∑ b, (f a b + f b a) := by
    simp only [Finset.sum_add_distrib]
    rw [two_smul]
    congr 1
    exact Finset.sum_comm
  apply smul_right_injective M (two_ne_zero : (2 : ℂ) ≠ 0)
  change (2 : ℂ) • _ = (2 : ℂ) • _
  rw [d, d]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h a b

lemma Cpl.ne {J : Fin (2 * K) → Fin (2 * K) → ℝ} (hJ : Cpl J) {i j} (h : J i j ≠ 0) :
    i.val % 2 ≠ j.val % 2 := fun e => h (hJ.odd i j e)

theorem ad_ad (hJ : Cpl J) (i : Fin (2 * K)) :
    hj n J * (hj n J * sU i - sU i * hj n J) - (hj n J * sU i - sU i * hj n J) * hj n J =
      (2 : ℂ)⁻¹ • (∑ j, ∑ l, ((J i j * J i l : ℝ) : ℂ) • (sU i * G2 l j - sU j * G2 i l) +
        ∑ j, ∑ m, ((J i j * J j m : ℝ) : ℂ) • (sU m * G2 i j - sU j * G2 i m) +
        ∑ j, ((J i j * J i j : ℝ) : ℂ) • bU i j) := by
  classical
  have one (j) : hj n J * bU i j - bU i j * hj n J =
      ∑ l, (J i l : ℂ) • (bU i l * sZ j - bZ i l * sU j) +
        ∑ m, (J j m : ℂ) • (sU i * bZ j m - sZ i * bU j m) := by
    have a1 := ad_U (n := n) hJ i
    have a2 := ad_Z (n := n) hJ i
    have a3 := ad_U (n := n) hJ j
    have a4 := ad_Z (n := n) hJ j
    have e : hj n J * bU i j - bU i j * hj n J =
        (2 : ℂ) • ((hj n J * sU i - sU i * hj n J) * sZ j + sU i * (hj n J * sZ j - sZ j * hj n J) -
          (hj n J * sZ i - sZ i * hj n J) * sU j - sZ i * (hj n J * sU j - sU j * hj n J)) := by
      rw [two_smul]
      noncomm_ring
    have pl (c : Fin (2 * K) → ℂ) (B : Fin (2 * K) → Matrix (Fin (2 * K) → Fin (n + 1))
        (Fin (2 * K) → Fin (n + 1)) ℂ) (X) : ((2 : ℂ)⁻¹ • ∑ l, c l • B l) * X =
        (2 : ℂ)⁻¹ • ∑ l, c l • (B l * X) := by
      rw [smul_mul_assoc, Finset.sum_mul]
      simp only [smul_mul_assoc]
    have pr (c : Fin (2 * K) → ℂ) (B : Fin (2 * K) → Matrix (Fin (2 * K) → Fin (n + 1))
        (Fin (2 * K) → Fin (n + 1)) ℂ) (X) : X * ((2 : ℂ)⁻¹ • ∑ l, c l • B l) =
        (2 : ℂ)⁻¹ • ∑ l, c l • (X * B l) := by
      rw [mul_smul_comm, Finset.mul_sum]
      simp only [mul_smul_comm]
    have sb (c : Fin (2 * K) → ℂ) (B C : Fin (2 * K) → Matrix (Fin (2 * K) → Fin (n + 1))
        (Fin (2 * K) → Fin (n + 1)) ℂ) : ∑ l, c l • (B l - C l) =
        ∑ l, c l • B l - ∑ l, c l • C l := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => smul_sub _ _ _
    rw [e, a1, a2, a3, a4, pl, pl, pr, pr, sb, sb]
    module
  have start : hj n J * (hj n J * sU i - sU i * hj n J) - (hj n J * sU i - sU i * hj n J) * hj n J =
      (2 : ℂ)⁻¹ • (∑ j, ∑ l, ((J i j * J i l : ℝ) : ℂ) • (bU (n := n) i l * sZ j - bZ i l * sU j) +
        ∑ j, ∑ m, ((J i j * J j m : ℝ) : ℂ) • (sU i * bZ j m - sZ i * bU j m)) := by
    rw [ad_U hJ i, mul_smul_comm, smul_mul_assoc, ← smul_sub, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, one j, smul_add, Finset.smul_sum,
      Finset.smul_sum]
    simp only [smul_smul, Complex.ofReal_mul]
  have first : ∑ j, ∑ l, ((J i j * J i l : ℝ) : ℂ) • (bU (n := n) i l * sZ j - bZ i l * sU j) =
      ∑ j, ∑ l, ((J i j * J i l : ℝ) : ℂ) • (sU i * G2 l j - sU j * G2 i l) := by
    apply sum_symm
    intro j l
    rw [mul_comm (J i l) (J i j), ← smul_add, ← smul_add]
    by_cases h : J i j * J i l = 0
    · rw [h]; simp
    have hj := hJ.ne (left_ne_zero_of_mul h)
    have hl := hJ.ne (right_ne_zero_of_mul h)
    have ij : i ≠ j := fun e => hj (by rw [e])
    have il : i ≠ l := fun e => hl (by rw [e])
    congr 1
    by_cases e : j = l
    · subst e
      rw [first_same (site_sp i) (site_sp j) (site_cm ij)]
    · exact first_diff (site_cm il) (site_cm ij) (site_cm (Ne.symm e))
  have second : ∑ j, ∑ m, ((J i j * J j m : ℝ) : ℂ) • (sU (n := n) i * bZ j m - sZ i * bU j m) =
      ∑ j, ∑ m, ((J i j * J j m : ℝ) : ℂ) • (sU m * G2 i j - sU j * G2 i m) +
        ∑ j, ((J i j * J i j : ℝ) : ℂ) • bU i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ((J i j * J i j : ℝ) : ℂ) • bU (n := n) i j =
        ∑ m, if m = i then ((J i j * J j m : ℝ) : ℂ) • bU i j else 0 := by
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), hJ.symm j i]
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : J i j * J j m = 0
    · rw [h]; simp
    have hj := hJ.ne (left_ne_zero_of_mul h)
    have hm := hJ.ne (right_ne_zero_of_mul h)
    have ij : i ≠ j := fun e => hj (by rw [e])
    have jm : j ≠ m := fun e => hm (by rw [e])
    by_cases e : m = i
    · subst e
      rw [if_pos rfl, ← smul_add]
      congr 1
      exact second_same (site_sp m) (site_cm ij)
    · rw [if_neg e, add_zero]
      congr 1
      exact second_diff (site_cm ij) (site_cm (Ne.symm e)) (site_cm jm)
  rw [start, first, second, add_assoc]

end Brackets

end EvenRingLargeSpin

namespace EvenRingLargeSpin

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet Matrix ComplexConjugate

section Moments

variable {N K n : ℕ} {J : Fin (2 * K) → Fin (2 * K) → ℝ}

/-- Expectation of twice the exchange. -/
noncomputable def g2 (v : (Fin N → Fin (n + 1)) → ℂ) (i j : Fin N) : ℝ := pair v (G2 i j *ᵥ v)

lemma sZ_star (i : Fin N) : (sZ (n := n) i)ᴴ = sZ i := by rw [site_star, sz_star]

lemma sU_star (i : Fin N) : (sU (n := n) i)ᴴ = sD i := site_star _ _

lemma sD_star (i : Fin N) : (sD (n := n) i)ᴴ = sU i := by rw [site_star, sm_star]

/-- The contraction of site `c` with the bracket at site `d` over the bond `d j`, doubled. -/
noncomputable def tm (c d j : Fin N) : Matrix (Fin N → Fin (n + 1)) (Fin N → Fin (n + 1)) ℂ :=
  (sZ c * bZ d j + sZ c * bZ d j) + (sD c * bU d j + sU c * bD d j)

lemma tm_self (c j : Fin N) : tm (n := n) c c j = -(G2 c j + G2 c j) := self_term (site_sp c)

lemma tm_back {c d : Fin N} (h : c ≠ d) : tm (n := n) c d c = G2 c d + G2 c d :=
  back_term (site_sp c) (site_cm h)

lemma tm_star {c d j : Fin N} (h1 : c ≠ d) (h2 : c ≠ j) (h3 : d ≠ j) :
    (tm (n := n) c d j)ᴴ = -tm c d j := by
  have c0 := site_cm (n := n) h1
  have c1 := site_cm (n := n) h2
  have c2 := site_cm (n := n) h3
  simp only [tm, conjTranspose_add, conjTranspose_sub, conjTranspose_mul, sZ_star, sU_star,
    sD_star, mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_assoc,
    c0.zz, c0.zu, c0.zd, c0.uz, c0.uu, c0.ud, c0.dz, c0.du, c0.dd,
    c1.zz, c1.zu, c1.zd, c1.uz, c1.uu, c1.ud, c1.dz, c1.du, c1.dd,
    c2.zz, c2.zu, c2.zd, c2.uz, c2.uu, c2.ud, c2.dz, c2.du, c2.dd,
    ext_mul c0.zz, ext_mul c0.zu, ext_mul c0.zd, ext_mul c0.uz, ext_mul c0.uu, ext_mul c0.ud,
    ext_mul c0.dz, ext_mul c0.du, ext_mul c0.dd,
    ext_mul c1.zz, ext_mul c1.zu, ext_mul c1.zd, ext_mul c1.uz, ext_mul c1.uu, ext_mul c1.ud,
    ext_mul c1.dz, ext_mul c1.du, ext_mul c1.dd]
  abel

lemma pair_neg {ι : Type} [Fintype ι] (v w : ι → ℂ) : pair v (-w) = -pair v w := by
  simp [pair, dotProduct_neg]

lemma tm_zero {c d j : Fin N} (h1 : c ≠ d) (h2 : c ≠ j) (h3 : d ≠ j)
    (v : (Fin N → Fin (n + 1)) → ℂ) : pair v (tm c d j *ᵥ v) = 0 := by
  have h := pair_adj v v (tm c d j)
  rw [tm_star h1 h2 h3, neg_mulVec, pair_comm (-_), pair_neg] at h
  linarith

/-- The real part of the sum over the three spin components of ⟨S_c v, M S_d v⟩. -/
noncomputable def con (M : Matrix (Fin N → Fin (n + 1)) (Fin N → Fin (n + 1)) ℂ)
    (v : (Fin N → Fin (n + 1)) → ℂ) (c d : Fin N) : ℝ :=
  pair (sZ c *ᵥ v) (M *ᵥ (sZ d *ᵥ v)) +
    (pair (sU c *ᵥ v) (M *ᵥ (sU d *ᵥ v)) + pair (sD c *ᵥ v) (M *ᵥ (sD d *ᵥ v))) / 2

theorem con_ham (hJ : Cpl J) {v : (Fin (2 * K) → Fin (n + 1)) → ℂ} {e : ℝ}
    (hv : hj n J *ᵥ v = (e : ℂ) • v) (c d : Fin (2 * K)) :
    con (hj n J - (e : ℂ) • 1) v c d =
      if c = d then -(∑ j, J c j * g2 v c j) / 2 else J c d * g2 v c d / 2 := by
  have mv (X : Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ) :
      (hj n J - (e : ℂ) • 1) *ᵥ (X *ᵥ v) = (hj n J * X - X * hj n J) *ᵥ v := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_mulVec, mulVec_mulVec, ← mulVec_mulVec _ X, hv,
      mulVec_smul]
  have main : con (hj n J - (e : ℂ) • 1) v c d = (∑ j, J d j * pair v (tm c d j *ᵥ v)) / 4 := by
    have q : (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
    have r (A X : Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ) :
        pair (A *ᵥ v) (X *ᵥ v) = pair v ((Aᴴ * X) *ᵥ v) := by
      rw [← pair_star, mulVec_mulVec]
    have s (A : Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ)
        (B : Fin (2 * K) → Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ) :
        pair v ((A * (2 : ℂ)⁻¹ • ∑ j, (J d j : ℂ) • B j) *ᵥ v) =
          (∑ j, J d j * pair v ((A * B j) *ᵥ v)) / 2 := by
      rw [q, mul_smul_comm, smul_mulVec, pair_smul, Finset.mul_sum, Matrix.sum_mulVec, pair_sum]
      simp only [mul_smul_comm, smul_mulVec, pair_smul]
      ring
    simp only [con, mv]
    rw [ad_Z hJ, ad_U hJ, ad_D hJ, r, r, r, sZ_star, sU_star, sD_star, s, s, s]
    simp only [tm, add_mulVec, pair_add, mul_add, Finset.sum_add_distrib]
    ring
  rw [main]
  split_ifs with h
  · subst h
    simp only [tm_self, neg_mulVec, pair_neg, add_mulVec, pair_add, g2]
    have : ∑ j, J c j * -(pair v (G2 c j *ᵥ v) + pair v (G2 c j *ᵥ v)) =
        -2 * ∑ j, J c j * pair v (G2 c j *ᵥ v) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    ring
  · rw [Finset.sum_eq_single c]
    · rw [tm_back h, add_mulVec, pair_add, hJ.symm d c, g2]
      ring
    · intro j _ hj
      by_cases hd : d = j
      · subst hd
        rw [hJ.diag, zero_mul]
      · rw [tm_zero h (Ne.symm hj) hd, mul_zero]
    · simp

end Moments

end EvenRingLargeSpin

namespace EvenRingLargeSpin

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet Matrix ComplexConjugate

section Norms

variable {ι : Type} [Fintype ι]

/-- The Euclidean norm. -/
noncomputable def nrm (v : ι → ℂ) : ℝ := Real.sqrt (mass v)

lemma nrm_nonneg (v : ι → ℂ) : 0 ≤ nrm v := Real.sqrt_nonneg _

lemma nrm_sq (v : ι → ℂ) : nrm v ^ 2 = mass v := Real.sq_sqrt (mass_nonneg v)

lemma nrm_smul (v : ι → ℂ) (r : ℝ) : nrm ((r : ℂ) • v) = |r| * nrm v := by
  rw [nrm, mass_smul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, nrm]

lemma nrm_zero : nrm (0 : ι → ℂ) = 0 := by rw [nrm, mass_zero, Real.sqrt_zero]

lemma pair_sq (v w : ι → ℂ) : pair v w ^ 2 ≤ mass v * mass w := by
  have h (r : ℝ) : 0 ≤ mass v + 2 * (r * pair v w) + r ^ 2 * mass w := by
    have := mass_nonneg (v + (r : ℂ) • w)
    rwa [mass_add, pair_smul, mass_smul] at this
  rcases eq_or_lt_of_le (mass_nonneg w) with h0 | h0
  · have : w = 0 := eq_zero_of_mass h0.symm.le
    subst this
    simp [pair, mass_zero]
  · have := h (-pair v w / mass w)
    have e : mass v + 2 * (-pair v w / mass w * pair v w) + (-pair v w / mass w) ^ 2 * mass w =
        (mass v * mass w - pair v w ^ 2) / mass w := by
      field_simp
      ring
    rw [e] at this
    have := (div_nonneg_iff.mp this).resolve_right (fun h => absurd h.2 (not_le.mpr h0))
    linarith [this.1]

lemma pair_le (v w : ι → ℂ) : |pair v w| ≤ nrm v * nrm w := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (nrm_nonneg v) (nrm_nonneg w))
  rw [mul_pow, nrm_sq, nrm_sq]
  exact pair_sq v w

lemma nrm_add (v w : ι → ℂ) : nrm (v + w) ≤ nrm v + nrm w := by
  apply le_of_sq_le_sq _ (add_nonneg (nrm_nonneg v) (nrm_nonneg w))
  rw [nrm_sq, mass_add, add_sq, nrm_sq, nrm_sq]
  have := (abs_le.mp (pair_le v w)).2
  linarith

lemma nrm_neg (v : ι → ℂ) : nrm (-v) = nrm v := by
  have := nrm_smul v (-1)
  simpa using this

lemma nrm_sub (v w : ι → ℂ) : nrm (v - w) ≤ nrm v + nrm w := by
  rw [sub_eq_add_neg, ← nrm_neg w]
  exact nrm_add v (-w)

lemma nrm_sum {α : Type} (s : Finset α) (f : α → ι → ℂ) :
    nrm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, nrm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nrm_add _ _).trans (by linarith)

lemma nrm_le_of_mass {v w : ι → ℂ} {c : ℝ} (hc : 0 ≤ c) (h : mass v ≤ c ^ 2 * mass w) :
    nrm v ≤ c * nrm w := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (nrm_nonneg w))
  rw [mul_pow, nrm_sq, nrm_sq]
  exact h

end Norms

section Casimir

variable {N K n : ℕ}

/-- `s (s + 1)` for the one-site spin `s = n / 2`. -/
noncomputable def sg (n : ℕ) : ℝ := n / 2 * (n / 2 + 1)

lemma cas_site (i : Fin N) : cas (sZ (n := n) i) (sU i) (sD i) = (sg n : ℂ) • 1 := by
  change atSite i (sz (n + 1)) * atSite i (sz (n + 1)) + atSite i (sz (n + 1)) +
    atSite i (sm (n + 1)) * atSite i (sp (n + 1)) = _
  rw [site_prod, site_prod, sp_sq, sz, diagonal_mul_diagonal, site_diag, site_diag,
    site_diag, diagonal_add, diagonal_add, smul_one_eq_diagonal]
  congr 1
  funext x
  rw [sg]
  push_cast
  ring

/-- The square of the spin of two sites. -/
noncomputable def C2 (a b : Fin N) : Matrix (Fin N → Fin (n + 1)) (Fin N → Fin (n + 1)) ℂ :=
  cas (sZ a + sZ b) (sU a + sU b) (sD a + sD b)

lemma pair_spin {a b : Fin N} (h : a ≠ b) :
    Spin (sZ (n := n) a + sZ b) (sU a + sU b) (sD a + sD b) := by
  have hg : Function.Injective ![a, b] := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [h.symm]
  have f (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : fam ![a, b] A = atSite a A + atSite b A := by
    simp [fam, Fin.sum_univ_two]
  have := fam_spin (d := n + 1) hg
  rwa [f, f, f] at this

lemma C2_eq {a b : Fin N} (h : a ≠ b) :
    C2 (n := n) a b = ((2 * sg n : ℝ) : ℂ) • 1 + G2 a b := by
  have e : C2 (n := n) a b = cas (sZ a) (sU a) (sD a) + cas (sZ b) (sU b) (sD b) + G2 a b := by
    have c := site_cm (n := n) h
    simp only [C2, cas, dbl, mul_add, add_mul, c.zz, c.du]
    abel
  rw [e, cas_site, cas_site]
  push_cast
  module

lemma pair_C2 {a b : Fin N} (h : a ≠ b) (v : (Fin N → Fin (n + 1)) → ℂ) :
    pair v (C2 a b *ᵥ v) = 2 * sg n * mass v + g2 v a b := by
  rw [C2_eq h, add_mulVec, smul_mulVec, one_mulVec, pair_add, pair_smul, mass_eq, g2]

lemma sg_nonneg (n : ℕ) : 0 ≤ sg n := by unfold sg; positivity

lemma sg_le (hn : 1 ≤ n) : sg n ≤ 3 / 4 * n ^ 2 := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold sg
  nlinarith

lemma pair_C2_nonneg {a b : Fin N} (h : a ≠ b) (v : (Fin N → Fin (n + 1)) → ℂ) :
    0 ≤ pair v (C2 a b *ᵥ v) := by
  rw [C2, (pair_spin h).pair_cas]
  have := mass_nonneg ((sZ a + sZ b) *ᵥ v)
  have := mass_nonneg ((sU a + sU b) *ᵥ v)
  have := mass_nonneg ((sD a + sD b) *ᵥ v)
  positivity

lemma site_nrm (hn : 1 ≤ n) (i : Fin N) (v : (Fin N → Fin (n + 1)) → ℂ) :
    nrm (sZ i *ᵥ v) ≤ 5 / 4 * n * nrm v ∧ nrm (sU i *ᵥ v) ≤ 5 / 4 * n * nrm v ∧
      nrm (sD i *ᵥ v) ≤ 5 / 4 * n * nrm v := by
  have h := site_mass (n := n) i v
  have s := sg_le hn
  rw [sg] at s
  have a := mass_nonneg (sZ (n := n) i *ᵥ v)
  have b := mass_nonneg (sU (n := n) i *ᵥ v)
  have c := mass_nonneg (sD (n := n) i *ᵥ v)
  have m := mul_le_mul_of_nonneg_right s (mass_nonneg v)
  have p : 0 ≤ (n : ℝ) ^ 2 * mass v := mul_nonneg (sq_nonneg _) (mass_nonneg v)
  refine ⟨nrm_le_of_mass (by positivity) ?_, nrm_le_of_mass (by positivity) ?_,
    nrm_le_of_mass (by positivity) ?_⟩ <;> nlinarith

/-- Couplings between the sublattices with row sums two and at least 2 / K between sites with
consecutive indices. -/
structure Nice (J : Fin (2 * K) → Fin (2 * K) → ℝ) : Prop extends Cpl J where
  row : ∀ i, ∑ j, J i j = 2
  big : ∀ i j, j.val = i.val + 1 → (2 : ℝ) / K ≤ J i j

variable {J : Fin (2 * K) → Fin (2 * K) → ℝ}

lemma excess (hJ : Nice J) (v : (Fin (2 * K) → Fin (n + 1)) → ℂ) :
    pair v (hj n J *ᵥ v) + 2 * K * sg n * mass v =
      (∑ i, ∑ j, J i j * pair v (C2 i j *ᵥ v)) / 4 := by
  have q : (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
  have t (i j : Fin (2 * K)) : J i j * pair v (C2 i j *ᵥ v) =
      J i j * (2 * sg n * mass v) + 2 * (J i j * pair v (exchange (n + 1) i j *ᵥ v)) := by
    by_cases h : i = j
    · subst h
      rw [hJ.toCpl.diag]; ring
    · rw [pair_C2 h, exchange_dbl, q, smul_mulVec, pair_smul, g2]
      ring
  simp only [t, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hJ.row]
  rw [pair_hj]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

lemma tele (F : ℕ → (Fin (2 * K) → Fin (n + 1)) → ℂ) (a m : ℕ) (h : a + m < 2 * K) :
    mass (F a - F (a + m)) ≤ 2 * K * ∑ i ∈ Finset.range (2 * K - 1), mass (F i - F (i + 1)) := by
  have s : ∀ m, F a - F (a + m) = ∑ i ∈ Finset.range m, (F (a + i) - F (a + i + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, ← add_assoc]
      abel
  have h1 : nrm (F a - F (a + m)) ≤ ∑ i ∈ Finset.range m, nrm (F (a + i) - F (a + i + 1)) := by
    rw [s m]
    exact nrm_sum _ _
  have h2 : (∑ i ∈ Finset.range m, nrm (F (a + i) - F (a + i + 1))) ^ 2 ≤
      m * ∑ i ∈ Finset.range m, mass (F (a + i) - F (a + i + 1)) := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range m)
      (f := fun i => nrm (F (a + i) - F (a + i + 1)))
    simpa only [nrm_sq, Finset.card_range] using this
  have h3 : ∑ i ∈ Finset.range m, mass (F (a + i) - F (a + i + 1)) ≤
      ∑ i ∈ Finset.range (2 * K - 1), mass (F i - F (i + 1)) := by
    rw [← Finset.sum_image (f := fun i => mass (F i - F (i + 1))) (g := fun i => a + i)
      (s := Finset.range m) (fun x _ y _ e => by simpa using e)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hi ⊢
      omega
    · exact fun _ _ _ => mass_nonneg _
  have h4 : (0 : ℝ) ≤ ∑ i ∈ Finset.range m, mass (F (a + i) - F (a + i + 1)) :=
    Finset.sum_nonneg fun _ _ => mass_nonneg _
  have h5 : (m : ℝ) ≤ 2 * K := by exact_mod_cast (by omega : m ≤ 2 * K)
  rw [← nrm_sq]
  calc _ ≤ _ := pow_le_pow_left₀ (nrm_nonneg _) h1 2
    _ ≤ _ := h2
    _ ≤ _ := mul_le_mul h5 h3 h4 (by positivity)

theorem bond_le (hK : 0 < K) (hJ : Nice J) (v : (Fin (2 * K) → Fin (n + 1)) → ℂ)
    (a b : Fin (2 * K)) (hab : a.val % 2 ≠ b.val % 2) :
    pair v (C2 a b *ᵥ v) ≤ 2 * K ^ 2 * (pair v (hj n J *ᵥ v) + 2 * K * sg n * mass v) := by
  classical
  have ne : a ≠ b := fun e => hab (by rw [e])
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  -- one component
  let F (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (m : ℕ) : (Fin (2 * K) → Fin (n + 1)) → ℂ :=
    if h : m < 2 * K then (((-1 : ℝ) ^ m : ℝ) : ℂ) • (atSite (⟨m, h⟩ : Fin (2 * K)) A *ᵥ v) else 0
  have Fv (A) (i : Fin (2 * K)) : F A i.val = (((-1 : ℝ) ^ i.val : ℝ) : ℂ) • (atSite i A *ᵥ v) := by
    simp only [F, dif_pos i.isLt]
  have flip (A) (i j : Fin (2 * K)) (h : i.val % 2 ≠ j.val % 2) :
      mass (F A i.val - F A j.val) = mass ((atSite i A + atSite j A) *ᵥ v) := by
    have e : F A i.val - F A j.val =
        (((-1 : ℝ) ^ i.val : ℝ) : ℂ) • ((atSite i A + atSite j A) *ᵥ v) := by
      have s : ((-1 : ℝ) ^ j.val) = -(-1 : ℝ) ^ i.val := by
        rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi <;>
          rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj
        · omega
        · rw [(Nat.even_iff.mpr hi).neg_one_pow, (Nat.odd_iff.mpr hj).neg_one_pow]
        · rw [(Nat.odd_iff.mpr hi).neg_one_pow, (Nat.even_iff.mpr hj).neg_one_pow]; norm_num
        · omega
      rw [Fv, Fv, s, add_mulVec]
      push_cast
      module
    have one : ((-1 : ℝ) ^ i.val) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e, mass_smul, one, one_mul]
  let S (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℝ :=
    ∑ i ∈ Finset.range (2 * K - 1), mass (F A i - F A (i + 1))
  have T (A) : mass ((atSite a A + atSite b A) *ᵥ v) ≤ 2 * K * S A := by
    rw [← flip A a b hab]
    rcases le_total a.val b.val with h | h
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
      rw [hm]
      exact tele (F A) a.val m (by have := b.isLt; omega)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
      have e : mass (F A a.val - F A b.val) = mass (F A b.val - F A a.val) := by
        rw [← neg_sub, ← nrm_sq, nrm_neg, nrm_sq]
      rw [e, hm]
      exact tele (F A) b.val m (by have := a.isLt; omega)
  have total : pair v (C2 a b *ᵥ v) ≤
      2 * K * (S (sz (n + 1)) + (S (sp (n + 1)) + S (sm (n + 1))) / 2) := by
    rw [C2, (pair_spin ne).pair_cas]
    have h1 := T (sz (n + 1))
    have h2 := T (sp (n + 1))
    have h3 := T (sm (n + 1))
    linarith
  -- the chain sum is part of the energy
  have chain : S (sz (n + 1)) + (S (sp (n + 1)) + S (sm (n + 1))) / 2 =
      ∑ i ∈ Finset.range (2 * K - 1), if h : i + 1 < 2 * K then
        pair v (C2 (⟨i, by omega⟩ : Fin (2 * K)) ⟨i + 1, h⟩ *ᵥ v) else 0 := by
    simp only [S]
    rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h : i + 1 < 2 * K := by rw [Finset.mem_range] at hi; omega
    have od : (⟨i, by omega⟩ : Fin (2 * K)).val % 2 ≠ (⟨i + 1, h⟩ : Fin (2 * K)).val % 2 := by
      simp only
      omega
    have f (A) := flip A ⟨i, by omega⟩ ⟨i + 1, h⟩ od
    simp only at f
    rw [dif_pos h, C2, (pair_spin (fun e => by simp at e)).pair_cas, f, f, f]
  have low : (2 : ℝ) / K * (S (sz (n + 1)) + (S (sp (n + 1)) + S (sm (n + 1))) / 2) ≤
      (∑ i, ∑ j, J i j * pair v (C2 i j *ᵥ v)) / 2 := by
    rw [chain, Finset.mul_sum]
    let P (i j : Fin (2 * K)) : ℝ := J i j * pair v (C2 i j *ᵥ v)
    have P0 (i j) : 0 ≤ P i j := by
      by_cases h : i = j
      · subst h; simp [P, hJ.toCpl.diag]
      · exact mul_nonneg (hJ.nonneg i j) (pair_C2_nonneg h v)
    have Ps (i j) : P i j = P j i := by
      by_cases h : i = j
      · rw [h]
      · simp only [P]
        rw [hJ.symm, C2_eq h, C2_eq (Ne.symm h), G2_symm h]
    have up : ∑ i ∈ Finset.range (2 * K - 1), (2 : ℝ) / K * (if h : i + 1 < 2 * K then
        pair v (C2 (⟨i, by omega⟩ : Fin (2 * K)) ⟨i + 1, h⟩ *ᵥ v) else 0) ≤
        ∑ i : Fin (2 * K), ∑ j : Fin (2 * K), if i < j then P i j else 0 := by
      have sub : ∑ i ∈ Finset.range (2 * K - 1), (2 : ℝ) / K * (if h : i + 1 < 2 * K then
          pair v (C2 (⟨i, by omega⟩ : Fin (2 * K)) ⟨i + 1, h⟩ *ᵥ v) else 0) ≤
          ∑ i ∈ Finset.range (2 * K), (2 : ℝ) / K * (if h : i + 1 < 2 * K then
          pair v (C2 (⟨i, by omega⟩ : Fin (2 * K)) ⟨i + 1, h⟩ *ᵥ v) else 0) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_mono (by omega)
        · intro i _ _
          split_ifs with h
          · exact mul_nonneg (by positivity) (pair_C2_nonneg (fun e => by simp at e) v)
          · simp
      refine sub.trans ?_
      rw [← Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) / K * (if h : i + 1 < 2 * K then
          pair v (C2 (⟨i, by omega⟩ : Fin (2 * K)) ⟨i + 1, h⟩ *ᵥ v) else 0)) (2 * K)]
      refine Finset.sum_le_sum fun i _ => ?_
      have nn : ∀ j, 0 ≤ if i < j then P i j else 0 := fun j => by
        split_ifs
        · exact P0 i j
        · exact le_rfl
      split_ifs with h
      · refine le_trans ?_ (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ ⟨i.val + 1, h⟩))
        have lt : i < ⟨i.val + 1, h⟩ := Fin.lt_def.mpr (Nat.lt_succ_self _)
        rw [if_pos lt]
        exact mul_le_mul_of_nonneg_right (hJ.big _ _ rfl) (pair_C2_nonneg lt.ne v)
      · rw [mul_zero]
        exact Finset.sum_nonneg fun j _ => nn j
    refine up.trans ?_
    have both : ∑ i : Fin (2 * K), ∑ j : Fin (2 * K), P i j ≥
        2 * ∑ i : Fin (2 * K), ∑ j : Fin (2 * K), if i < j then P i j else 0 := by
      have sw : ∑ i : Fin (2 * K), ∑ j : Fin (2 * K), (if i < j then P i j else 0) =
          ∑ i : Fin (2 * K), ∑ j : Fin (2 * K), if j < i then P i j else 0 := by
        rw [Finset.sum_comm]
        simp only [Ps]
      have dbl2 : 2 * ∑ i : Fin (2 * K), ∑ j : Fin (2 * K), (if i < j then P i j else 0) =
          ∑ i : Fin (2 * K), ∑ j : Fin (2 * K), (if i < j then P i j else 0) +
            ∑ i : Fin (2 * K), ∑ j : Fin (2 * K), if j < i then P i j else 0 := by
        rw [← sw]
        ring
      rw [ge_iff_le, dbl2, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rcases lt_trichotomy i j with h | h | h
      · rw [if_pos h, if_neg (not_lt.mpr h.le), add_zero]
      · subst h; simpa using P0 i i
      · rw [if_neg (not_lt.mpr h.le), if_pos h, zero_add]
    change _ ≤ (∑ i, ∑ j, P i j) / 2
    linarith
  have ex := excess hJ v
  have fin : S (sz (n + 1)) + (S (sp (n + 1)) + S (sm (n + 1))) / 2 ≤
      K * (pair v (hj n J *ᵥ v) + 2 * K * sg n * mass v) := by
    rw [ex]
    have := mul_le_mul_of_nonneg_left low (show (0 : ℝ) ≤ K / 2 by positivity)
    have e : (K : ℝ) / 2 * (2 / K * (S (sz (n + 1)) + (S (sp (n + 1)) + S (sm (n + 1))) / 2)) =
        S (sz (n + 1)) + (S (sp (n + 1)) + S (sm (n + 1))) / 2 := by
      field_simp
    rw [e] at this
    linarith
  calc _ ≤ _ := total
    _ ≤ 2 * K * (K * (pair v (hj n J *ᵥ v) + 2 * K * sg n * mass v)) :=
      mul_le_mul_of_nonneg_left fin (by positivity)
    _ = _ := by ring

end Casimir

end EvenRingLargeSpin

namespace EvenRingLargeSpin

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet Matrix ComplexConjugate

section Fourth

variable {ι : Type} [Fintype ι]

lemma Spin.polar {Z U D : Matrix ι ι ℂ} (h : Spin Z U D) (M : Matrix ι ι ℂ) (hz : Z * M = M * Z)
    (hu : U * M = M * U) (hd : D * M = M * D) (v : ι → ℂ) :
    pair v (M *ᵥ (cas Z U D *ᵥ v)) = pair (Z *ᵥ v) (M *ᵥ (Z *ᵥ v)) +
      (pair (U *ᵥ v) (M *ᵥ (U *ᵥ v)) + pair (D *ᵥ v) (M *ᵥ (D *ᵥ v))) / 2 := by
  rw [← pair_star, ← pair_star, ← pair_star, h.hz, h.hU, h.hD]
  simp only [mulVec_mulVec]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, hu, hd]
  simp only [Matrix.mul_assoc]
  rw [h.ud, cas]
  simp only [mul_add, add_mulVec, pair_add]
  ring

lemma sq_le {A C : Matrix ι ι ℂ} (hA : Aᴴ = A) (hc : A * C = C * A)
    (hle : ∀ x, mass (A *ᵥ x) ≤ pair x (C *ᵥ x)) (v : ι → ℂ) :
    nrm (A *ᵥ (A *ᵥ v)) ≤ nrm (C *ᵥ v) := by
  have h1 := hle (A *ᵥ v)
  have h2 : pair (A *ᵥ v) (C *ᵥ (A *ᵥ v)) = pair (A *ᵥ (A *ᵥ v)) (C *ᵥ v) := by
    rw [mulVec_mulVec _ C, ← hc, ← mulVec_mulVec, pair_adj, hA]
  rw [h2] at h1
  have h3 := (abs_le.mp (pair_le (A *ᵥ (A *ᵥ v)) (C *ᵥ v))).2
  rw [← nrm_sq] at h1
  rcases eq_or_lt_of_le (nrm_nonneg (A *ᵥ (A *ᵥ v))) with h0 | h0
  · rw [← h0]; exact nrm_nonneg _
  · nlinarith

lemma sq_diff {p q : Matrix ι ι ℂ} (hp : pᴴ = p) (hq : qᴴ = q) (hc : p * q = q * p) {B : ℝ}
    (v : ι → ℂ) (h1 : nrm (p *ᵥ (p *ᵥ v)) ≤ B) (h2 : nrm (q *ᵥ (q *ᵥ v)) ≤ B) :
    nrm ((p - q) *ᵥ ((p - q) *ᵥ v)) ≤ 4 * B := by
  have hB : 0 ≤ B := (nrm_nonneg _).trans h1
  have cross : nrm (p *ᵥ (q *ᵥ v)) ≤ B := by
    have e : mass (p *ᵥ (q *ᵥ v)) = pair (q *ᵥ (q *ᵥ v)) (p *ᵥ (p *ᵥ v)) := by
      have e1 : p *ᵥ (p *ᵥ (q *ᵥ v)) = q *ᵥ (p *ᵥ (p *ᵥ v)) := by
        have c (x : ι → ℂ) : p *ᵥ (q *ᵥ x) = q *ᵥ (p *ᵥ x) := by
          rw [mulVec_mulVec, hc, ← mulVec_mulVec]
        rw [c, c]
      rw [← mass_eq, pair_adj _ _ p, hp, e1, pair_comm, pair_adj, hq]
    have h3 := (abs_le.mp (pair_le (q *ᵥ (q *ᵥ v)) (p *ᵥ (p *ᵥ v)))).2
    rw [← e, ← nrm_sq] at h3
    apply le_of_sq_le_sq _ hB
    calc _ ≤ _ := h3
      _ ≤ B * B := mul_le_mul h2 h1 (nrm_nonneg _) hB
      _ = _ := by ring
  have e : (p - q) *ᵥ ((p - q) *ᵥ v) =
      p *ᵥ (p *ᵥ v) - p *ᵥ (q *ᵥ v) - (p *ᵥ (q *ᵥ v) - q *ᵥ (q *ᵥ v)) := by
    have : q *ᵥ (p *ᵥ v) = p *ᵥ (q *ᵥ v) := by rw [mulVec_mulVec, ← hc, ← mulVec_mulVec]
    rw [sub_mulVec, sub_mulVec, mulVec_sub, mulVec_sub, this]
  rw [e]
  have a := nrm_sub (p *ᵥ (p *ᵥ v) - p *ᵥ (q *ᵥ v)) (p *ᵥ (q *ᵥ v) - q *ᵥ (q *ᵥ v))
  have b := nrm_sub (p *ᵥ (p *ᵥ v)) (p *ᵥ (q *ᵥ v))
  have c := nrm_sub (p *ᵥ (q *ᵥ v)) (q *ᵥ (q *ᵥ v))
  linarith

end Fourth

section Bounds

variable {N K n : ℕ} {J : Fin (2 * K) → Fin (2 * K) → ℝ}

/-- The Hermitian components. -/
noncomputable def sX (i : Fin N) : Matrix (Fin N → Fin (n + 1)) (Fin N → Fin (n + 1)) ℂ :=
  (2 : ℂ)⁻¹ • (sU i + sD i)

noncomputable def sY (i : Fin N) : Matrix (Fin N → Fin (n + 1)) (Fin N → Fin (n + 1)) ℂ :=
  (Complex.I * (2 : ℂ)⁻¹) • (sD i - sU i)

lemma sX_star (i : Fin N) : (sX (n := n) i)ᴴ = sX i := by
  rw [sX, conjTranspose_smul, conjTranspose_add, sU_star, sD_star, add_comm (sD i)]
  congr 1
  simp

lemma sY_star (i : Fin N) : (sY (n := n) i)ᴴ = sY i := by
  rw [sY, conjTranspose_smul, conjTranspose_sub, sU_star, sD_star]
  simp only [star_mul, Complex.star_def, Complex.conj_I, map_inv₀, Complex.conj_ofNat]
  module

lemma I_half : (Complex.I * (2 : ℂ)⁻¹) * (Complex.I * (2 : ℂ)⁻¹) = -((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) := by
  linear_combination (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * Complex.I_mul_I

lemma C2_squares {a b : Fin N} (h : a ≠ b) :
    (sX (n := n) a + sX b) * (sX a + sX b) + (sY a + sY b) * (sY a + sY b) +
      (sZ a + sZ b) * (sZ a + sZ b) = C2 a b := by
  have e1 : sX (n := n) a + sX b = (2 : ℂ)⁻¹ • ((sU a + sU b) + (sD a + sD b)) := by
    simp only [sX]; module
  have e2 : sY (n := n) a + sY b = (Complex.I * (2 : ℂ)⁻¹) • ((sD a + sD b) - (sU a + sU b)) := by
    simp only [sY]; module
  have s := (pair_spin (n := n) h).ud
  rw [e1, e2, C2, cas]
  generalize sU (n := n) a + sU b = U at *
  generalize sD (n := n) a + sD b = D at *
  generalize sZ (n := n) a + sZ b = Z at *
  rw [smul_mul_smul_comm, smul_mul_smul_comm, I_half]
  have x : (U + D) * (U + D) - (D - U) * (D - U) = (2 : ℂ) • (U * D + D * U) := by
    rw [two_smul]; noncomm_ring
  have y : ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((U + D) * (U + D)) +
      (-((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹)) • ((D - U) * (D - U)) = D * U + Z := by
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, x, s]
    module
  rw [y]
  abel

lemma diff_squares {a b : Fin N} (h : a ≠ b) :
    (sX (n := n) a - sX b) * (sX a - sX b) + (sY a - sY b) * (sY a - sY b) +
      (sZ a - sZ b) * (sZ a - sZ b) = ((2 * sg n : ℝ) : ℂ) • 1 - G2 a b := by
  have e := C2_squares (n := n) h
  rw [C2_eq h] at e
  have one (i : Fin N) : sX (n := n) i * sX i + sY i * sY i + sZ i * sZ i = (sg n : ℂ) • 1 := by
    have s := (site_spin (d := n + 1) i).ud
    rw [← cas_site i, cas]
    change atSite i (sp (n + 1)) * atSite i (sm (n + 1)) = _ at s
    rw [sX, sY, smul_mul_smul_comm, smul_mul_smul_comm, I_half]
    have x : (sU (n := n) i + sD i) * (sU i + sD i) - (sD i - sU i) * (sD i - sU i) =
        (2 : ℂ) • (sU i * sD i + sD i * sU i) := by
      rw [two_smul]; noncomm_ring
    have y : ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((sU (n := n) i + sD i) * (sU i + sD i)) +
        (-((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹)) • ((sD i - sU i) * (sD i - sU i)) = sD i * sU i + sZ i := by
      rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, x, s]
      module
    rw [y]
    abel
  have oa := one a
  have ob := one b
  have t : (sX (n := n) a - sX b) * (sX a - sX b) + (sY a - sY b) * (sY a - sY b) +
      (sZ a - sZ b) * (sZ a - sZ b) =
      (sX a * sX a + sY a * sY a + sZ a * sZ a) + (sX a * sX a + sY a * sY a + sZ a * sZ a) +
      ((sX b * sX b + sY b * sY b + sZ b * sZ b) + (sX b * sX b + sY b * sY b + sZ b * sZ b)) -
      ((sX a + sX b) * (sX a + sX b) + (sY a + sY b) * (sY a + sY b) +
        (sZ a + sZ b) * (sZ a + sZ b)) := by noncomm_ring
  rw [t, oa, ob, e]
  push_cast
  module

end Bounds

end EvenRingLargeSpin

namespace EvenRingLargeSpin

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet Matrix ComplexConjugate

section Bounds

variable {N K n : ℕ} {J : Fin (2 * K) → Fin (2 * K) → ℝ}

/-- Data of a normalized low eigenvector. -/
structure Low (J : Fin (2 * K) → Fin (2 * K) → ℝ) (v : (Fin (2 * K) → Fin (n + 1)) → ℂ)
    (e : ℝ) : Prop where
  nice : Nice J
  K3 : 3 ≤ K
  n1 : 1 ≤ n
  eig : hj n J *ᵥ v = (e : ℂ) • v
  unit : mass v = 1
  low : e + 2 * K * sg n ≤ K * n

variable {v : (Fin (2 * K) → Fin (n + 1)) → ℂ} {e : ℝ}

lemma Low.nrm_one (h : Low J v e) : nrm v = 1 := by rw [nrm, h.unit, Real.sqrt_one]

lemma Low.K0 (h : Low J v e) : (3 : ℝ) ≤ K := by exact_mod_cast h.K3

lemma Low.n0 (h : Low J v e) : (1 : ℝ) ≤ n := by exact_mod_cast h.n1

lemma Low.g2_ge (h : Low J v e) {a b : Fin (2 * K)} (hab : a ≠ b) : -(2 * sg n) ≤ g2 v a b := by
  have := pair_C2_nonneg hab v
  rw [pair_C2 hab, h.unit] at this
  linarith

theorem Low.fourth (h : Low J v e) {a b : Fin (2 * K)} (hab : a.val % 2 ≠ b.val % 2) :
    nrm (C2 a b *ᵥ v) ≤ 5 / 2 * K ^ 3 * n := by
  classical
  have K3 := h.K0
  have n1 := h.n0
  have ne : a ≠ b := fun e => hab (by rw [e])
  have S := pair_spin (n := n) ne
  have hC := S.cas_h
  set M := hj n J - (e : ℂ) • 1 with hM
  have bl := fun x => bond_le (n := n) (by have := h.K3; omega) h.nice x a b hab
  have w0 : 0 ≤ e + 2 * K * sg n := by
    have := bl v
    rw [h.eig, pair_smul, mass_eq, h.unit] at this
    have p := pair_C2_nonneg ne v
    by_contra hc
    push_neg at hc
    have : 2 * (K : ℝ) ^ 2 * (e * 1 + 2 * K * sg n * 1) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith
  have form (x) : pair x (C2 a b *ᵥ x) ≤
      2 * K ^ 2 * (pair x (M *ᵥ x) + (e + 2 * K * sg n) * mass x) := by
    have := bl x
    have e2 : pair x (M *ᵥ x) = pair x (hj n J *ᵥ x) - e * mass x := by
      rw [hM, sub_mulVec, smul_mulVec, one_mulVec, pair_sub, pair_smul, mass_eq]
    rw [e2]
    calc _ ≤ _ := this
      _ = _ := by ring
  have pol := S.polar (C2 a b) S.cas_z.symm S.cas_u.symm S.cas_d.symm v
  have tot : mass (C2 a b *ᵥ v) = pair v (C2 a b *ᵥ (cas (sZ a + sZ b) (sU a + sU b) (sD a + sD b)
      *ᵥ v)) := by
    rw [← mass_eq, pair_adj v]
    rw [show (C2 (n := n) a b)ᴴ = C2 a b from hC]
    rfl
  have cc : con M v a a + con M v a b + con M v b a + con M v b b =
      pair ((sZ a + sZ b) *ᵥ v) (M *ᵥ ((sZ a + sZ b) *ᵥ v)) +
      (pair ((sU a + sU b) *ᵥ v) (M *ᵥ ((sU a + sU b) *ᵥ v)) +
        pair ((sD a + sD b) *ᵥ v) (M *ᵥ ((sD a + sD b) *ᵥ v))) / 2 := by
    simp only [con, add_mulVec, mulVec_add, pair_add, add_pair]
    ring
  have ch := fun c d => con_ham h.nice.toCpl h.eig c d
  rw [← hM] at ch
  have half (c d : Fin (2 * K)) (hcd : c ≠ d) :
      -(∑ j, J c j * g2 v c j) / 2 + J c d * g2 v c d / 2 ≤ 2 * sg n := by
    have t : ∑ j, -(J c j * g2 v c j) + J c d * g2 v c d ≤ ∑ j, J c j * (2 * sg n) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d),
        ← Finset.add_sum_erase _ (fun j => J c j * (2 * sg n)) (Finset.mem_univ d)]
      have s : ∑ j ∈ Finset.univ.erase d, -(J c j * g2 v c j) ≤
          ∑ j ∈ Finset.univ.erase d, J c j * (2 * sg n) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : c = j
        · rw [← hj, h.nice.toCpl.diag]; simp
        · have := mul_le_mul_of_nonneg_left (h.g2_ge hj) (h.nice.nonneg c j)
          linarith
      have := mul_nonneg (h.nice.nonneg c d) (mul_nonneg two_pos.le (sg_nonneg n))
      linarith
    rw [← Finset.sum_mul, h.nice.row, Finset.sum_neg_distrib] at t
    linarith
  have gs : g2 v b a = g2 v a b := by simp only [g2, G2_symm ne]
  have small : con M v a a + con M v a b + con M v b a + con M v b b ≤ 4 * sg n := by
    rw [ch, ch, ch, ch, if_pos rfl, if_neg ne, if_neg ne.symm, if_pos rfl]
    have h1 := half a b ne
    have h2 := half b a ne.symm
    linarith
  have ms := S.pair_cas v
  have base := form v
  have Mv : M *ᵥ v = 0 := by
    rw [hM, sub_mulVec, h.eig, smul_mulVec, one_mulVec, sub_self]
  rw [Mv, h.unit] at base
  have base' : pair v (C2 a b *ᵥ v) ≤ 2 * K ^ 2 * (e + 2 * K * sg n) := by
    simpa [pair] using base
  have f1 := form ((sZ a + sZ b) *ᵥ v)
  have f2 := form ((sU a + sU b) *ᵥ v)
  have f3 := form ((sD a + sD b) *ᵥ v)
  have key : mass (C2 a b *ᵥ v) ≤
      2 * K ^ 2 * (4 * sg n + (e + 2 * K * sg n) * pair v (C2 a b *ᵥ v)) := by
    rw [tot, pol, show pair v (C2 a b *ᵥ v) = _ from ms]
    rw [cc] at small
    have := mul_le_mul_of_nonneg_left small (show (0 : ℝ) ≤ 2 * K ^ 2 by positivity)
    linarith
  have k2 : (e + 2 * K * sg n) * pair v (C2 a b *ᵥ v) ≤ (K * n) * (2 * K ^ 2 * (K * n)) := by
    refine mul_le_mul h.low (base'.trans ?_) (pair_C2_nonneg ne v) (by positivity)
    exact mul_le_mul_of_nonneg_left h.low (by positivity)
  have sgl := sg_le h.n1
  have fin : mass (C2 a b *ᵥ v) ≤ (5 / 2 * K ^ 3 * n) ^ 2 := by
    refine key.trans ?_
    have : 4 * sg n + (e + 2 * K * sg n) * pair v (C2 a b *ᵥ v) ≤
        3 * n ^ 2 + (K * n) * (2 * K ^ 2 * (K * n)) := by linarith
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
    have k4 : (81 : ℝ) ≤ (K : ℝ) ^ 4 := by
      calc (81 : ℝ) = 3 ^ 4 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) K3 4
    have p : (0 : ℝ) ≤ (K : ℝ) ^ 2 * (n : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left k4 p]
  rw [nrm]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, fin⟩

end Bounds

end EvenRingLargeSpin

namespace EvenRingLargeSpin

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet Matrix ComplexConjugate

section Bounds

variable {N K n : ℕ} {J : Fin (2 * K) → Fin (2 * K) → ℝ}
  {v : (Fin (2 * K) → Fin (n + 1)) → ℂ} {e : ℝ}

/-- The sublattice sign. -/
def eps (i : Fin N) : ℝ := (-1) ^ i.val

lemma eps_same {i j : Fin N} (h : i.val % 2 = j.val % 2) : eps i * eps j = 1 := by
  unfold eps
  rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
  · rw [(Nat.even_iff.mpr hi).neg_one_pow, (Nat.even_iff.mpr (h ▸ hi)).neg_one_pow]; norm_num
  · rw [(Nat.odd_iff.mpr hi).neg_one_pow, (Nat.odd_iff.mpr (h ▸ hi)).neg_one_pow]; norm_num

lemma eps_opp {i j : Fin N} (h : i.val % 2 ≠ j.val % 2) : eps i * eps j = -1 := by
  unfold eps
  rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
  · have hj : j.val % 2 = 1 := by omega
    rw [(Nat.even_iff.mpr hi).neg_one_pow, (Nat.odd_iff.mpr hj).neg_one_pow]; norm_num
  · have hj : j.val % 2 = 0 := by omega
    rw [(Nat.odd_iff.mpr hi).neg_one_pow, (Nat.even_iff.mpr hj).neg_one_pow]; norm_num

/-- The deviation of twice the exchange from its classical value. -/
noncomputable def dev (v : (Fin N → Fin (n + 1)) → ℂ) (i j : Fin N) :
    (Fin N → Fin (n + 1)) → ℂ :=
  G2 i j *ᵥ v - ((eps i * eps j * (n ^ 2 / 2) : ℝ) : ℂ) • v

theorem Low.dev_le (h : Low J v e) (a b : Fin (2 * K)) : nrm (dev v a b) ≤ 31 * K ^ 3 * n := by
  have K3 := h.K0
  have n1 := h.n0
  have k1 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have kn : (n : ℝ) ≤ K ^ 3 * n := le_mul_of_one_le_left (by positivity) k1
  have sgv : 2 * sg n = n ^ 2 / 2 + n := by unfold sg; ring
  by_cases hab : a.val % 2 = b.val % 2
  swap
  · have ne : a ≠ b := fun e => hab (by rw [e])
    have e1 : dev v a b = C2 a b *ᵥ v - ((n : ℝ) : ℂ) • v := by
      rw [dev, C2_eq ne, eps_opp hab, add_mulVec, smul_mulVec, one_mulVec, sgv]
      push_cast
      module
    have := nrm_sub (C2 a b *ᵥ v) (((n : ℝ) : ℂ) • v)
    rw [← e1, nrm_smul, h.nrm_one, abs_of_nonneg (by positivity)] at this
    have := h.fourth hab
    linarith
  by_cases heq : a = b
  · subst heq
    have e0 : G2 (n := n) a a = ((2 * sg n : ℝ) : ℂ) • 1 := by
      have s := (site_spin (d := n + 1) a).ud
      change sU a * sD a = _ at s
      have e2 : G2 (n := n) a a = cas (sZ a) (sU a) (sD a) + cas (sZ a) (sU a) (sD a) := by
        simp only [dbl, cas]
        rw [s]
        abel
      rw [e2, cas_site]
      push_cast
      module
    have e1 : dev v a a = ((n : ℝ) : ℂ) • v := by
      rw [dev, e0, eps_same rfl, smul_mulVec, one_mulVec, sgv]
      push_cast
      module
    rw [e1, nrm_smul, h.nrm_one, abs_of_nonneg (by positivity)]
    linarith
  -- a site of the other sublattice
  obtain ⟨c, hc⟩ : ∃ c : Fin (2 * K), a.val % 2 ≠ c.val % 2 := by
    have := h.K3
    refine ⟨⟨(a.val + 1) % 2, by omega⟩, ?_⟩
    simp only
    omega
  have hc' : b.val % 2 ≠ c.val % 2 := hab ▸ hc
  have ac : a ≠ c := fun e => hc (by rw [e])
  have bc : b ≠ c := fun e => hc' (by rw [e])
  have Fa := h.fourth hc
  have Fb := h.fourth hc'
  -- one Hermitian component
  have comp (S : Fin (2 * K) → Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ)
      (hs : ∀ i, (S i)ᴴ = S i) (hcm : ∀ i j, i ≠ j → S i * S j = S j * S i)
      (hC : ∀ i j, i ≠ j → (S i + S j) * C2 i j = C2 i j * (S i + S j))
      (hle : ∀ i j, i ≠ j → ∀ x, mass ((S i + S j) *ᵥ x) ≤ pair x (C2 i j *ᵥ x)) :
      nrm (((S a - S b) * (S a - S b)) *ᵥ v) ≤ 10 * K ^ 3 * n := by
    have st (i j) : (S i + S j)ᴴ = S i + S j := by rw [conjTranspose_add, hs, hs]
    have e1 : S a - S b = (S a + S c) - (S b + S c) := by abel
    rw [e1, ← mulVec_mulVec]
    have cm : (S a + S c) * (S b + S c) = (S b + S c) * (S a + S c) := by
      simp only [mul_add, add_mul]
      rw [hcm a b heq, hcm a c ac, hcm b c bc]
      abel
    have := sq_diff (st a c) (st b c) cm v
      ((sq_le (st a c) (hC a c ac) (hle a c ac) v).trans Fa)
      ((sq_le (st b c) (hC b c bc) (hle b c bc) v).trans Fb)
    linarith
  have sq (i j : Fin (2 * K)) (hij : i ≠ j) (x : (Fin (2 * K) → Fin (n + 1)) → ℂ) :
      pair x (C2 i j *ᵥ x) = mass ((sX i + sX j) *ᵥ x) + mass ((sY i + sY j) *ᵥ x) +
        mass ((sZ i + sZ j) *ᵥ x) := by
    have st (A : Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ) (hA : Aᴴ = A) :
        pair x ((A * A) *ᵥ x) = mass (A *ᵥ x) := by
      rw [← mulVec_mulVec, pair_adj, hA, mass_eq]
    rw [← C2_squares hij, add_mulVec, add_mulVec, pair_add, pair_add, st, st, st]
    · rw [conjTranspose_add, sZ_star, sZ_star]
    · rw [conjTranspose_add, sY_star, sY_star]
    · rw [conjTranspose_add, sX_star, sX_star]
  have cx := comp sX sX_star
    (fun i j hij => by
      have c := site_cm (n := n) hij
      simp only [sX, smul_mul_smul_comm, mul_add, add_mul, c.uu, c.du, c.ud, c.dd]
      module)
    (fun i j hij => by
      have s := pair_spin (n := n) hij
      have e1 : sX (n := n) i + sX j = (2 : ℂ)⁻¹ • ((sU i + sU j) + (sD i + sD j)) := by
        simp only [sX]; module
      rw [e1, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
      congr 2
      · exact s.cas_u.symm
      · exact s.cas_d.symm)
    (fun i j hij x => by
      rw [sq i j hij]
      have := mass_nonneg ((sY i + sY j) *ᵥ x)
      have := mass_nonneg ((sZ i + sZ j) *ᵥ x)
      linarith)
  have cy := comp sY sY_star
    (fun i j hij => by
      have c := site_cm (n := n) hij
      simp only [sY, smul_mul_smul_comm, mul_sub, sub_mul, c.uu, c.du, c.ud, c.dd]
      module)
    (fun i j hij => by
      have s := pair_spin (n := n) hij
      have e1 : sY (n := n) i + sY j =
          (Complex.I * (2 : ℂ)⁻¹) • ((sD i + sD j) - (sU i + sU j)) := by
        simp only [sY]; module
      rw [e1, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
      congr 2
      · exact s.cas_d.symm
      · exact s.cas_u.symm)
    (fun i j hij x => by
      rw [sq i j hij]
      have := mass_nonneg ((sX i + sX j) *ᵥ x)
      have := mass_nonneg ((sZ i + sZ j) *ᵥ x)
      linarith)
  have cz := comp sZ sZ_star (fun i j hij => ((site_cm (n := n) hij).zz).symm)
    (fun i j hij => (pair_spin (n := n) hij).cas_z.symm)
    (fun i j hij x => by
      rw [sq i j hij]
      have := mass_nonneg ((sX i + sX j) *ᵥ x)
      have := mass_nonneg ((sY i + sY j) *ᵥ x)
      linarith)
  have e1 : dev v a b = ((n : ℝ) : ℂ) • v - (((sX a - sX b) * (sX a - sX b)) *ᵥ v +
      ((sY a - sY b) * (sY a - sY b)) *ᵥ v + ((sZ a - sZ b) * (sZ a - sZ b)) *ᵥ v) := by
    rw [← add_mulVec, ← add_mulVec, diff_squares heq, dev, eps_same hab, sub_mulVec, smul_mulVec,
      one_mulVec, sgv]
    push_cast
    module
  have t1 := nrm_sub (((n : ℝ) : ℂ) • v) (((sX a - sX b) * (sX a - sX b)) *ᵥ v +
      ((sY a - sY b) * (sY a - sY b)) *ᵥ v + ((sZ a - sZ b) * (sZ a - sZ b)) *ᵥ v)
  have t2 := nrm_add (((sX a - sX b) * (sX a - sX b)) *ᵥ v +
      ((sY a - sY b) * (sY a - sY b)) *ᵥ v) (((sZ a - sZ b) * (sZ a - sZ b)) *ᵥ v)
  have t3 := nrm_add (((sX a - sX b) * (sX a - sX b)) *ᵥ v)
    (((sY a - sY b) * (sY a - sY b)) *ᵥ v)
  rw [← e1, nrm_smul, h.nrm_one, abs_of_nonneg (by positivity)] at t1
  linarith

end Bounds

end EvenRingLargeSpin

namespace EvenRingLargeSpin

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet Matrix ComplexConjugate

section Residual

variable {K n : ℕ} {J : Fin (2 * K) → Fin (2 * K) → ℝ}
  {v : (Fin (2 * K) → Fin (n + 1)) → ℂ} {e : ℝ}

/-- The second bracket with the Hamiltonian of a raising matrix. -/
noncomputable def ad2 (J : Fin (2 * K) → Fin (2 * K) → ℝ) (i : Fin (2 * K)) :
    Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ :=
  hj n J * (hj n J * sU i - sU i * hj n J) - (hj n J * sU i - sU i * hj n J) * hj n J

/-- Error of the linearized second bracket at site `i`. -/
noncomputable def res (J : Fin (2 * K) → Fin (2 * K) → ℝ) (v : (Fin (2 * K) → Fin (n + 1)) → ℂ)
    (i : Fin (2 * K)) : (Fin (2 * K) → Fin (n + 1)) → ℂ :=
  ad2 J i *ᵥ v - ((n ^ 2 / 4 : ℝ) : ℂ) • ((4 : ℂ) • (sU i *ᵥ v) -
    ∑ j, ∑ m, ((J i j * J j m : ℝ) : ℂ) • (sU m *ᵥ v))

lemma res_eq (hJ : Nice J) (i : Fin (2 * K)) : res J v i =
    (((1 / 2 : ℝ)) : ℂ) • (∑ j, ∑ l, ((J i j * J i l : ℝ) : ℂ) •
        (sU i *ᵥ dev v l j - sU j *ᵥ dev v i l) +
      ∑ j, ∑ m, ((J i j * J j m : ℝ) : ℂ) • (sU m *ᵥ dev v i j - sU j *ᵥ dev v i m) +
      ∑ j, ((J i j * J i j : ℝ) : ℂ) • (bU i j *ᵥ v)) := by
  set h : ℂ := ((n ^ 2 / 2 : ℝ) : ℂ) with hh
  have gv (a b : Fin (2 * K)) : G2 a b *ᵥ v = dev v a b + ((eps a * eps b : ℝ) : ℂ) • h • v := by
    rw [dev, hh, smul_smul, ← Complex.ofReal_mul]
    module
  have t1 (j l : Fin (2 * K)) : (((J i j * J i l : ℝ) : ℂ) • (sU i * G2 l j - sU j * G2 i l)) *ᵥ v =
      ((J i j * J i l : ℝ) : ℂ) • (sU i *ᵥ dev v l j - sU j *ᵥ dev v i l) +
        ((J i j * J i l : ℝ) : ℂ) • h • (sU i *ᵥ v + sU j *ᵥ v) := by
    by_cases h0 : J i j * J i l = 0
    · rw [h0]; simp
    have hj := hJ.toCpl.ne (left_ne_zero_of_mul h0)
    have hl := hJ.toCpl.ne (right_ne_zero_of_mul h0)
    rw [smul_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, gv, gv, eps_opp hl,
      eps_same (show l.val % 2 = j.val % 2 by omega)]
    simp only [mulVec_add, mulVec_smul]
    push_cast
    module
  have t2 (j m : Fin (2 * K)) : (((J i j * J j m : ℝ) : ℂ) • (sU m * G2 i j - sU j * G2 i m)) *ᵥ v =
      ((J i j * J j m : ℝ) : ℂ) • (sU m *ᵥ dev v i j - sU j *ᵥ dev v i m) -
        ((J i j * J j m : ℝ) : ℂ) • h • (sU m *ᵥ v + sU j *ᵥ v) := by
    by_cases h0 : J i j * J j m = 0
    · rw [h0]; simp
    have hj := hJ.toCpl.ne (left_ne_zero_of_mul h0)
    have hm := hJ.toCpl.ne (right_ne_zero_of_mul h0)
    rw [smul_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, gv, gv, eps_opp hj,
      eps_same (show i.val % 2 = m.val % 2 by omega)]
    simp only [mulVec_add, mulVec_smul]
    push_cast
    module
  have rowc (i : Fin (2 * K)) : ∑ j, (J i j : ℂ) = 2 := by
    rw [← Complex.ofReal_sum, hJ.row]; norm_num
  have s1 : ∑ j, ∑ l, ((J i j * J i l : ℝ) : ℂ) • h • (sU i *ᵥ v + sU j *ᵥ v) =
      h • ((4 : ℂ) • (sU i *ᵥ v) + (2 : ℂ) • ∑ j, (J i j : ℂ) • (sU j *ᵥ v)) := by
    have : ∀ j, ∑ l, ((J i j * J i l : ℝ) : ℂ) • h • (sU i *ᵥ v + sU j *ᵥ v) =
        (2 * h) • ((J i j : ℂ) • (sU i *ᵥ v) + (J i j : ℂ) • (sU j *ᵥ v)) := by
      intro j
      rw [← Finset.sum_smul]
      simp only [Complex.ofReal_mul, ← Finset.mul_sum, rowc]
      module
    rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.smul_sum, Finset.sum_add_distrib,
      ← Finset.sum_smul, rowc]
    module
  have s2 : ∑ j, ∑ m, ((J i j * J j m : ℝ) : ℂ) • h • (sU m *ᵥ v + sU j *ᵥ v) =
      h • ((∑ j, ∑ m, ((J i j * J j m : ℝ) : ℂ) • (sU m *ᵥ v)) +
        (2 : ℂ) • ∑ j, (J i j : ℂ) • (sU j *ᵥ v)) := by
    have : ∀ j, ∑ m, ((J i j * J j m : ℝ) : ℂ) • h • (sU m *ᵥ v + sU j *ᵥ v) =
        h • (∑ m, ((J i j * J j m : ℝ) : ℂ) • (sU m *ᵥ v)) + h • (2 : ℂ) • (J i j : ℂ) • (sU j *ᵥ v) := by
      intro j
      have a : ∀ m, ((J i j * J j m : ℝ) : ℂ) • h • (sU m *ᵥ v + sU j *ᵥ v) =
          h • ((J i j * J j m : ℝ) : ℂ) • (sU m *ᵥ v) + ((J i j * J j m : ℝ) : ℂ) • h • (sU j *ᵥ v) :=
        fun m => by module
      rw [Finset.sum_congr rfl fun m _ => a m, Finset.sum_add_distrib, ← Finset.smul_sum,
        ← Finset.sum_smul]
      simp only [Complex.ofReal_mul, ← Finset.mul_sum, rowc]
      module
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← Finset.smul_sum, ← Finset.smul_sum, smul_add]
  have q : ((n ^ 2 / 4 : ℝ) : ℂ) = (2 : ℂ)⁻¹ * h := by rw [hh]; push_cast; ring
  rw [res, ad2, ad_ad hJ.toCpl, smul_mulVec, add_mulVec, add_mulVec]
  simp only [Matrix.sum_mulVec, t1, t2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [s1, s2, q]
  simp only [smul_mulVec]
  push_cast
  module

theorem Low.res_le (h : Low J v e) (i : Fin (2 * K)) : nrm (res J v i) ≤ 311 * K ^ 3 * n ^ 2 := by
  have K3 := h.K0
  have n1 := h.n0
  have hJ := h.nice
  have D := h.dev_le
  have o := h.nrm_one
  have su (j : Fin (2 * K)) (x) : nrm (sU (n := n) j *ᵥ x) ≤ 5 / 4 * n * nrm x := (site_nrm h.n1 j x).2.1
  have sz' (j : Fin (2 * K)) (x) : nrm (sZ (n := n) j *ᵥ x) ≤ 5 / 4 * n * nrm x := (site_nrm h.n1 j x).1
  set X : ℝ := 31 * K ^ 3 * n with hX
  have two (a b : Fin (2 * K)) (x y) (hx : nrm x ≤ X) (hy : nrm y ≤ X) :
      nrm (sU (n := n) a *ᵥ x - sU b *ᵥ y) ≤ 5 / 2 * n * X := by
    have h1 := nrm_sub (sU (n := n) a *ᵥ x) (sU b *ᵥ y)
    have h2 := (su a x).trans (mul_le_mul_of_nonneg_left hx (by positivity))
    have h3 := (su b y).trans (mul_le_mul_of_nonneg_left hy (by positivity))
    linarith
  have bb (j : Fin (2 * K)) : nrm (bU (n := n) i j *ᵥ v) ≤ 25 / 4 * n ^ 2 := by
    have c (a b : Fin (2 * K)) : nrm (sU (n := n) a *ᵥ (sZ b *ᵥ v)) ≤ 25 / 16 * n ^ 2 ∧
        nrm (sZ (n := n) a *ᵥ (sU b *ᵥ v)) ≤ 25 / 16 * n ^ 2 := by
      have a1 := sz' b v
      have a2 := su b v
      rw [o, mul_one] at a1 a2
      constructor
      · refine (su a _).trans ((mul_le_mul_of_nonneg_left a1 (by positivity)).trans (le_of_eq ?_))
        ring
      · refine (sz' a _).trans ((mul_le_mul_of_nonneg_left a2 (by positivity)).trans (le_of_eq ?_))
        ring
    have c1 := (c i j).1
    have c2 := (c i j).2
    rw [add_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    have d1 := nrm_add (sU (n := n) i *ᵥ (sZ j *ᵥ v) - sZ i *ᵥ (sU j *ᵥ v))
      (sU (n := n) i *ᵥ (sZ j *ᵥ v) - sZ i *ᵥ (sU j *ᵥ v))
    have d2 := nrm_sub (sU (n := n) i *ᵥ (sZ j *ᵥ v)) (sZ i *ᵥ (sU j *ᵥ v))
    linarith
  have row2 (c : Fin (2 * K) → Fin (2 * K) → ℝ) (hc : ∀ a b, 0 ≤ c a b) (hs : ∑ a, ∑ b, c a b = 4)
      (f : Fin (2 * K) → Fin (2 * K) → (Fin (2 * K) → Fin (n + 1)) → ℂ) (B : ℝ)
      (hf : ∀ a b, nrm (f a b) ≤ B) : nrm (∑ a, ∑ b, (c a b : ℂ) • f a b) ≤ 4 * B := by
    rw [← hs, Finset.sum_mul]
    refine (nrm_sum _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [Finset.sum_mul]
    refine (nrm_sum _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [nrm_smul, abs_of_nonneg (hc a b)]
    exact mul_le_mul_of_nonneg_left (hf a b) (hc a b)
  have nn := hJ.nonneg
  have r1 := row2 (fun j l => J i j * J i l) (fun a b => mul_nonneg (nn _ _) (nn _ _))
    (by simp only [← Finset.mul_sum, hJ.row, ← Finset.sum_mul]; norm_num)
    (fun j l => sU i *ᵥ dev v l j - sU j *ᵥ dev v i l) _
    (fun j l => two i j _ _ (D l j) (D i l))
  have r2 := row2 (fun j m => J i j * J j m) (fun a b => mul_nonneg (nn _ _) (nn _ _))
    (by simp only [← Finset.mul_sum, hJ.row, ← Finset.sum_mul]; norm_num)
    (fun j m => sU m *ᵥ dev v i j - sU j *ᵥ dev v i m) _
    (fun j m => two m j _ _ (D i j) (D i m))
  have r3 : nrm (∑ j, ((J i j * J i j : ℝ) : ℂ) • (bU i j *ᵥ v)) ≤ 4 * (25 / 4 * n ^ 2) := by
    refine (nrm_sum _ _).trans ?_
    have le1 : ∀ j, J i j * J i j ≤ 2 * J i j := fun j =>
      mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun j _ => nn i j)
        (Finset.mem_univ j)).trans (hJ.row i).le) (nn i j)
    calc _ ≤ ∑ j, 2 * J i j * (25 / 4 * (n : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [nrm_smul, abs_of_nonneg (mul_nonneg (nn i j) (nn i j))]
          exact mul_le_mul (le1 j) (bb j) (nrm_nonneg _) (mul_nonneg two_pos.le (nn i j))
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hJ.row]; ring
  rw [res_eq hJ, nrm_smul]
  have a1 := nrm_add (∑ j, ∑ l, ((J i j * J i l : ℝ) : ℂ) •
        (sU i *ᵥ dev v l j - sU j *ᵥ dev v i l) +
      ∑ j, ∑ m, ((J i j * J j m : ℝ) : ℂ) • (sU m *ᵥ dev v i j - sU j *ᵥ dev v i m))
      (∑ j, ((J i j * J i j : ℝ) : ℂ) • (bU i j *ᵥ v))
  have a2 := nrm_add (∑ j, ∑ l, ((J i j * J i l : ℝ) : ℂ) •
        (sU i *ᵥ dev v l j - sU j *ᵥ dev v i l))
      (∑ j, ∑ m, ((J i j * J j m : ℝ) : ℂ) • (sU m *ᵥ dev v i j - sU j *ᵥ dev v i m))
  have k27 : (27 : ℝ) ≤ (K : ℝ) ^ 3 := by
    calc (27 : ℝ) = 3 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) K3 3
  have kn := mul_le_mul_of_nonneg_right k27 (sq_nonneg (n : ℝ))
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have e1 : 5 / 2 * n * X = 155 / 2 * (K ^ 3 * n ^ 2) := by rw [hX]; ring
  rw [e1] at r1 r2
  have r1' : nrm (∑ j, ∑ l, ((J i j * J i l : ℝ) : ℂ) •
      (sU i *ᵥ dev v l j - sU j *ᵥ dev v i l)) ≤ 4 * (155 / 2 * (K ^ 3 * n ^ 2)) := r1
  have r2' : nrm (∑ j, ∑ m, ((J i j * J j m : ℝ) : ℂ) •
      (sU m *ᵥ dev v i j - sU j *ᵥ dev v i m)) ≤ 4 * (155 / 2 * (K ^ 3 * n ^ 2)) := r2
  have a3 := a1.trans (add_le_add (a2.trans (add_le_add r1' r2')) r3)
  refine (mul_le_mul_of_nonneg_left a3 (by norm_num)).trans ?_
  have pn : (0 : ℝ) ≤ n ^ 2 := sq_nonneg _
  linarith

end Residual

section Rotation

variable {K n : ℕ} {v : (Fin (2 * K) → Fin (n + 1)) → ℂ}

/-- A real combination of one-site matrices. -/
noncomputable def cmb (f : Fin (2 * K) → ℝ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ :=
  ∑ i, (f i : ℂ) • atSite i A

lemma cmb_mulVec (f : Fin (2 * K) → ℝ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    cmb f A *ᵥ v = ∑ i, (f i : ℂ) • (atSite i A *ᵥ v) := by
  rw [cmb, Matrix.sum_mulVec]
  simp only [smul_mulVec]

lemma tot_cmb (f : Fin (2 * K) → ℝ) {A B C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (h : A * B = B * A + C) (hA : fam (N := 2 * K) id A *ᵥ v = 0) :
    fam (N := 2 * K) id A *ᵥ (cmb f B *ᵥ v) = cmb f C *ᵥ v := by
  have e : fam (N := 2 * K) id A * cmb f B = cmb f B * fam (N := 2 * K) id A + cmb f C := by
    simp only [cmb, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := fam_site (N := 2 * K) (g := id) Function.injective_id i h
    simp only [id] at this
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, this]
  rw [mulVec_mulVec, e, add_mulVec, ← mulVec_mulVec, hA, mulVec_zero, zero_add]

lemma cmb_neg (f : Fin (2 * K) → ℝ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    cmb f (-A) = -cmb f A := by
  simp only [cmb, site_neg, smul_neg, Finset.sum_neg_distrib]

lemma cmb_add (f : Fin (2 * K) → ℝ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    cmb f (A + B) = cmb f A + cmb f B := by
  simp only [cmb, site_add, smul_add, Finset.sum_add_distrib]

lemma Singlet.rot (h : Singlet v) (f : Fin (2 * K) → ℝ)
    (M : Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ)
    (hu : fam (N := 2 * K) id (sp (n + 1)) * M = M * fam (N := 2 * K) id (sp (n + 1)))
    (hd : fam (N := 2 * K) id (sm (n + 1)) * M = M * fam (N := 2 * K) id (sm (n + 1))) :
    pair (cmb f (sp (n + 1)) *ᵥ v) (M *ᵥ (cmb f (sp (n + 1)) *ᵥ v)) =
        2 * pair (cmb f (sz (n + 1)) *ᵥ v) (M *ᵥ (cmb f (sz (n + 1)) *ᵥ v)) ∧
      pair (cmb f (sm (n + 1)) *ᵥ v) (M *ᵥ (cmb f (sm (n + 1)) *ᵥ v)) =
        2 * pair (cmb f (sz (n + 1)) *ᵥ v) (M *ᵥ (cmb f (sz (n + 1)) *ᵥ v)) := by
  have T := tot_spin (K := K) (n := n)
  have e1 : fam (N := 2 * K) id (sm (n + 1)) *ᵥ (cmb f (sz (n + 1)) *ᵥ v) =
      cmb f (sm (n + 1)) *ᵥ v := tot_cmb f (by rw [one_zd]; abel) h.d
  have e2 : fam (N := 2 * K) id (sp (n + 1)) *ᵥ (cmb f (sm (n + 1)) *ᵥ v) =
      ((2 : ℝ) : ℂ) • (cmb f (sz (n + 1)) *ᵥ v) := by
    rw [tot_cmb f (one_ud (n + 1)) h.u, cmb_add, add_mulVec]
    push_cast
    module
  have e3 : fam (N := 2 * K) id (sp (n + 1)) *ᵥ (cmb f (sz (n + 1)) *ᵥ v) =
      -(cmb f (sp (n + 1)) *ᵥ v) := by
    rw [tot_cmb f (one_uz (n + 1)) h.u, cmb_neg, neg_mulVec]
  have e4 : fam (N := 2 * K) id (sm (n + 1)) *ᵥ (cmb f (sp (n + 1)) *ᵥ v) =
      -(((2 : ℝ) : ℂ) • (cmb f (sz (n + 1)) *ᵥ v)) := by
    rw [tot_cmb f (C := -(sz (n + 1) + sz (n + 1))) (by rw [one_ud]; abel) h.d, cmb_neg, cmb_add,
      neg_mulVec, add_mulVec]
    push_cast
    module
  constructor
  · have a := pair_star (cmb f (sz (n + 1)) *ᵥ v) (M *ᵥ (cmb f (sp (n + 1)) *ᵥ v))
      (fam (N := 2 * K) id (sp (n + 1)))
    rw [e3, T.hU, mulVec_mulVec, hd, ← mulVec_mulVec, e4, mulVec_neg, mulVec_smul, pair_neg,
      pair_smul, pair_comm (-_), pair_neg] at a
    have c1 := pair_comm (M *ᵥ (cmb f (sp (n + 1)) *ᵥ v)) (cmb f (sp (n + 1)) *ᵥ v)
    linarith
  · have a := pair_star (cmb f (sz (n + 1)) *ᵥ v) (M *ᵥ (cmb f (sm (n + 1)) *ᵥ v))
      (fam (N := 2 * K) id (sm (n + 1)))
    rw [e1, T.hD, mulVec_mulVec, hu, ← mulVec_mulVec, e2, mulVec_smul, pair_smul] at a
    linarith

end Rotation

end EvenRingLargeSpin

namespace EvenRingLargeSpin

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet Matrix ComplexConjugate

section Core

variable {K n : ℕ} {J : Fin (2 * K) → Fin (2 * K) → ℝ}
  {v : (Fin (2 * K) → Fin (n + 1)) → ℂ} {e : ℝ}

/-- A lower bound for the quadratic form of the couplings on normalized functions orthogonal to the
constant and the sign. -/
def Gap (J : Fin (2 * K) → Fin (2 * K) → ℝ) : Prop :=
  ∀ f : Fin (2 * K) → ℝ, ∑ i, f i = 0 → ∑ i, eps i * f i = 0 → ∑ i, f i ^ 2 = 1 →
    1 / (K : ℝ) ^ 2 ≤ ∑ a, ∑ b, J a b * (f a - f b) ^ 2

/-- A normalized real eigenvector of the couplings. -/
structure Mode (J : Fin (2 * K) → Fin (2 * K) → ℝ) (f : Fin (2 * K) → ℝ) (m : ℝ) : Prop where
  norm : ∑ i, f i ^ 2 = 1
  eig : ∀ a, ∑ b, J a b * f b = m * f a

lemma eps_sq {N : ℕ} (i : Fin N) : eps i * eps i = 1 := eps_same rfl

lemma Mode.minus {f : Fin (2 * K) → ℝ} {m : ℝ} (hJ : Nice J) (h : Mode J f m) :
    ∑ a, ∑ b, J a b * (f a - f b) ^ 2 = 4 - 2 * m := by
  have e1 : ∑ a, ∑ b, J a b * f a ^ 2 = 2 := by
    simp only [← Finset.sum_mul, hJ.row, ← Finset.mul_sum, h.norm]; norm_num
  have e2 : ∑ a, ∑ b, J a b * f b ^ 2 = 2 := by
    rw [Finset.sum_comm]
    have : ∀ b, ∑ a, J a b * f b ^ 2 = 2 * f b ^ 2 := fun b => by
      rw [← Finset.sum_mul, Finset.sum_congr rfl fun a _ => hJ.symm a b, hJ.row]
    rw [Finset.sum_congr rfl fun b _ => this b, ← Finset.mul_sum, h.norm, mul_one]
  have e3 : ∑ a, ∑ b, J a b * (f a * f b) = m := by
    have : ∀ a, ∑ b, J a b * (f a * f b) = m * f a ^ 2 := fun a => by
      rw [show m * f a ^ 2 = f a * (m * f a) by ring, ← h.eig, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl fun a _ => this a, ← Finset.mul_sum, h.norm, mul_one]
  have t : ∀ a b, J a b * (f a - f b) ^ 2 =
      J a b * f a ^ 2 + J a b * f b ^ 2 - 2 * (J a b * (f a * f b)) := fun a b => by ring
  have e4 : ∑ a, ∑ b, 2 * (J a b * (f a * f b)) = 2 * m := by
    rw [← e3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  simp only [t, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [e1, e2, e4]
  norm_num

lemma Mode.stag {f : Fin (2 * K) → ℝ} {m : ℝ} (hJ : Nice J) (h : Mode J f m) :
    Mode J (fun i => eps i * f i) (-m) where
  norm := by
    rw [← h.norm]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination f i ^ 2 * eps_sq i
  eig := by
    intro a
    have : ∀ b, J a b * (eps b * f b) = -eps a * (J a b * f b) := by
      intro b
      by_cases h0 : J a b = 0
      · rw [h0]; ring
      · have := eps_opp (hJ.toCpl.ne h0)
        linear_combination (eps b * J a b * f b) * (-1 : ℝ) * eps_sq a + (eps a * J a b * f b) * this
    rw [Finset.sum_congr rfl fun b _ => this b, ← Finset.mul_sum, h.eig]
    ring

lemma Mode.range {f : Fin (2 * K) → ℝ} {m : ℝ} (hJ : Nice J) (h : Mode J f m) :
    -2 ≤ m ∧ m ≤ 2 := by
  have nn (g : Fin (2 * K) → ℝ) : 0 ≤ ∑ a, ∑ b, J a b * (g a - g b) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (hJ.nonneg a b) (sq_nonneg _)
  have h1 := nn f
  have h2 := nn fun i => eps i * f i
  rw [h.minus hJ] at h1
  rw [(h.stag hJ).minus hJ] at h2
  constructor <;> linarith

lemma Mode.const {f : Fin (2 * K) → ℝ} (hK : 0 < K) (hJ : Nice J) (h : Mode J f 2) :
    ∃ c, ∀ i, f i = c := by
  have z : ∑ a, ∑ b, J a b * (f a - f b) ^ 2 = 0 := by rw [h.minus hJ]; norm_num
  have nn : ∀ a b, 0 ≤ J a b * (f a - f b) ^ 2 := fun a b =>
    mul_nonneg (hJ.nonneg a b) (sq_nonneg _)
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have each : ∀ a b, J a b * (f a - f b) ^ 2 = 0 := fun a b => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => nn a b).mp z a
      (Finset.mem_univ a)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => nn a b).mp h1 b (Finset.mem_univ b)
  refine ⟨f ⟨0, by omega⟩, ?_⟩
  have : ∀ m : ℕ, ∀ hm : m < 2 * K, f ⟨m, hm⟩ = f ⟨0, by omega⟩ := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro hm
      rw [← ih (by omega)]
      have b := hJ.big ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl
      have p : (0 : ℝ) < 2 / K := by positivity
      have := (mul_eq_zero.mp (each ⟨m, by omega⟩ ⟨m + 1, hm⟩)).resolve_left (by linarith)
      have := pow_eq_zero_iff (two_ne_zero) |>.mp this
      linarith
  exact fun i => this i.val i.isLt

lemma Mode.freq {f : Fin (2 * K) → ℝ} {m : ℝ} (hK : 0 < K) (hJ : Nice J) (hg : Gap J)
    (h : Mode J f m) (h1 : m ≠ -2) (h2 : m ≠ 2) :
    1 / (2 * (K : ℝ) ^ 2) ≤ 2 - m ∧ 1 / (2 * (K : ℝ) ^ 2) ≤ 2 + m := by
  have s1 {f : Fin (2 * K) → ℝ} {m : ℝ} (h : Mode J f m) (h2 : m ≠ 2) : ∑ i, f i = 0 := by
    have : m * ∑ a, f a = 2 * ∑ b, f b := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl fun a _ => (h.eig a).symm,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_mul, Finset.sum_congr rfl fun a _ => hJ.symm a b, hJ.row]
    have : (m - 2) * ∑ a, f a = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h2)
  have t := h.stag hJ
  have a := s1 h h2
  have b := s1 t (fun h => h1 (by linarith))
  have g1 := hg f a b h.norm
  have g2 := hg _ b (by
    rw [← a]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination f i * eps_sq i) t.norm
  rw [h.minus hJ] at g1
  rw [t.minus hJ] at g2
  have e : 1 / (2 * (K : ℝ) ^ 2) = 1 / (K : ℝ) ^ 2 / 2 := by ring
  rw [e]
  constructor <;> linarith

lemma mass_cmb (f : Fin (2 * K) → ℝ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (M : Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ) :
    pair (cmb f A *ᵥ v) (M *ᵥ (cmb f A *ᵥ v)) =
      ∑ a, ∑ b, f a * f b * pair (atSite a A *ᵥ v) (M *ᵥ (atSite b A *ᵥ v)) := by
  have s (w : (Fin (2 * K) → Fin (n + 1)) → ℂ) : pair (cmb f A *ᵥ v) w =
      ∑ a, f a * pair (atSite a A *ᵥ v) w := by
    rw [cmb_mulVec, pair_comm, pair_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pair_smul, pair_comm]
  rw [s]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cmb_mulVec, mulVec_sum, pair_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mulVec_smul, pair_smul]
  ring

/-- Total weight of a combination in the three spin components. -/
noncomputable def wgt (v : (Fin (2 * K) → Fin (n + 1)) → ℂ) (f : Fin (2 * K) → ℝ) : ℝ :=
  ∑ a, ∑ b, f a * f b * con 1 v a b

lemma con_sum (f : Fin (2 * K) → ℝ)
    (M : Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ) :
    ∑ a, ∑ b, f a * f b * con M v a b =
      pair (cmb f (sz (n + 1)) *ᵥ v) (M *ᵥ (cmb f (sz (n + 1)) *ᵥ v)) +
      (pair (cmb f (sp (n + 1)) *ᵥ v) (M *ᵥ (cmb f (sp (n + 1)) *ᵥ v)) +
        pair (cmb f (sm (n + 1)) *ᵥ v) (M *ᵥ (cmb f (sm (n + 1)) *ᵥ v))) / 2 := by
  rw [mass_cmb, mass_cmb, mass_cmb]
  simp only [con, mul_add, Finset.sum_add_distrib, mul_div_assoc', ← Finset.sum_div]

lemma Singlet.con_eq (h : Singlet v) (f : Fin (2 * K) → ℝ)
    (M : Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ)
    (hu : fam (N := 2 * K) id (sp (n + 1)) * M = M * fam (N := 2 * K) id (sp (n + 1)))
    (hd : fam (N := 2 * K) id (sm (n + 1)) * M = M * fam (N := 2 * K) id (sm (n + 1))) :
    ∑ a, ∑ b, f a * f b * con M v a b =
      3 / 2 * pair (cmb f (sp (n + 1)) *ᵥ v) (M *ᵥ (cmb f (sp (n + 1)) *ᵥ v)) := by
  obtain ⟨h1, h2⟩ := h.rot f M hu hd
  rw [con_sum, h1, h2]
  ring

lemma Singlet.wgt_eq (h : Singlet v) (f : Fin (2 * K) → ℝ) :
    wgt v f = 3 / 2 * mass (cmb f (sp (n + 1)) *ᵥ v) := by
  rw [wgt, h.con_eq f 1 (by simp) (by simp), one_mulVec, mass_eq]

lemma resolve {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (y r : ι → ℂ) (w : ℝ) (hw : 0 < w)
    (hr : M *ᵥ (M *ᵥ y) - ((w ^ 2 : ℝ) : ℂ) • y = r)
    (pos : -(w / 2) * mass (M *ᵥ y - (w : ℂ) • y) ≤
      pair (M *ᵥ y - (w : ℂ) • y) (M *ᵥ (M *ᵥ y - (w : ℂ) • y))) :
    nrm (M *ᵥ y - (w : ℂ) • y) ≤ 2 * nrm r / w := by
  set z := M *ᵥ y - (w : ℂ) • y with hz
  have e : M *ᵥ z = r - (w : ℂ) • z := by
    rw [← hr, hz, mulVec_sub, mulVec_smul]
    push_cast
    module
  rw [e, pair_sub, pair_smul, mass_eq] at pos
  have c := (abs_le.mp (pair_le z r)).2
  rw [← nrm_sq] at pos
  rw [le_div_iff₀ hw]
  rcases eq_or_lt_of_le (nrm_nonneg z) with h | h
  · rw [← h]
    have := nrm_nonneg r
    linarith
  · have : nrm z * (nrm z * w) ≤ nrm z * (2 * nrm r) := by nlinarith
    exact le_of_mul_le_mul_left this h

lemma abs_mix (a b : ℝ) : |a * b - a ^ 2| ≤ 3 / 2 * a ^ 2 + 1 / 2 * b ^ 2 := by
  have h1 := sq_nonneg (a + b)
  have h2 := sq_nonneg (a - b)
  have h3 := sq_nonneg a
  have e1 : (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
  have e2 : (a - b) ^ 2 = a ^ 2 - 2 * (a * b) + b ^ 2 := by ring
  rw [abs_le]
  constructor <;> linarith

theorem Low.sum_rule (h : Low J v e) {f : Fin (2 * K) → ℝ} {m : ℝ} (hf : Mode J f m) :
    |∑ a, ∑ b, f a * f b * con (hj n J - (e : ℂ) • 1) v a b - n ^ 2 / 4 * (2 - m)| ≤
      62 * (K : ℝ) ^ 3 * n := by
  have hJ := h.nice
  have K3 := h.K0
  have n1 := h.n0
  have gd (a b : Fin (2 * K)) (hab : J a b ≠ 0) : |g2 v a b + (n : ℝ) ^ 2 / 2| ≤ 31 * (K : ℝ) ^ 3 * n := by
    have e1 : g2 v a b + (n : ℝ) ^ 2 / 2 = pair v (dev v a b) := by
      rw [dev, eps_opp (hJ.toCpl.ne hab), pair_sub, pair_smul, mass_eq, h.unit, g2]
      ring
    rw [e1]
    refine (pair_le _ _).trans ?_
    rw [h.nrm_one, one_mul]
    exact h.dev_le a b
  let D (a b : Fin (2 * K)) : ℝ := J a b * (g2 v a b + n ^ 2 / 2)
  have Db (a b) : |D a b| ≤ J a b * (31 * K ^ 3 * n) := by
    by_cases h0 : J a b = 0
    · simp [D, h0]
    · simp only [D]
      rw [abs_mul, abs_of_nonneg (hJ.nonneg a b)]
      exact mul_le_mul_of_nonneg_left (gd a b h0) (hJ.nonneg a b)
  have cf (a b) : con (hj n J - (e : ℂ) • 1) v a b = (if a = b then n ^ 2 / 2 - (∑ j, D a j) / 2 else 0) +
      (D a b / 2 - J a b * (n ^ 2 / 4)) := by
    rw [con_ham hJ.toCpl h.eig]
    split_ifs with hab
    · subst hab
      have : ∑ j, D a j = ∑ j, J a j * g2 v a j + n ^ 2 := by
        simp only [D, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hJ.row]
        ring
      rw [this]
      simp only [D, hJ.toCpl.diag]
      ring
    · simp only [D]
      ring
  have q2 : ∑ a, ∑ b, f a * f b * con (hj n J - (e : ℂ) • 1) v a b = n ^ 2 / 4 * (2 - m) +
      (∑ a, ∑ b, (f a * f b - f a ^ 2) * D a b) / 2 := by
    have t1 : ∑ a, ∑ b, f a * f b * con (hj n J - (e : ℂ) • 1) v a b =
        ∑ a, (f a ^ 2 * (n ^ 2 / 2) - (∑ b, f a ^ 2 * D a b) / 2 + (∑ b, f a * f b * D a b) / 2 -
          n ^ 2 / 4 * (f a * ∑ b, J a b * f b)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [cf, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
      have a1 : ∑ b, f a * f b * (D a b / 2) = ∑ b, f a * f b * D a b / 2 :=
        Finset.sum_congr rfl fun b _ => by ring
      have a2 : ∑ b, f a * f b * (J a b * (n ^ 2 / 4)) = ∑ b, n ^ 2 / 4 * (f a * (J a b * f b)) :=
        Finset.sum_congr rfl fun b _ => by ring
      have a3 : ∑ b, f a * f a * (D a b / 2) = ∑ b, f a ^ 2 * D a b / 2 :=
        Finset.sum_congr rfl fun b _ => by ring
      simp only [← Finset.sum_div] at a1 a3 ⊢
      rw [a1, a2, a3]
      ring
    rw [t1]
    simp only [hf.eig, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_div, ← Finset.mul_sum]
    have t2 : ∑ a, f a * (m * f a) = m := by
      have : ∀ a, f a * (m * f a) = m * f a ^ 2 := fun a => by ring
      rw [Finset.sum_congr rfl fun a _ => this a, ← Finset.mul_sum, hf.norm, mul_one]
    rw [t2, hf.norm]
    ring
  have q3 : |∑ a, ∑ b, (f a * f b - f a ^ 2) * D a b| ≤ 4 * (31 * (K : ℝ) ^ 3 * n) := by
    have t (a b) : |(f a * f b - f a ^ 2) * D a b| ≤
        (3 / 2 * (J a b * f a ^ 2) + 1 / 2 * (J a b * f b ^ 2)) * (31 * K ^ 3 * n) := by
      rw [abs_mul]
      have c1 : |f a * f b - f a ^ 2| ≤ 3 / 2 * f a ^ 2 + 1 / 2 * f b ^ 2 := by
        exact abs_mix (f a) (f b)
      calc _ ≤ (3 / 2 * f a ^ 2 + 1 / 2 * f b ^ 2) * (J a b * (31 * K ^ 3 * n)) :=
            mul_le_mul c1 (Db a b) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun b _ => t a b)).trans (le_of_eq ?_)
    simp only [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have e2 : ∑ a, ∑ b, J a b * f b ^ 2 = 2 := by
      rw [Finset.sum_comm]
      have : ∀ b, ∑ a, J a b * f b ^ 2 = 2 * f b ^ 2 := fun b => by
        rw [← Finset.sum_mul, Finset.sum_congr rfl fun a _ => hJ.symm a b, hJ.row]
      rw [Finset.sum_congr rfl fun b _ => this b, ← Finset.mul_sum, hf.norm, mul_one]
    rw [e2]
    simp only [hJ.row, ← Finset.mul_sum, hf.norm]
    norm_num
  rw [q2, add_sub_cancel_left, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith

theorem Low.mode (h : Low J v e) (hs : Singlet v) (hg : Gap J)
    (pos : ∀ y, fam (N := 2 * K) id (sz (n + 1)) *ᵥ y = (((1 : ℕ) : ℝ) : ℂ) • y →
      -(n / (4 * K)) * mass y ≤ pair y ((hj n J - (e : ℂ) • 1) *ᵥ y))
    {f : Fin (2 * K) → ℝ} {m : ℝ} (hf : Mode J f m) (h1 : m ≠ -2) (h2 : m ≠ 2)
    (hp : (2 + m) * wgt v f ≤ 2 * K * n) :
    (n : ℝ) / (2 * K) ≤ Real.sqrt (n ^ 2 / 4 * (4 - m ^ 2)) ∧
    |Real.sqrt (n ^ 2 / 4 * (4 - m ^ 2)) * wgt v f - n ^ 2 / 4 * (2 - m)| ≤
      6124 * K ^ 5 * n * Real.sqrt (K ^ 3 * n) := by
  have K3 := h.K0
  have n1 := h.n0
  have hJ := h.nice
  have K0 : 0 < K := by have := h.K3; omega
  obtain ⟨gp1, gp2⟩ := hf.freq K0 hJ hg h1 h2
  obtain ⟨r1, r2⟩ := hf.range hJ
  set w := Real.sqrt (n ^ 2 / 4 * (4 - m ^ 2)) with hw
  have prod : 1 / (K : ℝ) ^ 2 ≤ 4 - m ^ 2 := by
    have e1 : 1 / (K : ℝ) ^ 2 = 2 * (1 / (2 * (K : ℝ) ^ 2)) := by field_simp
    have pk : 0 < 1 / (2 * (K : ℝ) ^ 2) := by positivity
    rw [e1]
    rcases le_total 0 m with h0 | h0 <;> nlinarith
  have w2 : w ^ 2 = n ^ 2 / 4 * (4 - m ^ 2) := Real.sq_sqrt (by
    have : 0 < 1 / (K : ℝ) ^ 2 := by positivity
    have : 0 ≤ 4 - m ^ 2 := by linarith
    positivity)
  have wl : (n : ℝ) / (2 * K) ≤ w := by
    apply Real.le_sqrt_of_sq_le
    calc ((n : ℝ) / (2 * K)) ^ 2 = n ^ 2 / 4 * (1 / (K : ℝ) ^ 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left prod (by positivity)
  have w0 : 0 < w := lt_of_lt_of_le (by positivity) wl
  refine ⟨wl, ?_⟩
  set M := hj n J - (e : ℂ) • 1 with hM
  have cu : fam (N := 2 * K) id (sp (n + 1)) * M = M * fam (N := 2 * K) id (sp (n + 1)) := by
    rw [hM, mul_sub, sub_mul, ham_up]; simp
  have cd : fam (N := 2 * K) id (sm (n + 1)) * M = M * fam (N := 2 * K) id (sm (n + 1)) := by
    rw [hM, mul_sub, sub_mul, ham_down hJ.toCpl]; simp
  have cz : fam (N := 2 * K) id (sz (n + 1)) * M = M * fam (N := 2 * K) id (sz (n + 1)) := by
    rw [hM, mul_sub, sub_mul, ham_z hJ.toCpl]; simp
  set y := cmb f (sp (n + 1)) *ᵥ v with hy
  have yz : fam (N := 2 * K) id (sz (n + 1)) *ᵥ y = (((1 : ℕ) : ℝ) : ℂ) • y := by
    rw [hy, tot_cmb f (one_zu (n + 1)) hs.z]; simp
  -- the equation of motion
  have mv (X : Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ) :
      M *ᵥ (X *ᵥ v) = (hj n J * X - X * hj n J) *ᵥ v := by
    rw [hM, sub_mulVec, smul_mulVec, one_mulVec, sub_mulVec, mulVec_mulVec, ← mulVec_mulVec _ X,
      h.eig, mulVec_smul]
  set r := ∑ i, (f i : ℂ) • res J v i with hr
  have two : ∑ i, (f i : ℂ) • ∑ j, ∑ k, ((J i j * J j k : ℝ) : ℂ) • (sU (n := n) k *ᵥ v) =
      ((m ^ 2 : ℝ) : ℂ) • y := by
    have a (k) : ∑ i, ∑ j, f i * (J i j * J j k) = m ^ 2 * f k := by
      rw [Finset.sum_comm]
      have : ∀ j, ∑ i, f i * (J i j * J j k) = m * (J k j * f j) := fun j => by
        rw [show m * (J k j * f j) = J k j * (m * f j) by ring, ← hf.eig, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hJ.symm i j, hJ.symm j k]
        ring
      rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.mul_sum, hf.eig]
      ring
    have b : ∑ i, (f i : ℂ) • ∑ j, ∑ k, ((J i j * J j k : ℝ) : ℂ) • (sU (n := n) k *ᵥ v) =
        ∑ k, ((∑ i, ∑ j, f i * (J i j * J j k) : ℝ) : ℂ) • (sU (n := n) k *ᵥ v) := by
      simp only [Finset.smul_sum, smul_smul, ← Complex.ofReal_mul]
      have : ∀ i, ∑ j, ∑ k, ((f i * (J i j * J j k) : ℝ) : ℂ) • (sU (n := n) k *ᵥ v) =
          ∑ k, ∑ j, ((f i * (J i j * J j k) : ℝ) : ℂ) • (sU (n := n) k *ᵥ v) :=
        fun i => Finset.sum_comm
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_smul]
    rw [b, hy, cmb_mulVec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [a, smul_smul, ← Complex.ofReal_mul]
  have eq : M *ᵥ (M *ᵥ y) - ((w ^ 2 : ℝ) : ℂ) • y = r := by
    have e1 : M *ᵥ (M *ᵥ y) = ∑ i, (f i : ℂ) • (ad2 J i *ᵥ v) := by
      rw [hy, cmb_mulVec]
      simp only [mulVec_sum, mulVec_smul, mv]
      rfl
    have e2 : r = ∑ i, (f i : ℂ) • (ad2 J i *ᵥ v) - ((n ^ 2 / 4 : ℝ) : ℂ) • ((4 : ℂ) • y -
        ((m ^ 2 : ℝ) : ℂ) • y) := by
      rw [← two, hr, hy, cmb_mulVec, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [res]
      module
    rw [e1, e2, w2]
    push_cast
    module
  have rb : nrm r ≤ 622 * K ^ 4 * n ^ 2 := by
    have f1 (i) : |f i| ≤ 1 := by
      apply abs_le_of_sq_le_sq _ (by norm_num)
      rw [one_pow, ← hf.norm]
      exact Finset.single_le_sum (f := fun i => f i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    calc _ ≤ ∑ i, nrm ((f i : ℂ) • res J v i) := nrm_sum _ _
      _ ≤ ∑ _i : Fin (2 * K), 311 * (K : ℝ) ^ 3 * n ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [nrm_smul]
        calc _ ≤ 1 * (311 * (K : ℝ) ^ 3 * n ^ 2) :=
              mul_le_mul (f1 i) (h.res_le i) (nrm_nonneg _) (by norm_num)
          _ = _ := one_mul _
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  have half : (n : ℝ) / (4 * K) ≤ w / 2 := by
    have : (n : ℝ) / (4 * K) = n / (2 * K) / 2 := by field_simp; ring
    linarith
  have zb := resolve M y r w w0 eq (by
    refine le_trans ?_ (pos _ ?_)
    · have := mul_le_mul_of_nonneg_right half (mass_nonneg (M *ᵥ y - (w : ℂ) • y))
      linarith
    · rw [mulVec_sub, mulVec_smul, mulVec_mulVec, cz, ← mulVec_mulVec, yz, mulVec_smul]
      module)
  set z := M *ᵥ y - (w : ℂ) • y with hz
  have zb' : nrm z ≤ 2488 * K ^ 5 * n := by
    refine zb.trans ?_
    rw [div_le_iff₀ w0]
    have : 2488 * (K : ℝ) ^ 5 * n * (n / (2 * K)) = 1244 * K ^ 4 * n ^ 2 := by field_simp; ring
    have := mul_le_mul_of_nonneg_left wl (show (0 : ℝ) ≤ 2488 * K ^ 5 * n by positivity)
    linarith
  -- size of the mode
  set S := Real.sqrt (K ^ 3 * n) with hS
  have S2 : S ^ 2 = K ^ 3 * n := Real.sq_sqrt (by positivity)
  have S0 : 0 ≤ S := Real.sqrt_nonneg _
  have k27 : (27 : ℝ) ≤ (K : ℝ) ^ 3 := by
    calc (27 : ℝ) = 3 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) K3 3
  have S5 : 5 ≤ S := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have we := hs.wgt_eq f
  rw [← hy] at we
  have wn : 0 ≤ wgt v f := by rw [we]; have := mass_nonneg y; positivity
  have wb : wgt v f ≤ 4 * S ^ 2 := by
    have := (mul_le_mul_of_nonneg_right gp2 wn).trans hp
    rw [S2]
    have e1 : wgt v f = 2 * K ^ 2 * (1 / (2 * (K : ℝ) ^ 2) * wgt v f) := by field_simp
    rw [e1]
    calc _ ≤ 2 * (K : ℝ) ^ 2 * (2 * K * n) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have yb : nrm y ≤ 164 / 100 * S := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [nrm_sq, mul_pow]
    have := sq_nonneg S
    linarith
  -- the sum rule
  have q1 := hs.con_eq f M cu cd
  rw [← hy] at q1
  have My : M *ᵥ y = z + (w : ℂ) • y := by rw [hz]; module
  rw [My, pair_add, pair_smul, mass_eq] at q1
  have pz : |pair y z| ≤ 164 / 100 * S * (2488 * K ^ 5 * n) :=
    (pair_le y z).trans (mul_le_mul yb zb' (nrm_nonneg _) (by positivity))
  have small : 62 * (K : ℝ) ^ 3 * n ≤ 3 * (K ^ 5 * n * S) := by
    have k2 : (9 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have : (45 : ℝ) ≤ K ^ 2 * S := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ K ^ 3 * n by positivity)
    have e1 : (K : ℝ) ^ 3 * n * (K ^ 2 * S) = K ^ 5 * n * S := by ring
    rw [e1] at this
    have : (0 : ℝ) ≤ K ^ 3 * n := by positivity
    linarith
  have q3 := h.sum_rule hf
  rw [← hM, q1] at q3
  have fin : w * wgt v f - n ^ 2 / 4 * (2 - m) =
      (3 / 2 * (pair y z + w * mass y) - n ^ 2 / 4 * (2 - m)) - 3 / 2 * pair y z := by
    rw [we]
    ring
  rw [fin]
  obtain ⟨u1, u2⟩ := abs_le.mp q3
  obtain ⟨u3, u4⟩ := abs_le.mp pz
  have e3 : 164 / 100 * S * (2488 * (K : ℝ) ^ 5 * n) = 408032 / 100 * (K ^ 5 * n * S) := by ring
  rw [e3] at u3 u4
  have e4 : 6124 * (K : ℝ) ^ 5 * n * S = 6124 * (K ^ 5 * n * S) := by ring
  have pp : 0 ≤ (K : ℝ) ^ 5 * n * S := by positivity
  rw [e4, abs_le]
  constructor <;> linarith

end Core

end EvenRingLargeSpin

namespace EvenRingLargeSpin

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet Matrix ComplexConjugate

section Total

variable {K n : ℕ} {J : Fin (2 * K) → Fin (2 * K) → ℝ}

lemma real_modes {N : ℕ} (J : Fin N → Fin N → ℝ) (hs : ∀ a b, J a b = J b a) :
    ∃ (V : Fin N → Fin N → ℝ) (m : Fin N → ℝ),
      (∀ a b, ∑ k, V k a * V k b = if a = b then 1 else 0) ∧ (∀ k, ∑ a, V k a ^ 2 = 1) ∧
      (∀ a b, ∑ k, m k * (V k a * V k b) = J a b) ∧ ∀ k a, ∑ b, J a b * V k b = m k * V k a := by
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of J
  have hA : A.IsHermitian := by
    ext a b
    simp [A, hs a b]
  let U : Matrix (Fin N) (Fin N) ℝ := hA.eigenvectorUnitary
  have u1 : U * Uᴴ = 1 := hA.eigenvectorUnitary.property.2
  have u2 : Uᴴ * U = 1 := hA.eigenvectorUnitary.property.1
  have sp : A = U * diagonal hA.eigenvalues * Uᴴ := hA.spectral_theorem
  have ev : A * U = U * diagonal hA.eigenvalues := by
    calc A * U = U * diagonal hA.eigenvalues * (Uᴴ * U) := by
          conv_lhs => rw [sp]
          rw [Matrix.mul_assoc _ Uᴴ U]
      _ = _ := by rw [u2, Matrix.mul_one]
  refine ⟨fun k a => U a k, hA.eigenvalues, ?_, ?_, ?_, ?_⟩
  · intro a b
    have := congrFun (congrFun u1 a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  · intro k
    have := congrFun (congrFun u2 k) k
    simpa [Matrix.mul_apply, Matrix.one_apply, sq] using this
  · intro a b
    have := congrFun (congrFun sp a) b
    rw [Matrix.mul_apply] at this
    simp only [mul_diagonal, conjTranspose_apply, star_trivial] at this
    change J a b = _ at this
    rw [this]
    exact Finset.sum_congr rfl fun k _ => by ring
  · intro k a
    have := congrFun (congrFun ev a) k
    rw [Matrix.mul_apply, mul_diagonal] at this
    rw [mul_comm]
    exact this

theorem core (hJ : Nice J) (hg : Gap J) (K3 : 3 ≤ K) (n1 : 1 ≤ n) :
    ∃ ws : ℝ, ∀ (v : (Fin (2 * K) → Fin (n + 1)) → ℂ) (e : ℝ), Low J v e → Singlet v →
      (∀ y, fam (N := 2 * K) id (sz (n + 1)) *ᵥ y = (((1 : ℕ) : ℝ) : ℂ) • y →
        -(n / (4 * K)) * mass y ≤ pair y ((hj n J - (e : ℂ) • 1) *ᵥ y)) →
      |e + 2 * K * sg n - ws| ≤ 49000 * K ^ 7 * Real.sqrt (K ^ 3 * n) := by
  classical
  obtain ⟨V, m, o1, o2, o3, o4⟩ := real_modes J hJ.symm
  have md (k) : Mode J (V k) (m k) := ⟨o2 k, o4 k⟩
  let w (k) : ℝ := Real.sqrt (n ^ 2 / 4 * (4 - m k ^ 2))
  let c (k) : ℝ := if m k = -2 ∨ m k = 2 then 0 else (2 + m k) * ((n ^ 2 / 4 * (2 - m k)) / w k)
  refine ⟨(∑ k, c k) / 2, fun v e h hs pos => ?_⟩
  have K0 := h.K0
  have n0 := h.n0
  have swap (f : Fin (2 * K) → ℝ) : ∑ k, f k * wgt v (V k) =
      ∑ a, ∑ b, (∑ k, f k * (V k a * V k b)) * con 1 v a b := by
    simp only [wgt, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have s1 : ∑ k, wgt v (V k) = 2 * K * sg n := by
    have := swap fun _ => 1
    simp only [one_mul, o1, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    rw [this]
    have d (a) : con 1 v a a = sg n := by
      have := site_mass (n := n) a v
      simp only [con, one_mulVec, mass_eq]
      rw [this, h.unit, mul_one, sg]
    simp only [d, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have s2 : ∑ k, m k * wgt v (V k) = 2 * e := by
    rw [swap m]
    simp only [o3]
    have d (a b) : con 1 v a b = pair v (exchange (n + 1) a b *ᵥ v) := by
      rw [pair_exchange]
      simp only [con, one_mulVec]
      ring
    simp only [d]
    have := pair_hj (J := J) v
    rw [h.eig, pair_smul, mass_eq, h.unit] at this
    linarith
  have total : ∑ k, (2 + m k) * wgt v (V k) = 2 * (e + 2 * K * sg n) := by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, s1, s2]
    ring
  have wn (k) : 0 ≤ wgt v (V k) := by
    rw [hs.wgt_eq]
    have := mass_nonneg (cmb (V k) (sp (n + 1)) *ᵥ v)
    positivity
  have tn (k) : 0 ≤ (2 + m k) * wgt v (V k) :=
    mul_nonneg (by have := ((md k).range hJ).1; linarith) (wn k)
  have each (k) : (2 + m k) * wgt v (V k) ≤ 2 * K * n := by
    have a := Finset.single_le_sum (fun k _ => tn k) (Finset.mem_univ k)
    rw [total] at a
    have := h.low
    linarith
  set S := Real.sqrt (K ^ 3 * n) with hS
  have S0 : 0 ≤ S := Real.sqrt_nonneg _
  have close (k) : |(2 + m k) * wgt v (V k) - c k| ≤ 48992 * K ^ 6 * S := by
    by_cases hk : m k = -2 ∨ m k = 2
    · simp only [c, if_pos hk, sub_zero]
      have z : (2 + m k) * wgt v (V k) = 0 := by
        rcases hk with hk | hk
        · rw [hk]; ring
        · have mk := md k
          rw [hk] at mk
          obtain ⟨q, hq⟩ := mk.const (by omega) hJ
          have : cmb (V k) (sp (n + 1)) *ᵥ v = 0 := by
            have e1 : cmb (V k) (sp (n + 1)) = (q : ℂ) • fam (N := 2 * K) id (sp (n + 1)) := by
              simp only [cmb, hq, fam, id, Finset.smul_sum]
            rw [e1, smul_mulVec, hs.u, smul_zero]
          rw [hs.wgt_eq, this, mass_zero]
          ring
      rw [z, abs_zero]
      positivity
    · simp only [c, if_neg hk]
      push_neg at hk
      obtain ⟨f1, f2⟩ := h.mode hs hg pos (md k) hk.1 hk.2 (each k)
      change (n : ℝ) / (2 * K) ≤ w k at f1
      change |w k * wgt v (V k) - _| ≤ _ at f2
      have w0 : 0 < w k := lt_of_lt_of_le (by positivity) f1
      have r := (md k).range hJ
      have e1 : (2 + m k) * wgt v (V k) - (2 + m k) * ((n ^ 2 / 4 * (2 - m k)) / w k) =
          (2 + m k) * ((w k * wgt v (V k) - n ^ 2 / 4 * (2 - m k)) / w k) := by
        field_simp
      rw [e1, abs_mul, abs_div, abs_of_pos w0, abs_of_nonneg (by linarith [r.1] : 0 ≤ 2 + m k)]
      have e2 : |w k * wgt v (V k) - n ^ 2 / 4 * (2 - m k)| / w k ≤ 12248 * K ^ 6 * S := by
        rw [div_le_iff₀ w0]
        refine f2.trans ?_
        have a := mul_le_mul_of_nonneg_left f1 (show (0 : ℝ) ≤ 12248 * K ^ 6 * S by positivity)
        have b : 12248 * (K : ℝ) ^ 6 * S * (n / (2 * K)) = 6124 * K ^ 5 * n * S := by
          field_simp
          ring
        rw [b] at a
        exact a
      calc _ ≤ 4 * (12248 * K ^ 6 * S) :=
            mul_le_mul (by linarith [r.2]) e2 (div_nonneg (abs_nonneg _) w0.le) (by norm_num)
        _ = _ := by ring
  have sum : |∑ k, (2 + m k) * wgt v (V k) - ∑ k, c k| ≤ 2 * K * (48992 * K ^ 6 * S) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => close k).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [total] at sum
  have e1 : 2 * (K : ℝ) * (48992 * K ^ 6 * S) = 2 * (48992 * K ^ 7 * S) := by ring
  rw [e1] at sum
  have p : 0 ≤ (K : ℝ) ^ 7 * S := by positivity
  rw [abs_le] at sum ⊢
  constructor <;> linarith [sum.1, sum.2]

end Total

end EvenRingLargeSpin

namespace EvenRingLargeSpin

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet Matrix ComplexConjugate

section Part10

variable {K n : ℕ} {J : Fin (2 * K) → Fin (2 * K) → ℝ}

/-- The alternating product state with the sublattice `ev` at index zero. -/
def neel (K n : ℕ) : Fin (2 * K) → Fin (n + 1) := fun k => if k.val % 2 = 0 then 0 else Fin.last n

/-- Multiplication by a function of the index sum of the sublattice `ev`. -/
noncomputable def cut {K n : ℕ} (f : ℕ → ℂ) : Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ :=
  diagonal fun x => f (cnt ev x)

lemma cut_up (f : ℕ → ℂ) :
    fam (ev (K := K)) (sp (n + 1)) * cut f = cut (fun k => f (k + 1)) * fam (ev (K := K)) (sp (n + 1)) := by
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
    fam (od (K := K)) A * cut f = cut f * fam (od (K := K)) A := by
  rw [fam, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext x y
  rw [cut, mul_diagonal, diagonal_mul]
  by_cases h : atSite (od i) A x y = 0
  · rw [h]; ring
  obtain ⟨h1, _⟩ := site_support _ _ _ _ h
  rw [cnt_far ev (od i) (fun j => ev_od j i) x y h1]
  ring

lemma cut_cas (f : ℕ → ℂ) (hf : ∀ k, star (f k) = f k) :
    cas (fam (ev (K := K)) (sz (n + 1))) (fam (ev (K := K)) (sp (n + 1))) (fam (ev (K := K)) (sm (n + 1))) * cut f =
      cut f * cas (fam (ev (K := K)) (sz (n + 1))) (fam (ev (K := K)) (sp (n + 1))) (fam (ev (K := K)) (sm (n + 1))) := by
  have hc (f : ℕ → ℂ) (hf : ∀ k, star (f k) = f k) : (cut (K := K) (n := n) f)ᴴ = cut f := by
    rw [cut, diagonal_conjTranspose]
    congr 1
    funext x
    exact hf _
  have hz : fam (ev (K := K)) (sz (n + 1)) * cut f = cut f * fam (ev (K := K)) (sz (n + 1)) := by
    rw [z_diag, cut, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext x
    ring
  have hu := cut_up (K := K) (n := n) f
  have hd := congrArg Matrix.conjTranspose hu
  rw [conjTranspose_mul, conjTranspose_mul, hc _ hf, hc _ (fun k => hf (k + 1)),
    (fam_spin (ev_inj (K := K))).hU] at hd
  obtain ⟨G, hG⟩ : ∃ G, G = cut (K := K) (n := n) fun k => f (k + 1) := ⟨_, rfl⟩
  rw [← hG] at hu hd
  clear hG
  generalize fam (ev (K := K)) (sz (n + 1)) = Z at *
  generalize fam (ev (K := K)) (sp (n + 1)) = U at *
  generalize fam (ev (K := K)) (sm (n + 1)) = D at *
  generalize cut (K := K) (n := n) f = E at *
  have h1 : Z * Z * E = E * (Z * Z) := by
    rw [Matrix.mul_assoc, hz, ← Matrix.mul_assoc, hz, Matrix.mul_assoc]
  have h2 : D * U * E = E * (D * U) := by
    rw [Matrix.mul_assoc, hu, ← Matrix.mul_assoc, ← hd, Matrix.mul_assoc]
  rw [cas, add_mul, add_mul, mul_add, mul_add, h1, hz, h2]
lemma Singlet.flip {v : (Fin (2 * K) → Fin (n + 1)) → ℂ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (h : fam (N := 2 * K) id A *ᵥ v = 0) : fam (od (K := K)) A *ᵥ v = -(fam (ev (K := K)) A *ᵥ v) := by
  rw [total, add_mulVec] at h
  exact (neg_eq_of_add_eq_zero_right h).symm

lemma neel_top : cas (fam (ev (K := K)) (sz (n + 1))) (fam (ev (K := K)) (sp (n + 1))) (fam (ev (K := K)) (sm (n + 1))) *ᵥ
    Pi.single (neel K n) 1 =
      ((K * n / 2 * (K * n / 2 + 1) : ℝ) : ℂ) • Pi.single (neel K n) (1 : ℂ) := by
  have h0 (i : Fin K) : neel K n (ev i) = 0 := by simp [neel, ev]
  apply cas_top
  · rw [fam, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun i _ => ?_
    funext x
    rw [mulVec_single_one]
    change atSite (ev i) (sp (n + 1)) x (neel K n) = 0
    by_contra h
    have := sp_support _ _ (site_support _ _ _ _ h).2
    rw [h0] at this
    simp at this
  · rw [z_diag]
    funext x
    rw [mulVec_diagonal]
    by_cases hx : x = neel K n
    · subst hx
      simp [cnt, h0]
    · simp [Pi.single_eq_of_ne hx]

lemma Singlet.zero {w : (Fin (2 * K) → Fin (n + 1)) → ℂ} (h : Singlet w)
    (hc : cas (fam (ev (K := K)) (sz (n + 1))) (fam (ev (K := K)) (sp (n + 1))) (fam (ev (K := K)) (sm (n + 1))) *ᵥ w =
      ((K * n / 2 * (K * n / 2 + 1) : ℝ) : ℂ) • w) (h0 : w (neel K n) = 0) : w = 0 := by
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
  have yu : fam (ev (K := K)) (sp (n + 1)) *ᵥ y = 0 := by
    have e : fam (ev (K := K)) (sp (n + 1)) *ᵥ w = -(fam (od (K := K)) (sp (n + 1)) *ᵥ w) := by
      rw [Singlet.flip h.u, neg_neg]
    rw [show y = cut f *ᵥ w from rfl, mulVec_mulVec, cut_up, ← mulVec_mulVec, e, mulVec_neg,
      mulVec_mulVec, ← cut_far, ← mulVec_mulVec, low, mulVec_zero, neg_zero]
  have yz : fam (ev (K := K)) (sz (n + 1)) *ᵥ y = ((K * n / 2 - k : ℝ) : ℂ) • y := by
    funext z
    rw [z_diag, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    simp only [y, cut, mulVec_diagonal, f]
    split_ifs with e
    · rw [e]
    · simp
  have yc := cas_top (D := fam (ev (K := K)) (sm (n + 1))) yu yz
  rw [show y = cut f *ᵥ w from rfl, mulVec_mulVec, cut_cas f hf, ← mulVec_mulVec, hc,
    mulVec_smul] at yc
  have e := congrFun yc x
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at e
  have e1 := mul_right_cancel₀ (show (cut f *ᵥ w) x ≠ 0 by change y x ≠ 0; rw [yx]; exact hx) e
  have e2 : (K * n / 2 * (K * n / 2 + 1) : ℝ) = (K * n / 2 - k) * (K * n / 2 - k + 1) := by
    exact_mod_cast e1
  have kle : k ≤ K * n := by
    rw [← hk, cnt]
    calc _ ≤ ∑ _i : Fin K, n := Finset.sum_le_sum fun i _ => by have := (x (ev i)).isLt; omega
      _ = _ := by simp
  have kle' : (k : ℝ) ≤ K * n := by exact_mod_cast kle
  have k0 : k = 0 := by
    have : (k : ℝ) * (K * n + 1 - k) = 0 := by linarith
    rcases mul_eq_zero.mp this with a | a
    · exact_mod_cast a
    · linarith
  rw [k0] at hk
  have tot : cnt (id : Fin (2 * K) → Fin (2 * K)) x = K * n := by
    have t := z_eig (a := 0) (by rw [h.z, zero_smul]) x hx
    have t' : (0 : ℝ) = Fintype.card (Fin (2 * K)) * n / 2 - cnt (id : Fin (2 * K) → Fin (2 * K)) x := by
      exact_mod_cast t
    rw [Fintype.card_fin] at t'
    push_cast at t'
    have : (cnt (id : Fin (2 * K) → Fin (2 * K)) x : ℝ) = K * n := by linarith
    exact_mod_cast this
  have xn : x = neel K n := by
    have z0 : ∀ a, (x (ev a)).val = 0 := fun a =>
      (Finset.sum_eq_zero_iff.mp hk) a (Finset.mem_univ a)
    have so : ∑ a : Fin K, (x (od a)).val = K * n := by
      have := cnt_total x
      rw [tot, hk, zero_add] at this
      exact this.symm
    have z1 : ∀ a, (x (od a)).val = n := by
      have le : ∀ a ∈ Finset.univ, (x (od a)).val ≤ n := fun a _ => by
        have := (x (od a)).isLt; omega
      have := (Finset.sum_eq_sum_iff_of_le le).mp (by rw [so]; simp)
      exact fun a => this a (Finset.mem_univ a)
    funext j
    apply Fin.ext
    rcases ev_or j with ⟨h2, a, rfl⟩ | ⟨h2, a, rfl⟩
    · rw [z0]; simp [neel, h2]
    · rw [z1]; simp [neel, h2]
  exact hx (by rw [xn]; exact h0)

lemma spin_sq : totalSpinSq (2 * K) (n + 1) = cas (fam (N := 2 * K) id (sz (n + 1)))
    (fam (N := 2 * K) id (sp (n + 1))) (fam (N := 2 * K) id (sm (n + 1))) := by
  have ud := (tot_spin (K := K) (n := n)).ud
  have e : totalSpinSq (2 * K) (n + 1) = fam (N := 2 * K) id (sz (n + 1)) * fam (N := 2 * K) id (sz (n + 1)) +
      (2 : ℂ)⁻¹ • (fam (N := 2 * K) id (sp (n + 1)) * fam (N := 2 * K) id (sm (n + 1)) +
        fam (N := 2 * K) id (sm (n + 1)) * fam (N := 2 * K) id (sp (n + 1))) := by
    simp only [totalSpinSq, exchange, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← Finset.mul_sum, ← Finset.sum_mul, fam, id]
  rw [e, ud, cas]
  module

theorem triplet (hJ : Cpl J) {t : ℝ} {v : (Fin (2 * K) → Fin (n + 1)) → ℂ} (v0 : v ≠ 0)
    (Hv : hj n J *ᵥ v = (t : ℂ) • v)
    (vz : fam (N := 2 * K) id (sz (n + 1)) *ᵥ v = (((1 : ℕ) : ℝ) : ℂ) • v)
    (vu : fam (N := 2 * K) id (sp (n + 1)) *ᵥ v = 0)
    (uniq : ∀ y, hj n J *ᵥ y = (t : ℂ) • y →
        fam (N := 2 * K) id (sz (n + 1)) *ᵥ y = (((1 : ℕ) : ℝ) : ℂ) • y → ∃ c : ℂ, y = c • v)
    (no : ∀ y, hj n J *ᵥ y = (t : ℂ) • y → Singlet y → y = 0) :
    Module.finrank ℂ (Module.End.eigenspace (toLin' (hj n J)) (t : ℂ)) = 3 ∧
      ∀ y ∈ Module.End.eigenspace (toLin' (hj n J)) (t : ℂ),
        totalSpinSq (2 * K) (n + 1) *ᵥ y = (2 : ℂ) • y := by
  have T := tot_spin (K := K) (n := n)
  have hU := ham_up (n := n) (J := J)
  have hD := ham_down (n := n) hJ
  rw [spin_sq]
  set H := hj n J
  set Z := fam (N := 2 * K) id (sz (n + 1))
  set U := fam (N := 2 * K) id (sp (n + 1))
  set D := fam (N := 2 * K) id (sm (n + 1))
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
  have two' (y : (Fin (2 * K) → Fin (n + 1)) → ℂ) : mass ((2 : ℂ) • y) = 4 * mass y := by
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
  have adj (A : Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ) (x y) :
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
  have nz {x : (Fin (2 * K) → Fin (n + 1)) → ℂ} (hx : x ≠ 0) : star x ⬝ᵥ x ≠ 0 := fun h =>
    (mass_pos hx).ne' (by rw [← mass_eq, pair, h, Complex.zero_re])
  -- the orthogonal complement inside the level is zero
  let Kr : Submodule ℂ ((Fin (2 * K) → Fin (n + 1)) → ℂ) :=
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
  have K0 (y) (hy : y ∈ Kr) : y = 0 := by
    by_contra hne
    obtain ⟨x, ⟨x0, x1, x2, x3⟩, xn, hx⟩ := reach Kr ⟨y, hy, hne⟩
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
  let b : Fin 3 → (Fin (2 * K) → Fin (n + 1)) → ℂ := ![v, v1, v2]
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

end Part10

end EvenRingLargeSpin

namespace EvenRingLargeSpin

open Matrix ComplexConjugate

section Squeeze

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem squeeze (H P : Matrix ι ι ℂ) (hh : Hᴴ = H) (p1 : P * P = P) (p2 : Pᴴ = P)
    (p3 : P * H = H * P) (c c' : ℝ)
    (gap : ∀ y (e : ℝ), y ≠ 0 → P *ᵥ y = y → H *ᵥ y = (e : ℂ) • y → e ≤ c → e ≤ c')
    (W : Submodule ℂ (ι → ℂ)) (hW : 2 ≤ Module.finrank ℂ W) (hP : ∀ x ∈ W, P *ᵥ x = x)
    (hf : ∀ x ∈ W, pair x (H *ᵥ x) ≤ c * mass x) :
    ∃ W' : Submodule ℂ (ι → ℂ), 2 ≤ Module.finrank ℂ W' ∧ (∀ x ∈ W', P *ᵥ x = x) ∧
      ∀ x ∈ W', pair x (H *ᵥ x) ≤ c' * mass x := by
  classical
  -- shift the complement of the projection above `c`
  let T : ℂ := ((c + 1 : ℝ) : ℂ)
  let A : Matrix ι ι ℂ := P * H * P + T • (1 - P)
  have hT : star T = T := by simp only [T, Complex.star_def, Complex.conj_ofReal]
  have hA : A.IsHermitian := by
    change Aᴴ = A
    simp only [A, conjTranspose_add, conjTranspose_mul, conjTranspose_smul, conjTranspose_sub,
      conjTranspose_one, p2, hh, hT, Matrix.mul_assoc]
  have hAP (x : ι → ℂ) (hx : P *ᵥ x = x) : A *ᵥ x = H *ᵥ x := by
    have e1 : (P * H * P) *ᵥ x = H *ᵥ x := by
      rw [p3, Matrix.mul_assoc, p1, ← mulVec_mulVec, hx]
    simp only [A, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, e1, hx, sub_self, smul_zero,
      add_zero]
  obtain ⟨V, f, h1, h2, hd⟩ := exists_diag A hA
  have Vi (x : ι → ℂ) : Vᴴ *ᵥ (V *ᵥ x) = x := by rw [mulVec_mulVec, h1, one_mulVec]
  have iV (x : ι → ℂ) : V *ᵥ (Vᴴ *ᵥ x) = x := by rw [mulVec_mulVec, h2, one_mulVec]
  have form (x : ι → ℂ) : pair x (A *ᵥ x) = ∑ i, f i * Complex.normSq ((V *ᵥ x) i) := by
    conv_lhs => rw [hd, ← mulVec_mulVec, ← mulVec_mulVec, pair_star, pair_diag]
  have ms (x : ι → ℂ) : mass x = ∑ i, Complex.normSq ((V *ᵥ x) i) := by
    rw [← unit_mass V h1 x, mass]
  -- eigenvectors below `c`
  let col (i : ι) : ι → ℂ := Vᴴ *ᵥ Pi.single i 1
  have colA (i) : A *ᵥ col i = (f i : ℂ) • col i := by
    have e1 : diagonal (fun k => (f k : ℂ)) *ᵥ Pi.single i 1 =
        (f i : ℂ) • (Pi.single i (1 : ℂ)) := by
      funext k
      by_cases hk : k = i <;> simp [mulVec_diagonal, hk]
    conv_lhs => rw [hd]
    rw [← mulVec_mulVec, ← mulVec_mulVec, iV, e1, mulVec_smul]
  have col0 (i) : col i ≠ 0 := by
    intro h0
    have := iV (Pi.single i 1)
    rw [show Vᴴ *ᵥ Pi.single i 1 = col i from rfl, h0, mulVec_zero] at this
    simpa using congrFun this i
  have colP (i) (hi : f i ≤ c) : P *ᵥ col i = col i := by
    have e1 : (1 - P) * A = T • (1 - P) := by
      have a1 : (1 - P) * (P * H * P) = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p1, sub_self]
      have a2 : (1 - P) * (1 - P) = 1 - P := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, p1]; simp
      simp only [A, mul_add, a1, mul_smul_comm, a2, zero_add]
    have e2 := congrArg (fun B => B *ᵥ col i) e1
    simp only [← mulVec_mulVec, colA, mulVec_smul, smul_mulVec] at e2
    have e3 : ((f i : ℂ) - T) • ((1 - P) *ᵥ col i) = 0 := by rw [sub_smul, e2, sub_self]
    have ne : (f i : ℂ) - T ≠ 0 := by
      intro h0
      have h3 : (f i : ℂ) = ((c + 1 : ℝ) : ℂ) := sub_eq_zero.mp h0
      have : f i = c + 1 := Complex.ofReal_injective h3
      linarith
    have := (smul_eq_zero.mp e3).resolve_left ne
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at this
    exact this.symm
  have fle (i) (hi : f i ≤ c) : f i ≤ c' :=
    gap (col i) (f i) (col0 i) (colP i hi) (by rw [← hAP _ (colP i hi), colA]) hi
  let I := {i // f i ≤ c}
  -- the space maps injectively to the coordinates below `c`
  have card : 2 ≤ Fintype.card I := by
    let F : W →ₗ[ℂ] (I → ℂ) :=
      { toFun := fun x i => (V *ᵥ x.1) i.1
        map_add' := fun x y => by
          funext i
          simp [mulVec_add]
        map_smul' := fun a x => by
          funext i
          simp [mulVec_smul] }
    have inj : Function.Injective F := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have z (i) (hi : f i ≤ c) : (V *ᵥ x.1) i = 0 := congrFun hx ⟨i, hi⟩
      have a := hf x.1 x.2
      rw [← hAP _ (hP _ x.2), form, ms, Finset.mul_sum] at a
      have zz : V *ᵥ x.1 = 0 := by
        by_contra hne
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
        have ic : c < f i := by
          by_contra hc
          exact hi (z i (not_lt.mp hc))
        refine absurd a (not_le.mpr (Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩))
        · by_cases hj : f j ≤ c
          · rw [z j hj]; simp
          · exact mul_le_mul_of_nonneg_right (not_le.mp hj).le (Complex.normSq_nonneg _)
        · exact mul_lt_mul_of_pos_right ic (Complex.normSq_pos.mpr hi)
      apply Subtype.ext
      have := Vi x.1
      rw [zz, mulVec_zero] at this
      exact this.symm
    have := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_fintype_fun_eq_card] at this
    exact hW.trans this
  let E (g : I → ℂ) : ι → ℂ := fun i => if h : f i ≤ c then g ⟨i, h⟩ else 0
  let G : (I → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun g => Vᴴ *ᵥ E g
      map_add' := fun x y => by
        rw [← mulVec_add]
        congr 1
        funext i
        simp only [E, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun a x => by
        rw [RingHom.id_apply, ← mulVec_smul]
        congr 1
        funext i
        simp only [E, Pi.smul_apply]
        split_ifs <;> simp }
  have Ginj : Function.Injective G := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have : E g = 0 := by
      have := iV (E g)
      rw [show Vᴴ *ᵥ E g = 0 from hg, mulVec_zero] at this
      exact this.symm
    funext i
    have h3 := congrFun this i.1
    have h4 : E g i.1 = g i := by
      simp only [E, dif_pos i.2]
      rfl
    rw [← h4, h3]
    rfl
  refine ⟨LinearMap.range G, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj Ginj, Module.finrank_fintype_fun_eq_card]
    exact card
  all_goals
    rintro _ ⟨g, rfl⟩
    have Px : P *ᵥ (Vᴴ *ᵥ E g) = Vᴴ *ᵥ E g := by
      have e1 : E g = ∑ i, E g i • Pi.single i (1 : ℂ) := by
        funext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [e1, mulVec_sum, mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_smul, mulVec_smul]
      by_cases hi : f i ≤ c
      · rw [show Vᴴ *ᵥ Pi.single i 1 = col i from rfl, colP i hi]
      · have : E g i = 0 := by simp only [E, dif_neg hi]
        rw [this]; simp
  · exact Px
  · change pair (Vᴴ *ᵥ E g) (H *ᵥ (Vᴴ *ᵥ E g)) ≤ c' * mass (Vᴴ *ᵥ E g)
    rw [← hAP _ Px, form, ms, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [iV]
    by_cases hi : f i ≤ c
    · exact mul_le_mul_of_nonneg_right (fle i hi) (Complex.normSq_nonneg _)
    · have : E g i = 0 := by simp only [E, dif_neg hi]
      rw [this]; simp

end Squeeze

end EvenRingLargeSpin

namespace EvenRingLargeSpin

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet Matrix ComplexConjugate

section Couplings

variable {K n : ℕ}

/-- The couplings of the ring. -/
noncomputable def ringJ (K : ℕ) (i j : Fin (2 * K)) : ℝ :=
  (if j = finRotate (2 * K) i then 1 else 0) + (if i = finRotate (2 * K) j then 1 else 0)

/-- Equal couplings between all sites of opposite sublattices. -/
noncomputable def allJ (K : ℕ) (i j : Fin (2 * K)) : ℝ :=
  if i.val % 2 = j.val % 2 then 0 else 2 / K

/-- The interpolation between them. -/
noncomputable def mixJ (K : ℕ) (l : ℝ) (i j : Fin (2 * K)) : ℝ :=
  l * ringJ K i j + (1 - l) * allJ K i j

lemma rot_val (hK : 0 < K) (i : Fin (2 * K)) :
    (finRotate (2 * K) i).val = if i.val + 1 = 2 * K then 0 else i.val + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * K = m + 1 := ⟨2 * K - 1, by omega⟩
  generalize 2 * K = N at *
  subst hm
  split_ifs with h
  · have : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [this, finRotate_last]; rfl
  · exact coe_finRotate_of_ne_last fun e => h (by rw [e]; simp)

lemma rot_odd (hK : 0 < K) (i : Fin (2 * K)) : i.val % 2 ≠ (finRotate (2 * K) i).val % 2 := by
  rw [rot_val hK]
  split_ifs <;> omega

lemma sum_all (hK : 0 < K) (i : Fin (2 * K)) : ∑ j, allJ K i j = 2 := by
  have K0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [sum_two]
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h
  · have a : ∀ a : Fin K, allJ K i (ev a) = 0 := fun a => by simp [allJ, ev, h]
    have b : ∀ a : Fin K, allJ K i (od a) = 2 / K := fun a => by
      rw [allJ, if_neg (by simp only [od]; omega)]
    simp only [a, b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    simp
  · have a : ∀ a : Fin K, allJ K i (od a) = 0 := fun a => by
      rw [allJ, if_pos (by simp only [od]; omega)]
    have b : ∀ a : Fin K, allJ K i (ev a) = 2 / K := fun a => by
      rw [allJ, if_neg (by simp only [ev]; omega)]
    simp only [a, b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    simp

lemma sum_ring (i : Fin (2 * K)) : ∑ j, ringJ K i j = 2 := by
  have e : ∀ j, (if i = finRotate (2 * K) j then (1 : ℝ) else 0) =
      if j = (finRotate (2 * K)).symm i then 1 else 0 := fun j => by
    congr 1
    exact propext ⟨fun h => by rw [h, Equiv.symm_apply_apply],
      fun h => by rw [h, Equiv.apply_symm_apply]⟩
  simp only [ringJ, e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num

lemma mix_nice (hK : 3 ≤ K) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) : Nice (mixJ K l) := by
  have K0 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hK' : 0 < K := by omega
  have p : (0 : ℝ) < 2 / K := by positivity
  have p1 : (2 : ℝ) / K ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have rn : ∀ i j, 0 ≤ ringJ K i j := fun i j => by
    unfold ringJ
    split_ifs <;> norm_num
  have an : ∀ i j, 0 ≤ allJ K i j := fun i j => by
    unfold allJ
    split_ifs
    · exact le_rfl
    · exact p.le
  have bg : ∀ i j : Fin (2 * K), j.val = i.val + 1 → (2 : ℝ) / K ≤ mixJ K l i j := by
    intro i j h
    have r : j = finRotate (2 * K) i := Fin.ext (by
      rw [rot_val hK', if_neg (by have := j.isLt; omega), h])
    have a1 : 1 ≤ ringJ K i j := by
      unfold ringJ
      rw [if_pos r]
      split_ifs <;> norm_num
    have a2 : allJ K i j = 2 / K := by rw [allJ, if_neg (by omega)]
    unfold mixJ
    rw [a2]
    have := mul_le_mul_of_nonneg_left (p1.trans a1) h0
    linarith
  refine { symm := ?_, nonneg := ?_, odd := ?_, link := ?_, row := ?_, big := bg }
  · intro i j
    simp only [mixJ, ringJ, allJ, eq_comm (a := i.val % 2)]
    ring
  · exact fun i j => add_nonneg (mul_nonneg h0 (rn i j)) (mul_nonneg (by linarith) (an i j))
  · intro i j h
    have a : allJ K i j = 0 := by rw [allJ, if_pos h]
    have b : ringJ K i j = 0 := by
      unfold ringJ
      rw [if_neg (fun e => rot_odd hK' i (by rw [← e]; exact h)),
        if_neg (fun e => rot_odd hK' j (by rw [← e]; exact h.symm))]
      norm_num
    rw [mixJ, a, b]
    ring
  · exact fun i j h => lt_of_lt_of_le p (bg i j h)
  · intro i
    simp only [mixJ, Finset.sum_add_distrib, ← Finset.mul_sum, sum_ring, sum_all hK']
    ring

lemma poincare (hK : 0 < K) (f : Fin (2 * K) → ℝ) (h0 : ∑ i, f i = 0) (h1 : ∑ i, f i ^ 2 = 1) :
    1 / (K : ℝ) ^ 2 ≤ ∑ a, ∑ b, ringJ K a b * (f a - f b) ^ 2 := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  let F : ℕ → ℝ := fun m => if h : m < 2 * K then f ⟨m, h⟩ else 0
  have Fv (i : Fin (2 * K)) : F i.val = f i := by simp only [F, dif_pos i.isLt]
  let D : ℝ := ∑ i ∈ Finset.range (2 * K - 1), (F i - F (i + 1)) ^ 2
  have tl (a m : ℕ) (h : a + m < 2 * K) : (F a - F (a + m)) ^ 2 ≤ 2 * K * D := by
    have s : ∀ m, F a - F (a + m) = ∑ i ∈ Finset.range m, (F (a + i) - F (a + i + 1)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih, ← add_assoc]
        ring
    have h2 : (F a - F (a + m)) ^ 2 ≤
        m * ∑ i ∈ Finset.range m, (F (a + i) - F (a + i + 1)) ^ 2 := by
      rw [s m]
      have := sq_sum_le_card_mul_sum_sq (s := Finset.range m)
        (f := fun i => F (a + i) - F (a + i + 1))
      simpa only [Finset.card_range] using this
    have h3 : ∑ i ∈ Finset.range m, (F (a + i) - F (a + i + 1)) ^ 2 ≤ D := by
      rw [← Finset.sum_image (f := fun i => (F i - F (i + 1)) ^ 2) (g := fun i => a + i)
        (s := Finset.range m) (fun x _ y _ e => by simpa using e)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_range] at hi ⊢
        omega
      · exact fun _ _ _ => sq_nonneg _
    have h5 : (m : ℝ) ≤ 2 * K := by exact_mod_cast (by omega : m ≤ 2 * K)
    exact h2.trans (mul_le_mul h5 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have tl2 (a b : Fin (2 * K)) : (f a - f b) ^ 2 ≤ 2 * K * D := by
    rw [← Fv, ← Fv]
    rcases le_total a.val b.val with h | h
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
      rw [hm]
      exact tl a.val m (by have := b.isLt; omega)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
      rw [show (F a.val - F b.val) ^ 2 = (F b.val - F a.val) ^ 2 by ring, hm]
      exact tl b.val m (by have := a.isLt; omega)
  have all : ∑ a, ∑ b, (f a - f b) ^ 2 = 4 * K := by
    have t : ∀ a b, (f a - f b) ^ 2 = f a ^ 2 + f b ^ 2 - 2 * (f a * f b) := fun a b => by ring
    simp only [t, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1,
      mul_zero, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have le : (4 * K : ℝ) ≤ 2 * K * (2 * K * (2 * K * D)) := by
    rw [← all]
    calc _ ≤ ∑ _a : Fin (2 * K), ∑ _b : Fin (2 * K), 2 * K * D :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => tl2 a b
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  have D1 : 1 / (K : ℝ) ^ 2 ≤ 2 * D := by
    rw [div_le_iff₀ (by positivity)]
    have : (4 * K : ℝ) * 1 ≤ 4 * K * (2 * D * K ^ 2) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  refine D1.trans ?_
  -- the ring sum counts every neighbour twice
  have one : D ≤ ∑ a, (f a - f (finRotate (2 * K) a)) ^ 2 := by
    have sub : D ≤ ∑ i ∈ Finset.range (2 * K),
        if h : i < 2 * K then (f ⟨i, h⟩ - f (finRotate (2 * K) ⟨i, h⟩)) ^ 2 else 0 := by
      refine (Finset.sum_le_sum (g := fun i => if h : i < 2 * K then
        (f ⟨i, h⟩ - f (finRotate (2 * K) ⟨i, h⟩)) ^ 2 else 0) fun i hi => ?_).trans ?_
      · rw [Finset.mem_range] at hi
        have h : i < 2 * K := by omega
        have h' : i + 1 < 2 * K := by omega
        have r : finRotate (2 * K) ⟨i, h⟩ = ⟨i + 1, h'⟩ := Fin.ext (by
          rw [rot_val hK, if_neg (by simp only; omega)])
        rw [dif_pos h, r]
        simp only [F, dif_pos h, dif_pos h']
        exact le_rfl
      · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        intro i _ _
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
    refine sub.trans (le_of_eq ?_)
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < 2 * K then
      (f ⟨i, h⟩ - f (finRotate (2 * K) ⟨i, h⟩)) ^ 2 else 0) (2 * K)]
    exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.isLt]
  have two : ∑ a, ∑ b, ringJ K a b * (f a - f b) ^ 2 =
      2 * ∑ a, (f a - f (finRotate (2 * K) a)) ^ 2 := by
    simp only [ringJ, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have : ∑ a, ∑ b, (if a = finRotate (2 * K) b then (f a - f b) ^ 2 else 0) =
        ∑ a, (f a - f (finRotate (2 * K) a)) ^ 2 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [this]
    ring
  rw [two]
  linarith

lemma mix_gap (hK : 3 ≤ K) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) : Gap (mixJ K l) := by
  intro f f0 f1 f2
  have hK' : 0 < K := by omega
  have K0 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have r := poincare hK' f f0 f2
  -- both sublattice sums vanish
  have a : ∑ a, ∑ b, allJ K a b * (f a - f b) ^ 2 = 4 := by
    have ze : ∑ a : Fin K, f (ev a) = 0 ∧ ∑ a : Fin K, f (od a) = 0 := by
      rw [sum_two] at f0 f1
      have e1 : ∀ a : Fin K, eps (ev a) * f (ev a) = f (ev a) := fun a => by
        simp [eps, ev, pow_mul]
      have e2 : ∀ a : Fin K, eps (od a) * f (od a) = -f (od a) := fun a => by
        simp [eps, od, pow_succ, pow_mul]
      simp only [e1, e2, Finset.sum_neg_distrib] at f1
      constructor <;> linarith
    have cr : ∑ a, ∑ b, allJ K a b * (f a * f b) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [sum_two]
      have t (g : Fin K → Fin (2 * K)) (q : ℝ) (hq : ∀ b, allJ K a (g b) = q)
          (hg : ∑ b, f (g b) = 0) : ∑ b, allJ K a (g b) * (f a * f (g b)) = 0 := by
        simp only [hq, ← Finset.mul_sum, hg, mul_zero]
      have q1 : ∀ b : Fin K, allJ K a (ev b) = if a.val % 2 = 0 then (0 : ℝ) else 2 / K := fun b => by
        simp [allJ, ev]
      have q2 : ∀ b : Fin K, allJ K a (od b) = if a.val % 2 = 1 then (0 : ℝ) else 2 / K := fun b => by
        have : (od b).val % 2 = 1 := by simp only [od]; omega
        rw [allJ, this]
      rw [t ev _ q1 ze.1, t od _ q2 ze.2, add_zero]
    have s : ∀ i j, allJ K i j = allJ K j i := fun i j => by
      simp only [allJ, eq_comm (a := i.val % 2)]
    have x1 : ∑ a, ∑ b, allJ K a b * f a ^ 2 = 2 := by
      simp only [← Finset.sum_mul, sum_all hK', ← Finset.mul_sum, f2]; norm_num
    have x2 : ∑ a, ∑ b, allJ K a b * f b ^ 2 = 2 := by
      rw [Finset.sum_comm, ← x1]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [s]
    have t : ∀ a b, allJ K a b * (f a - f b) ^ 2 =
        allJ K a b * f a ^ 2 + allJ K a b * f b ^ 2 - 2 * (allJ K a b * (f a * f b)) :=
      fun a b => by ring
    simp only [t, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have cr2 : ∑ a, ∑ b, 2 * (allJ K a b * (f a * f b)) = 0 := by
      simp only [← Finset.mul_sum] at cr ⊢
      rw [cr, mul_zero]
    rw [x1, x2, cr2]
    norm_num
  have e : ∑ a, ∑ b, mixJ K l a b * (f a - f b) ^ 2 =
      l * ∑ a, ∑ b, ringJ K a b * (f a - f b) ^ 2 +
        (1 - l) * ∑ a, ∑ b, allJ K a b * (f a - f b) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mixJ]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e, a]
  have k1 : 1 / (K : ℝ) ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have := mul_le_mul_of_nonneg_left r h0
  have := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ 1 - l)
  linarith

lemma ring_ham (hK : 0 < K) : hj n (mixJ K 1) = hamiltonian (2 * K) (n + 1) := by
  have e : ∀ i j, mixJ K 1 i j = ringJ K i j := fun i j => by simp [mixJ]
  have ne (i : Fin (2 * K)) : i ≠ finRotate (2 * K) i := fun h => rot_odd hK i (by rw [← h])
  simp only [hj, e, ringJ, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  have a : ∑ i, ∑ j, (((if j = finRotate (2 * K) i then 1 else 0 : ℝ)) : ℂ) •
      exchange (n + 1) i j = hamiltonian (2 * K) (n + 1) := by
    rw [hamiltonian]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (finRotate (2 * K) i)]
    · rw [if_pos rfl, Complex.ofReal_one, one_smul]
    · intro j _ hj
      rw [if_neg hj, Complex.ofReal_zero, zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have b : ∑ i, ∑ j, (((if i = finRotate (2 * K) j then 1 else 0 : ℝ)) : ℂ) •
      exchange (n + 1) i j = hamiltonian (2 * K) (n + 1) := by
    rw [Finset.sum_comm, hamiltonian]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (finRotate (2 * K) j)]
    · rw [if_pos rfl, Complex.ofReal_one, one_smul, exchange_comm _ _ (ne j)]
    · intro i _ hi
      rw [if_neg hi, Complex.ofReal_zero, zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [a, b]
  module

lemma mix_ham (l l' : ℝ) : hj n (mixJ K l') = hj n (mixJ K l) +
    ((l' - l : ℝ) : ℂ) • (hj n (mixJ K 1) - hj n (mixJ K 0)) := by
  have key : ∑ i, ∑ j, (mixJ K l' i j : ℂ) • exchange (n + 1) i j =
      ∑ i, ∑ j, (mixJ K l i j : ℂ) • exchange (n + 1) i j + ((l' - l : ℝ) : ℂ) •
        (∑ i, ∑ j, (mixJ K 1 i j : ℂ) • exchange (n + 1) i j -
          ∑ i, ∑ j, (mixJ K 0 i j : ℂ) • exchange (n + 1) i j) := by
    simp only [smul_sub, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [mixJ]
    push_cast
    module
  simp only [hj]
  rw [key]
  module

end Couplings

end EvenRingLargeSpin

namespace EvenRingLargeSpin

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet Matrix ComplexConjugate

section Chain

variable {K n : ℕ} {J : Fin (2 * K) → Fin (2 * K) → ℝ}

lemma form_bound {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (hX : Xᴴ = X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |pair x (X *ᵥ x)| ≤ B * mass x := by
  rcases isEmpty_or_nonempty ι with he | he
  · exact ⟨0, le_rfl, fun x => by simp [pair, mass]⟩
  obtain ⟨a, _, ha⟩ := min_eig X hX
  obtain ⟨b, _, hb⟩ := min_eig (-X) (by rw [Matrix.IsHermitian, conjTranspose_neg, hX])
  refine ⟨|a| + |b|, by positivity, fun x => ?_⟩
  have h1 := ha x
  have h2 := hb x
  rw [neg_mulVec, pair_neg] at h2
  have m := mass_nonneg x
  have a1 := mul_le_mul_of_nonneg_right (neg_abs_le a) m
  have b1 := mul_le_mul_of_nonneg_right (neg_abs_le b) m
  have a2 := mul_nonneg (abs_nonneg a) m
  have b2 := mul_nonneg (abs_nonneg b) m
  rw [abs_le]
  constructor <;> linarith

/-- The least energy of weight one. -/
structure Least (J : Fin (2 * K) → Fin (2 * K) → ℝ) (n : ℕ) (t : ℝ) : Prop where
  low : ∀ y, fam (N := 2 * K) id (sz (n + 1)) *ᵥ y = (((1 : ℕ) : ℝ) : ℂ) • y →
    t * mass y ≤ pair y (hj n J *ᵥ y)
  att : ∃ y, y ≠ 0 ∧ hj n J *ᵥ y = (t : ℂ) • y ∧
    fam (N := 2 * K) id (sz (n + 1)) *ᵥ y = (((1 : ℕ) : ℝ) : ℂ) • y

/-- A space of singlets of dimension at least two on which the energy is at most d above the least
energy of weight one. -/
def Two (J : Fin (2 * K) → Fin (2 * K) → ℝ) (n : ℕ) (d : ℝ) : Prop :=
  ∃ t, Least J n t ∧ ∃ W : Submodule ℂ ((Fin (2 * K) → Fin (n + 1)) → ℂ),
    2 ≤ Module.finrank ℂ W ∧ (∀ x ∈ W, Singlet x) ∧
      ∀ x ∈ W, pair x (hj n J *ᵥ x) ≤ (t + d) * mass x

lemma exists_least (hK : 3 ≤ K) (n1 : 1 ≤ n) (hJ : Cpl J) : ∃ t, Least J n t := by
  have : 1 ≤ K * n := Nat.mul_pos (by omega) n1
  obtain ⟨t, v, v0, Hv, vz, _, vmin, _⟩ := ground (n := n) hJ 1 this
  exact ⟨t, vmin, v, v0, Hv, vz⟩

lemma wv_mass (hK : 3 ≤ K) (n1 : 1 ≤ n) : 0 < mass (wv (K := K) n 1) := by
  apply mass_pos
  intro h
  have k1 : 1 ≤ K * n := Nat.mul_pos (by omega) n1
  let x : Fin (2 * K) → Fin (n + 1) := fun i => ⟨min n (K * n - 1 - i.val * n), by omega⟩
  obtain ⟨r, hr, e⟩ := wv_pos 1 x (by
    simp only [cnt, id, x]
    rw [Fin.sum_univ_eq_sum_range (fun i => min n (K * n - 1 - i * n)) (2 * K), fill]
    have : 2 * K * n = 2 * (K * n) := by ring
    omega)
  rw [h, Pi.zero_apply] at e
  have : (0 : ℝ) = (-1) ^ cnt ev x * r := by exact_mod_cast e
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hr.ne') this.symm

lemma Least.upper (hK : 3 ≤ K) (n1 : 1 ≤ n) (hJ : Nice J) {t : ℝ} (h : Least J n t) :
    t ≤ -(K * n ^ 2 / 2) - n + 2 / K := by
  have a := h.low _ (wv_z 1)
  rw [trial (by omega) hJ.toCpl hJ.row] at a
  exact le_of_mul_le_mul_right a (wv_mass hK n1)

lemma ground_singlet (hJ : Cpl J) {t : ℝ} (h : Least J n t) :
    ∃ (g : ℝ) (u : (Fin (2 * K) → Fin (n + 1)) → ℂ), u ≠ 0 ∧ Singlet u ∧
      hj n J *ᵥ u = (g : ℂ) • u ∧ g ≤ t := by
  have T := tot_spin (K := K) (n := n)
  obtain ⟨g, u, u0, Hu, uz, uu, umin, _⟩ := ground (n := n) hJ 0 (Nat.zero_le _)
  have uz' : fam (N := 2 * K) id (sz (n + 1)) *ᵥ u = 0 := by rw [uz]; simp
  refine ⟨g, u, u0, ⟨uz', uu, eq_zero_of_mass ?_⟩, Hu, ?_⟩
  · rw [T.mass_d, uu, mass_zero, uz']
    simp [pair]
  · obtain ⟨y, y0, Hy, yz⟩ := h.att
    set w := fam (N := 2 * K) id (sm (n + 1)) *ᵥ y with hw
    have wz : fam (N := 2 * K) id (sz (n + 1)) *ᵥ w = (((0 : ℕ) : ℝ) : ℂ) • w := by
      rw [hw, T.down yz]; norm_num
    have wH : hj n J *ᵥ w = (t : ℂ) • w := by
      rw [hw, mulVec_mulVec, ← ham_down hJ, ← mulVec_mulVec, Hy, mulVec_smul]
    have w0 : 0 < mass w := by
      rw [hw, T.mass_d, yz, pair_smul, mass_eq]
      have := mass_nonneg (fam (N := 2 * K) id (sp (n + 1)) *ᵥ y)
      have := mass_pos y0
      push_cast
      linarith
    have a := umin w wz
    rw [wH, pair_smul, mass_eq] at a
    exact le_of_mul_le_mul_right a w0

lemma singlet_proj : ∃ P : Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ,
    P * P = P ∧ Pᴴ = P ∧ (∀ x, P *ᵥ x = x ↔ Singlet x) ∧
      ∀ J : Fin (2 * K) → Fin (2 * K) → ℝ, Cpl J → P * hj n J = hj n J * P := by
  have T := tot_spin (K := K) (n := n)
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := exists_proj _ T.cas_h 0
  refine ⟨P, p1, p2, fun x => ⟨fun h => ?_, fun h => p4 x ?_⟩, fun J hJ => p5 _ ?_⟩
  · have e : cas (fam (N := 2 * K) id (sz (n + 1))) (fam (N := 2 * K) id (sp (n + 1)))
        (fam (N := 2 * K) id (sm (n + 1))) *ᵥ x = 0 := by
      rw [← h, mulVec_mulVec, p3]; simp
    have m := T.pair_cas x
    rw [e] at m
    have z : pair x (0 : (Fin (2 * K) → Fin (n + 1)) → ℂ) = 0 := by simp [pair]
    rw [z] at m
    have a := mass_nonneg (fam (N := 2 * K) id (sz (n + 1)) *ᵥ x)
    have b := mass_nonneg (fam (N := 2 * K) id (sp (n + 1)) *ᵥ x)
    have c := mass_nonneg (fam (N := 2 * K) id (sm (n + 1)) *ᵥ x)
    exact ⟨eq_zero_of_mass (by linarith), eq_zero_of_mass (by linarith),
      eq_zero_of_mass (by linarith)⟩
  · rw [cas, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h.z, h.u]
    simp
  · have a := ham_z (n := n) hJ
    have b := ham_up (n := n) (J := J)
    have c := ham_down (n := n) hJ
    generalize hj n J = H at a b c ⊢
    generalize fam (N := 2 * K) id (sz (n + 1)) = Z at a ⊢
    generalize fam (N := 2 * K) id (sp (n + 1)) = U at b ⊢
    generalize fam (N := 2 * K) id (sm (n + 1)) = D at c ⊢
    have h1 : Z * Z * H = H * (Z * Z) := by
      rw [Matrix.mul_assoc, a, ← Matrix.mul_assoc, a, Matrix.mul_assoc]
    have h2 : D * U * H = H * (D * U) := by
      rw [Matrix.mul_assoc, b, ← Matrix.mul_assoc, c, Matrix.mul_assoc]
    rw [cas, add_mul, add_mul, mul_add, mul_add, h1, a, h2]

/-- Largeness of the spin. -/
def Big (K n : ℕ) : Prop := 1568000 * (K : ℝ) ^ 8 * Real.sqrt (K ^ 3 * n) ≤ n

theorem nearer (hK : 3 ≤ K) (n1 : 1 ≤ n) (hb : Big K n) (hJ : Nice J) (hg : Gap J) {t : ℝ}
    (h : Least J n t) {y : (Fin (2 * K) → Fin (n + 1)) → ℂ} {e : ℝ} (y0 : y ≠ 0)
    (hs : Singlet y) (hy : hj n J *ᵥ y = (e : ℂ) • y) (he : e ≤ t + n / (8 * K)) :
    e ≤ t + n / (16 * K) := by
  have K0 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  obtain ⟨ws, hw⟩ := core (n := n) hJ hg hK n1
  have tu := h.upper hK n1 hJ
  have q : (n : ℝ) / (8 * K) ≤ n / (4 * K) := by
    apply div_le_div_of_nonneg_left <;> linarith
  have q0 : 0 ≤ (n : ℝ) / (8 * K) := by positivity
  have use {y : (Fin (2 * K) → Fin (n + 1)) → ℂ} {e : ℝ} (y0 : y ≠ 0)
      (hs : Singlet y) (hy : hj n J *ᵥ y = (e : ℂ) • y) (he : e ≤ t + n / (8 * K)) :
      |e + 2 * K * sg n - ws| ≤ 49000 * K ^ 7 * Real.sqrt (K ^ 3 * n) := by
    have m0 := mass_pos y0
    let c : ℝ := (Real.sqrt (mass y))⁻¹
    have c2 : c ^ 2 * mass y = 1 := by
      simp only [c]
      rw [inv_pow, Real.sq_sqrt m0.le, inv_mul_cancel₀ m0.ne']
    refine hw ((c : ℂ) • y) e ⟨hJ, hK, n1, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ?_
    · rw [mulVec_smul, hy, smul_comm]
    · rw [mass_smul, c2]
    · have a1 : (2 : ℝ) / K ≤ 2 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have a2 : (n : ℝ) / (8 * K) ≤ n / 24 := by
        apply div_le_div_of_nonneg_left <;> linarith
      have a3 : 2 * (K : ℝ) * sg n = K * n ^ 2 / 2 + K * n := by unfold sg; ring
      rw [a3]
      linarith
    · rw [mulVec_smul, hs.z, smul_zero]
    · rw [mulVec_smul, hs.u, smul_zero]
    · rw [mulVec_smul, hs.d, smul_zero]
    · intro x hx
      have a := h.low x hx
      rw [sub_mulVec, smul_mulVec, one_mulVec, pair_sub, pair_smul, mass_eq]
      have : -(n / (4 * K)) * mass x ≤ (t - e) * mass x :=
        mul_le_mul_of_nonneg_right (by linarith) (mass_nonneg x)
      linarith
  obtain ⟨g, u, u0, us, Hu, gt⟩ := ground_singlet hJ.toCpl h
  have a := use y0 hs hy he
  have b := use u0 us Hu (by linarith)
  have c : 98000 * (K : ℝ) ^ 7 * Real.sqrt (K ^ 3 * n) ≤ n / (16 * K) := by
    rw [le_div_iff₀ (by positivity)]
    unfold Big at hb
    calc _ = 1568000 * (K : ℝ) ^ 8 * Real.sqrt (K ^ 3 * n) := by ring
      _ ≤ _ := hb
  rw [abs_le] at a b
  linarith [a.2, b.1]

theorem Two.step (hK : 3 ≤ K) (n1 : 1 ≤ n) (hb : Big K n) {B : ℝ}
    (hB : ∀ x : (Fin (2 * K) → Fin (n + 1)) → ℂ,
      |pair x ((hj n (mixJ K 1) - hj n (mixJ K 0)) *ᵥ x)| ≤ B * mass x)
    {l l' : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (h0' : 0 ≤ l') (h1' : l' ≤ 1)
    (hl : |l' - l| * B ≤ n / (64 * K)) (h : Two (mixJ K l) n (n / (8 * K))) :
    Two (mixJ K l') n (n / (8 * K)) := by
  have K0 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hJ := mix_nice hK h0 h1
  obtain ⟨t, ht, W, W2, Ws, Wf⟩ := h
  obtain ⟨P, p1, p2, p3, p4⟩ := singlet_proj (K := K) (n := n)
  obtain ⟨W', W2', Ws', Wf'⟩ := squeeze (hj n (mixJ K l)) P (ham_star hJ.toCpl) p1 p2
    (p4 _ hJ.toCpl) (t + n / (8 * K)) (t + n / (16 * K))
    (fun y e y0 yP hy he => nearer hK n1 hb hJ (mix_gap hK h0 h1) ht y0 ((p3 y).mp yP) hy he)
    W W2 (fun x hx => (p3 x).mpr (Ws x hx)) Wf
  have hJ' := mix_nice hK h0' h1'
  obtain ⟨t', ht'⟩ := exists_least (n := n) hK n1 hJ'.toCpl
  have move (x : (Fin (2 * K) → Fin (n + 1)) → ℂ) :
      |pair x (hj n (mixJ K l') *ᵥ x) - pair x (hj n (mixJ K l) *ᵥ x)| ≤ n / (64 * K) * mass x := by
    rw [mix_ham l l', add_mulVec, smul_mulVec, pair_add, pair_smul, add_sub_cancel_left, abs_mul]
    calc _ ≤ |l' - l| * (B * mass x) := mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)
      _ = |l' - l| * B * mass x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hl (mass_nonneg x)
  have tt : t - n / (64 * K) ≤ t' := by
    obtain ⟨y, y0, Hy, yz⟩ := ht'.att
    have a := ht.low y yz
    have b := (abs_le.mp (move y)).1
    rw [Hy, pair_smul, mass_eq] at b
    have m := mass_pos y0
    have : (t - n / (64 * K)) * mass y ≤ t' * mass y := by linarith
    exact le_of_mul_le_mul_right this m
  refine ⟨t', ht', W', W2', fun x hx => (p3 x).mp (Ws' x hx), fun x hx => ?_⟩
  have a := Wf' x hx
  have b := (abs_le.mp (move x)).2
  have m := mass_nonneg x
  have e1 : (n : ℝ) / (16 * K) = 4 * (n / (64 * K)) := by field_simp; norm_num
  have e2 : (n : ℝ) / (8 * K) = 8 * (n / (64 * K)) := by field_simp; norm_num
  have q : 0 ≤ (n : ℝ) / (64 * K) := by positivity
  rw [e1] at a
  rw [e2]
  have : (t + 4 * (n / (64 * K))) * mass x + n / (64 * K) * mass x ≤
      (t' + 8 * (n / (64 * K))) * mass x := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) m
  linarith

theorem not_two_zero (hK : 3 ≤ K) (n1 : 1 ≤ n) : ¬ Two (mixJ K 0) n (n / (8 * K)) := by
  rintro ⟨t, ht, W, W2, Ws, Wf⟩
  have K0 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have hJ := mix_nice hK le_rfl zero_le_one
  have tu := ht.upper hK n1 hJ
  -- a vector of the space with zero alternating coordinate
  obtain ⟨x, hxW, x0, xn⟩ : ∃ x ∈ W, x ≠ 0 ∧ x (neel K n) = 0 := by
    by_contra! hno
    let F : W →ₗ[ℂ] ℂ := (LinearMap.proj (neel K n)).comp W.subtype
    have inj : Function.Injective F := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hne
      exact hno x.1 x.2 (fun e => hne (Subtype.ext e)) hx
    have := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_self] at this
    omega
  have sx := Ws x hxW
  have fx := Wf x hxW
  have m := mass_pos x0
  have sA := fam_spin (d := n + 1) (ev_inj (K := K))
  have sB := fam_spin (d := n + 1) (od_inj (K := K))
  set CA := cas (fam (ev (K := K)) (sz (n + 1))) (fam ev (sp (n + 1))) (fam ev (sm (n + 1))) with hCA
  set L : ℝ := K * n / 2 with hL
  have L1 : 3 / 2 ≤ L := by rw [hL]; nlinarith
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := exists_proj CA sA.cas_h (L * (L + 1))
  have farA (X : Matrix (Fin (2 * K) → Fin (n + 1)) (Fin (2 * K) → Fin (n + 1)) ℂ)
      (hX : ∀ M, fam (ev (K := K)) M * X = X * fam ev M) : CA * X = X * CA := by
    rw [hCA, cas, add_mul, add_mul, mul_add, mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [hX]
    simp only [← Matrix.mul_assoc, hX]
  have PT (M) (hM : CA * fam ev M = fam ev M * CA) :
      P * fam (N := 2 * K) id M = fam (N := 2 * K) id M * P := by
    rw [total, mul_add, add_mul, p5 _ hM, p5 _ (farA _ fun M' => fam_apart ev_od M' M)]
  have Px : P *ᵥ x = 0 := by
    have sP : Singlet (P *ᵥ x) :=
      ⟨by rw [mulVec_mulVec, ← PT _ sA.cas_z, ← mulVec_mulVec, sx.z, mulVec_zero],
        by rw [mulVec_mulVec, ← PT _ sA.cas_u, ← mulVec_mulVec, sx.u, mulVec_zero],
        by rw [mulVec_mulVec, ← PT _ sA.cas_d, ← mulVec_mulVec, sx.d, mulVec_zero]⟩
    refine sP.zero (by rw [← hCA, mulVec_mulVec, p3, smul_mulVec]) ?_
    have col := p4 _ neel_top
    rw [mulVec_single_one] at col
    have row : ∀ y, P (neel K n) y = star ((Pi.single (neel K n) (1 : ℂ) : _ → ℂ) y) := by
      intro y
      rw [← col]
      conv_lhs => rw [← p2]
      rfl
    simp only [mulVec, dotProduct, row]
    rw [Finset.sum_eq_single (neel K n)]
    · simp [xn]
    · intro y _ hy
      simp [Pi.single_eq_of_ne hy]
    · simp
  -- the sublattice spin is not maximal
  have up := sA.upper L (L * (L - 1))
    (fun w a w0 hw => by
      obtain ⟨k, hk⟩ := z_hint (n := n) ev w a w0 hw
      exact ⟨k, by rw [hk, Fintype.card_fin]⟩)
    (CA - ((2 * L : ℝ) : ℂ) • P)
    (by rw [conjTranspose_sub, conjTranspose_smul, p2, sA.cas_h, Complex.star_def,
      Complex.conj_ofReal])
    (by rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, p5 _ sA.cas_u, ← sA.cas_u])
    (by rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, p5 _ sA.cas_z, ← sA.cas_z])
    (fun w k w0 wu wz => by
      have Cw := cas_top (D := fam ev (sm (n + 1))) wu wz
      rw [← hCA] at Cw
      have mw := mass_nonneg w
      have pp : 0 ≤ pair w (P *ᵥ w) := by
        have : pair w (P *ᵥ w) = mass (P *ᵥ w) := by
          conv_lhs => rw [← p1, ← mulVec_mulVec, pair_adj, p2]
          rw [mass_eq]
        rw [this]
        exact mass_nonneg _
      rw [sub_mulVec, smul_mulVec, pair_sub, pair_smul, Cw, pair_smul, mass_eq]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        rw [p4 w (by rw [Cw]; norm_num), mass_eq]
        push_cast
        linarith
      · have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have nn := sA.top_nonneg w0 wu wz
        have : (L - k) * (L - k + 1) ≤ (L - 1) * L :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        have := mul_le_mul_of_nonneg_right this mw
        have := mul_nonneg (by linarith : 0 ≤ 2 * L) pp
        linarith) x
  rw [sub_mulVec, smul_mulVec, Px, smul_zero, sub_zero] at up
  -- the energy
  have en : pair x (hj n (mixJ K 0) *ᵥ x) = -(2 / K * pair x (CA *ᵥ x)) := by
    have j0 : ∀ i j, mixJ K 0 i j = allJ K i j := fun i j => by simp [mixJ]
    have cross : ∑ i : Fin K, ∑ j : Fin K, pair x (exchange (n + 1) (ev i) (od j) *ᵥ x) =
        pair (fam ev (sz (n + 1)) *ᵥ x) (fam od (sz (n + 1)) *ᵥ x) +
        (pair (fam ev (sm (n + 1)) *ᵥ x) (fam od (sm (n + 1)) *ᵥ x) +
          pair (fam ev (sp (n + 1)) *ᵥ x) (fam od (sp (n + 1)) *ᵥ x)) / 2 := by
      have e (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
          pair (fam ev M *ᵥ x) (fam od M *ᵥ x) =
            ∑ i : Fin K, ∑ j : Fin K, pair (atSite (ev i) M *ᵥ x) (atSite (od j) M *ᵥ x) := by
        rw [fam, fam, Matrix.sum_mulVec, Matrix.sum_mulVec, pair_comm, pair_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pair_comm, pair_sum]
      rw [e, e, e]
      simp only [pair_exchange, Finset.sum_add_distrib, ← Finset.sum_div]
    have cc := sA.pair_cas x
    rw [← hCA] at cc
    rw [Singlet.flip sx.z, Singlet.flip sx.u, Singlet.flip sx.d, pair_neg, pair_neg, pair_neg, mass_eq, mass_eq,
      mass_eq] at cross
    have a1 : ∀ a b : Fin K, allJ K (ev a) (ev b) = 0 := fun a b => by simp [allJ, ev]
    have a2 : ∀ a b : Fin K, allJ K (od a) (od b) = 0 := fun a b => by
      rw [allJ, if_pos (by simp only [od]; omega)]
    have a3 : ∀ a b : Fin K, allJ K (ev a) (od b) = 2 / K := fun a b => by
      rw [allJ, if_neg (by simp only [od, ev]; omega)]
    have a4 : ∀ a b : Fin K, allJ K (od a) (ev b) = 2 / K := fun a b => by
      rw [allJ, if_neg (by simp only [od, ev]; omega)]
    have sw : ∑ a : Fin K, ∑ b : Fin K, pair x (exchange (n + 1) (od a) (ev b) *ᵥ x) =
        ∑ i : Fin K, ∑ j : Fin K, pair x (exchange (n + 1) (ev i) (od j) *ᵥ x) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => exchange_symm _ _ _
    rw [pair_hj]
    simp only [j0, sum_two, a1, a2, a3, a4, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      ← Finset.mul_sum]
    rw [sw, cross, cc]
    ring
  have kk : (2 : ℝ) / K * (L * (L - 1)) = K * n ^ 2 / 2 - n := by
    rw [hL]; field_simp
  have low := mul_le_mul_of_nonneg_left up (show (0 : ℝ) ≤ 2 / K by positivity)
  have e3 : (2 : ℝ) / K * (L * (L - 1) * mass x) = (K * n ^ 2 / 2 - n) * mass x := by
    rw [← kk]; ring
  rw [e3] at low
  rw [en] at fx
  have a1 : (2 : ℝ) / K ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have a2 : (n : ℝ) / (8 * K) ≤ n / 24 := by
    apply div_le_div_of_nonneg_left <;> linarith
  have b1 : (t + n / (8 * K)) * mass x < (-(K * n ^ 2 / 2) + n) * mass x :=
    mul_lt_mul_of_pos_right (by linarith) m
  linarith

theorem not_two (hK : 3 ≤ K) (n1 : 1 ≤ n) (hb : Big K n) :
    ¬ Two (mixJ K 1) n (n / (8 * K)) := by
  intro h
  have K0 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  obtain ⟨B, B0, hB⟩ := form_bound (hj n (mixJ K 1) - hj n (mixJ K 0)) (by
    rw [conjTranspose_sub, ham_star (mix_nice hK zero_le_one le_rfl).toCpl,
      ham_star (mix_nice hK le_rfl zero_le_one).toCpl])
  have q : (0 : ℝ) < n / (64 * K) := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (n / (64 * K)))
  have N0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have all : ∀ i : ℕ, i ≤ N → Two (mixJ K (1 - i / N)) n (n / (8 * K)) := by
    intro i
    induction i with
    | zero => intro _; simpa using h
    | succ i ih =>
      intro hi
      have i1 : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
      have i2 : (i : ℝ) ≤ N := by exact_mod_cast (by omega : i ≤ N)
      have r1 : ((i + 1 : ℕ) : ℝ) / N ≤ 1 := (div_le_one N0).mpr i1
      have r2 : (i : ℝ) / N ≤ 1 := (div_le_one N0).mpr i2
      have r3 : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / N := by positivity
      have r4 : (0 : ℝ) ≤ (i : ℝ) / N := by positivity
      refine Two.step hK n1 hb hB (by linarith) (by linarith) (by linarith) (by linarith) ?_
        (ih (by omega))
      have e : 1 - ((i + 1 : ℕ) : ℝ) / N - (1 - i / N) = -(1 / N) := by
        push_cast
        field_simp
        ring
      rw [e, abs_neg, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ N0]
      exact ((div_lt_iff₀ q).mp hN).le
  have := all N le_rfl
  rw [div_self N0.ne', sub_self] at this
  exact not_two_zero hK n1 this

end Chain

end EvenRingLargeSpin

namespace EvenRingLargeSpin

open OMA.S_even_heisenberg_spin_rings_first_excited_triplet Matrix ComplexConjugate

section Final

variable {K n : ℕ}

lemma one_singlet (hK : 3 ≤ K) (n1 : 1 ≤ n) (hb : Big K n) {t : ℝ} (ht : Least (mixJ K 1) n t)
    {g e : ℝ} {u y : (Fin (2 * K) → Fin (n + 1)) → ℂ} (hu : Singlet u) (hy : Singlet y)
    (u0 : u ≠ 0) (y0 : y ≠ 0) (Hu : hj n (mixJ K 1) *ᵥ u = (g : ℂ) • u)
    (Hy : hj n (mixJ K 1) *ᵥ y = (e : ℂ) • y) (hg : g ≤ t) (he : e ≤ t) : e = g := by
  by_contra hne
  have hJ := mix_nice hK zero_le_one le_rfl
  have HH := ham_star (n := n) hJ.toCpl
  set H := hj n (mixJ K 1) with hH
  refine not_two hK n1 hb ⟨t, ht, Submodule.span ℂ (Set.range ![u, y]), ?_, ?_, ?_⟩
  · have li : LinearIndependent ℂ ![u, y] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have h1 := congrArg (fun x => H *ᵥ x) hab
      simp only [mulVec_add, mulVec_smul, Hu, Hy, mulVec_zero] at h1
      have h2 : ((g : ℂ) - e) • (a • u) = 0 := by
        have : ((g : ℂ) - e) • (a • u) =
            a • (g : ℂ) • u + b • (e : ℂ) • y - (e : ℂ) • (a • u + b • y) := by module
        rw [this, h1, hab]; simp
      have gne : (g : ℂ) - e ≠ 0 := fun h => hne (by exact_mod_cast (sub_eq_zero.mp h).symm)
      have a0 := (smul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left gne)).resolve_right u0
      rw [a0, zero_smul, zero_add] at hab
      exact ⟨a0, (smul_eq_zero.mp hab).resolve_right y0⟩
    rw [finrank_span_eq_card li, Fintype.card_fin]
  all_goals
    intro x hx
    rw [show Set.range ![u, y] = {u, y} by simp [Set.pair_comm], Submodule.mem_span_pair] at hx
    obtain ⟨a, b, rfl⟩ := hx
  · exact ⟨by rw [mulVec_add, mulVec_smul, mulVec_smul, hu.z, hy.z]; simp,
      by rw [mulVec_add, mulVec_smul, mulVec_smul, hu.u, hy.u]; simp,
      by rw [mulVec_add, mulVec_smul, mulVec_smul, hu.d, hy.d]; simp⟩
  · have Ha : H *ᵥ (a • u) = (g : ℂ) • (a • u) := by rw [mulVec_smul, Hu, smul_comm]
    have Hb : H *ᵥ (b • y) = (e : ℂ) • (b • y) := by rw [mulVec_smul, Hy, smul_comm]
    have orth : pair (a • u) (b • y) = 0 := by
      have h1 : pair (a • u) (H *ᵥ (b • y)) = pair (H *ᵥ (a • u)) (b • y) := by rw [pair_adj, HH]
      rw [Ha, Hb, pair_smul, smul_pair] at h1
      have : (e - g) * pair (a • u) (b • y) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
    rw [mulVec_add, Ha, Hb, pair_add, pair_smul, pair_smul, pair_comm _ (a • u),
      pair_comm _ (b • y), pair_add, pair_add, mass_add, mass_eq, mass_eq,
      pair_comm (b • y) (a • u), orth]
    have q : 0 ≤ (n : ℝ) / (8 * K) := by positivity
    have := mul_le_mul_of_nonneg_right (by linarith : g ≤ t + n / (8 * K)) (mass_nonneg (a • u))
    have := mul_le_mul_of_nonneg_right (by linarith : e ≤ t + n / (8 * K)) (mass_nonneg (b • y))
    linarith

theorem large (hK : 3 ≤ K) (n1 : 1 ≤ n) (hb : Big K n) :
    ∃ E₀ E₁ : ℝ, IsLeast (levels (2 * K) (n + 1)) E₀ ∧
      IsLeast {E ∈ levels (2 * K) (n + 1) | E₀ < E} E₁ ∧
      Module.finrank ℂ
        (Module.End.eigenspace (Matrix.toLin' (hamiltonian (2 * K) (n + 1))) (E₁ : ℂ)) = 3 ∧
      ∀ v ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian (2 * K) (n + 1))) (E₁ : ℂ),
        (totalSpinSq (2 * K) (n + 1)).mulVec v = (2 : ℂ) • v := by
  have hJ := mix_nice hK zero_le_one le_rfl
  have k1 : 1 ≤ K * n := Nat.mul_pos (by omega) n1
  have lv : levels (2 * K) (n + 1) =
      {E : ℝ | Module.End.HasEigenvalue (toLin' (hj n (mixJ K 1))) (E : ℂ)} := by
    rw [ring_ham (by omega)]; rfl
  rw [← ring_ham (by omega : 0 < K), lv]
  clear lv
  generalize hJJ : mixJ K 1 = J at *
  have one {t : ℝ} (ht : Least J n t)
      {g e : ℝ} {u y : (Fin (2 * K) → Fin (n + 1)) → ℂ} (hu : Singlet u) (hy : Singlet y)
      (u0 : u ≠ 0) (y0 : y ≠ 0) (Hu : hj n J *ᵥ u = (g : ℂ) • u)
      (Hy : hj n J *ᵥ y = (e : ℂ) • y) (hg : g ≤ t) (he : e ≤ t) : e = g := by
    subst hJJ
    exact one_singlet hK n1 hb ht hu hy u0 y0 Hu Hy hg he
  have T := tot_spin (K := K) (n := n)
  obtain ⟨t, v, v0, Hv, vz, vu, vmin, vuniq⟩ := ground (n := n) hJ.toCpl 1 k1
  obtain ⟨g, u, u0, Hu, uz, uu, umin, uuniq⟩ := ground (n := n) hJ.toCpl 0 (Nat.zero_le _)
  have us : Singlet u := by
    have uz' : fam (N := 2 * K) id (sz (n + 1)) *ᵥ u = 0 := by rw [uz]; simp
    refine ⟨uz', uu, eq_zero_of_mass ?_⟩
    rw [T.mass_d, uu, mass_zero, uz']
    simp [pair]
  -- the lowered triplet state lies in the weight-zero sector
  set w := fam (N := 2 * K) id (sm (n + 1)) *ᵥ v with hw
  have wz : fam (N := 2 * K) id (sz (n + 1)) *ᵥ w = (((0 : ℕ) : ℝ) : ℂ) • w := by
    rw [hw, T.down vz]; norm_num
  have wH : hj n J *ᵥ w = (t : ℂ) • w := by
    rw [hw, mulVec_mulVec, ← ham_down hJ.toCpl, ← mulVec_mulVec, Hv, mulVec_smul]
  have wu : fam (N := 2 * K) id (sp (n + 1)) *ᵥ w = (2 : ℂ) • v := by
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
  have mem {e : ℝ} : e ∈ {E : ℝ | Module.End.HasEigenvalue (toLin' (hj n J)) (E : ℂ)} ↔
      ∃ y, y ≠ 0 ∧ hj n J *ᵥ y = (e : ℂ) • y := by
    constructor
    · intro h
      obtain ⟨y, hy⟩ := Module.End.HasEigenvalue.exists_hasEigenvector h
      exact ⟨y, hy.2, by simpa using hy.apply_eq_smul⟩
    · rintro ⟨y, h0, hy⟩
      exact Module.End.hasEigenvalue_of_hasEigenvector (x := y)
        ⟨Module.End.mem_eigenspace_iff.mpr (by rw [toLin'_apply, hy]), h0⟩
  have low {e : ℝ} (he : e ∈ {E : ℝ | Module.End.HasEigenvalue (toLin' (hj n J)) (E : ℂ)}) : e = g ∨ t ≤ e := by
    obtain ⟨y, y0, hy⟩ := mem.mp he
    let W := Module.End.eigenspace (toLin' (hj n J)) (e : ℂ)
    have hW (x) : x ∈ W ↔ hj n J *ᵥ x = (e : ℂ) • x := by
      rw [Module.End.mem_eigenspace_iff, toLin'_apply]
    obtain ⟨x, xW, x0, hx⟩ := reach W ⟨y, (hW y).mpr hy, y0⟩
      (fun x hx => by
        rw [hW] at hx ⊢
        rw [mulVec_mulVec, ← ham_up, ← mulVec_mulVec, hx, mulVec_smul])
      (fun x hx => by
        rw [hW] at hx ⊢
        rw [mulVec_mulVec, ← ham_down hJ.toCpl, ← mulVec_mulVec, hx, mulVec_smul])
    rw [hW] at xW
    rcases hx with hx | hx
    · right
      have h := vmin x hx
      rw [xW, pair_smul, mass_eq] at h
      exact le_of_mul_le_mul_right h (mass_pos x0)
    · rcases le_or_gt t e with h | h
      · exact Or.inr h
      · exact Or.inl (one ⟨vmin, v, v0, Hv, vz⟩ us hx u0 x0 Hu xW gt.le h.le)
  obtain ⟨f1, f2⟩ := triplet hJ.toCpl v0 Hv vz vu vuniq fun y hy ys => by
    by_contra y0
    exact gt.ne (one ⟨vmin, v, v0, Hv, vz⟩ us ys u0 y0 Hu hy gt.le le_rfl).symm
  refine ⟨g, t, ⟨mem.mpr ⟨u, u0, Hu⟩, ?_⟩, ⟨⟨mem.mpr ⟨v, v0, Hv⟩, gt⟩, ?_⟩, f1, f2⟩
  · intro e he
    rcases low he with h | h
    · exact h.ge
    · exact gt.le.trans h
  · rintro e ⟨he, hge⟩
    rcases low he with h | h
    · exact absurd h hge.ne'
    · exact h


lemma big_of (hK : 3 ≤ K) (h : (2 * K) ^ 28 ≤ n + 1) : Big K n := by
  have K0 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have h' : (2 * K : ℝ) ^ 28 ≤ n + 1 := by exact_mod_cast h
  have k9 : (19683 : ℝ) ≤ (K : ℝ) ^ 9 := by
    calc (19683 : ℝ) = 3 ^ 9 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) K0 9
  have k19 : (1 : ℝ) ≤ (K : ℝ) ^ 19 := one_le_pow₀ (by linarith)
  have e : (2 * K : ℝ) ^ 28 = 268435456 * (K ^ 9 * K ^ 19) := by ring
  have a : 2458624000000 * (K : ℝ) ^ 19 ≤ n := by
    have := mul_le_mul_of_nonneg_right k9 (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 19)
    rw [e] at h'
    linarith
  unfold Big
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  apply le_of_sq_le_sq _ n0
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc _ = 2458624000000 * (K : ℝ) ^ 19 * n := by ring
    _ ≤ n * n := mul_le_mul_of_nonneg_right a n0
    _ = _ := by ring

/-- The claim for every even ring with at least six sites and at least `N ^ 28` states per site. -/
theorem even_large (N d : ℕ) (hN : 6 ≤ N) (he : Even N) (hd : N ^ 28 ≤ d) :
    ∃ E₀ E₁ : ℝ, IsLeast (levels N d) E₀ ∧ IsLeast {E ∈ levels N d | E₀ < E} E₁ ∧
      Module.finrank ℂ
        (Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ)) = 3 ∧
      ∀ v ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E₁ : ℂ),
        (totalSpinSq N d).mulVec v = (2 : ℂ) • v := by
  obtain ⟨K, hK⟩ := he
  obtain rfl : N = 2 * K := by omega
  have two : 2 ≤ (2 * K) ^ 28 := by
    calc 2 ≤ 2 * K := by omega
      _ = (2 * K) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact large (by omega) (by omega) (big_of (by omega) hd)

end Final

end EvenRingLargeSpin

theorem OMA.solution : OMA.R_even_heisenberg_spin_rings_first_excited_triplet_R3.H1 :=
  EvenRingLargeSpin.even_large
