import OMAReductions.R_heisenberg_odd_ring_first_excited_state_R2
import Mathlib

/-!
Support of the second distinct energy level of an odd Heisenberg ring

For odd N ≥ 7 and even d ≥ 2, the two lowest distinct levels E₀ < E₁ exist.
Put L = d−1. Every vector at E₁ vanishes on each product state for which
4(w+1) < (N−1)L holds with w the sum of the indices or the sum of their
complements in L. The proof works for every d ≥ 2.

Scope
This proves H1. It does not establish H2 or the full conjecture about the
dimension, total spin and momentum multiplicities at E₁.

Credit
J. Schnack (2000, arXiv cond-mat/0006317, §II) conjectured the degeneracy,
spin and momenta in question. H.-J. Schmidt, Linear energy bounds for
Heisenberg spin systems (2002, arXiv cond-mat/0203270, Theorem 1, eq. 27),
proved a fixed-magnon bound. For this ring the coupling matrix has row sum 2
and least eigenvalue j_min ≥ −2. With C = NL²/2 his bound already gives
E ≥ C − Lw(2 − j_min) ≥ C − 4Lw at fixed index sum w, and spin reversal
gives the same estimate for the complementary sum. We prove the weaker
inequality directly from the spin matrices. No priority is claimed.

Outline
Restrict an eigenvector to one index sum and complete a square on each edge.
This bounds the energy below by C − 4Lw for either choice of w.
An alternating product state bounds E₀ above by C − (N−1)L².
Choose a ground vector in the smallest index sum occurring at E₀.
Local raising gives a nonzero trial vector orthogonal to the whole ground space.
At a site maximizing its norm, the two incident edges give a gap bound of 4L.
The spectral estimates ensure both levels exist and exclude the stated sums at E₁.
-/

namespace OddRing

open OMA.S_heisenberg_odd_ring_first_excited_state Matrix ComplexConjugate

variable {N d : ℕ}

def count (x : Fin N → Fin d) : ℕ := ∑ i, (x i).val

noncomputable def height (N d : ℕ) : ℝ := N * ((d : ℝ) - 1) ^ 2 / 2

noncomputable def edge (d : ℕ) (i j : Fin N) :=
  (2 : ℂ) • exchange d i j

lemma rot_ne (hN : 7 ≤ N) (i : Fin N) : i ≠ finRotate N i := by
  have : NeZero N := ⟨by omega⟩
  have hone : (1 : Fin N).val = 1 := by
    change 1 % N = 1
    exact Nat.mod_eq_of_lt (by omega)
  intro h
  have he := congrArg Fin.val h
  rw [finRotate_apply, Fin.val_add, hone] at he
  by_cases hlt : i.val + 1 < N
  · rw [Nat.mod_eq_of_lt hlt] at he
    omega
  · rw [show i.val + 1 = N by omega, Nat.mod_self] at he
    omega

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

lemma edge_form (d : ℕ) (i j : Fin N) (h : i ≠ j) :
    edge d i j =
    (2 : ℂ) • (atSite i (sz d) * atSite j (sz d)) +
    (atSite i (sm d) * atSite j (sp d) + atSite j (sm d) * atSite i (sp d)) := by
  rw [edge, exchange, smul_add, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
    one_smul, site_comm i j h (sp d) (sm d), add_comm (atSite j (sm d) * _)]

lemma ham_sum (N d : ℕ) : hamiltonian N d = ∑ i, edge d i (finRotate N i) := by
  rw [hamiltonian, Finset.smul_sum]
  rfl

lemma herm (hN : 7 ≤ N) (d : ℕ) : (hamiltonian N d).IsHermitian := by
  have hz : (sz d)ᴴ = sz d := by
    ext a b
    have htwo : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two, _root_.map_add, map_one]
    simp [sz, diagonal_apply, eq_comm]
    split_ifs <;> simp_all
  change (hamiltonian N d)ᴴ = _
  rw [ham_sum, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [edge_form d i _ (rot_ne hN i), conjTranspose_add, conjTranspose_add,
    conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    site_star, site_star, site_star, site_star, site_star, site_star, hz,
    site_comm _ _ (rot_ne hN i).symm (sz d) (sz d)]
  simp only [sm, conjTranspose_conjTranspose, star_ofNat]
  rw [add_comm (atSite (finRotate N i) _ * _)]

def occ (b : Bool) (a : Fin d) := if b then d - 1 - a.val else a.val

def weight (b : Bool) (x : Fin N → Fin d) := ∑ i, occ b (x i)

noncomputable def up (b : Bool) (d : ℕ) := if b then sm d else sp d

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

lemma up_sq (b : Bool) (d : ℕ) : (up b d)ᴴ * up b d =
    diagonal (fun a => (occ b a : ℂ) * (d - (occ b a : ℂ))) := by
  cases b
  · exact sp_sq d
  · change (sm d)ᴴ * sm d = _
    rw [show (sm d)ᴴ = sp d by simp [sm], sm_sq]
    congr 1
    funext a
    simp only [occ, if_true, Nat.cast_sub (show a.val ≤ d - 1 by omega),
      Nat.cast_sub (show 1 ≤ d from Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt), Nat.cast_one]
    ring

lemma weight_step (i : Fin N) (x y : Fin N → Fin d)
    (h : ∀ k, k ≠ i → x k = y k) (hi : (x i).val + 1 = (y i).val) :
    count x + 1 = count y := by
  unfold count
  rw [← Finset.add_sum_erase _ (fun j => (x j).val) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => (y j).val) (Finset.mem_univ i)]
  have he : (∑ j ∈ Finset.univ.erase i, (x j).val) =
      ∑ j ∈ Finset.univ.erase i, (y j).val :=
    Finset.sum_congr rfl fun j hj => congrArg Fin.val (h j (Finset.mem_erase.mp hj).1)
  rw [he]
  omega

lemma raise_step (i : Fin N) (x y : Fin N → Fin d)
    (h : atSite i (sp d) x y ≠ 0) : count x + 1 = count y := by
  simp only [atSite, of_apply, sp] at h
  split at h
  next hs =>
    split at h
    next he => exact weight_step i x y hs he.symm
    next => contradiction
  next => contradiction

lemma hop_zero (i j : Fin N) (x y : Fin N → Fin d) (h : count x ≠ count y) :
    (atSite i (sm d) * atSite j (sp d)) x y = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : atSite j (sp d) z y = 0
  · rw [hz, mul_zero]
  have hi : atSite i (sp d) z x = 0 := by
    by_contra hn
    exact h ((raise_step i z x hn).symm.trans (raise_step j z y hz))
  rw [sm, ← site_star, conjTranspose_apply, hi, star_zero, zero_mul]

lemma ham_zero (hN : 7 ≤ N) (x y : Fin N → Fin d) (h : count x ≠ count y) :
    hamiltonian N d x y = 0 := by
  have hn : x ≠ y := fun he => h (congrArg count he)
  rw [ham_sum, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [edge_form d _ _ (rot_ne hN i), Matrix.add_apply, Matrix.add_apply, hop_zero _ _ x y h,
    hop_zero _ _ x y h, sz, site_diag, site_diag, diagonal_mul_diagonal]
  simp [hn]

def slice (a : ℕ) (v : (Fin N → Fin d) → ℂ) := fun x => if count x = a then v x else 0

lemma slice_eig (hN : 7 ≤ N) (a : ℕ) (v : (Fin N → Fin d) → ℂ) (z : ℂ)
    (h : hamiltonian N d *ᵥ v = z • v) : hamiltonian N d *ᵥ slice a v = z • slice a v := by
  funext x
  change (∑ y, hamiltonian N d x y * slice a v y) = z * slice a v x
  by_cases hx : count x = a
  · rw [show slice a v x = v x by simp [slice, hx]]
    refine Eq.trans ?_ (congrFun h x)
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : count y = a
    · simp [slice, hy]
    · simp only [ham_zero hN x y (by omega), zero_mul]
  · rw [show slice a v x = 0 by simp [slice, hx], mul_zero]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : count y = a
    · rw [ham_zero hN x y (by omega), zero_mul]
    · simp [slice, hy]

lemma flip_weight (x : Fin N → Fin d) :
    weight true x + count x = N * (d - 1) := by
  rw [weight, count, ← Finset.sum_add_distrib]
  have he (i : Fin N) : occ true (x i) + (x i).val = d - 1 := by
    simp only [occ, if_true]
    omega
  simp [he]

noncomputable def floorEdge (b : Bool) (a c : Fin d) : ℝ :=
  ((d : ℝ) - 1) ^ 2 / 2 - 2 * ((d : ℝ) - 1) * (occ b a + (occ b c : ℝ)) +
    (occ b a + (occ b c : ℝ)) * (occ b a + (occ b c : ℝ) - 1)

lemma edge_scalar (b : Bool) (a c : Fin d) :
    2 * ((((d : ℂ) - 1) / 2 - a.val) * (((d : ℂ) - 1) / 2 - c.val)) =
      (floorEdge b a c : ℂ) + (occ b a : ℂ) * (d - (occ b a : ℂ)) +
       (occ b c : ℂ) * (d - (occ b c : ℂ)) := by
  cases b <;> simp only [floorEdge, occ, if_true, Bool.false_eq_true, if_false] <;>
    push_cast [Nat.cast_sub (show a.val ≤ d - 1 by omega),
      Nat.cast_sub (show c.val ≤ d - 1 by omega), Nat.cast_sub (show 1 ≤ d from Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)] <;> ring

lemma square_edge (b : Bool) (d : ℕ) (i j : Fin N) (h : i ≠ j) :
    edge d i j =
    diagonal (fun x => (floorEdge b (x i) (x j) : ℂ)) +
    (atSite i (up b d) + atSite j (up b d))ᴴ * (atSite i (up b d) + atSite j (up b d)) := by
  have hoff : atSite i (sm d) * atSite j (sp d) + atSite j (sm d) * atSite i (sp d) =
      atSite i (up b d)ᴴ * atSite j (up b d) + atSite j (up b d)ᴴ * atSite i (up b d) := by
    cases b
    · rfl
    · simp only [up, if_true, sm, conjTranspose_conjTranspose]
      rw [site_comm i j h (sp d) _, site_comm j i h.symm (sp d) _, add_comm]
  rw [edge_form d i j h, hoff, conjTranspose_add, site_star, site_star, add_mul, mul_add,
    mul_add, site_prod i, site_prod j, up_sq, site_diag, site_diag]
  have he :
      (2 : ℂ) • (atSite i (sz d) * atSite j (sz d)) =
      diagonal (fun x => (floorEdge b (x i) (x j) : ℂ)) +
      diagonal (fun x : Fin N → Fin d => (occ b (x i) : ℂ) * (d - (occ b (x i) : ℂ))) +
      diagonal (fun x : Fin N → Fin d => (occ b (x j) : ℂ) * (d - (occ b (x j) : ℂ))) := by
    rw [sz, site_diag, site_diag, diagonal_mul_diagonal]
    ext x y
    by_cases hxy : x = y
    · subst y
      simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, diagonal_apply_eq]
        using edge_scalar b (x i) (x j)
    · simp [hxy]
  rw [he]
  abel

lemma floor_sum (b : Bool) (x : Fin N → Fin d) :
    height N d - 4 * ((d : ℝ) - 1) * weight b x ≤
    ∑ i : Fin N, floorEdge b (x i) (x (finRotate N i)) := by
  have he : (∑ i, (occ b (x (finRotate N i)) : ℝ)) = ∑ i, (occ b (x i) : ℝ) :=
    Equiv.sum_comp (finRotate N) (fun i => (occ b (x i) : ℝ))
  let f (i : Fin N) : ℝ := ((d : ℝ) - 1) ^ 2 / 2 -
    2 * ((d : ℝ) - 1) * (occ b (x i) + (occ b (x (finRotate N i)) : ℝ))
  calc
    _ = ∑ i, f i := by
      unfold f height weight
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, he]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => le_add_of_nonneg_right ?_
      let k := occ b (x i) + occ b (x (finRotate N i))
      have hh : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
        by_cases hk : k = 0
        · simp [hk]
        · exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk))
      simpa [k] using hh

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

lemma sector_bound (hN : 7 ≤ N) (x : Fin N → Fin d) (e : ℝ)
    (v : (Fin N → Fin d) → ℂ) (hv : hamiltonian N d *ᵥ v = (e : ℂ) • v)
    (hx : v x ≠ 0) (b : Bool) :
    height N d - 4 * ((d : ℝ) - 1) * weight b x ≤ e := by
  let w := slice (count x) v
  have hw : w ≠ 0 := fun h => hx (by simpa [w, slice] using congrFun h x)
  apply le_of_mul_le_mul_right _ (mass_pos hw)
  have he : e * mass w = pair w (hamiltonian N d *ᵥ w) := by
    rw [slice_eig hN _ _ _ hv, pair_smul, mass_eq]
  rw [he, ham_sum, Matrix.sum_mulVec, pair_sum]
  let f (i : Fin N) (y : Fin N → Fin d) := floorEdge b (y i) (y (finRotate N i))
  calc
    _ ≤ ∑ y, (∑ i, f i y) * Complex.normSq (w y) := by
      rw [mass, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : count y = count x
      · have hw' : weight b y = weight b x := by
          cases b
          · exact hy
          · have := flip_weight x
            have := flip_weight y
            omega
        rw [← hw']
        exact mul_le_mul_of_nonneg_right (floor_sum b y) (Complex.normSq_nonneg _)
      · simp [w, slice, hy]
    _ = ∑ i, ∑ y, f i y * Complex.normSq (w y) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [square_edge b d i _ (rot_ne hN i), Matrix.add_mulVec, pair_add,
        ← Matrix.mulVec_mulVec, pair_star, mass_eq, pair_diag]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

section Spectral

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma unit_pair (V : Matrix ι ι ℂ) (hu : Vᴴ * V = 1) (v : ι → ℂ) :
    mass (V *ᵥ v) = mass v := by
  rw [← mass_eq, ← pair_star, Matrix.mulVec_mulVec, hu, one_mulVec, mass_eq]

lemma spectral_lower (H : Matrix ι ι ℂ) (hh : H.IsHermitian) (v : ι → ℂ) (c : ℝ)
    (hc : ∀ e : ℝ, e < c → ∀ u, H *ᵥ u = (e : ℂ) • u → star u ⬝ᵥ v = 0) :
    c * mass v ≤ pair v (H *ᵥ v) := by
  let V : Matrix ι ι ℂ := (hh.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ
  have hv : Vᴴ * V = 1 := by
    unfold V; rw [conjTranspose_conjTranspose]
    exact hh.eigenvectorUnitary.property.2
  have hv' : V * Vᴴ = 1 := by
    unfold V
    rw [conjTranspose_conjTranspose]
    exact hh.eigenvectorUnitary.property.1
  have hf : H = Vᴴ * diagonal (fun i => (hh.eigenvalues i : ℂ)) * V := by
    unfold V
    rw [conjTranspose_conjTranspose]
    exact hh.spectral_theorem
  conv_rhs => rw [hf, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pair_star, pair_diag]
  rw [← unit_pair V hv v, mass, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases le_or_gt c (hh.eigenvalues i) with h | h
  · exact mul_le_mul_of_nonneg_right h (Complex.normSq_nonneg _)
  let u := Vᴴ *ᵥ Pi.single i (1 : ℂ)
  have hdiag : diagonal (fun k => (hh.eigenvalues k : ℂ)) *ᵥ Pi.single i 1 =
      (hh.eigenvalues i : ℂ) • (Pi.single i (1 : ℂ)) := by
    funext k
    by_cases hk : k = i <;> simp [mulVec_diagonal, hk]
  have hu : H *ᵥ u = (hh.eigenvalues i : ℂ) • u := by
    unfold u
    conv_lhs => rw [hf]
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ V, hv', one_mulVec,
      ← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_smul]
  have hz := hc _ h u hu
  unfold u at hz
  rw [Matrix.star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec] at hz
  have hz' : (V *ᵥ v) i = 0 := by simpa using hz
  simp [hz']

end Spectral

noncomputable def alt (N d : ℕ) (hd : 2 ≤ d) (i : Fin N) : Fin d :=
  if i.val % 2 = 0 then ⟨0, by omega⟩ else ⟨d-1, by omega⟩

lemma alt_energy (hN : 7 ≤ N) (ho : Odd N) (hd : 2 ≤ d) :
    hamiltonian N d (alt N d hd) (alt N d hd) =
      ((height N d - (N - 1 : ℝ) * ((d : ℝ) - 1) ^ 2 : ℝ) : ℂ) := by
  have : NeZero N := ⟨by omega⟩
  have hone : (1 : Fin N).val = 1 := by
    change 1 % N = 1
    exact Nat.mod_eq_of_lt (by omega)
  let k : Fin N := ⟨N-1, by omega⟩
  let L : ℂ := d - 1
  rw [ham_sum, Matrix.sum_apply]
  have he (i : Fin N) : edge d i (finRotate N i) (alt N d hd) (alt N d hd) =
      (if i = k then L^2 else 0) - L^2 / 2 := by
    rw [edge_form d i _ (rot_ne hN i), Matrix.add_apply, Matrix.add_apply, sz,
      site_diag, site_diag, diagonal_mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      diagonal_apply_eq, site_other i _ (rot_ne hN i), site_other _ i (rot_ne hN i).symm]
    have hrot : (finRotate N i).val = if i = k then 0 else i.val + 1 := by
      rw [finRotate_apply, Fin.val_add, hone]
      split
      next h =>
        rw [h, show k.val + 1 = N by dsimp [k]; omega, Nat.mod_self]
      next h =>
        exact Nat.mod_eq_of_lt (by have : i.val ≠ k.val := fun he => h (Fin.ext he); dsimp [k] at this; omega)
    have hsp (a : Fin d) : sp d a a = 0 := by simp [sp]
    simp only [hsp, mul_zero, ite_self, add_zero, alt, hrot, L]
    obtain ⟨m, hm⟩ := ho
    have hk : k.val = N - 1 := rfl
    split_ifs <;> try (exfalso; omega)
    all_goals
      simp only [Nat.cast_zero, Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
      ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  simp [height, L]
  ring

noncomputable def space (N d : ℕ) (e : ℝ) :=
  Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (e : ℂ)

lemma has_level (e : ℝ) {v : (Fin N → Fin d) → ℂ} (hne : v ≠ 0)
    (hv : hamiltonian N d *ᵥ v = (e : ℂ) • v) : e ∈ levels N d := by
  apply Module.End.hasEigenvalue_iff.mpr
  intro h
  have he : v ∈ space N d e := Module.End.mem_eigenspace_iff.mpr hv
  rw [space, h] at he
  exact hne he

lemma ground_upper (hN : 7 ≤ N) (ho : Odd N) (hd : 2 ≤ d)
    {g : ℝ} (hg : ∀ e ∈ levels N d, g ≤ e) :
    g ≤ height N d - (N - 1 : ℝ) * ((d : ℝ) - 1) ^ 2 := by
  let x := alt N d hd
  let v : (Fin N → Fin d) → ℂ := Pi.single x 1
  have he := spectral_lower _ (herm hN d) v g (by
    intro e he u hu
    by_cases hn : u = 0
    · simp [hn]
    · exact (he.not_ge (hg e (has_level _ hn hu))).elim)
  have hs : star v = v := by
    funext y
    by_cases h : y = x <;> simp [v, h]
  have hm : mass v = 1 := by
    rw [← mass_eq, pair, hs]
    simp [v]
  rw [hm, mul_one, pair, hs] at he
  unfold v at he
  rw [Matrix.mulVec_single_one, single_dotProduct, one_mul] at he
  change g ≤ (hamiltonian N d (alt N d hd) (alt N d hd)).re at he
  rwa [alt_energy hN ho hd, Complex.ofReal_re] at he

lemma z_raise (i : Fin N) (d : ℕ) :
    atSite i (sz d) * atSite i (sp d) - atSite i (sp d) * atSite i (sz d) = atSite i (sp d) := by
  rw [site_prod, site_prod]
  ext x y
  simp only [Matrix.sub_apply, atSite, of_apply, sz, diagonal_mul, mul_diagonal, sp]
  by_cases k : (y i).val = (x i).val + 1
  · have he : ((y i).val : ℂ) = (x i).val + 1 := by exact_mod_cast k
    simp only [if_pos k, he]
    split_ifs <;> ring
  · simp [k]

lemma f_raise (i : Fin N) (d : ℕ) :
    atSite i (sm d) * atSite i (sp d) - atSite i (sp d) * atSite i (sm d) =
      -(atSite i (sz d) + atSite i (sz d)) := by
  rw [site_prod, site_prod, sp_sq, sm_sq, sz, site_diag, site_diag, site_diag]
  ext x y
  by_cases h : x = y
  · subst y
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, diagonal_apply_eq]
    ring
  · simp [h]

lemma edge_swap (i j : Fin N) (h : i ≠ j) (d : ℕ) : edge d i j = edge d j i := by
  rw [edge_form d i j h, edge_form d j i h.symm, site_comm i j h (sz d) (sz d),
    add_comm (atSite i (sm d) * _)]

noncomputable def kick (d : ℕ) (i j : Fin N) :=
  atSite j (sz d) * atSite i (sp d) - atSite i (sz d) * atSite j (sp d)

lemma edge_kick (i j : Fin N) (h : i ≠ j) (d : ℕ) :
    edge d i j * atSite i (sp d) - atSite i (sp d) * edge d i j =
    kick d i j + kick d i j := by
  have hr (A B R : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
      (hab : B * R = R * B) :
      A * B * R - R * (A * B) = (A * R - R * A) * B := by
    rw [mul_assoc, hab, sub_mul, mul_assoc, mul_assoc]
  have hz := hr (atSite i (sz d)) _ _ (site_comm j i h.symm (sz d) (sp d))
  have hf := hr (atSite i (sm d)) _ _ (site_comm j i h.symm (sp d) (sp d))
  have hp := hr (atSite i (sp d)) _ _ (site_comm j i h.symm (sm d) (sp d))
  rw [z_raise, site_comm i j h (sp d) (sz d)] at hz
  rw [f_raise, neg_mul, add_mul] at hf
  rw [sub_self, zero_mul] at hp
  rw [edge_form d i j h, site_comm j i h.symm (sm d) (sp d),
    ← one_add_one_eq_two, add_smul, one_smul, kick]
  simp only [add_mul, mul_add]
  rw [sub_eq_iff_eq_add.mp hz, sub_eq_iff_eq_add.mp hf, sub_eq_iff_eq_add.mp hp]
  abel

lemma edge_far (i j k : Fin N) (h : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) (d : ℕ) :
    edge d i j * atSite k (sp d) - atSite k (sp d) * edge d i j = 0 := by
  have hc (A B : Matrix (Fin d) (Fin d) ℂ) :
      atSite i A * atSite j B * atSite k (sp d) = atSite k (sp d) * (atSite i A * atSite j B) := by
    rw [mul_assoc, site_comm j k hj, ← mul_assoc, site_comm i k hi, mul_assoc]
  rw [edge_form d i j h, site_comm j i h.symm (sm d) (sp d)]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hc, sub_self]

lemma ham_kick (hN : 7 ≤ N) (d : ℕ) (i : Fin N) :
    hamiltonian N d * atSite i (sp d) - atSite i (sp d) * hamiltonian N d =
    (kick d i (finRotate N i) + kick d i (finRotate N i)) +
      (kick d i ((finRotate N).symm i) + kick d i ((finRotate N).symm i)) := by
  rw [ham_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  let f := fun j => kick d i j + kick d i j
  have ha : (∑ j, if j = i then f (finRotate N j) else 0) = f (finRotate N i) := by simp
  have hb : (∑ j, if finRotate N j = i then f j else 0) = f ((finRotate N).symm i) := by
    simp only [← Equiv.eq_symm_apply]
    simp
  change _ = f (finRotate N i) + f ((finRotate N).symm i)
  rw [← ha, ← hb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j
    rw [if_pos rfl, if_neg (rot_ne hN i).symm, add_zero, edge_kick _ _ (rot_ne hN i)]
  rw [if_neg h, zero_add]
  split
  next he =>
    subst i
    rw [edge_swap _ _ (rot_ne hN j), edge_kick _ _ (rot_ne hN j).symm]
  next he => exact edge_far _ _ _ (rot_ne hN j) h he d

lemma z_pair (i : Fin N) (v w : (Fin N → Fin d) → ℂ) :
    |pair v (atSite i (sz d) *ᵥ w)| ≤ ((d : ℝ) - 1) / 4 * (mass v + mass w) := by
  rw [sz, site_diag, pair, dotProduct, Complex.re_sum, mass, mass, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  let z : ℝ := ((d : ℝ) - 1) / 2 - (x i).val
  have hZ : |z| ≤ ((d : ℝ) - 1) / 2 := by
    have he : ((x i).val : ℝ) + 1 ≤ d := by exact_mod_cast (x i).isLt
    dsimp [z]
    exact abs_le.mpr ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) (x i).val]⟩
  have he : (((d : ℂ) - 1) / 2 - (x i).val) = (z : ℂ) := by simp [z]
  rw [Matrix.mulVec_diagonal, he, mul_left_comm, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, abs_mul]
  have hcross : |(star v x * w x).re| ≤ (Complex.normSq (v x) + Complex.normSq (w x)) / 2 := by
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg ((v x).re + (w x).re), sq_nonneg ((v x).im + (w x).im)]
    · nlinarith [sq_nonneg ((v x).re - (w x).re), sq_nonneg ((v x).im - (w x).im)]
  exact (mul_le_mul hZ hcross (abs_nonneg _) ((abs_nonneg z).trans hZ)).trans_eq (by ring)

lemma kick_bound (hd : 2 ≤ d) (v : (Fin N → Fin d) → ℂ) (i j : Fin N)
    (h : mass (atSite j (sp d) *ᵥ v) ≤ mass (atSite i (sp d) *ᵥ v)) :
    pair (atSite i (sp d) *ᵥ v) (kick d i j *ᵥ v) ≤
      ((d : ℝ) - 1) * mass (atSite i (sp d) *ᵥ v) := by
  let u := atSite i (sp d) *ᵥ v
  let w := atSite j (sp d) *ᵥ v
  rw [kick, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pair_sub]
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (d : ℝ) - 1 by
    exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ d by omega)))
  linarith only [(abs_le.mp (z_pair j u u)).2, (abs_le.mp (z_pair i u w)).1, hh]

lemma raised_positive (v : (Fin N → Fin d) → ℂ) (x : Fin N → Fin d)
    (hx : v x ≠ 0) (hp : 0 < count x) : ∃ i, atSite i (sp d) *ᵥ v ≠ 0 := by
  have hex : ∃ i, (x i).val ≠ 0 := by
    by_contra! he
    simp [count, he] at hp
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, fun h => ?_⟩
  have hz : (atSite i (sm d) * atSite i (sp d)) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  rw [site_prod, sp_sq, site_diag] at hz
  have ht := congrFun hz x
  rw [Matrix.mulVec_diagonal, Pi.zero_apply] at ht
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hi)
    (sub_ne_zero.mpr (by exact_mod_cast (x i).isLt.ne'))) hx ht

lemma extremal (hN : 7 ≤ N) (ho : Odd N) (hd : 2 ≤ d) {g : ℝ}
    (hg : IsLeast (levels N d) g) :
    ∃ v : (Fin N → Fin d) → ℂ, hamiltonian N d *ᵥ v = (g : ℂ) • v ∧
      (∃ i, atSite i (sp d) *ᵥ v ≠ 0) ∧
      ∀ i, ∀ u, hamiltonian N d *ᵥ u = (g : ℂ) • u →
        star u ⬝ᵥ (atSite i (sp d) *ᵥ v) = 0 := by
  classical
  let S := Finset.univ.filter (fun x : Fin N → Fin d => ∃ w ∈ space N d g, w x ≠ 0)
  have hS : S.Nonempty := by
    have hne : space N d g ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hg.1
    have hwit : ∃ w ∈ space N d g, w ≠ 0 := by
      by_contra! hz
      apply hne
      refine le_antisymm ?_ bot_le
      intro w hw
      change w = 0
      exact hz w hw
    obtain ⟨w, hw, hn⟩ := hwit
    have hex : ∃ x, w x ≠ 0 := by
      by_contra! he
      exact hn (funext he)
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hx⟩⟩
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image S count hS
  obtain ⟨w, hw, hwx⟩ := (Finset.mem_filter.mp hx).2
  have hw' : hamiltonian N d *ᵥ w = (g : ℂ) • w := Module.End.mem_eigenspace_iff.mp hw
  have hp : 0 < count x := by
    by_contra! hh
    have he := sector_bound hN x g w hw' hwx false
    change height N d - 4 * ((d : ℝ) - 1) * count x ≤ g at he
    rw [Nat.eq_zero_of_le_zero hh, Nat.cast_zero, mul_zero, sub_zero] at he
    have hL : (1 : ℝ) < d := by exact_mod_cast hd
    have hk : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    exact (sub_lt_self _ (mul_pos (sub_pos.mpr hk) (sq_pos_of_pos (sub_pos.mpr hL)))).not_ge
      (he.trans (ground_upper hN ho hd (fun _ h => hg.2 h)))
  refine ⟨slice (count x) w, slice_eig hN _ w _ hw',
    raised_positive _ x (by simpa [slice] using hwx) hp, ?_⟩
  intro i u hu
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : u y = 0
  · simp [hy]
  have hle := hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u,
    Module.End.mem_eigenspace_iff.mpr hu, hy⟩)
  refine mul_eq_zero.mpr (Or.inr ?_)
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : atSite i (sp d) y z = 0
  · simp [hz]
  have hs := raise_step i y z hz
  have hn : count z ≠ count x := by omega
  simp [slice, hn]

lemma gap (hN : 7 ≤ N) (ho : Odd N) (hd : 2 ≤ d) {g t : ℝ}
    (hg : IsLeast (levels N d) g) (ht : ∀ e ∈ levels N d, g < e → t ≤ e) :
    t ≤ g + 4 * ((d : ℝ) - 1) := by
  obtain ⟨v, hv, ⟨j, hj⟩, horth⟩ := extremal hN ho hd hg
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin N => mass (atSite k (sp d) *ᵥ v)) ⟨j, Finset.mem_univ _⟩
  let w := atSite i (sp d) *ᵥ v
  have hpos : 0 < mass w := (mass_pos hj).trans_le (hmax j (Finset.mem_univ _))
  have hl := spectral_lower _ (herm hN d) w t (by
    intro e he u hu
    by_cases hn : u = 0
    · simp [hn]
    have hel := has_level _ hn hu
    rcases (hg.2 hel).eq_or_lt with h | h
    · subst e
      exact horth i u hu
    · exact (he.not_ge (ht e hel h)).elim)
  have he := congrArg (fun A => pair w (A *ᵥ v)) (ham_kick hN d i)
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul,
    pair_sub, pair_smul] at he
  simp only [Matrix.add_mulVec, pair_add] at he
  have hb (k : Fin N) := kick_bound hd v i k (hmax k (Finset.mem_univ _))
  apply le_of_mul_le_mul_right _ hpos
  unfold w at *
  rw [mass_eq] at he
  linarith only [he, hl, hb (finRotate N i), hb ((finRotate N).symm i)]

lemma least_in (hN : 7 ≤ N) (S : Set ℝ) (hs : S ⊆ levels N d) (hn : S.Nonempty) :
    ∃ e, IsLeast S e := by
  classical
  let hh := herm hN d
  let V : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
    (hh.eigenvectorUnitary : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)ᴴ
  let D := diagonal (fun i => (hh.eigenvalues i : ℂ))
  have hv : Vᴴ * V = 1 := by
    unfold V
    rw [conjTranspose_conjTranspose]
    exact hh.eigenvectorUnitary.property.2
  have hf : hamiltonian N d = Vᴴ * D * V := by
    unfold V D
    rw [conjTranspose_conjTranspose]
    exact hh.spectral_theorem
  let F := (Finset.univ.image hh.eigenvalues).filter (fun e => e ∈ S)
  have mem (e : ℝ) (he : e ∈ S) : e ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, he⟩
    by_contra hnmem
    have hbad (i : Fin N → Fin d) : hh.eigenvalues i ≠ e := fun h => hnmem ⟨i, Finset.mem_univ i, h⟩
    have hne : space N d e ≠ ⊥ := Module.End.hasEigenvalue_iff.mp (hs he)
    apply hne
    refine le_antisymm ?_ bot_le
    intro v hvv
    have heig : hamiltonian N d *ᵥ v = (e : ℂ) • v := Module.End.mem_eigenspace_iff.mp hvv
    have hv' : V * Vᴴ = 1 := by
      unfold V
      rw [conjTranspose_conjTranspose]
      exact hh.eigenvectorUnitary.property.1
    have heq : D *ᵥ (V *ᵥ v) = (e : ℂ) • (V *ᵥ v) := by
      rw [← Matrix.mulVec_smul, ← heig, hf, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec _ V Vᴴ, hv', one_mulVec]
    have hz : V *ᵥ v = 0 := by
      funext i
      have hi := congrFun heq i
      rw [show D = diagonal (fun i => (hh.eigenvalues i : ℂ)) from rfl,
        Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi
      have he' : (hh.eigenvalues i : ℂ) ≠ (e : ℂ) := by
        exact_mod_cast (show hh.eigenvalues i ≠ e from hbad i)
      exact (mul_eq_zero.mp (by rw [sub_mul, hi, sub_self] :
        ((hh.eigenvalues i : ℂ) - e) * (V *ᵥ v) i = 0)).resolve_left (sub_ne_zero.mpr he')
    change v = 0
    rw [← Matrix.one_mulVec v, ← hv, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  obtain ⟨e, he⟩ := hn
  obtain ⟨x, hx, hl⟩ := Finset.exists_min_image F (fun a => a) ⟨e, mem e he⟩
  exact ⟨x, (Finset.mem_filter.mp hx).2, fun a ha => hl a (mem a ha)⟩

lemma support_bound (hN : 7 ≤ N) (ho : Odd N) (hd : 2 ≤ d) {g t : ℝ}
    (hg : IsLeast (levels N d) g) (ht : IsLeast {e ∈ levels N d | g < e} t)
    (v : (Fin N → Fin d) → ℂ) (hv : v ∈ space N d t) (x : Fin N → Fin d) (hx : v x ≠ 0)
    (b : Bool) : (N - 1) * (d - 1) ≤ 4 * (weight b x + 1) := by
  have hu := ground_upper hN ho hd (g := g) (fun _ he => hg.2 he)
  have ht' := gap hN ho hd hg (t := t) (fun _ he h => ht.2 ⟨he, h⟩)
  have hl := sector_bound hN x t v (Module.End.mem_eigenspace_iff.mp hv) hx b
  by_contra! hn
  have hk : 4 * ((weight b x : ℝ) + 1) < ((N : ℝ) - 1) * ((d : ℝ) - 1) := by
    have ha : ((4 * (weight b x + 1) : ℕ) : ℝ) < (((N - 1) * (d - 1) : ℕ) : ℝ) :=
      by exact_mod_cast hn
    push_cast [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_sub (show 1 ≤ d by omega)] at ha
    exact ha
  have hL : (1 : ℝ) < d := by exact_mod_cast hd
  linarith only [hu, ht', hl, mul_lt_mul_of_pos_right hk (sub_pos.mpr hL)]

theorem exists_low (hN : 7 ≤ N) (ho : Odd N) (hd : 2 ≤ d) :
    ∃ g t : ℝ, IsLeast (levels N d) g ∧ IsLeast {e ∈ levels N d | g < e} t ∧
      ∀ v ∈ space N d t, ∀ x : Fin N → Fin d,
        4 * (weight false x + 1) < (N - 1) * (d - 1) ∨
        4 * (weight true x + 1) < (N - 1) * (d - 1) → v x = 0 := by
  obtain ⟨g, hg⟩ := least_in hN (d := d) (levels N d) (fun _ h => h) (by
    by_contra h
    let z := height N d - ((N : ℝ) - 1) * ((d : ℝ) - 1) ^ 2
    exact (lt_add_of_pos_right z (zero_lt_one : (0 : ℝ) < 1)).not_ge (ground_upper hN ho hd (g := z + 1)
      (fun e he => (h ⟨e, he⟩).elim)))
  obtain ⟨t, ht⟩ := least_in hN {e ∈ levels N d | g < e} (d := d) (fun _ h => h.1) (by
    by_contra h
    let z := g + 4 * ((d : ℝ) - 1)
    exact (lt_add_of_pos_right z (zero_lt_one : (0 : ℝ) < 1)).not_ge (gap hN ho hd hg (t := z + 1)
      (fun e he hgt => (h ⟨e, he, hgt⟩).elim)))
  refine ⟨g, t, hg, ht, ?_⟩
  intro v hv x h
  by_contra hx
  have hb := support_bound hN ho hd hg ht v hv x hx
  exact h.elim (not_lt.mpr (hb false)) (not_lt.mpr (hb true))

end OddRing

theorem OMA.solution : OMA.R_heisenberg_odd_ring_first_excited_state_R2.H1 := fun _ _ hN ho hd _ => OddRing.exists_low hN ho hd
