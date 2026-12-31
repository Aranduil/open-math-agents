import OMAReductions.R_heisenberg_spin_rings_odd_k_rule_R3
import Mathlib

/-!
The k-rule for odd Heisenberg rings when the spin is large and N does not divide a

Let N ≥ 5 be odd, d = 2s + 1 ≥ 2, and let a be a natural number that N does not divide, with
(aN)³ ≤ 4(d − 1) = 8s. Then the least level E of the Hamiltonian on the sector 𝓗_a exists, its
eigenspace G_a in 𝓗_a has dimension 2, and G_a meets each of the eigenspaces of the shift T for
ω^q and ω^(−q), q = a(N + 1)/2, in dimension 1.

Scope
This proves H1 of the split. It does not settle H2, which contains every case with N ∣ a and every
case with 4(d − 1) < (aN)³, and so it does not settle the k-rule. For fixed N and a, with N not
dividing a, it covers all but finitely many spins. For fixed d it covers only finitely many pairs (N, a).

Credit
The k-rule was conjectured by K. Bärwinkel, P. Hage, H.-J. Schmidt and J. Schnack, Quantum numbers
for relative ground states of antiferromagnetic Heisenberg spin rings (2003, arXiv cond-mat/0303386).
Section IV of that paper treats a = 1, the ground states of odd rings with s = 1/2, the ring N = 3,
a weakened form for a = 2 and odd N, and Haldane systems for large N. The passage to polynomial
hopping amplitudes used below goes back to F. J. Dyson (1956) and S. V. Maleev (1958). The matrix
element, symmetry and sector lemmas at the start of the file are adapted from the Fourier-block
reduction of the same problem that is already in this library. No priority is claimed.

Outline
Dividing by square roots of binomial coefficients turns a vector of 𝓗_a into a symmetric function f
of a positions on the ring, and H − Ns² into sK + W. Here K moves one particle at a time, and W is
an interaction of neighbouring particles that does not depend on s.
In Fourier space K is diagonal. Its least value is attained exactly when every momentum is one of
the two closest to π, and all other values are higher by at least 32/N².
On the symmetric functions in that lowest space the mean of W is least on the two plane waves with all momenta equal, and it is
larger by at least 2(a − 1)/N when the coefficients of both vanish. Since W is bounded by 2a(a − 1), an eigenfunction for which both
of these coefficients vanish has an energy above an explicit bound.
A spiral trial state, evaluated with Vandermonde sums, shows that E does not exceed this bound.
So the two coefficients determine a vector of G_a. The shift multiplies them by two different
phases, and complex conjugation exchanges them up to conjugation, which gives the dimensions.
-/

section
open Matrix BigOperators
open OMA.S_heisenberg_spin_rings_odd_k_rule
namespace OddRingLargeSpin

theorem site_apply {N d : ℕ} (i : Fin N) (M : Matrix (Fin d) (Fin d) ℂ)
    (σ τ : Fin N → Fin d) :
  atSite i M σ τ = if ∀ k, k ≠ i → σ k = τ k then M (σ i) (τ i) else 0 := rfl

theorem site_prod {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (M L : Matrix (Fin d) (Fin d) ℂ) (σ τ : Fin N → Fin d) :
    (atSite i M * atSite j L) σ τ =
    if ∀ k, k ≠ i → k ≠ j → σ k = τ k then M (σ i) (τ i) * L (σ j) (τ j) else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases h : ∀ k, k ≠ i → k ≠ j → σ k = τ k
  · rw [if_pos h]
    let ρ := Function.update σ i (τ i)
    rw [Finset.sum_eq_single ρ]
    · rw [site_apply, site_apply, if_pos, if_pos]
      · simp [ρ, Function.update_of_ne hij.symm]
      · intro k hkj
        by_cases hki : k = i
        · subst k; simp [ρ]
        · simp [ρ, Function.update_of_ne hki, h k hki hkj]
      · intro k hki
        simp [ρ, Function.update_of_ne hki]
    · intro w _ hw
      rw [site_apply, site_apply]
      split_ifs with h1 h2 <;> try simp
      · exfalso; apply hw
        funext k
        by_cases hk : k = i
        · subst k
          simp [ρ, h2 i hij]
        · simp [ρ, Function.update_of_ne hk, ← h1 k hk]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro w _
    rw [site_apply, site_apply]
    split_ifs with h1 h2 <;> try simp
    · exfalso; exact h (fun k hki hkj => (h1 k hki).trans (h2 k hkj))

theorem site_sz {N d : ℕ} (i : Fin N) (σ τ : Fin N → Fin d) :
    atSite i (sz d) σ τ = if σ = τ then ((d : ℂ)-1)/2 - (σ i : ℕ) else 0 := by
  classical
  rw [site_apply]
  unfold sz
  by_cases h : σ = τ
  · subst τ; simp
  · rw [if_neg h]
    split_ifs with h₁ <;> try rfl
    simp only [Matrix.diagonal_apply]
    rw [if_neg]
    intro he
    apply h
    funext k
    by_cases hk : k = i
    · subst k; exact he
    · exact h₁ k hk

theorem totalSz_apply {N d : ℕ} (σ τ : Fin N → Fin d) :
    totalSz N d σ τ = if σ = τ then (N : ℂ) * (((d : ℂ)-1)/2) - ∑ i, ((σ i : ℕ) : ℂ) else 0 := by
  classical
  simp only [totalSz, Matrix.sum_apply, site_sz]
  by_cases h : σ = τ
  · simp [h, Finset.sum_sub_distrib]
  · simp [h]

theorem totalSz_mulVec {N d : ℕ} (v : (Fin N → Fin d) → ℂ) (σ : Fin N → Fin d) :
    (totalSz N d).mulVec v σ =
    ((N : ℂ) * (((d : ℂ)-1)/2) - ∑ i, ((σ i : ℕ) : ℂ)) * v σ := by
  classical
  simp only [Matrix.mulVec, dotProduct, totalSz_apply]
  rw [Finset.sum_eq_single σ]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem sector_iff {N d a : ℕ} (v : (Fin N → Fin d) → ℂ) :
    v ∈ sector N d a ↔ ∀ σ, (∑ i, (σ i : ℕ)) ≠ a → v σ = 0 := by
  classical
  rw [sector, Module.End.mem_eigenspace_iff]
  change (totalSz N d).mulVec v = _ • v ↔ _
  constructor
  · intro h σ hσ
    have he := congrFun h σ
    rw [totalSz_mulVec] at he
    simp only [Pi.smul_apply, smul_eq_mul] at he
    have hh : ((a : ℂ) - ∑ i, ((σ i : ℕ) : ℂ)) * v σ = 0 := by linear_combination he
    rcases mul_eq_zero.mp hh with hh | hv
    · exfalso; apply hσ
      exact_mod_cast (sub_eq_zero.mp hh).symm
    · exact hv
  · intro h
    funext σ
    rw [totalSz_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hh : (∑ i, (σ i : ℕ)) = a
    · have hh' : ∑ i, ((σ i : ℕ) : ℂ) = (a : ℂ) := by exact_mod_cast hh
      rw [hh']; ring
    · simp [h σ hh]

theorem exchange_apply {N d : ℕ} (i j : Fin N) (hij : i ≠ j) (σ τ : Fin N → Fin d) :
    exchange d i j σ τ =
    (if σ = τ then (((d : ℂ)-1)/2 - (σ i : ℕ)) * (((d : ℂ)-1)/2 - (σ j : ℕ)) else 0) +
    (if ∀ k, k ≠ i → k ≠ j → σ k = τ k then
      (2 : ℂ)⁻¹ * (sp d (σ i) (τ i) * sm d (σ j) (τ j) +
                     sm d (σ i) (τ i) * sp d (σ j) (τ j)) else 0) := by
  classical
  simp only [exchange, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, site_prod i j hij]
  by_cases h : ∀ k, k ≠ i → k ≠ j → σ k = τ k
  · simp only [if_pos h]
    congr 1
    unfold sz
    simp only [Matrix.diagonal_apply]
    by_cases hσ : σ = τ
    · subst τ; simp
    · rw [if_neg hσ]
      by_cases hi : σ i = τ i
      · have hj : σ j ≠ τ j := by
          intro he; apply hσ; funext k
          by_cases hik : k = i
          · subst k; exact hi
          by_cases hjk : k = j
          · subst k; exact he
          exact h k hik hjk
        simp [hi, hj]
      · simp [hi]
  · have hσ : σ ≠ τ := fun he => h (by subst τ; simp)
    simp [h, hσ]

theorem ring_nofix {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : i ≠ finRotate N i := by
  have : NeZero N := ⟨by omega⟩
  rw [finRotate_apply]
  intro he
  have hh := congrArg Fin.val he
  simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < N by omega)] at hh
  have hi := i.isLt
  by_cases h : i.val + 1 < N
  · rw [Nat.mod_eq_of_lt h] at hh; omega
  · have hs : i.val + 1 = N := by omega
    rw [hs, Nat.mod_self] at hh; omega


theorem sm_transpose {d : ℕ} (a b : Fin d) : sm d a b = sp d b a := by
  simp only [sm,Matrix.conjTranspose_apply,sp,Matrix.of_apply]
  split_ifs <;> simp

theorem sp_conj {d : ℕ} (a b : Fin d) : star (sp d a b) = sp d a b := by
  simp only [sp, Matrix.of_apply]
  split_ifs <;> simp

theorem exchange_symm {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (σ τ : Fin N → Fin d) : exchange d i j σ τ = star (exchange d i j τ σ) := by
  classical
  have heq : (∀ k, k ≠ i → k ≠ j → σ k = τ k) ↔ (∀ k, k ≠ i → k ≠ j → τ k = σ k) :=
    ⟨fun h k hki hkj => (h k hki hkj).symm,fun h k hki hkj => (h k hki hkj).symm⟩
  rw [exchange_apply i j hij,exchange_apply i j hij]
  by_cases h : σ = τ
  · subst τ
    simp [sm_transpose,sp_conj,star_add,star_mul]
    ring
  · have h' := Ne.symm h
    by_cases hh : ∀ k, k ≠ i → k ≠ j → σ k = τ k
    · simp only [if_neg h, if_neg h', if_pos hh, if_pos (heq.mp hh),zero_add,sm_transpose,
        star_mul, star_add,sp_conj]
      norm_num
      ring
    · simp [h,h',hh,heq.not.mp hh]

theorem hamiltonian_hermitian {N d : ℕ} (hN : 2 ≤ N) : (hamiltonian N d).IsHermitian := by
  change (hamiltonian N d)ᴴ = hamiltonian N d
  ext σ τ
  simp only [Matrix.conjTranspose_apply,hamiltonian,Matrix.sum_apply]
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (exchange_symm i _ (ring_nofix hN i) σ τ).symm

theorem exchange_relabel {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (e : Equiv.Perm (Fin N)) (σ τ : Fin N → Fin d) :
    exchange d i j (σ ∘ e) (τ ∘ e) = exchange d (e i) (e j) σ τ := by
  classical
  rw [exchange_apply i j hij,exchange_apply (e i) (e j) (e.injective.ne hij)]
  have he : σ ∘ e = τ ∘ e ↔ σ = τ :=
    ⟨fun h => funext fun k => by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun h (e.symm k),
      fun h => by rw [h]⟩
  have h2 : (∀ k, k ≠ i → k ≠ j → (σ ∘ e) k = (τ ∘ e) k) ↔
      ∀ k, k ≠ e i → k ≠ e j → σ k = τ k := by
    constructor
    · intro h k hi hj
      have h1 : e.symm k ≠ i := fun hh => hi (by rw [← hh,Equiv.apply_symm_apply])
      have h2 : e.symm k ≠ j := fun hh => hj (by rw [← hh,Equiv.apply_symm_apply])
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h _ h1 h2
    · intro h k hi hj; exact h _ (e.injective.ne hi) (e.injective.ne hj)
  simp only [Function.comp_apply] at h2
  simp only [he,h2,Function.comp_apply]

theorem hamiltonian_relabel {N d : ℕ} (hN : 2 ≤ N) (σ τ : Fin N → Fin d) :
    hamiltonian N d (σ ∘ finRotate N) (τ ∘ finRotate N) = hamiltonian N d σ τ := by
  simp only [hamiltonian,Matrix.sum_apply,exchange_relabel _ _ (ring_nofix hN _) (finRotate N)]
  exact Equiv.sum_comp (finRotate N) (fun i => exchange d i (finRotate N i) σ τ)

theorem shift_action {N d : ℕ} (v : (Fin N → Fin d) → ℂ) (σ : Fin N → Fin d) :
    (shift N d).mulVec v σ = v (σ ∘ finRotate N) := by
  classical
  simp only [shift,Matrix.mulVec,dotProduct,Matrix.of_apply]
  let τ := σ ∘ finRotate N
  have he : σ = τ ∘ (finRotate N).symm := by
    funext k; simp only [τ,Function.comp_apply,Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single τ]
  · rw [if_pos he,one_mul]
  · intro b _ hb; rw [if_neg]
    · simp
    · intro h; apply hb; funext k
      change b k = σ (finRotate N k)
      rw [h]
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
  · simp

theorem commute_shift {N d : ℕ} (hN : 2 ≤ N) (v : (Fin N → Fin d) → ℂ) :
    (hamiltonian N d).mulVec ((shift N d).mulVec v) =
      (shift N d).mulVec ((hamiltonian N d).mulVec v) := by
  classical
  funext σ
  rw [shift_action]
  change (∑ τ, hamiltonian N d σ τ * (shift N d).mulVec v τ) =
      ∑ τ, hamiltonian N d (σ ∘ finRotate N) τ * v τ
  simp_rw [shift_action]
  let rot : Equiv.Perm (Fin N → Fin d) := Equiv.arrowCongr (finRotate N).symm (Equiv.refl _)
  conv_rhs => rw [← Equiv.sum_comp rot]
  apply Finset.sum_congr rfl
  intro τ _
  have hrot : rot τ = τ ∘ finRotate N := rfl
  rw [hrot,hamiltonian_relabel hN]

theorem sp_nonzero {d : ℕ} (a b : Fin d) (h : sp d a b ≠ 0) : (b : ℕ) = (a : ℕ)+1 := by
  by_contra hh; apply h; simp [sp,hh]

theorem config_sum_eq {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (σ τ : Fin N → Fin d) (h : ∀ k, k ≠ i → k ≠ j → σ k = τ k)
    (hij' : (σ i : ℕ) + (σ j : ℕ) = (τ i : ℕ)+(τ j : ℕ)) :
    ∑ k, (σ k : ℕ) = ∑ k, (τ k : ℕ) := by
  classical
  have he : ∑ k ∈ (Finset.univ.erase i).erase j, (σ k : ℕ) =
      ∑ k ∈ (Finset.univ.erase i).erase j, (τ k : ℕ) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_erase,Finset.mem_univ,and_true] at hk
    rw [h k hk.2 hk.1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add _ _ (show j ∈ Finset.univ.erase i by simp [Ne.symm hij]),
      ← Finset.sum_erase_add _ _ (show j ∈ Finset.univ.erase i by simp [Ne.symm hij])]
  omega

theorem exchange_preserves {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (σ τ : Fin N → Fin d) (h : (∑ k, (σ k : ℕ)) ≠ ∑ k, (τ k : ℕ)) :
    exchange d i j σ τ = 0 := by
  classical
  have hne : σ ≠ τ := fun hh => h (by rw [hh])
  rw [exchange_apply i j hij,if_neg hne,zero_add]
  by_cases he : ∀ k, k ≠ i → k ≠ j → σ k = τ k
  · rw [if_pos he,sm_transpose,sm_transpose]
    have h1 : sp d (σ i) (τ i) * sp d (τ j) (σ j) = 0 := by
      by_contra hh
      have h1 := sp_nonzero _ _ (left_ne_zero_of_mul hh)
      have h2 := sp_nonzero _ _ (right_ne_zero_of_mul hh)
      exact h (config_sum_eq i j hij σ τ he (by omega))
    have h2 : sp d (τ i) (σ i) * sp d (σ j) (τ j) = 0 := by
      by_contra hh
      have h1 := sp_nonzero _ _ (left_ne_zero_of_mul hh)
      have h2 := sp_nonzero _ _ (right_ne_zero_of_mul hh)
      exact h (config_sum_eq i j hij σ τ he (by omega))
    rw [h1,h2,add_zero,mul_zero]
  · rw [if_neg he]

theorem sector_invariant_H {N d a : ℕ} (hN : 2 ≤ N) (v : (Fin N → Fin d) → ℂ)
    (hv : v ∈ sector N d a) : (hamiltonian N d).mulVec v ∈ sector N d a := by
  rw [sector_iff] at hv ⊢
  intro σ hσ
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro τ _
  by_cases ht : (∑ k, (τ k : ℕ)) = a
  · have hne : (∑ k, (σ k : ℕ)) ≠ ∑ k, (τ k : ℕ) := by rwa [ht]
    have hz : hamiltonian N d σ τ = 0 := by
      simp only [hamiltonian,Matrix.sum_apply,exchange_preserves _ _ (ring_nofix hN _) _ _ hne,Finset.sum_const_zero]
    rw [hz,zero_mul]
  · rw [hv τ ht,mul_zero]

theorem sector_invariant_T {N d a : ℕ} (v : (Fin N → Fin d) → ℂ)
    (hv : v ∈ sector N d a) : (shift N d).mulVec v ∈ sector N d a := by
  rw [sector_iff] at hv ⊢
  intro σ hσ
  rw [shift_action]
  apply hv
  have he := Equiv.sum_comp (finRotate N) (fun i : Fin N => (σ i : ℕ))
  change (∑ i, (σ (finRotate N i) : ℕ)) ≠ a
  rw [he]; exact hσ

end OddRingLargeSpin
end

section
open Matrix BigOperators
namespace OddRingLargeSpin
variable {N a : ℕ} [NeZero N]

noncomputable def ch (j : ZMod N) : ℂ := ZMod.stdAddChar j

theorem ch_add (i j : ZMod N) : ch (i + j) = ch i * ch j := AddChar.map_add_eq_mul _ _ _
theorem ch_zero : ch (0 : ZMod N) = 1 := AddChar.map_zero_eq_one _
theorem ch_norm (j : ZMod N) : ‖ch j‖ = 1 := by
  unfold ch; exact Circle.norm_coe _
theorem ch_star (j : ZMod N) : star (ch j) = ch (-j) := by
  have h : ch j * ch (-j) = 1 := by rw [← ch_add, add_neg_cancel, ch_zero]
  have h2 : star (ch j) * ch j = 1 := by
    change (starRingEnd ℂ) (ch j) * ch j = 1
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ch_norm]; norm_num
  calc star (ch j) = star (ch j) * (ch j * ch (-j)) := by rw [h, mul_one]
    _ = ch (-j) := by rw [← mul_assoc, h2, one_mul]
theorem ch_inj {i j : ZMod N} (h : ch i = ch j) : i = j :=
  ZMod.injective_stdAddChar h

theorem sum_ch (j : ZMod N) : ∑ x : ZMod N, ch (x * j) = if j = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp [ch_zero, ZMod.card]
  · have h1 : ch j ≠ 1 := fun hh => h (ch_inj (hh.trans ch_zero.symm))
    have h2 : ∑ x : ZMod N, ch (x * j) = ch j * ∑ x : ZMod N, ch (x * j) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Equiv.coe_addRight, add_mul, one_mul, ch_add, mul_comm]
    have h3 : (ch j - 1) * ∑ x : ZMod N, ch (x * j) = 0 := by rw [sub_mul, ← h2]; ring
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h1)

theorem sum_ch_vec (k : Fin a → ZMod N) :
    ∑ x : Fin a → ZMod N, ch (k ⬝ᵥ x) = if k = 0 then (N : ℂ) ^ a else 0 := by
  split_ifs with h
  · subst h; simp [ch_zero, ZMod.card]
  · obtain ⟨l, hl⟩ : ∃ l, k l ≠ 0 := by
      by_contra hh; push Not at hh; exact h (funext hh)
    have h1 : ch (k l) ≠ 1 := fun hh => hl (ch_inj (hh.trans ch_zero.symm))
    have h2 : ∑ x : Fin a → ZMod N, ch (k ⬝ᵥ x) = ch (k l) * ∑ x : Fin a → ZMod N, ch (k ⬝ᵥ x) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (Pi.single l (1 : ZMod N)))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Equiv.coe_addRight, dotProduct_add, dotProduct_single, mul_one, ch_add, mul_comm]
    have h3 : (ch (k l) - 1) * ∑ x : Fin a → ZMod N, ch (k ⬝ᵥ x) = 0 := by
      rw [sub_mul, ← h2]; ring
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h1)

/-- The unnormalised Fourier transform on `a`-tuples of ring sites. -/
noncomputable def F (f : (Fin a → ZMod N) → ℂ) (k : Fin a → ZMod N) : ℂ :=
  ∑ x, ch (-(k ⬝ᵥ x)) * f x

theorem F_add (f g : (Fin a → ZMod N) → ℂ) (k) : F (fun x => f x + g x) k = F f k + F g k := by
  simp [F, mul_add, Finset.sum_add_distrib]
theorem F_sub (f g : (Fin a → ZMod N) → ℂ) (k) : F (fun x => f x - g x) k = F f k - F g k := by
  simp [F, mul_sub, Finset.sum_sub_distrib]
theorem F_smul (c : ℂ) (f : (Fin a → ZMod N) → ℂ) (k) : F (fun x => c * f x) k = c * F f k := by
  simp only [F, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
theorem F_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin a → ZMod N) → ℂ) (k) :
    F (fun x => ∑ i ∈ s, f i x) k = ∑ i ∈ s, F (f i) k := by
  simp only [F, Finset.mul_sum]; rw [Finset.sum_comm]

theorem F_shift (f : (Fin a → ZMod N) → ℂ) (u k : Fin a → ZMod N) :
    F (fun x => f (x + u)) k = ch (k ⬝ᵥ u) * F f k := by
  unfold F
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight u)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight, dotProduct_add, neg_add, ch_add]
  have : ch (k ⬝ᵥ u) * ch (-(k ⬝ᵥ u)) = 1 := by rw [← ch_add, add_neg_cancel, ch_zero]
  linear_combination (-(ch (-(k ⬝ᵥ x)) * f (x + u))) * this

theorem F_mul_ch (f : (Fin a → ZMod N) → ℂ) (p k : Fin a → ZMod N) :
    F (fun x => ch (p ⬝ᵥ x) * f x) k = F f (k - p) := by
  unfold F
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, ← ch_add, sub_dotProduct]; congr 2; ring

theorem parseval (f g : (Fin a → ZMod N) → ℂ) :
    ∑ k, star (F f k) * F g k = (N : ℂ) ^ a * ∑ x, star (f x) * g x := by
  have h (k : Fin a → ZMod N) : star (F f k) * F g k =
      ∑ x, ∑ y, star (f x) * g y * ch ((x - y) ⬝ᵥ k) := by
    unfold F
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [star_mul', ch_star, neg_neg, sub_dotProduct, sub_eq_add_neg, ch_add,
      dotProduct_comm x k, dotProduct_comm y k]
    ring
  simp_rw [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_ch_vec, sub_eq_zero]
  simp [mul_comm]

/-- The inverse transform. -/
noncomputable def G (Z : (Fin a → ZMod N) → ℂ) (x : Fin a → ZMod N) : ℂ :=
  ((N : ℂ) ^ a)⁻¹ * ∑ k, Z k * ch (k ⬝ᵥ x)

theorem F_G (Z : (Fin a → ZMod N) → ℂ) (k) : F (G Z) k = Z k := by
  have hN : (N : ℂ) ^ a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have h : F (G Z) k = ((N : ℂ) ^ a)⁻¹ * ∑ p, Z p * ∑ x, ch ((p - k) ⬝ᵥ x) := by
    unfold F G
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => ?_
    rw [sub_dotProduct, sub_eq_add_neg, ch_add]; ring
  rw [h]
  simp_rw [sum_ch_vec, sub_eq_zero]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp

theorem F_injective {f : (Fin a → ZMod N) → ℂ} (h : ∀ k, F f k = 0) : f = 0 := by
  have hp := parseval f f
  simp only [h, mul_zero, Finset.sum_const_zero] at hp
  have hN : (N : ℂ) ^ a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have h0 := (mul_eq_zero.mp hp.symm).resolve_left hN
  have h1 : ∑ x, ‖f x‖ ^ 2 = 0 := by
    have : ((∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← h0]; push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      exact (Complex.conj_mul' (f x)).symm
    exact_mod_cast this
  funext x
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg ‖f x‖)).mp h1 x (Finset.mem_univ x)
  simpa using this

/-- One particle's interaction term. -/
noncomputable def T (l m : Fin a) (r : ZMod N) (f : (Fin a → ZMod N) → ℂ) (x : Fin a → ZMod N) : ℂ :=
  if x m = x l + r then f x - f (x + Pi.single l r) else 0

theorem F_T {l m : Fin a} (hlm : l ≠ m) (r : ZMod N) (f : (Fin a → ZMod N) → ℂ) (k) :
    F (T l m r f) k = (N : ℂ)⁻¹ * ∑ j : ZMod N, ch (-(j * r)) * (1 - ch ((k l + j) * r)) *
      F f (k + Pi.single l j - Pi.single m j) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h1 : T l m r f = fun x => (N : ℂ)⁻¹ * ∑ j : ZMod N, ch (-(j * r)) *
      (ch ((Pi.single m j - Pi.single l j) ⬝ᵥ x) * (f x - f (x + Pi.single l r))) := by
    funext x
    have h2 (j : ZMod N) : ch (-(j * r)) *
        (ch ((Pi.single m j - Pi.single l j) ⬝ᵥ x) * (f x - f (x + Pi.single l r))) =
        ch (j * (x m - (x l + r))) * (f x - f (x + Pi.single l r)) := by
      rw [← mul_assoc, ← ch_add, sub_dotProduct, single_dotProduct, single_dotProduct]
      congr 2; ring
    simp_rw [h2, ← Finset.sum_mul, sum_ch, sub_eq_zero]
    unfold T
    split_ifs
    · field_simp
    · simp
  rw [h1, F_smul, F_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [F_smul, F_mul_ch, F_sub, F_shift, dotProduct_single]
  have h3 : k - (Pi.single m j - Pi.single l j) = k + Pi.single l j - Pi.single m j := by
    funext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have h4 : (k + Pi.single l j - Pi.single m j : Fin a → ZMod N) l = k l + j := by
    simp [Pi.single_eq_of_ne hlm]
  rw [h3, h4]; ring
end OddRingLargeSpin
end

section
open Matrix BigOperators
namespace OddRingLargeSpin
variable {N : ℕ} [NeZero N]

noncomputable def cs (j : ZMod N) : ℝ := (ch j).re

theorem ch_add_neg (j : ZMod N) : ch j + ch (-j) = ((2 * cs j : ℝ) : ℂ) := by
  rw [← ch_star]
  have := Complex.add_conj (ch j)
  change ch j + (starRingEnd ℂ) (ch j) = _
  rw [this]; rfl

theorem cs_neg (j : ZMod N) : cs (-j) = cs j := by
  unfold cs; rw [← ch_star]; exact Complex.conj_re _

theorem ch_int (z : ℤ) : ch (z : ZMod N) = Complex.exp (2 * Real.pi * Complex.I * z / N) := by
  unfold ch; exact ZMod.stdAddChar_coe z

theorem cs_int (z : ℤ) : cs (z : ZMod N) = Real.cos (2 * Real.pi * z / N) := by
  unfold cs; rw [ch_int]
  have : (2 * Real.pi * Complex.I * z / N : ℂ) = ((2 * Real.pi * z / N : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

/-- One half in the residues modulo an odd number. -/
def hf (N : ℕ) : ZMod N := (((N + 1) / 2 : ℕ) : ZMod N)

theorem hf_add (ho : Odd N) : hf N + hf N = 1 := by
  obtain ⟨b, hb⟩ := ho
  have h : (N + 1) / 2 + (N + 1) / 2 = N + 1 := by omega
  unfold hf
  rw [← Nat.cast_add, h, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

theorem cs_shifted (t : ℝ) (hN : (N : ℝ) ≠ 0) :
    Real.cos (2 * Real.pi * ((N + t) / 2) / N) = -Real.cos (Real.pi * t / N) := by
  rw [← Real.cos_add_pi]; congr 1; field_simp; ring

theorem cs_hf (ho : Odd N) : cs (hf N) = -Real.cos (Real.pi / N) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  obtain ⟨b, hb⟩ := ho
  have h1 : hf N = (((b : ℤ) + 1 : ℤ) : ZMod N) := by
    unfold hf; rw [show (N + 1) / 2 = b + 1 by omega]; push_cast; rfl
  have h2 := cs_shifted (N := N) 1 hN
  rw [h1, cs_int, ← mul_one Real.pi, ← h2]
  congr 3
  · ring
  · rw [show (N : ℝ) = 2 * b + 1 by exact_mod_cast hb]; push_cast; ring

theorem cs_one : cs (1 : ZMod N) = Real.cos (2 * Real.pi / N) := by
  have := cs_int (N := N) 1
  simpa using this

theorem cs_gap (hN5 : 5 ≤ N) (ho : Odd N) {j : ZMod N} (h1 : j ≠ hf N) (h2 : j ≠ -hf N) :
    cs (hf N) + 16 / (N : ℝ) ^ 2 ≤ cs j := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNp : (5 : ℝ) ≤ N := by exact_mod_cast hN5
  have hj : ((j.val : ℕ) : ZMod N) = j := ZMod.natCast_zmod_val j
  have hlt : j.val < N := ZMod.val_lt j
  obtain ⟨b, hb⟩ := ho
  have hn1 : j.val ≠ b + 1 := by
    intro h; apply h1; rw [← hj, h]; unfold hf; congr 1; omega
  have hn2 : j.val ≠ b := by
    intro h; apply h2
    have : j + hf N = 0 := by
      rw [← hj, h]; unfold hf
      rw [← Nat.cast_add, show b + (N + 1) / 2 = N by omega, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left this
  let t : ℝ := 2 * (j.val : ℝ) - N
  have hc : cs j = -Real.cos (Real.pi * |t| / N) := by
    have h3 := cs_int (N := N) (j.val : ℤ)
    rw [Int.cast_natCast, hj] at h3
    have h4 := cs_shifted (N := N) t hN
    have h5 : Real.cos (Real.pi * |t| / N) = Real.cos (Real.pi * t / N) := by
      rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      rw [show Real.pi * -t / N = -(Real.pi * t / N) by ring, Real.cos_neg]
    rw [h3, h5, ← h4]
    congr 3
    simp only [t]; push_cast; ring
  have hbr : (N : ℝ) = 2 * b + 1 := by exact_mod_cast hb
  have ht3 : 3 ≤ |t| := by
    rcases (by omega : j.val + 1 ≤ b ∨ b + 2 ≤ j.val) with h | h
    · have : (j.val : ℝ) + 1 ≤ b := by exact_mod_cast h
      refine le_trans ?_ (neg_le_abs t)
      simp only [t]; linarith
    · have : (b : ℝ) + 2 ≤ j.val := by exact_mod_cast h
      refine le_trans ?_ (le_abs_self t)
      simp only [t]; linarith
  have htN : |t| ≤ N := by
    have h0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    have h3 : (j.val : ℝ) ≤ N := by exact_mod_cast hlt.le
    rw [abs_le]; constructor <;> simp only [t] <;> linarith
  have hpos : (0 : ℝ) < N := by linarith
  have hle : Real.cos (Real.pi * |t| / N) ≤ Real.cos (Real.pi * 3 / N) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · rw [div_le_iff₀ hpos]; exact mul_le_mul_of_nonneg_left htN Real.pi_pos.le
    · gcongr
  have hdiff : Real.cos (Real.pi / N) - Real.cos (Real.pi * 3 / N) =
      2 * Real.sin (2 * Real.pi / N) * Real.sin (Real.pi / N) := by
    rw [Real.cos_sub_cos]
    have e1 : (Real.pi / N + Real.pi * 3 / N) / 2 = 2 * Real.pi / N := by ring
    have e2 : (Real.pi / N - Real.pi * 3 / N) / 2 = -(Real.pi / N) := by ring
    rw [e1, e2, Real.sin_neg]; ring
  have hs1 : 2 / (N : ℝ) ≤ Real.sin (Real.pi / N) := by
    have := Real.mul_le_sin (x := Real.pi / N) (by positivity)
      (by rw [div_le_div_iff₀ hpos (by norm_num)]; nlinarith [Real.pi_pos])
    calc 2 / (N : ℝ) = 2 / Real.pi * (Real.pi / N) := by field_simp
      _ ≤ _ := this
  have hs2 : 4 / (N : ℝ) ≤ Real.sin (2 * Real.pi / N) := by
    have := Real.mul_le_sin (x := 2 * Real.pi / N) (by positivity)
      (by rw [div_le_div_iff₀ hpos (by norm_num)]; nlinarith [Real.pi_pos])
    calc 4 / (N : ℝ) = 2 / Real.pi * (2 * Real.pi / N) := by field_simp; norm_num
      _ ≤ _ := this
  have hprod : 16 / (N : ℝ) ^ 2 ≤ 2 * Real.sin (2 * Real.pi / N) * Real.sin (Real.pi / N) := by
    have := mul_le_mul hs2 hs1 (by positivity) (le_trans (by positivity) hs2)
    calc 16 / (N : ℝ) ^ 2 = 2 * (4 / N * (2 / N)) := by field_simp; norm_num
      _ ≤ _ := by linarith
  rw [hc, cs_hf ⟨b, hb⟩]; linarith

theorem cs_diff (hN5 : 5 ≤ N) (ho : Odd N) : 1 ≤ cs (1 : ZMod N) - cs (hf N) := by
  have hNp : (5 : ℝ) ≤ N := by exact_mod_cast hN5
  rw [cs_one, cs_hf ho]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / N)
  have h2 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / N)
  have h3 : Real.pi / N ≤ 0.63 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [Real.pi_lt_d2]
  have h4 : 0 ≤ Real.pi / N := by positivity
  have h5 : 2 * Real.pi / N = 2 * (Real.pi / N) := by ring
  rw [h5] at h1 ⊢
  nlinarith

theorem cs_hf_bounds : -1 ≤ cs (hf N) ∧ cs (hf N) ≤ 1 := by
  have h := Complex.abs_re_le_norm (ch (hf N))
  rw [ch_norm] at h; exact abs_le.mp h
end OddRingLargeSpin
end

section
open Matrix BigOperators
namespace OddRingLargeSpin
variable {N a : ℕ} [NeZero N]

/-- Every coordinate is one of the two frequencies nearest to `π`. -/
def PP (k : Fin a → ZMod N) : Prop := ∀ l, k l = hf N ∨ k l = -hf N

theorem one_ne (hN5 : 5 ≤ N) : (1 : ZMod N) ≠ 0 := by
  intro h
  have h1 : ((1 : ℕ) : ZMod N) = 0 := by rw [Nat.cast_one]; exact h
  have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 N).mp h1)
  omega
theorem two_ne (hN5 : 5 ≤ N) : (1 + 1 : ZMod N) ≠ 0 := by
  intro h
  have h1 : ((2 : ℕ) : ZMod N) = 0 := by rw [← h]; push_cast; ring
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 N).mp h1)
  omega

theorem step_cases (hN5 : 5 ≤ N) (ho : Odd N) {p q j : ZMod N}
    (hp : p = hf N ∨ p = -hf N) (hq : q = hf N ∨ q = -hf N)
    (hp' : p + j = hf N ∨ p + j = -hf N) (hq' : q - j = hf N ∨ q - j = -hf N) :
    j = 0 ∨ (j = -(p + p) ∧ q = -p) := by
  have h := hf_add ho
  have h1 := one_ne hN5
  have h2 := two_ne hN5
  rcases hp with hp | hp <;> rcases hp' with hp' | hp'
  · left; linear_combination hp' - hp
  · right
    refine ⟨by linear_combination hp' + hp, ?_⟩
    rcases hq with hq | hq
    · exfalso
      rcases hq' with hq' | hq'
      · exact h1 (by linear_combination hq' - hq + hp' - hp - h)
      · exact h2 (by linear_combination hq' - hq + hp' - hp - 2 * h)
    · rw [hq, hp]
  · right
    refine ⟨by linear_combination hp' + hp, ?_⟩
    rcases hq with hq | hq
    · rw [hq, hp, neg_neg]
    · exfalso
      rcases hq' with hq' | hq'
      · exact h2 (by linear_combination -hq' + hq - hp' + hp - 2 * h)
      · exact h1 (by linear_combination -hq' + hq - hp' + hp - h)
  · left; linear_combination hp' - hp

theorem swap_eq {l m : Fin a} (hlm : l ≠ m) (k : Fin a → ZMod N) (h : k m = -k l) :
    k + Pi.single l (-(k l + k l)) - Pi.single m (-(k l + k l)) = k ∘ Equiv.swap l m := by
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply]
  by_cases hl : i = l
  · subst hl
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hlm, Equiv.swap_apply_left, h]; ring
  by_cases hm : i = m
  · subst hm
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hl, Equiv.swap_apply_right, h]; ring
  rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hm, Equiv.swap_apply_of_ne_of_ne hl hm]; ring

theorem ch_pair {p : ZMod N} (hp : p = hf N ∨ p = -hf N) :
    ch p + ch (-p) = ((2 * cs (hf N) : ℝ) : ℂ) := by
  rw [ch_add_neg]; rcases hp with h | h <;> rw [h]
  rw [cs_neg]

theorem ch_pair2 (ho : Odd N) {p : ZMod N} (hp : p = hf N ∨ p = -hf N) :
    ch (p + p) + ch (-(p + p)) = ((2 * cs (1 : ZMod N) : ℝ) : ℂ) := by
  rw [ch_add_neg]; rcases hp with h | h <;> rw [h]
  · rw [hf_add ho]
  · rw [← neg_add, hf_add ho, cs_neg]

theorem pair_term (hN5 : 5 ≤ N) (ho : Odd N) {l m : Fin a} (hlm : l ≠ m)
    (Z : (Fin a → ZMod N) → ℂ) (hZ : ∀ k, ¬ PP k → Z k = 0)
    (hs : ∀ i j k, Z (k ∘ Equiv.swap i j) = Z k) {k : Fin a → ZMod N} (hk : PP k) :
    F (T l m 1 (G Z)) k + F (T l m (-1) (G Z)) k =
      (N : ℂ)⁻¹ * (((2 - 2 * cs (hf N) +
        if k l ≠ k m then 2 * cs (1 : ZMod N) - 2 * cs (hf N) else 0 : ℝ) : ℂ) * Z k) := by
  rw [F_T hlm, F_T hlm, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  simp_rw [F_G]
  have h1 := one_ne hN5
  have hzero : ∀ j : ZMod N, ¬ (j = 0 ∨ (j = -(k l + k l) ∧ k m = -k l)) →
      Z (k + Pi.single l j - Pi.single m j) = 0 := by
    intro j hj
    apply hZ
    intro hP
    apply hj
    have hl := hP l
    have hm := hP m
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hlm,
      Pi.single_eq_of_ne hlm.symm, sub_zero, add_zero] at hl hm
    exact step_cases hN5 ho (hk l) (hk m) hl hm
  have hself : k + Pi.single l (0 : ZMod N) - Pi.single m (0 : ZMod N) = k := by simp
  have hpk := ch_pair (hk l)
  have hpk2 := ch_pair2 ho (hk l)
  by_cases hne : k l ≠ k m
  · have hop : k m = -k l := by
      rcases hk l with h | h <;> rcases hk m with h' | h'
      · exact absurd (h.trans h'.symm) hne
      · rw [h, h']
      · rw [h, h', neg_neg]
      · exact absurd (h.trans h'.symm) hne
    have hj0 : (0 : ZMod N) ≠ -(k l + k l) := by
      intro h
      apply h1
      rcases hk l with h' | h' <;> rw [h'] at h
      · linear_combination h - hf_add ho
      · linear_combination -h - hf_add ho
    rw [Finset.sum_eq_add (0 : ZMod N) (-(k l + k l)) hj0]
    · rw [hself, swap_eq hlm k hop, hs, if_pos hne]
      have e1 : (k l + -(k l + k l)) = -k l := by ring
      rw [e1]
      simp only [mul_one, mul_neg, zero_mul, neg_neg, neg_zero, ch_zero, add_zero, one_mul]
      push_cast at hpk hpk2 ⊢
      have e2 : ch (k l + k l) * ch (-k l) = ch (k l) := by rw [← ch_add]; congr 1; ring
      have e3 : ch (-(k l + k l)) * ch (k l) = ch (-k l) := by rw [← ch_add]; congr 1; ring
      linear_combination (-2 * Z k) * hpk + Z k * hpk2 - Z k * e2 - Z k * e3
    · intro c _ hc
      rw [hzero c (by rintro (h | h); exacts [hc.1 h, hc.2 h.1])]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hop : ¬ k m = -k l := by
      intro h
      push Not at hne
      rw [← hne] at h
      apply h1
      rcases hk l with h' | h' <;> rw [h'] at h
      · linear_combination h - hf_add ho
      · linear_combination -h - hf_add ho
    rw [Finset.sum_eq_single (0 : ZMod N), if_neg hne, hself]
    · simp only [mul_one, mul_neg, zero_mul, neg_zero, ch_zero, add_zero, one_mul]
      push_cast at hpk ⊢
      linear_combination (-Z k) * hpk
    · intro c _ hc
      rw [hzero c (by rintro (h | h); exacts [hc h, hop h.2])]; ring
    · intro h; exact absurd (Finset.mem_univ _) h

/-- The interaction in first-quantised form. -/
noncomputable def W (f : (Fin a → ZMod N) → ℂ) (x : Fin a → ZMod N) : ℂ :=
  (2 : ℂ)⁻¹ * ∑ l, ∑ m, (T l m 1 f x + T l m (-1) f x)

theorem T_self (l : Fin a) {r : ZMod N} (hr : r ≠ 0) (f : (Fin a → ZMod N) → ℂ) :
    T l l r f = 0 := by
  funext x; unfold T; rw [if_neg]; · rfl
  · intro h; exact hr (by linear_combination -h)

/-- The number of ordered pairs of coordinates with different frequencies. -/
noncomputable def nd (k : Fin a → ZMod N) : ℝ := ∑ l, ∑ m, if k l ≠ k m then (1 : ℝ) else 0

theorem F_W (hN5 : 5 ≤ N) (ho : Odd N)
    (Z : (Fin a → ZMod N) → ℂ) (hZ : ∀ k, ¬ PP k → Z k = 0)
    (hs : ∀ i j k, Z (k ∘ Equiv.swap i j) = Z k) {k : Fin a → ZMod N} (hk : PP k) :
    F (W (G Z)) k = (((a * (a - 1) * (1 - cs (hf N)) +
      nd k * (cs (1 : ZMod N) - cs (hf N))) / N : ℝ) : ℂ) * Z k := by
  have h1 := one_ne hN5
  have h2 : (-1 : ZMod N) ≠ 0 := neg_ne_zero.mpr h1
  have hF0 : F (0 : (Fin a → ZMod N) → ℂ) k = 0 := by simp [F]
  have hterm (l m : Fin a) : F (fun x => T l m 1 (G Z) x + T l m (-1) (G Z) x) k =
      ((((if l = m then 0 else 1) * (2 - 2 * cs (hf N)) + (if k l ≠ k m then 1 else 0) *
        (2 * cs (1 : ZMod N) - 2 * cs (hf N)) : ℝ)) : ℂ) * ((N : ℂ)⁻¹ * Z k) := by
    rw [F_add]
    by_cases hlm : l = m
    · subst hlm
      rw [T_self l h1, T_self l h2, hF0]; simp
    · rw [pair_term hN5 ho hlm Z hZ hs hk, if_neg hlm]
      split_ifs <;> push_cast <;> ring
  have hcount : ∑ l : Fin a, ∑ m : Fin a, (if l = m then (0 : ℝ) else 1) = a * (a - 1) := by
    have (l : Fin a) : ∑ m : Fin a, (if l = m then (0 : ℝ) else 1) = a - 1 := by
      have h (m : Fin a) : (if l = m then (0 : ℝ) else 1) = 1 - if l = m then 1 else 0 := by
        split_ifs <;> norm_num
      simp_rw [h, Finset.sum_sub_distrib]; simp
    simp_rw [this]; simp; ring
  unfold W
  rw [F_smul, F_sum]
  simp_rw [F_sum, hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, hcount]
  unfold nd
  push_cast
  ring

theorem nd_lower {k : Fin a → ZMod N} (h1 : ∃ l m, k l ≠ k m) : 2 * ((a : ℝ) - 1) ≤ nd k := by
  obtain ⟨p, q, hpq⟩ := h1
  have hne : p ≠ q := fun h => hpq (by rw [h])
  let R (l : Fin a) : ℝ := ∑ m, if k l ≠ k m then (1 : ℝ) else 0
  have hR (l : Fin a) : 1 ≤ R l := by
    obtain ⟨m, hm⟩ : ∃ m, k l ≠ k m := by
      by_cases h : k l = k p
      · exact ⟨q, by rw [h]; exact hpq⟩
      · exact ⟨p, h⟩
    calc (1 : ℝ) = if k l ≠ k m then (1 : ℝ) else 0 := by rw [if_pos hm]
      _ ≤ R l := Finset.single_le_sum (f := fun m => if k l ≠ k m then (1 : ℝ) else 0)
          (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ m)
  have hpqR : (a : ℝ) ≤ R p + R q := by
    simp only [R]
    rw [← Finset.sum_add_distrib]
    calc (a : ℝ) = ∑ _m : Fin a, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun m _ => by
        by_cases h : k p = k m
        · have : k q ≠ k m := fun h' => hpq (h.trans h'.symm)
          rw [if_pos this]; split_ifs <;> norm_num
        · rw [if_pos h]; split_ifs <;> norm_num
  have hrest : ∑ l ∈ Finset.univ \ {p, q}, (1 : ℝ) ≤ ∑ l ∈ Finset.univ \ {p, q}, R l :=
    Finset.sum_le_sum fun l _ => hR l
  have hcard : ∑ l ∈ (Finset.univ : Finset (Fin a)) \ {p, q}, (1 : ℝ) = a - 2 := by
    have h := Finset.sum_sdiff (f := fun _ : Fin a => (1 : ℝ)) (Finset.subset_univ ({p, q} : Finset (Fin a)))
    rw [Finset.sum_pair hne] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h ⊢
    linarith
  have htot := Finset.sum_sdiff (f := R) (Finset.subset_univ ({p, q} : Finset (Fin a)))
  rw [Finset.sum_pair hne] at htot
  change 2 * ((a : ℝ) - 1) ≤ ∑ l, R l
  linarith

noncomputable def nn (f : (Fin a → ZMod N) → ℂ) : ℝ := Real.sqrt (∑ x, ‖f x‖ ^ 2)

theorem nn_nonneg (f : (Fin a → ZMod N) → ℂ) : 0 ≤ nn f := Real.sqrt_nonneg _
theorem nn_sq (f : (Fin a → ZMod N) → ℂ) : nn f ^ 2 = ∑ x, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem T_bound (l m : Fin a) (r : ZMod N) (u v : (Fin a → ZMod N) → ℂ) :
    ‖∑ x, star (u x) * T l m r v x‖ ≤ 2 * (nn u * nn v) := by
  have hsh : ∑ x : Fin a → ZMod N, ‖v (x + Pi.single l r)‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (Pi.single l r : Fin a → ZMod N)) fun x => ‖v x‖ ^ 2
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖u x‖) (fun x => ‖v x‖)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖u x‖)
    (fun x => ‖v (x + Pi.single l r)‖)
  rw [hsh] at h2
  calc ‖∑ x, star (u x) * T l m r v x‖ ≤ ∑ x, ‖star (u x) * T l m r v x‖ := norm_sum_le _ _
    _ ≤ ∑ x, (‖u x‖ * ‖v x‖ + ‖u x‖ * ‖v (x + Pi.single l r)‖) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul, norm_star, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        unfold T
        split_ifs
        · exact norm_sub_le _ _
        · rw [norm_zero]; positivity
    _ ≤ _ := by rw [Finset.sum_add_distrib]; unfold nn; linarith

theorem W_bound (hN5 : 5 ≤ N) (u v : (Fin a → ZMod N) → ℂ) :
    ‖∑ x, star (u x) * W v x‖ ≤ 2 * (a * (a - 1)) * (nn u * nn v) := by
  have h1 := one_ne hN5
  have h2 : (-1 : ZMod N) ≠ 0 := neg_ne_zero.mpr h1
  have he : ∑ x, star (u x) * W v x = (2 : ℂ)⁻¹ * ∑ l, ∑ m,
      (∑ x, star (u x) * T l m 1 v x + ∑ x, star (u x) * T l m (-1) v x) := by
    simp_rw [← Finset.sum_add_distrib]
    unfold W
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ => by ring
  have hcount : ∑ l : Fin a, ∑ m : Fin a, (if l = m then (0 : ℝ) else 1) = a * (a - 1) := by
    have (l : Fin a) : ∑ m : Fin a, (if l = m then (0 : ℝ) else 1) = a - 1 := by
      have h (m : Fin a) : (if l = m then (0 : ℝ) else 1) = 1 - if l = m then 1 else 0 := by
        split_ifs <;> norm_num
      simp_rw [h, Finset.sum_sub_distrib]; simp
    simp_rw [this]; simp; ring
  rw [he, norm_mul]
  have hb : ‖∑ l : Fin a, ∑ m : Fin a,
      (∑ x, star (u x) * T l m 1 v x + ∑ x, star (u x) * T l m (-1) v x)‖ ≤
      ∑ l : Fin a, ∑ m : Fin a, (if l = m then (0 : ℝ) else 1) * (4 * (nn u * nn v)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_))
    by_cases hlm : l = m
    · subst hlm; rw [T_self l h1, T_self l h2]; simp
    · rw [if_neg hlm]
      have := norm_add_le (∑ x, star (u x) * T l m 1 v x) (∑ x, star (u x) * T l m (-1) v x)
      linarith [T_bound l m 1 u v, T_bound l m (-1) u v]
  simp_rw [← Finset.sum_mul, hcount] at hb
  have h3 : ‖(2 : ℂ)⁻¹‖ = 1 / 2 := by norm_num
  rw [h3]
  linarith
end OddRingLargeSpin
end

section
open Matrix BigOperators
namespace OddRingLargeSpin
variable {N a : ℕ} [NeZero N]

/-- The free hopping operator. -/
noncomputable def K (f : (Fin a → ZMod N) → ℂ) (x : Fin a → ZMod N) : ℂ :=
  ∑ l, ((f (x + Pi.single l 1) - f x) + (f (x + Pi.single l (-1)) - f x))

/-- The eigenvalue of the free hopping operator on a plane wave. -/
noncomputable def kap (k : Fin a → ZMod N) : ℝ := ∑ l, (2 * cs (k l) - 2)

theorem F_K (f : (Fin a → ZMod N) → ℂ) (k) : F (K f) k = (kap k : ℂ) * F f k := by
  unfold K
  rw [F_sum]
  simp_rw [F_add, F_sub, F_shift, dotProduct_single, mul_one, mul_neg, mul_one]
  unfold kap
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := ch_add_neg (k l)
  push_cast at this ⊢
  linear_combination (F f k) * this

theorem kap_PP {k : Fin a → ZMod N} (hk : PP k) : kap k = a * (2 * cs (hf N) - 2) := by
  unfold kap
  rw [Finset.sum_congr rfl (g := fun _ => 2 * cs (hf N) - 2)]
  · simp; ring
  · intro l _
    rcases hk l with h | h <;> rw [h]
    rw [cs_neg]

theorem kap_not_PP (hN5 : 5 ≤ N) (ho : Odd N) {k : Fin a → ZMod N} (hk : ¬ PP k) :
    a * (2 * cs (hf N) - 2) + 32 / (N : ℝ) ^ 2 ≤ kap k := by
  unfold PP at hk
  push Not at hk
  obtain ⟨p, hp1, hp2⟩ := hk
  have hg := cs_gap hN5 ho hp1 hp2
  have hpos : 0 ≤ 16 / (N : ℝ) ^ 2 := by positivity
  have hall (l : Fin a) : 0 ≤ cs (k l) - cs (hf N) := by
    by_cases h : k l = hf N
    · rw [h]; simp
    by_cases h' : k l = -hf N
    · rw [h', cs_neg]; simp
    linarith [cs_gap hN5 ho h h']
  have h1 := Finset.single_le_sum (f := fun l => cs (k l) - cs (hf N))
    (fun l _ => hall l) (Finset.mem_univ p)
  have h2 : kap k = a * (2 * cs (hf N) - 2) + 2 * ∑ l, (cs (k l) - cs (hf N)) := by
    unfold kap
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h2]
  have h3 : 32 / (N : ℝ) ^ 2 = 2 * (16 / (N : ℝ) ^ 2) := by ring
  rw [h3]
  linarith

theorem F_swap (f : (Fin a → ZMod N) → ℂ) (hs : ∀ i j x, f (x ∘ Equiv.swap i j) = f x) (i j k) :
    F f (k ∘ Equiv.swap i j) = F f k := by
  unfold F
  let e : Equiv.Perm (Fin a → ZMod N) := Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl _)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : e x = x ∘ Equiv.swap i j := by funext t; simp [e, Equiv.arrowCongr]
  rw [he, hs]
  congr 3
  exact Equiv.sum_comp (Equiv.swap i j) fun t => k t * x t

theorem parseval_self (f : (Fin a → ZMod N) → ℂ) : ∑ k, ‖F f k‖ ^ 2 = (N : ℝ) ^ a * nn f ^ 2 := by
  have h := parseval f f
  have h1 (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; exact Complex.conj_mul' z
  simp_rw [h1] at h
  rw [nn_sq]
  exact_mod_cast h

/-- The scalar inequality behind the threshold. -/
theorem scalar_end {A M s m p q : ℝ} (hA : 2 ≤ A) (hM : 5 ≤ M) (hs : A ^ 3 * M ^ 3 ≤ 8 * s)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : m ≤ (2 * A * (A - 1) + (A - 1)) / M)
    (h1 : (s * (32 / M ^ 2) - m) * q ^ 2 ≤ 2 * (A * (A - 1)) * (q * p + q * q))
    (h2 : (A - 1) / M * p ^ 2 ≤ 2 * (A * (A - 1)) * (p * q)) : p = 0 ∧ q = 0 := by
  have hM0 : 0 < M := by linarith
  have hpq : p ≤ 2 * A * M * q := by
    rcases hp.eq_or_lt with h | h
    · rw [← h]; positivity
    · have h3 : (A - 1) / M * p ^ 2 * M = (A - 1) * p ^ 2 := by field_simp
      have h4 := mul_le_mul_of_nonneg_right h2 hM0.le
      rw [h3] at h4
      have h5 : ((A - 1) * p) * p ≤ ((A - 1) * p) * (2 * A * M * q) := by nlinarith
      exact le_of_mul_le_mul_left h5 (mul_pos (by linarith) h)
  have hq0 : q = 0 := by
    by_contra hne
    have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hne)
    have h3 : 4 * A ^ 3 * M ≤ s * (32 / M ^ 2) := by
      have : s * (32 / M ^ 2) = 4 * (8 * s) / M ^ 2 := by ring
      rw [this, le_div_iff₀ (by positivity)]
      calc 4 * A ^ 3 * M * M ^ 2 = 4 * (A ^ 3 * M ^ 3) := by ring
        _ ≤ _ := by linarith
    have hm2 : m ≤ 2 * A * (A - 1) + (A - 1) := by
      refine hm.trans (div_le_self ?_ (by linarith))
      nlinarith
    have hAA : 0 ≤ A * (A - 1) := mul_nonneg (by linarith) (by linarith)
    have h4 : 2 * (A * (A - 1)) * (q * p + q * q) ≤ 2 * (A * (A - 1)) * (2 * A * M + 1) * q ^ 2 := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpq hq)
        (show 0 ≤ 2 * (A * (A - 1)) by linarith)
      nlinarith
    have h5 : s * (32 / M ^ 2) - m ≤ 2 * (A * (A - 1)) * (2 * A * M + 1) :=
      le_of_mul_le_mul_right (h1.trans h4) (by positivity)
    have h6 : 4 * A ^ 2 * M ≤ 4 * (A * (A - 1)) + (A - 1) := by nlinarith
    have h7 : 4 * A ^ 2 * 5 ≤ 4 * A ^ 2 * M := by
      apply mul_le_mul_of_nonneg_left hM; positivity
    nlinarith
  refine ⟨le_antisymm ?_ hp, hq0⟩
  rw [hq0] at hpq; simpa using hpq

/-- A symmetric eigenfunction without the two extreme Fourier coefficients has high energy. -/
theorem core (hN5 : 5 ≤ N) (ho : Odd N) (ha : 1 ≤ a) {s t : ℝ}
    (hs : (a : ℝ) ^ 3 * (N : ℝ) ^ 3 ≤ 8 * s) (f : (Fin a → ZMod N) → ℂ) (hne : f ≠ 0)
    (hsym : ∀ i j x, f (x ∘ Equiv.swap i j) = f x)
    (heq : ∀ x, (s : ℂ) * K f x + W f x = (t : ℂ) * f x)
    (h1 : F f (fun _ => hf N) = 0) (h2 : F f (fun _ => -hf N) = 0) :
    s * (a * (2 * cs (hf N) - 2)) + (a * (a - 1) * (1 - cs (hf N)) + (a - 1)) / N < t := by
  classical
  by_contra! hcon
  have hNR : (5 : ℝ) ≤ N := by exact_mod_cast hN5
  have hN0 : (0 : ℝ) < N := by linarith
  have hNa : (0 : ℝ) < (N : ℝ) ^ a := pow_pos hN0 _
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hspos : 0 < s := by
    have : 0 < (a : ℝ) ^ 3 * (N : ℝ) ^ 3 := by positivity
    linarith
  set Z : (Fin a → ZMod N) → ℂ := fun k => if PP k then F f k else 0 with hZdef
  have hZ : ∀ k, ¬ PP k → Z k = 0 := fun k hk => if_neg hk
  have hZs : ∀ i j k, Z (k ∘ Equiv.swap i j) = Z k := by
    intro i j k
    have hP : PP (k ∘ Equiv.swap i j) ↔ PP k := by
      constructor
      · intro h l
        have := h (Equiv.swap i j l)
        simpa using this
      · intro h l; exact h _
    simp only [hZdef, hP, F_swap f hsym]
  set u := G Z with hu
  set y : (Fin a → ZMod N) → ℂ := fun x => f x - u x with hy
  have hFu (k) : F u k = Z k := F_G Z k
  have hFy (k) : F y k = if PP k then 0 else F f k := by
    rw [hy, F_sub, hFu]; simp only [hZdef]; split_ifs <;> ring
  have hE (k) : ((s * kap k : ℝ) : ℂ) * F f k + F (W f) k = (t : ℂ) * F f k := by
    have h3 : F (fun x => (s : ℂ) * K f x + W f x) k = F (fun x => (t : ℂ) * f x) k := by
      congr 1; funext x; exact heq x
    rw [F_add, F_smul, F_smul, F_K] at h3
    push_cast; rw [← h3]; ring
  have hsq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; exact Complex.conj_mul' z
  have hWadd (x) : W f x = W u x + W y x := by
    have hT (l m : Fin a) (r : ZMod N) : T l m r f x = T l m r u x + T l m r y x := by
      unfold T; split_ifs
      · simp only [hy]; ring
      · ring
    unfold W
    simp_rw [hT]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hpW (g : (Fin a → ZMod N) → ℂ) : ∑ k, star (F g k) * F (W f) k =
      (N : ℂ) ^ a * (∑ x, star (g x) * W u x + ∑ x, star (g x) * W y x) := by
    rw [parseval, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [hWadd, mul_add]
  -- the energy identity on the complement
  have hA : ∑ k, (t - s * kap k) * ‖F y k‖ ^ 2 =
      (N : ℝ) ^ a * (∑ x, star (y x) * W u x + ∑ x, star (y x) * W y x).re := by
    have h3 : ((∑ k, (t - s * kap k) * ‖F y k‖ ^ 2 : ℝ) : ℂ) = ∑ k, star (F y k) * F (W f) k := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_mul, ← hsq, hFy]
      split_ifs
      · simp
      · have := hE k; push_cast at this ⊢; linear_combination (-star (F f k)) * this
    rw [hpW] at h3
    have := congrArg Complex.re h3
    rw [Complex.ofReal_re] at this
    rw [this, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hB : (t - s * (a * (2 * cs (hf N) - 2))) * ((N : ℝ) ^ a * nn u ^ 2) =
      (N : ℝ) ^ a * (∑ x, star (u x) * W u x + ∑ x, star (u x) * W y x).re := by
    have h3 : (((t - s * (a * (2 * cs (hf N) - 2))) * ((N : ℝ) ^ a * nn u ^ 2) : ℝ) : ℂ) =
        ∑ k, star (F u k) * F (W f) k := by
      rw [← parseval_self, Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_mul, ← hsq, hFu]
      by_cases hk : PP k
      · have := hE k
        rw [kap_PP hk] at this
        simp only [hZdef, if_pos hk]
        push_cast at this ⊢; linear_combination (-star (F f k)) * this
      · rw [hZ k hk]; simp
    rw [hpW] at h3
    have := congrArg Complex.re h3
    rw [Complex.ofReal_re] at this
    rw [this, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hconst {k : Fin a → ZMod N} (hk : PP k) (hz : Z k ≠ 0) : ∃ l m, k l ≠ k m := by
    by_contra! hall
    apply hz
    simp only [hZdef, if_pos hk]
    have hk0 : k = fun _ => k ⟨0, ha⟩ := funext fun l => hall l _
    rcases hk ⟨0, ha⟩ with h | h <;> rw [h] at hk0 <;> rw [hk0]
    · exact h1
    · exact h2
  -- the first-order energy on the degenerate space
  have hC : ((a * (a - 1) * (1 - cs (hf N)) + 2 * (a - 1)) / N : ℝ) * nn u ^ 2 ≤
      (∑ x, star (u x) * W u x).re := by
    have h3 := parseval u (W u)
    have h4 : ∑ k, star (F u k) * F (W u) k = ((∑ k, ((a * (a - 1) * (1 - cs (hf N)) +
        nd k * (cs (1 : ZMod N) - cs (hf N))) / N) * ‖F u k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_mul, ← hsq, hFu]
      by_cases hk : PP k
      · rw [hu, F_W hN5 ho Z hZ hZs hk]; ring
      · rw [hZ k hk]; simp
    rw [h4] at h3
    have h5 := congrArg Complex.re h3
    rw [Complex.ofReal_re, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul] at h5
    refine le_of_mul_le_mul_left ?_ hNa
    rw [← h5, mul_left_comm, ← parseval_self, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hz : Z k = 0
    · rw [hFu, hz]; simp
    · have hk : PP k := by by_contra h; exact hz (hZ k h)
      have hn := nd_lower (hconst hk hz)
      have hd := cs_diff hN5 ho
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      refine div_le_div_of_nonneg_right ?_ hN0.le
      nlinarith
  have hre (g v : (Fin a → ZMod N) → ℂ) :
      -(2 * ((a : ℝ) * (a - 1)) * (nn g * nn v)) ≤ (∑ x, star (g x) * W v x).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans (W_bound hN5 g v))).1
  have hcb := cs_hf_bounds (N := N)
  -- complement inequality
  have hD : (s * (32 / (N : ℝ) ^ 2) - (t - s * (a * (2 * cs (hf N) - 2)))) * nn y ^ 2 ≤
      2 * ((a : ℝ) * (a - 1)) * (nn y * nn u + nn y * nn y) := by
    have h3 : ∑ k, (t - s * kap k) * ‖F y k‖ ^ 2 ≤
        ((t - s * (a * (2 * cs (hf N) - 2))) - s * (32 / (N : ℝ) ^ 2)) *
          ((N : ℝ) ^ a * nn y ^ 2) := by
      rw [← parseval_self, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : PP k
      · rw [hFy, if_pos hk]; simp
      · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have := mul_le_mul_of_nonneg_left (kap_not_PP hN5 ho hk) hspos.le
        linarith
    rw [hA, mul_left_comm] at h3
    have h4 := le_of_mul_le_mul_left h3 hNa
    rw [Complex.add_re] at h4
    linarith [hre y u, hre y y]
  have hP2 : (t - s * (a * (2 * cs (hf N) - 2))) * nn u ^ 2 =
      (∑ x, star (u x) * W u x).re + (∑ x, star (u x) * W y x).re := by
    rw [mul_left_comm] at hB
    rw [← Complex.add_re]
    exact mul_left_cancel₀ hNa.ne' hB
  have hzero : nn u = 0 ∧ nn y = 0 := by
    rcases (by omega : a = 1 ∨ 2 ≤ a) with h | h
    · have hu0 : nn u = 0 := by
        have h3 : ∑ k, ‖F u k‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [hFu]
          by_cases hz : Z k = 0
          · rw [hz]; simp
          · exfalso
            have hk : PP k := by by_contra h; exact hz (hZ k h)
            obtain ⟨l, m, hlm⟩ := hconst hk hz
            exact hlm (by congr 1; apply Fin.ext; have := l.isLt; have := m.isLt; omega)
        rw [parseval_self] at h3
        exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h3).resolve_left hNa.ne')
      refine ⟨hu0, ?_⟩
      rw [hu0] at hD
      have ha1 : (a : ℝ) = 1 := by exact_mod_cast h
      rw [ha1] at hD hcon
      have h4 : 0 < s * (32 / (N : ℝ) ^ 2) := by positivity
      norm_num at hD hcon
      by_contra hy0
      have h5 : 0 < nn y ^ 2 := by positivity
      nlinarith
    · have h2R : (2 : ℝ) ≤ a := by exact_mod_cast h
      refine scalar_end h2R hNR hs (nn_nonneg u) (nn_nonneg y) ?_ hD ?_
      · have : (a * (a - 1) * (1 - cs (hf N)) + (a - 1)) / (N : ℝ) ≤
            (2 * a * (a - 1) + (a - 1)) / N := by
          refine div_le_div_of_nonneg_right ?_ hN0.le
          have : 0 ≤ (a : ℝ) * (a - 1) := mul_nonneg (by linarith) (by linarith)
          nlinarith
        linarith
      · have h3 := hre u y
        have h4 : (t - s * (a * (2 * cs (hf N) - 2))) * nn u ^ 2 ≤
            (a * (a - 1) * (1 - cs (hf N)) + (a - 1)) / N * nn u ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        have h5 : ((a : ℝ) - 1) / N * nn u ^ 2 =
            ((a * (a - 1) * (1 - cs (hf N)) + 2 * (a - 1)) / N : ℝ) * nn u ^ 2 -
            (a * (a - 1) * (1 - cs (hf N)) + (a - 1)) / N * nn u ^ 2 := by ring
        rw [h5]; linarith
  apply hne
  funext x
  have hz {g : (Fin a → ZMod N) → ℂ} (h : nn g = 0) : g x = 0 := by
    have h3 := nn_sq g
    rw [h] at h3
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg ‖g x‖)).mp
      (by rw [← h3]; norm_num) x (Finset.mem_univ x)
    simpa using this
  have h3 := hz hzero.2
  have h4 := hz hzero.1
  simp only [hy] at h3
  rw [h4, sub_zero] at h3
  exact h3
end OddRingLargeSpin
end

section
open Matrix BigOperators
open OMA.S_heisenberg_spin_rings_odd_k_rule
namespace OddRingLargeSpin
variable {N d : ℕ}

/-- Move one unit from site `i` to site `j`. -/
def mv (σ : Fin N → Fin d) (i j : Fin N) : Fin N → Fin d := fun k =>
  if k = i then ⟨(σ i : ℕ) - 1, by have := (σ i).isLt; omega⟩
  else if k = j then ⟨min ((σ j : ℕ) + 1) (d - 1), by have := (σ i).isLt; omega⟩ else σ k

noncomputable def hop (σ : Fin N → Fin d) (i j : Fin N) : ℝ :=
  Real.sqrt ((σ i : ℕ) * ((d : ℝ) - (σ i : ℕ))) *
    Real.sqrt (((σ j : ℕ) + 1) * ((d : ℝ) - ((σ j : ℕ) + 1)))

theorem hop_term {i j : Fin N} (hij : i ≠ j) (σ τ : Fin N → Fin d)
    (hh : ∀ k, k ≠ i → k ≠ j → σ k = τ k) :
    sm d (σ i) (τ i) * sp d (σ j) (τ j) = if τ = mv σ i j then (hop σ i j : ℂ) else 0 := by
  have hj := (σ j).isLt
  have hi := (σ i).isLt
  have hτj := (τ j).isLt
  rw [sm_transpose]
  by_cases h1 : (σ i : ℕ) = (τ i : ℕ) + 1
  · by_cases h2 : (τ j : ℕ) = (σ j : ℕ) + 1
    · have he : τ = mv σ i j := by
        funext k
        unfold mv
        by_cases hk : k = i
        · subst hk; rw [if_pos rfl]; apply Fin.ext; simp only; omega
        · rw [if_neg hk]
          by_cases hk' : k = j
          · subst hk'; rw [if_pos rfl]; apply Fin.ext; simp only; omega
          · rw [if_neg hk', hh k hk hk']
      rw [if_pos he]
      simp only [sp, Matrix.of_apply, if_pos h1, if_pos h2, hop]
      rw [h2]; push_cast; ring
    · have h0 : sp d (σ j) (τ j) = 0 := by simp [sp, h2]
      rw [h0, mul_zero]
      split_ifs with he
      · have h3 : (τ j : ℕ) = min ((σ j : ℕ) + 1) (d - 1) := by
          rw [he]; unfold mv; rw [if_neg hij.symm, if_pos rfl]
        have h4 : (σ j : ℕ) + 1 = d := by omega
        have h5 : ((σ j : ℕ) : ℝ) + 1 = d := by exact_mod_cast h4
        simp [hop, h5]
      · rfl
  · have h0 : sp d (τ i) (σ i) = 0 := by simp [sp, h1]
    rw [h0, zero_mul]
    split_ifs with he
    · have h3 : (τ i : ℕ) = (σ i : ℕ) - 1 := by rw [he]; unfold mv; rw [if_pos rfl]
      have h4 : (σ i : ℕ) = 0 := by omega
      simp [hop, h4]
    · rfl

theorem mv_agree (σ : Fin N → Fin d) (i j k : Fin N) (hi : k ≠ i) (hj : k ≠ j) :
    σ k = mv σ i j k := by unfold mv; rw [if_neg hi, if_neg hj]

theorem exchange_act {i j : Fin N} (hij : i ≠ j) (v : (Fin N → Fin d) → ℂ) (σ : Fin N → Fin d) :
    ∑ τ, exchange d i j σ τ * v τ =
      (((d : ℂ) - 1) / 2 - (σ i : ℕ)) * (((d : ℂ) - 1) / 2 - (σ j : ℕ)) * v σ +
      (2 : ℂ)⁻¹ * ((hop σ i j : ℂ) * v (mv σ i j) + (hop σ j i : ℂ) * v (mv σ j i)) := by
  classical
  have h (τ : Fin N → Fin d) : exchange d i j σ τ * v τ =
      (if σ = τ then (((d : ℂ) - 1) / 2 - (σ i : ℕ)) * (((d : ℂ) - 1) / 2 - (σ j : ℕ)) * v τ else 0) +
      ((if τ = mv σ i j then (2 : ℂ)⁻¹ * ((hop σ i j : ℂ) * v τ) else 0) +
       (if τ = mv σ j i then (2 : ℂ)⁻¹ * ((hop σ j i : ℂ) * v τ) else 0)) := by
    rw [exchange_apply i j hij]
    by_cases hh : ∀ k, k ≠ i → k ≠ j → σ k = τ k
    · rw [if_pos hh, hop_term hij σ τ hh, mul_comm (sp d (σ i) (τ i)),
        hop_term hij.symm σ τ (fun k h1 h2 => hh k h2 h1)]
      split_ifs <;> ring
    · have h1 : τ ≠ mv σ i j := fun he => hh fun k hi hj => by rw [he]; exact mv_agree σ i j k hi hj
      have h2 : τ ≠ mv σ j i := fun he => hh fun k hi hj => by rw [he]; exact mv_agree σ j i k hj hi
      rw [if_neg hh, if_neg h1, if_neg h2]
      split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- The product of binomial coefficients. Dividing a vector by its square root `w` turns the
square-root hopping amplitudes into polynomial ones. -/
def wt (σ : Fin N → Fin d) : ℕ := ∏ i, (d - 1).choose (σ i)
noncomputable def w (σ : Fin N → Fin d) : ℝ := Real.sqrt (wt σ)

theorem wt_pos (σ : Fin N → Fin d) : 0 < wt σ :=
  Finset.prod_pos fun i _ => Nat.choose_pos (by have := (σ i).isLt; omega)
theorem w_pos (σ : Fin N → Fin d) : 0 < w σ := Real.sqrt_pos.mpr (by exact_mod_cast wt_pos σ)
theorem w_sq (σ : Fin N → Fin d) : w σ ^ 2 = wt σ := Real.sq_sqrt (Nat.cast_nonneg _)

theorem wt_split {i j : Fin N} (hij : i ≠ j) (σ : Fin N → Fin d) :
    wt σ = (d - 1).choose (σ i) * ((d - 1).choose (σ j) *
      ∏ k ∈ (Finset.univ.erase i).erase j, (d - 1).choose (σ k)) := by
  unfold wt
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (show j ∈ Finset.univ.erase i by simp [hij.symm])]

theorem hop_w {i j : Fin N} (hij : i ≠ j) (σ : Fin N → Fin d) :
    hop σ i j * w (mv σ i j) = (σ i : ℕ) * ((d : ℝ) - 1 - (σ j : ℕ)) * w σ := by
  have hj := (σ j).isLt
  have hi := (σ i).isLt
  have hiR : ((σ i : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast hi
  have hjR : ((σ j : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast hj
  by_cases h1 : (σ i : ℕ) = 0
  · simp [hop, h1]
  by_cases h2 : (σ j : ℕ) + 1 = d
  · have h5 : ((σ j : ℕ) : ℝ) + 1 = d := by exact_mod_cast h2
    have h6 : (d : ℝ) - 1 - (σ j : ℕ) = 0 := by linarith
    rw [h6]; simp [hop, h5]
  have hmi : ((mv σ i j i : Fin d) : ℕ) = (σ i : ℕ) - 1 := by unfold mv; rw [if_pos rfl]
  have hmj : ((mv σ i j j : Fin d) : ℕ) = (σ j : ℕ) + 1 := by
    unfold mv; rw [if_neg hij.symm, if_pos rfl]; simp only; omega
  have hR : ∏ k ∈ (Finset.univ.erase i).erase j, (d - 1).choose (mv σ i j k) =
      ∏ k ∈ (Finset.univ.erase i).erase j, (d - 1).choose (σ k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    rw [← mv_agree σ i j k hk.2 hk.1]
  have hc1 := Nat.choose_succ_right_eq (d - 1) ((σ i : ℕ) - 1)
  have hc2 := Nat.choose_succ_right_eq (d - 1) (σ j : ℕ)
  rw [show (σ i : ℕ) - 1 + 1 = (σ i : ℕ) by omega,
    show d - 1 - ((σ i : ℕ) - 1) = d - (σ i : ℕ) by omega] at hc1
  have hc1R : ((d - 1).choose (σ i) : ℝ) * (σ i : ℕ) =
      (d - 1).choose ((σ i : ℕ) - 1) * ((d : ℝ) - (σ i : ℕ)) := by
    rw [← Nat.cast_sub hi.le]; exact_mod_cast hc1
  have hc2R : ((d - 1).choose ((σ j : ℕ) + 1) : ℝ) * ((σ j : ℕ) + 1) =
      (d - 1).choose (σ j) * ((d : ℝ) - 1 - (σ j : ℕ)) := by
    have : ((d - 1 - (σ j : ℕ) : ℕ) : ℝ) = (d : ℝ) - 1 - (σ j : ℕ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
    rw [← this]; exact_mod_cast hc2
  have hsq : ((σ i : ℕ) * ((d : ℝ) - (σ i : ℕ))) * (((σ j : ℕ) + 1) * ((d : ℝ) - ((σ j : ℕ) + 1))) *
      (wt (mv σ i j) : ℝ) = ((σ i : ℕ) * ((d : ℝ) - 1 - (σ j : ℕ))) ^ 2 * (wt σ : ℝ) := by
    rw [wt_split hij, wt_split hij σ, hmi, hmj, hR]
    push_cast
    set R : ℝ := ∏ k ∈ (Finset.univ.erase i).erase j, ((d - 1).choose (σ k) : ℝ)
    linear_combination (-(σ i : ℕ) * ((d : ℝ) - ((σ j : ℕ) + 1)) *
        ((d - 1).choose ((σ j : ℕ) + 1) * ((σ j : ℕ) + 1)) * R) * hc1R +
      ((σ i : ℕ) * ((d : ℝ) - ((σ j : ℕ) + 1)) * ((d - 1).choose (σ i) * (σ i : ℕ)) * R) * hc2R
  have hA : 0 ≤ (σ i : ℕ) * ((d : ℝ) - (σ i : ℕ)) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hB : 0 ≤ (((σ j : ℕ) : ℝ) + 1) * ((d : ℝ) - ((σ j : ℕ) + 1)) :=
    mul_nonneg (by positivity) (by linarith)
  have hC : 0 ≤ ((σ i : ℕ) : ℝ) * ((d : ℝ) - 1 - (σ j : ℕ)) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  unfold hop w
  rw [← Real.sqrt_mul hA, ← Real.sqrt_mul (mul_nonneg hA hB), hsq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]

/-- The Hamiltonian in the rational gauge. -/
theorem ham_act (hN : 2 ≤ N) (U : (Fin N → Fin d) → ℂ) (σ : Fin N → Fin d) :
    (hamiltonian N d).mulVec (fun τ => (w τ : ℂ) * U τ) σ = (w σ : ℂ) * ∑ i,
      ((((d : ℂ) - 1) / 2 - (σ i : ℕ)) * (((d : ℂ) - 1) / 2 - (σ (finRotate N i) : ℕ)) * U σ +
      (2 : ℂ)⁻¹ * ((σ i : ℕ) * ((d : ℂ) - 1 - (σ (finRotate N i) : ℕ)) * U (mv σ i (finRotate N i)) +
        (σ (finRotate N i) : ℕ) * ((d : ℂ) - 1 - (σ i : ℕ)) * U (mv σ (finRotate N i) i))) := by
  have h1 : (hamiltonian N d).mulVec (fun τ => (w τ : ℂ) * U τ) σ =
      ∑ i, ∑ τ, exchange d i (finRotate N i) σ τ * ((w τ : ℂ) * U τ) := by
    simp only [hamiltonian, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hij := ring_nofix hN i
  rw [exchange_act hij]
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) (hop_w hij σ)
  have h3 := congrArg (fun r : ℝ => (r : ℂ)) (hop_w hij.symm σ)
  push_cast at h2 h3
  linear_combination ((2 : ℂ)⁻¹ * U (mv σ i (finRotate N i))) * h2 +
    ((2 : ℂ)⁻¹ * U (mv σ (finRotate N i) i)) * h3
end OddRingLargeSpin
end

section
open Matrix BigOperators Polynomial
namespace OddRingLargeSpin
variable {N d : ℕ}

theorem gen (c : Fin N → ℕ → ℕ) (a : ℕ) :
    ∑ σ : Fin N → Fin d, (if ∑ i, (σ i : ℕ) = a then ∏ i, c i (σ i) else 0) =
      (∏ i, ∑ m : Fin d, C (c i m) * X ^ (m : ℕ) : ℕ[X]).coeff a := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_prod, coeff_C_mul_X_pow]
  simp only [eq_comm]

theorem binom_poly (hd : 1 ≤ d) :
    (∑ m : Fin d, C ((d - 1).choose m) * X ^ (m : ℕ) : ℕ[X]) = (X + 1) ^ (d - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => (C ((d - 1).choose m) * X ^ m : ℕ[X])) d, add_pow]
  rw [show d - 1 + 1 = d by omega]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_pow, mul_one, mul_comm]; simp

theorem binom_poly' (hd : 2 ≤ d) :
    (∑ m : Fin d, C ((d - 1).choose m * m) * X ^ (m : ℕ) : ℕ[X]) =
      C (d - 1) * X * (X + 1) ^ (d - 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => (C ((d - 1).choose m * m) * X ^ m : ℕ[X])) d]
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  rw [Finset.sum_range_succ', show e + 2 - 1 = e + 1 by omega, show e + 2 - 2 = e by omega, add_pow,
    Finset.mul_sum]
  simp only [mul_zero, map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := Nat.add_one_mul_choose_eq e m
  rw [← h, one_pow, mul_one, pow_succ, map_mul]
  have : ((e.choose m : ℕ) : ℕ[X]) = C (e.choose m) := by simp
  rw [this]; ring

theorem wt_total (hd : 1 ≤ d) (a : ℕ) :
    ∑ σ : Fin N → Fin d, (if ∑ i, (σ i : ℕ) = a then wt σ else 0) = (N * (d - 1)).choose a := by
  unfold wt
  rw [gen (fun _ m => (d - 1).choose m)]
  rw [binom_poly hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    coeff_X_add_one_pow, mul_comm]; simp

theorem wt_pair (hd : 2 ≤ d) {i j : Fin N} (hij : i ≠ j) (a : ℕ) (ha : 2 ≤ a) :
    ∑ σ : Fin N → Fin d, (if ∑ i, (σ i : ℕ) = a then wt σ * ((σ i : ℕ) * (σ j : ℕ)) else 0) =
      (d - 1) ^ 2 * (N * (d - 1) - 2).choose (a - 2) := by
  classical
  let c : Fin N → ℕ → ℕ := fun k m => (d - 1).choose m * if k = i ∨ k = j then m else 1
  have h1 (σ : Fin N → Fin d) : wt σ * ((σ i : ℕ) * (σ j : ℕ)) = ∏ k, c k (σ k) := by
    simp only [c, Finset.prod_mul_distrib]
    unfold wt
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (show j ∈ Finset.univ.erase i by simp [hij.symm])]
    rw [Finset.prod_eq_one]
    · simp
    · intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      rw [if_neg (by rintro (h | h); exacts [hk.2 h, hk.1 h])]
  simp_rw [h1]
  rw [gen]
  have hi : (∑ m : Fin d, C (c i m) * X ^ (m : ℕ) : ℕ[X]) = C (d - 1) * X * (X + 1) ^ (d - 2) := by
    rw [← binom_poly' hd]; simp [c]
  have hj : (∑ m : Fin d, C (c j m) * X ^ (m : ℕ) : ℕ[X]) = C (d - 1) * X * (X + 1) ^ (d - 2) := by
    rw [← binom_poly' hd]; simp [c]
  have hk : ∏ k ∈ (Finset.univ.erase i).erase j, (∑ m : Fin d, C (c k m) * X ^ (m : ℕ) : ℕ[X]) =
      (X + 1) ^ ((d - 1) * (N - 2)) := by
    rw [Finset.prod_congr rfl (g := fun _ => (X + 1) ^ (d - 1))]
    · rw [Finset.prod_const, Finset.card_erase_of_mem (by simp [hij.symm]),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, ← pow_mul]
      rfl
    · intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      rw [← binom_poly (by omega)]
      have : ¬ (k = i ∨ k = j) := by rintro (h | h); exacts [hk.2 h, hk.1 h]
      simp [c, this]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (show j ∈ Finset.univ.erase i by simp [hij.symm]), hi, hj, hk]
  have hN : 2 ≤ N := by
    have := i.isLt; have := j.isLt
    by_contra h
    exact hij (Fin.ext (by omega))
  have hexp : (d - 2) + (d - 2) + (d - 1) * (N - 2) = N * (d - 1) - 2 := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
    simp only [Nat.add_sub_cancel, show e + 2 - 1 = e + 1 by omega]
    have : (M + 2) * (e + 1) = e + e + (e + 1) * M + 2 := by ring
    omega
  have hp : (C (d - 1) * X * (X + 1) ^ (d - 2) * (C (d - 1) * X * (X + 1) ^ (d - 2) *
      (X + 1) ^ ((d - 1) * (N - 2))) : ℕ[X]) =
      C ((d - 1) ^ 2) * ((X + 1) ^ (N * (d - 1) - 2) * X ^ 2) := by
    rw [← hexp, pow_add, pow_add, map_pow]; ring
  rw [hp, coeff_C_mul]
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  rw [coeff_mul_X_pow, coeff_X_add_one_pow]; simp

/-- Exact second moment of the binomial weights at two sites. -/
theorem wt_moment (hd : 2 ≤ d) {i j : Fin N} (hij : i ≠ j) (a : ℕ) :
    (N * (d - 1)) * (N * (d - 1) - 1) *
      ∑ σ : Fin N → Fin d, (if ∑ i, (σ i : ℕ) = a then wt σ * ((σ i : ℕ) * (σ j : ℕ)) else 0) =
    (d - 1) ^ 2 * (a * (a - 1)) *
      ∑ σ : Fin N → Fin d, (if ∑ i, (σ i : ℕ) = a then wt σ else 0) := by
  rw [wt_total (by omega)]
  rcases (by omega : a ≤ 1 ∨ 2 ≤ a) with ha | ha
  · have h0 : a * (a - 1) = 0 := by
      rw [show a - 1 = 0 by omega, mul_zero]
    rw [h0, mul_zero, zero_mul, Finset.sum_eq_zero, mul_zero]
    intro σ _
    split_ifs with h
    · have h1 : (σ i : ℕ) + (σ j : ℕ) ≤ ∑ k, (σ k : ℕ) := by
        rw [← Finset.sum_pair (f := fun k => (σ k : ℕ)) hij]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h2 : (σ i : ℕ) = 0 ∨ (σ j : ℕ) = 0 := by omega
      rcases h2 with h2 | h2 <;> simp [h2]
    · rfl
  · rw [wt_pair hd hij a ha]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
    have hN : 2 ≤ N := by
      have := i.isLt; have := j.isLt
      by_contra h
      exact hij (Fin.ext (by omega))
    have hM : 2 ≤ N * (d - 1) := le_trans hN (Nat.le_mul_of_pos_right _ (by omega))
    obtain ⟨M, hM'⟩ : ∃ M, N * (d - 1) = M + 2 := ⟨N * (d - 1) - 2, by omega⟩
    rw [hM']
    simp only [Nat.add_sub_cancel, show M + 2 - 1 = M + 1 by omega, show b + 2 - 1 = b + 1 by omega]
    have h1 := Nat.add_one_mul_choose_eq (M + 1) (b + 1)
    have h2 := Nat.add_one_mul_choose_eq M b
    calc (M + 2) * (M + 1) * ((d - 1) ^ 2 * M.choose b) =
        (d - 1) ^ 2 * ((M + 1 + 1) * ((M + 1) * M.choose b)) := by ring
      _ = (d - 1) ^ 2 * (((M + 1 + 1) * (M + 1).choose (b + 1)) * (b + 1)) := by rw [h2]; ring
      _ = _ := by rw [h1]; ring
end OddRingLargeSpin
end

section
open Matrix BigOperators
open OMA.S_heisenberg_spin_rings_odd_k_rule
namespace OddRingLargeSpin

theorem exists_min {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (T : V →ₗ[ℂ] V) (hT : T.IsSymmetric) :
    ∃ E : ℝ, (∃ v : V, v ≠ 0 ∧ T v = (E : ℂ) • v) ∧
      ∀ v : V, E * ‖v‖ ^ 2 ≤ RCLike.re (inner ℂ (T v) v) := by
  have h := hT.hasEigenvalue_iInf_of_finiteDimensional
  refine ⟨⨅ x : { x : V // x ≠ 0 }, RCLike.re (inner ℂ (T x) (x : V)) / ‖(x : V)‖ ^ 2, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩
  · intro v
    by_cases hv : v = 0
    · subst hv; simp
    have hpos : 0 < ‖v‖ ^ 2 := by positivity
    have hb : BddBelow (Set.range fun x : { x : V // x ≠ 0 } =>
        RCLike.re (inner ℂ (T x) x) / ‖(x : V)‖ ^ 2) := by
      refine ⟨-‖LinearMap.toContinuousLinearMap T‖, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hx : 0 < ‖(x : V)‖ ^ 2 := by have := x.2; positivity
      simp only
      rw [le_div_iff₀ hx]
      have h1 : |RCLike.re (inner ℂ (T x) (x : V))| ≤ ‖T x‖ * ‖(x : V)‖ :=
        (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      have h2 : ‖T x‖ ≤ ‖LinearMap.toContinuousLinearMap T‖ * ‖(x : V)‖ :=
        (LinearMap.toContinuousLinearMap T).le_opNorm x
      have h3 := (abs_le.mp h1).1
      nlinarith [norm_nonneg (x : V)]
    have := ciInf_le hb ⟨v, hv⟩
    rwa [le_div_iff₀ hpos] at this

/-- The lowest level of an occupied sector exists and is bounded by every trial energy. -/
theorem least_level {N d a : ℕ} (hN : 2 ≤ N) (hne : ∃ v ∈ sector N d a, v ≠ 0) :
    ∃ E : ℝ, IsLeast (sectorLevels N d a) E ∧ ∀ v ∈ sector N d a,
      E * ∑ σ, ‖v σ‖ ^ 2 ≤ (∑ σ, star (v σ) * (hamiltonian N d).mulVec v σ).re := by
  classical
  let L := (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ))
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin N → Fin d)) := (sector N d a).comap L.toLinearMap
  let T := Matrix.toEuclideanLin (hamiltonian N d)
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hamiltonian_hermitian hN)
  have hTL (v) : L (T v) = (hamiltonian N d).mulVec (L v) := rfl
  have hinv : ∀ v ∈ S, T v ∈ S := by
    intro v hv
    change L (T v) ∈ sector N d a
    rw [hTL]; exact sector_invariant_H hN _ hv
  obtain ⟨v0, hv0, hv0n⟩ := hne
  have : Nontrivial S := by
    refine ⟨⟨⟨L.symm v0, by change L (L.symm v0) ∈ sector N d a; rwa [L.apply_symm_apply]⟩, 0, ?_⟩⟩
    intro h
    apply hv0n
    have h1 : L.symm v0 = 0 := congrArg Subtype.val h
    rw [← L.apply_symm_apply v0, h1, map_zero]
  obtain ⟨E, ⟨v, hv, hEv⟩, hmin⟩ := exists_min (V := S) (T.restrict hinv) (hT.restrict_invariant hinv)
  have hbound : ∀ v ∈ sector N d a,
      E * ∑ σ, ‖v σ‖ ^ 2 ≤ (∑ σ, star (v σ) * (hamiltonian N d).mulVec v σ).re := by
    intro u hu
    have h := hmin ⟨L.symm u, by change L (L.symm u) ∈ sector N d a; rwa [L.apply_symm_apply]⟩
    have h1 : ‖(⟨L.symm u, by change L (L.symm u) ∈ sector N d a; rwa [L.apply_symm_apply]⟩ : S)‖ ^ 2 =
        ∑ σ, ‖u σ‖ ^ 2 := EuclideanSpace.norm_sq_eq _
    rw [h1] at h
    refine h.trans (le_of_eq ?_)
    change RCLike.re (inner ℂ (T (L.symm u)) (L.symm u)) = _
    rw [← inner_conj_symm, RCLike.conj_re, PiLp.inner_apply]
    change Complex.re _ = Complex.re _
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact mul_comm _ _
  refine ⟨E, ⟨⟨L v.1, v.2, ?_, ?_⟩, ?_⟩, hbound⟩
  · intro h; apply hv; apply Subtype.ext
    exact L.injective (h.trans (map_zero L).symm)
  · have h1 : T v.1 = (E : ℂ) • v.1 := congrArg Subtype.val hEv
    rw [← hTL, h1, map_smul]
  · rintro e ⟨u, hu, hun, hue⟩
    have h := hbound u hu
    rw [hue] at h
    have h1 : (∑ σ, star (u σ) * ((e : ℂ) • u) σ) = ((e * ∑ σ, ‖u σ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have : star (u σ) * u σ = (‖u σ‖ : ℂ) ^ 2 := Complex.conj_mul' _
      rw [Pi.smul_apply, smul_eq_mul, ← this]; ring
    rw [h1, Complex.ofReal_re] at h
    refine le_of_mul_le_mul_right h ?_
    obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hun
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨σ, Finset.mem_univ _, ?_⟩
    have : 0 < ‖u σ‖ := norm_pos_iff.mpr hσ
    positivity
end OddRingLargeSpin
end

section
open Matrix BigOperators
open OMA.S_heisenberg_spin_rings_odd_k_rule
namespace OddRingLargeSpin

section occ
variable {N a : ℕ} [NeZero N]

/-- The number of particles at a site. -/
def occ (x : Fin a → ZMod N) (i : ZMod N) : ℕ := ∑ l, if x l = i then 1 else 0

theorem occ_le (x : Fin a → ZMod N) (i : ZMod N) : occ x i ≤ a := by
  calc occ x i ≤ ∑ _l : Fin a, 1 := Finset.sum_le_sum fun l _ => by split_ifs <;> norm_num
    _ = a := by simp

theorem sum_occ (x : Fin a → ZMod N) (g : ZMod N → ℂ) :
    ∑ i, (occ x i : ℂ) * g i = ∑ l, g (x l) := by
  unfold occ
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp

theorem sum_occ_nat (x : Fin a → ZMod N) : ∑ i, occ x i = a := by
  unfold occ; rw [Finset.sum_comm]; simp

theorem occ_swap (x : Fin a → ZMod N) (p q : Fin a) (i : ZMod N) :
    occ (x ∘ Equiv.swap p q) i = occ x i :=
  Equiv.sum_comp (Equiv.swap p q) fun l => if x l = i then 1 else 0

theorem occ_shift (x : Fin a → ZMod N) (c i : ZMod N) :
    occ (fun l => x l + c) i = occ x (i - c) := by
  unfold occ
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  exact propext eq_sub_iff_add_eq.symm

theorem occ_move (x : Fin a → ZMod N) (l : Fin a) (r k : ZMod N) :
    occ (x + Pi.single l r) k + (if x l = k then 1 else 0) =
      occ x k + (if x l + r = k then 1 else 0) := by
  classical
  unfold occ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  have h : ∑ m ∈ Finset.univ.erase l, (if (x + Pi.single l r : Fin a → ZMod N) m = k then 1 else 0) =
      ∑ m ∈ Finset.univ.erase l, (if x m = k then 1 else 0) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hm), add_zero]
  rw [h, Pi.add_apply, Pi.single_eq_same]
  ring

theorem occ_surj {τ : ZMod N → ℕ} (h : ∑ i, τ i = a) : ∃ x : Fin a → ZMod N, occ x = τ := by
  have hc : Fintype.card (Fin a) = Fintype.card (Σ i : ZMod N, Fin (τ i)) := by simp [h]
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun l => (e l).1, ?_⟩
  funext i
  unfold occ
  rw [Equiv.sum_comp e fun p => if p.1 = i then 1 else 0, Fintype.sum_sigma]
  refine (Finset.sum_congr rfl (g := fun j => if j = i then τ j else 0) fun j _ => ?_).trans (by simp)
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem W_occ (f : (Fin a → ZMod N) → ℂ) (x : Fin a → ZMod N) :
    W f x = (2 : ℂ)⁻¹ * ∑ l, ((occ x (x l + 1) : ℂ) * (f x - f (x + Pi.single l 1)) +
      (occ x (x l + -1) : ℂ) * (f x - f (x + Pi.single l (-1)))) := by
  unfold W
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_add_distrib]
  unfold T occ
  push_cast
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
end occ

variable {n a d : ℕ}

/-- The spin configuration of a tuple of positions. -/
def cfg (ha : a < d) (x : Fin a → ZMod (n + 1)) : Fin (n + 1) → Fin d :=
  fun i => ⟨occ x (i : ZMod (n + 1)), lt_of_le_of_lt (occ_le x _) ha⟩

theorem cfg_val (ha : a < d) (x : Fin a → ZMod (n + 1)) (i : ZMod (n + 1)) :
    ((cfg ha x i : Fin d) : ℕ) = occ x i := rfl

theorem mv_left {N : ℕ} (σ : Fin N → Fin d) (i j : Fin N) :
    ((mv σ i j i : Fin d) : ℕ) = (σ i : ℕ) - 1 := by unfold mv; rw [if_pos rfl]
theorem mv_right {N : ℕ} (σ : Fin N → Fin d) {i j : Fin N} (h : j ≠ i) :
    ((mv σ i j j : Fin d) : ℕ) = min ((σ j : ℕ) + 1) (d - 1) := by
  unfold mv; rw [if_neg h, if_pos rfl]

theorem mv_cfg_val (ha : a < d) (x : Fin a → ZMod (n + 1)) (l : Fin a) {r : ZMod (n + 1)}
    (hr : r ≠ 0) (k : ZMod (n + 1)) :
    ((mv (cfg ha x) (x l) (x l + r : ZMod (n + 1)) k : Fin d) : ℕ) = occ (x + Pi.single l r) k := by
  have h := occ_move x l r k
  have hle := occ_le (x + Pi.single l r) k
  have hne : ¬ x l + r = x l := fun h => hr (by simpa using h)
  by_cases h1 : x l = k
  · rw [if_pos h1, if_neg (fun h => hne (h.trans h1.symm))] at h
    rw [← h1] at h ⊢
    refine (mv_left (cfg ha x) (x l) _).trans ?_
    change occ x (x l) - 1 = _
    omega
  · rw [if_neg h1] at h
    by_cases h2 : x l + r = k
    · rw [if_pos h2] at h
      rw [← h2] at h hle ⊢
      refine (mv_right (cfg ha x) hne).trans ?_
      change min (occ x (x l + r) + 1) (d - 1) = _
      omega
    · rw [if_neg h2] at h
      refine (congrArg Fin.val (mv_agree (cfg ha x) (x l) _ k (fun h => h1 h.symm)
        (fun h => h2 h.symm))).symm.trans ?_
      change occ x k = _
      omega

theorem mv_cfg (ha : a < d) (x : Fin a → ZMod (n + 1)) (l : Fin a) {r : ZMod (n + 1)}
    (hr : r ≠ 0) : mv (cfg ha x) (x l) (x l + r : ZMod (n + 1)) = cfg ha (x + Pi.single l r) :=
  funext fun k => Fin.ext (mv_cfg_val ha x l hr k)

/-- The spin Hamiltonian in the gauge of `ham_act`, read on tuples of positions. -/
theorem transfer (hn : 1 ≤ n) (ha : a < d) (U : (Fin (n + 1) → Fin d) → ℂ)
    (x : Fin a → ZMod (n + 1)) :
    ∑ i, ((((d : ℂ) - 1) / 2 - (cfg ha x i : ℕ)) *
        (((d : ℂ) - 1) / 2 - (cfg ha x (finRotate (n + 1) i) : ℕ)) * U (cfg ha x) +
      (2 : ℂ)⁻¹ * ((cfg ha x i : ℕ) * ((d : ℂ) - 1 - (cfg ha x (finRotate (n + 1) i) : ℕ)) *
          U (mv (cfg ha x) i (finRotate (n + 1) i)) +
        (cfg ha x (finRotate (n + 1) i) : ℕ) * ((d : ℂ) - 1 - (cfg ha x i : ℕ)) *
          U (mv (cfg ha x) (finRotate (n + 1) i) i))) =
    ((n + 1 : ℕ) : ℂ) * (((d : ℂ) - 1) / 2) ^ 2 * U (cfg ha x) +
      (((d : ℂ) - 1) / 2) * K (fun y => U (cfg ha y)) x + W (fun y => U (cfg ha y)) x := by
  have h1 : (1 : ZMod (n + 1)) ≠ 0 := by
    intro h
    have h' : ((1 : ℕ) : ZMod (n + 1)) = 0 := by rw [Nat.cast_one]; exact h
    have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 (n + 1)).mp h')
    omega
  have h1' : (-1 : ZMod (n + 1)) ≠ 0 := neg_ne_zero.mpr h1
  let o : ZMod (n + 1) → ℂ := fun i => (occ x i : ℂ)
  let V : ZMod (n + 1) → ZMod (n + 1) → ℂ := fun i j => U (mv (cfg ha x) i j)
  let f : (Fin a → ZMod (n + 1)) → ℂ := fun y => U (cfg ha y)
  let Φ : ZMod (n + 1) → ZMod (n + 1) → ℂ := fun i j =>
    (((d : ℂ) - 1) / 2 - o i) * (((d : ℂ) - 1) / 2 - o j) * f x +
      (2 : ℂ)⁻¹ * (o i * ((d : ℂ) - 1 - o j) * V i j + o j * ((d : ℂ) - 1 - o i) * V j i)
  have hL0 : ∑ i : ZMod (n + 1), Φ i (i + 1) =
      ∑ i : ZMod (n + 1), ((((d : ℂ) - 1) / 2 - o i) * (((d : ℂ) - 1) / 2 - o (i + 1)) * f x +
        (2 : ℂ)⁻¹ * (o i * (((d : ℂ) - 1 - o (i + 1)) * V i (i + 1)) +
          o (i + 1) * (((d : ℂ) - 1 - o i) * V (i + 1) i))) :=
    Finset.sum_congr rfl fun i _ => by simp only [Φ]; ring
  refine (Finset.sum_congr rfl fun i _ => ?_ : _ = ∑ i : ZMod (n + 1), Φ i (i + 1)).trans ?_
  · exact congrArg (Φ i) (finRotate_apply i)
  rw [hL0]
  have hs1 : ∑ i, o i = a := by
    have := sum_occ x fun _ => 1
    simpa using this
  have hs2 : ∑ i, o (i + 1) = a := by
    rw [← hs1]; exact Equiv.sum_comp (Equiv.addRight (1 : ZMod (n + 1))) o
  have hB : ∑ i, o i * (((d : ℂ) - 1 - o (i + 1)) * V i (i + 1)) =
      ∑ l, ((d : ℂ) - 1 - o (x l + 1)) * f (x + Pi.single l 1) := by
    rw [sum_occ x fun i => ((d : ℂ) - 1 - o (i + 1)) * V i (i + 1)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [V, f]; rw [mv_cfg ha x l h1]
  have hC : ∑ i, o (i + 1) * (((d : ℂ) - 1 - o i) * V (i + 1) i) =
      ∑ l, ((d : ℂ) - 1 - o (x l + -1)) * f (x + Pi.single l (-1)) := by
    have h2 := Equiv.sum_comp (Equiv.addRight (1 : ZMod (n + 1)))
      fun i => o i * (((d : ℂ) - 1 - o (i + -1)) * V i (i + -1))
    simp only [Equiv.coe_addRight, add_neg_cancel_right] at h2
    rw [h2, sum_occ x fun i => ((d : ℂ) - 1 - o (i + -1)) * V i (i + -1)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [V, f]; rw [mv_cfg ha x l h1']
  have hP : ∑ i, o i * o (i + 1) = ∑ l, o (x l + 1) := sum_occ x fun i => o (i + 1)
  have hM : ∑ i, o i * o (i + 1) = ∑ l, o (x l + -1) := by
    have h2 := Equiv.sum_comp (Equiv.addRight (1 : ZMod (n + 1))) fun i => o i * o (i + -1)
    simp only [Equiv.coe_addRight, add_neg_cancel_right] at h2
    rw [← sum_occ x fun i => o (i + -1), ← h2]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hA : ∑ i, (((d : ℂ) - 1) / 2 - o i) * (((d : ℂ) - 1) / 2 - o (i + 1)) =
      ((n + 1 : ℕ) : ℂ) * (((d : ℂ) - 1) / 2) ^ 2 - ((d : ℂ) - 1) * a + ∑ i, o i * o (i + 1) := by
    have h2 (i : ZMod (n + 1)) : (((d : ℂ) - 1) / 2 - o i) * (((d : ℂ) - 1) / 2 - o (i + 1)) =
        (((d : ℂ) - 1) / 2) ^ 2 - ((d : ℂ) - 1) / 2 * o i - ((d : ℂ) - 1) / 2 * o (i + 1) +
          o i * o (i + 1) := by ring
    simp_rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1, hs2]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hK : K f x = ∑ l, f (x + Pi.single l 1) + ∑ l, f (x + Pi.single l (-1)) - 2 * a * f x := by
    unfold K
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hW : W f x = (2 : ℂ)⁻¹ * ((∑ l, o (x l + 1)) * f x - ∑ l, o (x l + 1) * f (x + Pi.single l 1) +
      ((∑ l, o (x l + -1)) * f x - ∑ l, o (x l + -1) * f (x + Pi.single l (-1)))) := by
    rw [W_occ]
    simp_rw [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, hA, hB, hC]
  change _ = _ + ((d : ℂ) - 1) / 2 * K f x + W f x
  rw [hK, hW, ← hP, ← hM]
  simp_rw [sub_mul (_ - _), Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [f]
  ring
end OddRingLargeSpin
end

section
open Matrix BigOperators
open OMA.S_heisenberg_spin_rings_odd_k_rule
namespace OddRingLargeSpin
variable {N d : ℕ}

theorem mv_sum {R : Type*} [CommRing R] {σ : Fin N → Fin d} {i j : Fin N} (hij : i ≠ j)
    (h1 : (σ i : ℕ) ≠ 0) (h2 : (σ j : ℕ) + 1 < d) (g : Fin N → R) :
    ∑ k, g k * ((mv σ i j k : ℕ) : R) = ∑ k, g k * ((σ k : ℕ) : R) + g j - g i := by
  classical
  have hp (k : Fin N) : g k * ((mv σ i j k : ℕ) : R) =
      g k * ((σ k : ℕ) : R) + (if k = j then g k else 0) - (if k = i then g k else 0) := by
    unfold mv
    by_cases hi : k = i
    · subst hi
      rw [if_pos rfl, if_neg hij, if_pos rfl]
      simp only
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    · rw [if_neg hi, if_neg hi]
      by_cases hj : k = j
      · subst hj
        rw [if_pos rfl, if_pos rfl]
        simp only
        rw [min_eq_left (by omega)]; push_cast; ring
      · rw [if_neg hj, if_neg hj]; ring
  simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

variable [NeZero N]

theorem rot_cast (i : Fin N) : (((finRotate N i : Fin N) : ℕ) : ZMod N) = (i : ℕ) + 1 := by
  rw [finRotate_apply, Fin.val_add, ZMod.natCast_mod, Nat.cast_add, Fin.val_one', ZMod.natCast_mod]
  simp

noncomputable def ph (σ : Fin N → Fin d) : ZMod N := ∑ k : Fin N, ((k : ℕ) : ZMod N) * ((σ k : ℕ) : ZMod N)

/-- The spiral trial function in the rational gauge. -/
noncomputable def U0 (a : ℕ) (σ : Fin N → Fin d) : ℂ :=
  if ∑ i, (σ i : ℕ) = a then ch (hf N * ph σ) else 0

theorem U0_mv {a : ℕ} {σ : Fin N → Fin d} {i j : Fin N} (hij : i ≠ j) (r : ZMod N)
    (hr : ((j : ℕ) : ZMod N) = (i : ℕ) + r) :
    ((σ i : ℕ) : ℂ) * ((d : ℂ) - 1 - (σ j : ℕ)) * U0 a (mv σ i j) =
      ((σ i : ℕ) : ℂ) * ((d : ℂ) - 1 - (σ j : ℕ)) * (ch (hf N * r) * U0 a σ) := by
  by_cases h1 : (σ i : ℕ) = 0
  · simp [h1]
  by_cases h2 : (σ j : ℕ) + 1 < d
  · have hs : ∑ k, (mv σ i j k : ℕ) = ∑ k, (σ k : ℕ) := by
      have := mv_sum (R := ℤ) hij h1 h2 fun _ => 1
      simp only [one_mul, add_sub_cancel_right] at this
      exact_mod_cast this
    have hp : ph (mv σ i j) = ph σ + r := by
      unfold ph
      rw [mv_sum hij h1 h2 fun k => ((k : ℕ) : ZMod N), hr]; ring
    unfold U0
    rw [hs, hp]
    split_ifs
    · rw [mul_add, ch_add]; ring
    · ring
  · have h3 : (σ j : ℕ) + 1 = d := by have := (σ j).isLt; omega
    have h4 : (d : ℂ) - 1 - (σ j : ℕ) = 0 := by
      have h5 : (d : ℂ) = (σ j : ℕ) + 1 := by exact_mod_cast h3.symm
      linear_combination h5
    rw [h4]; ring

/-- Nearest-neighbour density product. -/
noncomputable def XX (σ : Fin N → Fin d) : ℝ := ∑ i, ((σ i : ℕ) : ℝ) * (σ (finRotate N i) : ℕ)

theorem trial_act (hN : 2 ≤ N) (a : ℕ) (σ : Fin N → Fin d) :
    star ((w σ : ℂ) * U0 a σ) * (hamiltonian N d).mulVec (fun τ => (w τ : ℂ) * U0 a τ) σ =
    ((if ∑ i, (σ i : ℕ) = a then (wt σ : ℝ) * (N * (((d : ℝ) - 1) / 2) ^ 2 +
      ((d : ℝ) - 1) * a * (cs (hf N) - 1) + (1 - cs (hf N)) * XX σ) else 0 : ℝ) : ℂ) := by
  rw [ham_act hN]
  by_cases hσ : ∑ i, (σ i : ℕ) = a
  swap
  · unfold U0; rw [if_neg hσ, if_neg hσ]; simp
  rw [if_pos hσ]
  have h1 (i : Fin N) :
      (((d : ℂ) - 1) / 2 - (σ i : ℕ)) * (((d : ℂ) - 1) / 2 - (σ (finRotate N i) : ℕ)) * U0 a σ +
      (2 : ℂ)⁻¹ * ((σ i : ℕ) * ((d : ℂ) - 1 - (σ (finRotate N i) : ℕ)) * U0 a (mv σ i (finRotate N i)) +
        (σ (finRotate N i) : ℕ) * ((d : ℂ) - 1 - (σ i : ℕ)) * U0 a (mv σ (finRotate N i) i)) =
      ((((d : ℂ) - 1) / 2) ^ 2 + (((d : ℂ) - 1) * cs (hf N) / 2 - ((d : ℂ) - 1) / 2) * (σ i : ℕ) +
        (((d : ℂ) - 1) * ch (hf N) / 2 * (σ i : ℕ) - ((d : ℂ) - 1) * cs (hf N) / 2 * (σ i : ℕ)) +
        (((d : ℂ) - 1) * ch (-hf N) / 2 - ((d : ℂ) - 1) / 2) * (σ (finRotate N i) : ℕ) +
        (1 - cs (hf N)) * ((σ i : ℕ) * (σ (finRotate N i) : ℕ))) * U0 a σ := by
    have hij := ring_nofix hN i
    rw [U0_mv hij 1 (rot_cast i), U0_mv hij.symm (-1) (by rw [rot_cast]; ring), mul_one, mul_neg, mul_one]
    have hc := ch_add_neg (hf N)
    push_cast at hc
    linear_combination (-(2 : ℂ)⁻¹ * (σ i : ℕ) * (σ (finRotate N i) : ℕ) * U0 a σ) * hc
  simp_rw [h1, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hs1 : ∑ i, ((σ i : ℕ) : ℂ) = a := by exact_mod_cast hσ
  have hs2 : ∑ i, ((σ (finRotate N i) : ℕ) : ℂ) = a := by
    rw [← hs1]; exact Equiv.sum_comp (finRotate N) fun i => ((σ i : ℕ) : ℂ)
  rw [hs1, hs2]
  have hw : star ((w σ : ℂ) * U0 a σ) * ((w σ : ℂ) * U0 a σ) = (wt σ : ℂ) := by
    have h2 : star ((w σ : ℂ) * U0 a σ) * ((w σ : ℂ) * U0 a σ) = (‖(w σ : ℂ) * U0 a σ‖ : ℂ) ^ 2 :=
      Complex.conj_mul' _
    rw [h2, norm_mul, U0, if_pos hσ, ch_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      ← Complex.ofReal_pow, sq_abs, w_sq]; simp
  have hc := ch_add_neg (hf N)
  unfold XX
  push_cast at hc ⊢
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hw]
  linear_combination (star ((w σ : ℂ) * U0 a σ) * ((w σ : ℂ) * U0 a σ) * (((d : ℂ) - 1) * a / 2)) * hc

theorem trial_norm (a : ℕ) (σ : Fin N → Fin d) :
    ‖(w σ : ℂ) * U0 a σ‖ ^ 2 = if ∑ i, (σ i : ℕ) = a then (wt σ : ℝ) else 0 := by
  unfold U0
  split_ifs
  · rw [norm_mul, ch_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, w_sq]
  · simp

/-- The energy bound supplied by the spiral trial state. -/
theorem trial_bound (hN : 2 ≤ N) (hd : 2 ≤ d) {a : ℕ} (ha : 1 ≤ a) (had : 2 * a + 1 ≤ N * (d - 1))
    {E : ℝ} (hE : ∀ v ∈ sector N d a,
      E * ∑ σ, ‖v σ‖ ^ 2 ≤ (∑ σ, star (v σ) * (hamiltonian N d).mulVec v σ).re) :
    E ≤ N * (((d : ℝ) - 1) / 2) ^ 2 + ((d : ℝ) - 1) * a * (cs (hf N) - 1) +
      (a * (a - 1) * (1 - cs (hf N)) + (a - 1)) / N := by
  classical
  have h := hE (fun τ => (w τ : ℂ) * U0 a τ) (by
    rw [sector_iff]; intro σ hσ; unfold U0; rw [if_neg hσ, mul_zero])
  simp_rw [trial_norm, trial_act hN] at h
  rw [← Complex.ofReal_sum, Complex.ofReal_re] at h
  set S : ℝ := ∑ σ : Fin N → Fin d, if ∑ i, (σ i : ℕ) = a then (wt σ : ℝ) else 0 with hS
  set Y : ℝ := ∑ σ : Fin N → Fin d, if ∑ i, (σ i : ℕ) = a then (wt σ : ℝ) * XX σ else 0 with hY
  have hsplit : ∑ σ : Fin N → Fin d, (if ∑ i, (σ i : ℕ) = a then (wt σ : ℝ) * (N * (((d : ℝ) - 1) / 2) ^ 2 +
      ((d : ℝ) - 1) * a * (cs (hf N) - 1) + (1 - cs (hf N)) * XX σ) else 0) =
      (N * (((d : ℝ) - 1) / 2) ^ 2 + ((d : ℝ) - 1) * a * (cs (hf N) - 1)) * S +
        (1 - cs (hf N)) * Y := by
    rw [hS, hY, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> ring
  rw [hsplit] at h
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hD : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hSpos : 0 < S := by
    have h1 := wt_total (N := N) (d := d) (by omega) a
    have h2 : S = ((N * (d - 1)).choose a : ℕ) := by rw [← h1, hS]; push_cast; rfl
    rw [h2]; exact_mod_cast Nat.choose_pos (by omega)
  have hadR : 2 * (a : ℝ) + 1 ≤ N * ((d : ℝ) - 1) := by rw [← hD]; exact_mod_cast had
  have hmom : (N * ((d : ℝ) - 1) - 1) * Y = ((d : ℝ) - 1) * (a * (a - 1)) * S := by
    have h1 (i : Fin N) : ((N * ((d : ℝ) - 1)) * (N * ((d : ℝ) - 1) - 1)) *
        (∑ σ : Fin N → Fin d, if ∑ i, (σ i : ℕ) = a then
          (wt σ : ℝ) * (((σ i : ℕ) : ℝ) * (σ (finRotate N i) : ℕ)) else 0) =
        ((d : ℝ) - 1) ^ 2 * (a * (a - 1)) * S := by
      have h2 := congrArg (fun n : ℕ => (n : ℝ)) (wt_moment hd (ring_nofix hN i) a)
      have e1 : ((N * (d - 1) - 1 : ℕ) : ℝ) = N * ((d : ℝ) - 1) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, hD]; norm_num
      have e2 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha]; norm_num
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, e1, e2, hD] at h2
      exact h2
    have h3 : Y = ∑ i : Fin N, ∑ σ : Fin N → Fin d, if ∑ i, (σ i : ℕ) = a then
          (wt σ : ℝ) * (((σ i : ℕ) : ℝ) * (σ (finRotate N i) : ℕ)) else 0 := by
      rw [Finset.sum_comm, hY]
      refine Finset.sum_congr rfl fun σ _ => ?_
      unfold XX
      split_ifs
      · rw [Finset.mul_sum]
      · simp
    have h4 : ((N * ((d : ℝ) - 1)) * (N * ((d : ℝ) - 1) - 1)) * Y =
        N * (((d : ℝ) - 1) ^ 2 * (a * (a - 1)) * S) := by
      rw [h3, Finset.mul_sum, Finset.sum_congr rfl fun i _ => h1 i]; simp
    have h5 : (N : ℝ) * ((d : ℝ) - 1) ≠ 0 := by
      have : 0 < (N : ℝ) * ((d : ℝ) - 1) := mul_pos (by linarith) (by linarith)
      exact this.ne'
    apply mul_left_cancel₀ h5
    linear_combination h4
  have hc := cs_hf_bounds (N := N)
  have hM : 0 < N * ((d : ℝ) - 1) - 1 := by linarith
  have hYb : (1 - cs (hf N)) * Y ≤ (a * (a - 1) * (1 - cs (hf N)) + (a - 1)) / N * S := by
    have hY' : Y = ((d : ℝ) - 1) * (a * (a - 1)) * S / (N * ((d : ℝ) - 1) - 1) := by
      rw [eq_div_iff hM.ne', ← hmom]; ring
    rw [hY', ← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ hM (by linarith)]
    have h6 : (1 - cs (hf N)) * a ≤ N * ((d : ℝ) - 1) - 1 := by nlinarith
    have h7 := mul_le_mul_of_nonneg_left h6 (mul_nonneg (show (0:ℝ) ≤ a - 1 by linarith) hSpos.le)
    linarith
  refine le_of_mul_le_mul_right ?_ hSpos
  linarith
end OddRingLargeSpin
end

section
open Matrix BigOperators
open OMA.S_heisenberg_spin_rings_odd_k_rule
namespace OddRingLargeSpin

theorem dims {V : Type*} [AddCommGroup V] [Module ℂ V] (S : Submodule ℂ V) (T : V →ₗ[ℂ] V)
    (hT : ∀ v ∈ S, T v ∈ S) (α β : V →ₗ[ℂ] ℂ) (p q : ℂ) (hpq : p ≠ q)
    (hα : ∀ v, α (T v) = p * α v) (hβ : ∀ v, β (T v) = q * β v)
    (hinj : ∀ v ∈ S, α v = 0 → β v = 0 → v = 0)
    (ha : ∃ v ∈ S, α v ≠ 0) (hb : ∃ v ∈ S, β v ≠ 0) :
    Module.finrank ℂ S = 2 ∧ Module.finrank ℂ ↥(S ⊓ Module.End.eigenspace T q) = 1 ∧
      Module.finrank ℂ ↥(S ⊓ Module.End.eigenspace T p) = 1 := by
  obtain ⟨v, hv, hva⟩ := ha
  obtain ⟨u, hu, hub⟩ := hb
  have hq (z) (hz : z ∈ S) (h : α z = 0) : z ∈ Module.End.eigenspace T q := by
    rw [Module.End.mem_eigenspace_iff, ← sub_eq_zero]
    refine hinj _ (S.sub_mem (hT z hz) (S.smul_mem q hz)) ?_ ?_
    · rw [map_sub, hα, map_smul, h]; simp
    · rw [map_sub, hβ, map_smul, smul_eq_mul, sub_self]
  have hp (z) (hz : z ∈ S) (h : β z = 0) : z ∈ Module.End.eigenspace T p := by
    rw [Module.End.mem_eigenspace_iff, ← sub_eq_zero]
    refine hinj _ (S.sub_mem (hT z hz) (S.smul_mem p hz)) ?_ ?_
    · rw [map_sub, hα, map_smul, smul_eq_mul, sub_self]
    · rw [map_sub, hβ, map_smul, h]; simp
  have hq' (z) (h : z ∈ Module.End.eigenspace T q) : α z = 0 := by
    have h1 := hα z
    rw [Module.End.mem_eigenspace_iff.mp h, map_smul, smul_eq_mul] at h1
    have h2 : (q - p) * α z = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hpq.symm)
  have hp' (z) (h : z ∈ Module.End.eigenspace T p) : β z = 0 := by
    have h1 := hβ z
    rw [Module.End.mem_eigenspace_iff.mp h, map_smul, smul_eq_mul] at h1
    have h2 : (p - q) * β z = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hpq)
  let v' := T v - q • v
  let u' := T u - p • u
  have hv'S : v' ∈ S := S.sub_mem (hT v hv) (S.smul_mem q hv)
  have hu'S : u' ∈ S := S.sub_mem (hT u hu) (S.smul_mem p hu)
  have hv'a : α v' ≠ 0 := by
    have : α v' = (p - q) * α v := by
      simp only [v', map_sub, hα, map_smul, smul_eq_mul]; ring
    rw [this]; exact mul_ne_zero (sub_ne_zero.mpr hpq) hva
  have hv'b : β v' = 0 := by simp only [v', map_sub, hβ, map_smul, smul_eq_mul, sub_self]
  have hu'b : β u' ≠ 0 := by
    have : β u' = (q - p) * β u := by
      simp only [u', map_sub, hβ, map_smul, smul_eq_mul]; ring
    rw [this]; exact mul_ne_zero (sub_ne_zero.mpr hpq.symm) hub
  have hu'a : α u' = 0 := by simp only [u', map_sub, hα, map_smul, smul_eq_mul, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · let φ : S →ₗ[ℂ] ℂ × ℂ := (α.comp S.subtype).prod (β.comp S.subtype)
    have h1 : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      exact Subtype.ext (hinj z.1 z.2 (congrArg Prod.fst hz) (congrArg Prod.snd hz))
    have h2 : Function.Surjective φ := by
      rintro ⟨x, y⟩
      refine ⟨⟨(x / α v') • v' + (y / β u') • u',
        S.add_mem (S.smul_mem _ hv'S) (S.smul_mem _ hu'S)⟩, ?_⟩
      apply Prod.ext
      · change α ((x / α v') • v' + (y / β u') • u') = x
        rw [map_add, map_smul, map_smul, hu'a, smul_eq_mul, smul_zero, add_zero, div_mul_cancel₀ _ hv'a]
      · change β ((x / α v') • v' + (y / β u') • u') = y
        rw [map_add, map_smul, map_smul, hv'b, smul_zero, zero_add, smul_eq_mul,
          div_mul_cancel₀ _ hu'b]
    rw [(LinearEquiv.ofBijective φ ⟨h1, h2⟩).finrank_eq]; simp
  · have hmem : u' ∈ S ⊓ Module.End.eigenspace T q := ⟨hu'S, hq u' hu'S hu'a⟩
    refine (finrank_eq_one_iff_of_nonzero' (⟨u', hmem⟩ : ↥(S ⊓ Module.End.eigenspace T q)) ?_).mpr ?_
    · intro h; apply hu'b; rw [show u' = 0 from congrArg Subtype.val h, map_zero]
    · rintro ⟨z, hz⟩
      refine ⟨β z / β u', Subtype.ext ?_⟩
      change (β z / β u') • u' = z
      rw [← sub_eq_zero]
      refine hinj _ (S.sub_mem (S.smul_mem _ hu'S) hz.1) ?_ ?_
      · rw [map_sub, map_smul, hu'a, hq' z hz.2]; simp
      · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu'b, sub_self]
  · have hmem : v' ∈ S ⊓ Module.End.eigenspace T p := ⟨hv'S, hp v' hv'S hv'b⟩
    refine (finrank_eq_one_iff_of_nonzero' (⟨v', hmem⟩ : ↥(S ⊓ Module.End.eigenspace T p)) ?_).mpr ?_
    · intro h; apply hv'a; rw [show v' = 0 from congrArg Subtype.val h, map_zero]
    · rintro ⟨z, hz⟩
      refine ⟨α z / α v', Subtype.ext ?_⟩
      change (α z / α v') • v' = z
      rw [← sub_eq_zero]
      refine hinj _ (S.sub_mem (S.smul_mem _ hv'S) hz.1) ?_ ?_
      · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv'a, sub_self]
      · rw [map_sub, map_smul, hv'b, hp' z hz.2]; simp

variable {n a d : ℕ}

/-- The first-quantised amplitude of a spin vector. -/
noncomputable def amp (ha : a < d) (v : (Fin (n + 1) → Fin d) → ℂ) (x : Fin a → ZMod (n + 1)) : ℂ :=
  v (cfg ha x) / (w (cfg ha x) : ℂ)

/-- A Fourier coefficient of the amplitude, as a linear form. -/
noncomputable def coef (ha : a < d) (k : Fin a → ZMod (n + 1)) :
    ((Fin (n + 1) → Fin d) → ℂ) →ₗ[ℂ] ℂ where
  toFun v := F (amp ha v) k
  map_add' u v := by
    rw [← F_add]; congr 1; funext x; simp only [amp, Pi.add_apply]; ring
  map_smul' c v := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← F_smul]; congr 1; funext x; simp only [amp, Pi.smul_apply, smul_eq_mul]; ring

theorem w_ne (σ : Fin (n + 1) → Fin d) : (w σ : ℂ) ≠ 0 := by exact_mod_cast (w_pos σ).ne'

theorem amp_eig (hn : 1 ≤ n) (ha : a < d) {E : ℝ} {v : (Fin (n + 1) → Fin d) → ℂ}
    (hv : (hamiltonian (n + 1) d).mulVec v = (E : ℂ) • v) (x : Fin a → ZMod (n + 1)) :
    ((((d : ℝ) - 1) / 2 : ℝ) : ℂ) * K (amp ha v) x + W (amp ha v) x =
      ((E - (n + 1 : ℕ) * (((d : ℝ) - 1) / 2) ^ 2 : ℝ) : ℂ) * amp ha v x := by
  let U : (Fin (n + 1) → Fin d) → ℂ := fun σ => v σ / (w σ : ℂ)
  have h1 : (fun τ => (w τ : ℂ) * U τ) = v := by
    funext τ; simp only [U]; rw [mul_div_cancel₀ _ (w_ne τ)]
  have h2 := ham_act (show 2 ≤ n + 1 by omega) U (cfg ha x)
  rw [h1, hv, transfer hn ha U x, Pi.smul_apply, smul_eq_mul] at h2
  have h3 : v (cfg ha x) = (w (cfg ha x) : ℂ) * amp ha v x := by
    unfold amp; rw [mul_div_cancel₀ _ (w_ne _)]
  rw [h3, mul_left_comm] at h2
  have h4 := mul_left_cancel₀ (w_ne _) h2
  have h5 : (fun y => U (cfg ha y)) = amp ha v := rfl
  have h6 : U (cfg ha x) = amp ha v x := rfl
  rw [h5, h6] at h4
  push_cast at h4 ⊢
  linear_combination -h4

theorem amp_swap (ha : a < d) (v : (Fin (n + 1) → Fin d) → ℂ) (i j : Fin a) (x) :
    amp ha v (x ∘ Equiv.swap i j) = amp ha v x := by
  have : cfg ha (x ∘ Equiv.swap i j) = cfg (n := n) ha x := by
    funext k; apply Fin.ext; exact occ_swap x i j k
  unfold amp; rw [this]

theorem amp_inj (ha : a < d) {v : (Fin (n + 1) → Fin d) → ℂ} (hv : v ∈ sector (n + 1) d a)
    (h : amp ha v = 0) : v = 0 := by
  rw [sector_iff] at hv
  funext σ
  by_cases hσ : ∑ i, (σ i : ℕ) = a
  · obtain ⟨x, hx⟩ := occ_surj (N := n + 1) (τ := fun i => ((σ i : Fin d) : ℕ)) hσ
    have h1 : cfg ha x = σ := by funext i; apply Fin.ext; exact congrFun hx i
    have h2 := congrFun h x
    unfold amp at h2
    rw [h1] at h2
    exact (div_eq_zero_iff.mp h2).resolve_right (w_ne σ)
  · exact hv σ hσ

theorem coef_shift (ha : a < d) (k : Fin a → ZMod (n + 1)) (v : (Fin (n + 1) → Fin d) → ℂ) :
    coef ha k (Matrix.toLin' (shift (n + 1) d) v) = ch (-∑ l, k l) * coef ha k v := by
  have h1 : amp ha (Matrix.toLin' (shift (n + 1) d) v) = fun x => amp ha v (x + fun _ => -1) := by
    funext x
    have h2 : cfg ha x ∘ finRotate (n + 1) = cfg ha (x + fun _ => -1) := by
      funext i; apply Fin.ext
      change occ x (finRotate (n + 1) i : Fin (n + 1)) = occ (fun l => x l + -1) i
      exact (congrArg (occ x) (finRotate_apply i)).trans
        ((occ_shift x (-1) i).trans (congrArg (occ x) (sub_neg_eq_add (show ZMod (n + 1) from i) 1))).symm
    have h3 : w (cfg ha x ∘ finRotate (n + 1)) = w (cfg ha x) := by
      unfold w wt
      congr 2
      exact Equiv.prod_comp (finRotate (n + 1)) fun i => (d - 1).choose (cfg ha x i)
    unfold amp
    rw [← h2, h3]
    change (shift (n + 1) d).mulVec v (cfg ha x) / _ = _
    rw [shift_action]
  change F (amp ha (Matrix.toLin' (shift (n + 1) d) v)) k = _ * F (amp ha v) k
  rw [h1, F_shift]
  congr 2
  simp [dotProduct]

theorem coef_star (ha : a < d) (k : Fin a → ZMod (n + 1)) (v : (Fin (n + 1) → Fin d) → ℂ) :
    coef ha k (star v) = star (coef ha (-k) v) := by
  change F (amp ha (star v)) k = star (F (amp ha v) (-k))
  unfold F
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul', ch_star, neg_dotProduct, neg_neg]
  congr 1
  unfold amp
  rw [Pi.star_apply, star_div₀]
  congr 1
  exact (Complex.conj_ofReal _).symm

theorem ham_star {N : ℕ} (hN : 2 ≤ N) (v : (Fin N → Fin d) → ℂ) :
    (hamiltonian N d).mulVec (star v) = star ((hamiltonian N d).mulVec v) := by
  have hreal (σ τ : Fin N → Fin d) : star (hamiltonian N d σ τ) = hamiltonian N d σ τ := by
    simp only [hamiltonian, Matrix.sum_apply]
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [exchange_apply i _ (ring_nofix hN i)]
    simp only [sm_transpose]
    split_ifs <;> simp [star_add, star_mul', sp_conj]
  funext σ
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply]
  rw [star_sum]
  exact Finset.sum_congr rfl fun τ _ => by rw [star_mul', hreal]

theorem kq (ho : Odd (n + 1)) :
    ((a * (n + 1 + 1) / 2 : ℕ) : ZMod (n + 1)) = a * hf (n + 1) := by
  obtain ⟨b, hb⟩ := ho
  unfold hf
  rw [← Nat.cast_mul]
  congr 1
  rw [show n + 1 + 1 = 2 * (b + 1) by omega, Nat.mul_left_comm, Nat.mul_div_cancel_left _ two_pos,
    Nat.mul_div_cancel_left _ two_pos]

theorem large_spin_succ (hN5 : 5 ≤ n + 1) (ho : Odd (n + 1)) (hd : 2 ≤ d) (hdiv : ¬ (n + 1) ∣ a)
    (hbig : (a * (n + 1)) ^ 3 ≤ 4 * (d - 1)) :
    ∃ E : ℝ, IsLeast (sectorLevels (n + 1) d a) E ∧
      Module.finrank ℂ (lowestSpace (n + 1) d a E) = 2 ∧
      Module.finrank ℂ (↥(lowestSpace (n + 1) d a E ⊓
        shiftSpace (n + 1) d (a * (n + 1 + 1) / 2 : ℕ))) = 1 ∧
      Module.finrank ℂ (↥(lowestSpace (n + 1) d a E ⊓
        shiftSpace (n + 1) d (-((a * (n + 1 + 1) / 2 : ℕ) : ℤ)))) = 1 := by
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · exact absurd (h ▸ dvd_zero _) hdiv
    · exact h
  have hsize : 125 * a ≤ 4 * (d - 1) := by
    refine le_trans ?_ hbig
    calc 125 * a = a * 5 ^ 3 := by ring
      _ ≤ a ^ 3 * (n + 1) ^ 3 := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) a) (Nat.pow_le_pow_left hN5 3)
      _ = _ := by ring
  have had : a < d := by omega
  have had2 : 2 * a + 1 ≤ (n + 1) * (d - 1) := by
    calc 2 * a + 1 ≤ 1 * (d - 1) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hN2 : 2 ≤ n + 1 := by omega
  obtain ⟨E, hleast, hmin⟩ := least_level (N := n + 1) (d := d) (a := a) hN2 (by
    refine ⟨fun σ => if ∑ i, (σ i : ℕ) = a then 1 else 0, ?_, ?_⟩
    · rw [sector_iff]; intro σ hσ; exact if_neg hσ
    · intro h
      have h1 := congrFun h (cfg had fun _ => 0)
      have h2 : ∑ i, ((cfg (n := n) had (fun _ => 0) i : Fin d) : ℕ) = a :=
        sum_occ_nat (N := n + 1) fun _ => 0
      simp only [h2, if_true] at h1
      exact one_ne_zero h1)
  have htrial := trial_bound hN2 hd ha1 had2 hmin
  let S := lowestSpace (n + 1) d a E
  let kp : Fin a → ZMod (n + 1) := fun _ => hf (n + 1)
  let km : Fin a → ZMod (n + 1) := fun _ => -hf (n + 1)
  have hinj : ∀ v ∈ S, coef had kp v = 0 → coef had km v = 0 → v = 0 := by
    intro v hv h1 h2
    apply amp_inj had hv.1
    by_contra hne
    have heq := Module.End.mem_eigenspace_iff.mp hv.2
    have hs : (a : ℝ) ^ 3 * ((n + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * (((d : ℝ) - 1) / 2) := by
      have h3 : (((a * (n + 1)) ^ 3 : ℕ) : ℝ) ≤ ((4 * (d - 1) : ℕ) : ℝ) := by exact_mod_cast hbig
      rw [Nat.cast_mul 4, Nat.cast_sub (show 1 ≤ d by omega)] at h3
      push_cast at h3 ⊢
      rw [mul_pow] at h3; linarith
    have := core hN5 ho ha1 hs (amp had v) hne (fun i j x => amp_swap had v i j x)
      (amp_eig (by omega) had heq) h1 h2
    nlinarith
  have hstar : ∀ v ∈ S, star v ∈ S := by
    intro v hv
    refine ⟨?_, ?_⟩
    · have h1 := (sector_iff v).mp hv.1
      exact (sector_iff _).mpr fun σ hσ => by rw [Pi.star_apply, h1 σ hσ, star_zero]
    · have h1 : (hamiltonian (n + 1) d).mulVec v = (E : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv.2
      apply Module.End.mem_eigenspace_iff.mpr
      change (hamiltonian (n + 1) d).mulVec (star v) = _
      rw [ham_star hN2, h1, star_smul]
      congr 1
      exact Complex.conj_ofReal E
  have hT : ∀ v ∈ S, Matrix.toLin' (shift (n + 1) d) v ∈ S := by
    intro v hv
    refine ⟨sector_invariant_T v hv.1, ?_⟩
    have h1 : (hamiltonian (n + 1) d).mulVec v = (E : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv.2
    apply Module.End.mem_eigenspace_iff.mpr
    change (hamiltonian (n + 1) d).mulVec ((shift (n + 1) d).mulVec v) =
      (E : ℂ) • (shift (n + 1) d).mulVec v
    rw [commute_shift hN2, h1, Matrix.mulVec_smul]
  have hkm : -kp = km := rfl
  have hkp : -km = kp := by funext l; exact neg_neg _
  obtain ⟨v, hv, hvn, hvE⟩ := hleast.1
  have hvS : v ∈ S := ⟨hv, Module.End.mem_eigenspace_iff.mpr hvE⟩
  have hs1 := coef_star had kp v
  have hs2 := coef_star had km v
  rw [hkm] at hs1
  rw [hkp] at hs2
  have hex : (∃ v ∈ S, coef had kp v ≠ 0) ∧ (∃ v ∈ S, coef had km v ≠ 0) := by
    by_cases h : coef had kp v = 0
    · have h' : coef had km v ≠ 0 := fun h' => hvn (hinj v hvS h h')
      exact ⟨⟨star v, hstar v hvS, by rw [hs1]; exact star_ne_zero.mpr h'⟩, ⟨v, hvS, h'⟩⟩
    · exact ⟨⟨v, hvS, h⟩, ⟨star v, hstar v hvS, by rw [hs2]; exact star_ne_zero.mpr h⟩⟩
  have hsp : ∑ l, kp l = a * hf (n + 1) := by simp [kp]
  have hsm : -∑ l, km l = a * hf (n + 1) := by simp [km]
  have hpq : ch (-((a : ZMod (n + 1)) * hf (n + 1))) ≠ ch ((a : ZMod (n + 1)) * hf (n + 1)) := by
    intro h
    have h1 := ch_inj h
    have h2 : (a : ZMod (n + 1)) = 0 := by
      linear_combination -h1 - (a : ZMod (n + 1)) * hf_add ho
    exact hdiv ((ZMod.natCast_eq_zero_iff a (n + 1)).mp h2)
  have hfinal := dims S (Matrix.toLin' (shift (n + 1) d)) hT (coef had kp) (coef had km)
    (ch (-((a : ZMod (n + 1)) * hf (n + 1)))) (ch ((a : ZMod (n + 1)) * hf (n + 1))) hpq
    (fun v => by rw [coef_shift, hsp]) (fun v => by rw [coef_shift, hsm]) hinj hex.1 hex.2
  have e1 : shiftSpace (n + 1) d (a * (n + 1 + 1) / 2 : ℕ) =
      Module.End.eigenspace (Matrix.toLin' (shift (n + 1) d)) (ch ((a : ZMod (n + 1)) * hf (n + 1))) := by
    unfold shiftSpace
    rw [← ch_int, Int.cast_natCast, kq ho]
  have e2 : shiftSpace (n + 1) d (-((a * (n + 1 + 1) / 2 : ℕ) : ℤ)) =
      Module.End.eigenspace (Matrix.toLin' (shift (n + 1) d)) (ch (-((a : ZMod (n + 1)) * hf (n + 1)))) := by
    unfold shiftSpace
    rw [← ch_int, Int.cast_neg, Int.cast_natCast, kq ho]
  refine ⟨E, hleast, hfinal.1, ?_, ?_⟩
  · rw [e1]; exact hfinal.2.1
  · rw [e2]; exact hfinal.2.2

theorem large_spin (N d a : ℕ) (hN5 : 5 ≤ N) (ho : Odd N) (hd : 2 ≤ d) (hdiv : ¬ N ∣ a)
    (hbig : (a * N) ^ 3 ≤ 4 * (d - 1)) :
    ∃ E : ℝ, IsLeast (sectorLevels N d a) E ∧
      Module.finrank ℂ (lowestSpace N d a E) = 2 ∧
      Module.finrank ℂ (↥(lowestSpace N d a E ⊓ shiftSpace N d (a * (N + 1) / 2 : ℕ))) = 1 ∧
      Module.finrank ℂ (↥(lowestSpace N d a E ⊓ shiftSpace N d (-((a * (N + 1) / 2 : ℕ) : ℤ)))) = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact large_spin_succ hN5 ho hd hdiv hbig
end OddRingLargeSpin
end

theorem OMA.solution : OMA.R_heisenberg_spin_rings_odd_k_rule_R3.H1 :=
  OddRingLargeSpin.large_spin
