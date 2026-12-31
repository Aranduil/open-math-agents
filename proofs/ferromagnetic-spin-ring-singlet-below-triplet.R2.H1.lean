import OMAReductions.R_ferromagnetic_spin_ring_singlet_below_triplet_R2
import Mathlib

/-!
Local z-spin excitations of a lowest singlet on an even spin ring

For every even L ≥ 6 there is a lowest singlet v that is an eigenvector of
cyclic rotation. Its energy a satisfies L a ≤ L + 2 and a < L/4. For every
real site profile f, let w be the sum of the vectors Sᶻᵢ v weighted by f(i).
The total spin squared operator maps w to 2w. If f is nonconstant, w is
nonzero and its Rayleigh quotient exceeds a.

Scope

This proves H1. It does not establish H2, positivity on the complement for
the shifted energy form, or the conjectured ordering of the two minima.

Credit

David Heson, Shannon Starr and Jacob Thornton, Violation of Ferromagnetic
Ordering of Energy Levels in Spin Rings for the Singlet (2025), Lemma 2.3
and Corollary 2.4, proved uniqueness of the singlet ground state and
computed the single-mode energy for Fourier raising operators. We use
their double-commutator method with real z-spin profiles. The singlet
construction adapts the pair argument in the R1 reduction by @PythonProgrammer77.
No priority is claimed.

Outline

Tensor singlet pairs and minimize the energy in the singlet sector.
Symmetrize a singlet within two contiguous blocks to bound a by 1 + 2/L.
Choose a rotation eigenvector at the minimum so all bond expectations agree.
Use the total spin commutators to place the excitations in the triplet sector.
A double commutator gives the shifted energy as a positive multiple of
the sum of squared differences of f across edges of the ring.
-/

namespace SpinRingModes

open Matrix OMA.S_ferromagnetic_spin_ring_singlet_below_triplet
open OMA.R_ferromagnetic_spin_ring_singlet_below_triplet_R2
open scoped InnerProductSpace

variable {L : ℕ}

lemma pair_invariant (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A 0 0 + A 1 1 = 0)
    (a b : Fin 2) :
    (∑ i : Fin 2, A a i * ((i.val : ℂ) - b.val)) +
    (∑ j : Fin 2, A b j * ((a.val : ℂ) - j.val)) = 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two] <;>
    try linear_combination hA
  all_goals linear_combination -hA

lemma pair_total (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A 0 0 + A 1 1 = 0)
    (v : (Fin L → Fin 2) → ℂ) :
    (∑ i : Fin (L + 2), atSite i A) *ᵥ
        (fun σ => ((σ 0).val - ((σ (Fin.succ 0)).val : ℂ)) *
          v (fun i => σ i.succ.succ)) =
      fun σ => ((σ 0).val - ((σ (Fin.succ 0)).val : ℂ)) *
        (((∑ i, atSite i A) *ᵥ v) (fun i => σ i.succ.succ)) := by
  funext σ
  have ht (i : Fin L) (b : Fin 2) :
      (fun j : Fin L => Function.update σ i.succ.succ b j.succ.succ) =
        Function.update (fun j : Fin L => σ j.succ.succ) i b := by
    funext j
    by_cases h : j = i
    · simp [h]
    · simp [h]
  rw [Matrix.sum_mulVec, Finset.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  simp only [site_action, ht, Matrix.sum_mulVec, Finset.sum_apply]
  simp only [Function.update_apply, Fin.succ_inj, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _),
    ↓reduceIte]
  have h := congrArg (fun z => z * v (fun i => σ i.succ.succ))
    (pair_invariant A hA (σ 0) (σ (Fin.succ 0)))
  simp only [add_mul, Finset.sum_mul, mul_assoc, zero_mul] at h
  rw [h, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma extend_pair {s : ℂ} (v : (Fin L → Fin 2) → ℂ) (hn : v ≠ 0)
    (hv : totalSpinSq L 2 *ᵥ v = s • v) :
    ∃ w : (Fin (L + 2) → Fin 2) → ℂ, w ≠ 0 ∧ totalSpinSq (L + 2) 2 *ᵥ w = s • w := by
  let lift : ((Fin L → Fin 2) → ℂ) → ((Fin (L+2) → Fin 2) → ℂ) :=
    fun x σ => ((σ 0).val - ((σ (Fin.succ 0)).val : ℂ)) * x (fun i => σ i.succ.succ)
  refine ⟨lift v, ?_, ?_⟩
  · intro h
    apply hn
    funext σ
    let τ : Fin (L+2) → Fin 2 := Fin.cons 1 (Fin.cons 0 σ)
    simpa [lift, τ] using congrFun h τ
  · have hz : (sz 2) 0 0 + (sz 2) 1 1 = 0 := by norm_num [sz]
    have hp : (sp 2) 0 0 + (sp 2) 1 1 = 0 := by norm_num [sp]
    have hm : (sm 2) 0 0 + (sm 2) 1 1 = 0 := by norm_num [sm, sp]
    have ht (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A 0 0 + A 1 1 = 0)
        (x : (Fin L → Fin 2) → ℂ) :
        (∑ i, atSite i A) *ᵥ lift x = lift ((∑ i, atSite i A) *ᵥ x) :=
      pair_total A hA x
    rw [casimir_expand] at hv ⊢
    simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, ht _ hz, ht _ hp, ht _ hm] at hv ⊢
    funext σ
    have h := congrFun hv (fun i => σ i.succ.succ)
    simp only [lift, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    linear_combination ((σ 0).val - ((σ (Fin.succ 0)).val : ℂ)) * h

lemma singlet_exists (hE : Even L) :
    ∃ v : (Fin L → Fin 2) → ℂ, v ≠ 0 ∧ totalSpinSq L 2 *ᵥ v = (0 : ℂ) • v := by
  obtain ⟨n, rfl⟩ := hE
  induction n with
  | zero => exact ⟨fun _ => 1, fun h => one_ne_zero (congrFun h Fin.elim0),
      by simp [totalSpinSq]⟩
  | succ n ih =>
    rw [show n.succ + n.succ = (n+n)+2 by omega]
    obtain ⟨v, hn, hv⟩ := ih
    exact extend_pair v hn hv

noncomputable section

abbrev Config (L : ℕ) := Fin L → Fin 2
abbrev V (L : ℕ) := Config L → ℂ
abbrev Op (L : ℕ) := Matrix (Config L) (Config L) ℂ
abbrev Spin := Matrix (Fin 2) (Fin 2) ℂ
abbrev tot (L : ℕ) (A : Spin) : Op L := ∑ i, atSite i A
abbrev Z (i : Fin L) := atSite i (sz 2)
abbrev P (i : Fin L) := atSite i (sp 2)
abbrev M (i : Fin L) := atSite i (sm 2)

def ip (u v : V L) := v ⬝ᵥ star u
def ev (v : V L) (A : Op L) := ip v (A *ᵥ v)
def mass (v : V L) := (ip v v).re

lemma mass_pos {v : V L} (h : v ≠ 0) : 0 < mass v := by
  let x : EuclideanSpace ℂ (Config L) := WithLp.toLp 2 v
  have hne : x ≠ 0 := fun e => h (congrArg (fun y => y.ofLp) e)
  change 0 < (x.ofLp ⬝ᵥ star x.ofLp).re
  rw [← EuclideanSpace.inner_eq_star_dotProduct]
  have hh : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [hh]
  positivity

lemma ip_adj (A : Op L) (u v : V L) : ip u (A *ᵥ v) = ip (Aᴴ *ᵥ u) v := by
  simp only [ip, star_mulVec, conjTranspose_conjTranspose, dotProduct_comm v,
    dotProduct_comm (A *ᵥ v), dotProduct_mulVec]

lemma site_adj (i : Fin L) (A : Spin) : (atSite i A)ᴴ = atSite i Aᴴ := by
  ext σ τ
  simp only [conjTranspose_apply, atSite, of_apply]
  simp only [show (∀ k, k ≠ i → τ k = σ k) ↔ (∀ k, k ≠ i → σ k = τ k) by
    simp only [eq_comm (a := τ _)]]
  split_ifs <;> simp

lemma sz_adj : (sz 2)ᴴ = sz 2 := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [sz, diagonal_apply]

lemma tot_adj (A : Spin) : (tot L A)ᴴ = tot L Aᴴ := by
  simp only [tot, conjTranspose_sum, site_adj]

lemma ev_square (v : V L) (A : Op L) :
    (ev v (Aᴴ * A)).re = mass (A *ᵥ v) := by
  rw [ev, ← mulVec_mulVec, ip_adj, conjTranspose_conjTranspose]; rfl

def Killed (v : V L) := tot L (sz 2) *ᵥ v = 0 ∧
  tot L (sp 2) *ᵥ v = 0 ∧ tot L (sm 2) *ᵥ v = 0

lemma killed {v : V L} (h : totalSpinSq L 2 *ᵥ v = 0) : Killed v := by
  have hnn (u : V L) : 0 ≤ mass u := by
    by_cases e : u = 0
    · simp [mass, ip, e]
    · exact (mass_pos e).le
  have he : (ev v (totalSpinSq L 2)).re = 0 := by simp [ev, ip, h]
  have a := ev_square v (tot L (sz 2))
  have b := ev_square v (tot L (sp 2))
  have c := ev_square v (tot L (sm 2))
  rw [tot_adj, sz_adj] at a
  rw [tot_adj] at b
  rw [tot_adj, sm, conjTranspose_conjTranspose] at c
  rw [casimir_expand] at he
  simp only [ev, ip, add_mulVec, smul_mulVec, add_dotProduct, smul_dotProduct,
    smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.inv_re, Complex.inv_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat] at he
  unfold ev ip at a b c
  unfold tot sm at *
  have hz := hnn ((∑ i, atSite i (sz 2)) *ᵥ v)
  have hp := hnn ((∑ i, atSite i (sp 2)) *ᵥ v)
  have hm := hnn ((∑ i, atSite i (sp 2)ᴴ) *ᵥ v)
  norm_num at he
  unfold Killed tot sm
  refine ⟨?_, ?_, ?_⟩ <;> by_contra e <;> linarith [mass_pos e]

/- Local commutators and singlet correlations -/

lemma site_comm {i j : Fin L} (h : i ≠ j) (A B : Spin) :
    atSite i A * atSite j B = atSite j B * atSite i A := by
  apply Matrix.mulVec_injective
  funext v σ
  simp only [← mulVec_mulVec, site_action, Function.update_of_ne h,
    Function.update_of_ne h.symm, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_left_comm, Function.update_comm h]

lemma br_tot (i : Fin L) (A B C : Spin) (h : A * B - B * A = C) :
    tot L A * atSite i B - atSite i B * tot L A = atSite i C := by
  rw [tot, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [site_mul, site_mul, ← h]
    ext σ τ
    simp only [atSite, Matrix.sub_apply, of_apply]
    split_ifs <;> simp
  · intro j _ hj
    rw [site_comm hj, sub_self]
  · simp

lemma pz (i : Fin L) :
    tot L (sp 2) * Z i - Z i * tot L (sp 2) = -P i := by
  have h : sp 2 * sz 2 - sz 2 * sp 2 = -sp 2 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [sz, sp, diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [br_tot i _ _ _ h]
  ext σ τ
  simp [P, atSite]
  split_ifs <;> simp

lemma mz (i : Fin L) :
    tot L (sm 2) * Z i - Z i * tot L (sm 2) = M i := by
  apply br_tot
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [sz, sp, sm, diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two]

lemma pm (i : Fin L) :
    tot L (sp 2) * M i - M i * tot L (sp 2) = Z i + Z i := by
  have h : sp 2 * sm 2 - sm 2 * sp 2 = sz 2 + sz 2 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [sz, sp, sm, diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [br_tot i _ _ _ h]
  ext σ τ
  simp [Z, atSite]
  split_ifs <;> simp

lemma mp (i : Fin L) :
    tot L (sm 2) * P i - P i * tot L (sm 2) = -(Z i + Z i) := by
  have h : sm 2 * sp 2 - sp 2 * sm 2 = -(sz 2 + sz 2) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [sz, sp, sm, diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [br_tot i _ _ _ h]
  ext σ τ
  simp [Z, atSite]
  split_ifs <;> simp

lemma move {v : V L} {A B C : Op L} (ha : A *ᵥ v = 0) (h : A * B - B * A = C) :
    A *ᵥ B *ᵥ v = C *ᵥ v := by
  rw [← h, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ha, mulVec_zero, sub_zero]

lemma triplet {v : V L} (h : Killed v) (i : Fin L) :
    totalSpinSq L 2 *ᵥ Z i *ᵥ v = (2 : ℂ) • (Z i *ᵥ v) := by
  have zz : tot L (sz 2) * Z i - Z i * tot L (sz 2) = 0 := by
    rw [br_tot i _ _ _ (sub_self (sz 2 * sz 2))]
    ext
    simp [atSite]
  rw [casimir_expand, add_mulVec, smul_mulVec, add_mulVec]
  simp only [← mulVec_mulVec, move h.1 zz, zero_mulVec, mulVec_zero, zero_add,
    move h.2.1 (pz i), move h.2.2 (mz i), move h.2.1 (pm i), neg_mulVec,
    mulVec_neg, move h.2.2 (mp i), neg_neg, add_mulVec]
  module

lemma iso {v : V L} (h : Killed v) (i j : Fin L) :
    ev v (exchange 2 i j) = 3 * ev v (Z i * Z j) := by
  have a : ev v (P i * M j) = 2 * ev v (Z i * Z j) := by
    have e := ip_adj (tot L (sp 2)) (Z i *ᵥ v) (M j *ᵥ v)
    rw [tot_adj, show (sp 2)ᴴ = sm 2 from rfl, move h.2.2 (mz i), move h.2.1 (pm j)] at e
    unfold ev
    rw [← mulVec_mulVec, ← mulVec_mulVec, ip_adj (P i), ip_adj (Z i),
      site_adj, site_adj, sz_adj]
    change ip (M i *ᵥ v) (M j *ᵥ v) = _
    rw [← e]
    simp only [add_mulVec, ip, add_dotProduct, two_mul]
  have b : ev v (M i * P j) = 2 * ev v (Z i * Z j) := by
    have e := ip_adj (tot L (sm 2)) (Z i *ᵥ v) (P j *ᵥ v)
    rw [tot_adj, show (sm 2)ᴴ = sp 2 from conjTranspose_conjTranspose _, move h.2.1 (pz i),
      move h.2.2 (mp j)] at e
    unfold ev
    rw [← mulVec_mulVec, ← mulVec_mulVec, ip_adj (M i), ip_adj (Z i),
      site_adj, site_adj, sz_adj, sm, conjTranspose_conjTranspose]
    simp only [neg_mulVec, add_mulVec, ip, neg_dotProduct, star_neg, dotProduct_neg,
      add_dotProduct, neg_inj] at e
    rw [two_mul]
    exact e.symm
  unfold ev ip at *
  rw [exchange, add_mulVec, smul_mulVec, add_mulVec, add_dotProduct, smul_dotProduct,
    add_dotProduct, smul_eq_mul, a, b]
  ring

/- Site permutations and a trial singlet with two symmetric blocks -/

def permV (p : Equiv.Perm (Fin L)) : V L →ₗ[ℂ] V L where
  toFun v σ := v (σ ∘ p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cov_site (p : Equiv.Perm (Fin L)) (i : Fin L) (A : Spin) (v : V L) :
    atSite (p i) A *ᵥ permV p v = permV p (atSite i A *ᵥ v) := by
  funext σ
  change (atSite (p i) A *ᵥ fun τ => v (τ ∘ p)) σ = (atSite i A *ᵥ v) (σ ∘ p)
  simp [site_action, Function.update_comp_equiv]

lemma cov_ex (p : Equiv.Perm (Fin L)) (i j : Fin L) (v : V L) :
    exchange 2 (p i) (p j) *ᵥ permV p v = permV p (exchange 2 i j *ᵥ v) := by
  simp only [exchange, add_mulVec, smul_mulVec, ← mulVec_mulVec, cov_site, map_add, map_smul]

lemma cov_sq (p : Equiv.Perm (Fin L)) (v : V L) :
    totalSpinSq L 2 *ᵥ permV p v = permV p (totalSpinSq L 2 *ᵥ v) := by
  simp only [totalSpinSq, Matrix.sum_mulVec, map_sum]
  symm
  refine Fintype.sum_equiv p _ _ fun i => Fintype.sum_equiv p _ _ fun j => ?_
  exact (cov_ex p i j v).symm

lemma ip_perm (p : Equiv.Perm (Fin L)) (v w : V L) :
    ip (permV p v) (permV p w) = ip v w := by
  exact Fintype.sum_equiv (Equiv.arrowCongr p.symm (Equiv.refl (Fin 2))) _ _ fun _ => rfl

lemma ex_perm (p : Equiv.Perm (Fin L)) {v : V L} {c : ℂ} (hp : permV p v = c • v)
    (hv : v ≠ 0) (i j : Fin L) :
    ev v (exchange 2 (p i) (p j)) = ev v (exchange 2 i j) := by
  have aux (w : V L) : ip (c • v) (c • w) = (c * star c) * ip v w := by
    simp only [ip, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_assoc]
    ring
  have h := ip_perm p v v
  rw [hp, aux] at h
  have hc : c * star c = 1 := mul_right_cancel₀ (show ip v v ≠ 0 from fun e =>
    (mass_pos hv).ne' (by rw [mass, e]; rfl)) (h.trans (one_mul _).symm)
  have he := ip_perm p v (exchange 2 i j *ᵥ v)
  rw [← cov_ex, hp, mulVec_smul, aux, hc, one_mul] at he
  exact he

lemma sorted_trial {u : V L} (hu : u ≠ 0) (hc : totalSpinSq L 2 *ᵥ u = 0) :
    ∃ (s : Config L) (v : V L), Monotone s ∧ v ≠ 0 ∧ totalSpinSq L 2 *ᵥ v = 0 ∧
      ∀ i j, s i = s j → permV (Equiv.swap i j) v = v := by
  classical
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hu
  let s := t ∘ Tuple.sort t
  let D := Finset.univ.filter fun p : Equiv.Perm (Fin L) => s ∘ p = t
  let v := ∑ p ∈ D, permV p u
  refine ⟨s, v, Tuple.monotone_sort t, ?_, ?_, ?_⟩
  · have hd : D.Nonempty := ⟨(Tuple.sort t).symm, by
      simp [D, s, Function.comp_assoc]⟩
    have hval : v s = (D.card : ℂ) * u t := by
      unfold v
      rw [Finset.sum_apply]
      calc
        _ = ∑ _p ∈ D, u t := Finset.sum_congr rfl fun p hp =>
          congrArg u (Finset.mem_filter.mp hp).2
        _ = _ := by simp
    intro e
    apply mul_ne_zero (Nat.cast_ne_zero.mpr hd.card_ne_zero) (show u t ≠ 0 from ht)
    rw [← hval, e]; rfl
  · simp only [v, Matrix.mulVec_sum, cov_sq, hc, map_zero, Finset.sum_const_zero]
  · intro i j hij
    let q := Equiv.swap i j
    have hs : s ∘ q = s := by
      funext k
      simp only [q, Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> grind
    unfold v
    rw [map_sum]
    refine Finset.sum_nbij' (fun p => q * p) (fun p => q * p) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      change (s ∘ q) ∘ p = t
      rw [hs, hp]
    · intro p hp
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      change (s ∘ q) ∘ p = t
      rw [hs, hp]
    · intro p _
      ext k
      simp [q]
    · intro p _
      ext k
      simp [q]
    · intro p _
      rfl

def cost (v : V L) (i j : Fin L) := mass v / 4 - (ev v (exchange 2 i j)).re

lemma cost_row {v : V L} (h : Killed v) (i : Fin L) :
    (∑ j, cost v i j) = L * (mass v / 4) := by
  have hzero : (∑ j, ev v (exchange 2 i j)) = 0 := by
    simp_rw [iso h]
    rw [← Finset.mul_sum]
    unfold ev ip
    rw [← sum_dotProduct, ← Matrix.sum_mulVec, ← Finset.mul_sum, ← mulVec_mulVec,
      h.1, mulVec_zero, zero_dotProduct, mul_zero]
  simp [cost, Finset.sum_sub_distrib, ← Complex.re_sum, hzero]

lemma cost_symm (v : V L) (i j : Fin L) : cost v i j = cost v j i := by
  by_cases hij : i = j
  · rw [hij]
  have h : exchange 2 i j *ᵥ v = exchange 2 j i *ᵥ v := by
    funext σ
    rw [bond_action hij, bond_action (Ne.symm hij), Equiv.swap_comm]
  rw [cost, cost, ev, ev, h]

lemma trial_cross {s : Config L} {v : V L} (hv : v ≠ 0) (hc : Killed v)
    (ht : ∀ i j, s i = s j → permV (Equiv.swap i j) v = v)
    {i j : Fin L} (h : s i ≠ s j) :
    (L : ℝ) * cost v i j = (L + 2 : ℝ) * (mass v / 2) := by
  have same (x k : Fin L) (hx : s x = s k) :
      cost v x k = if k = x then -(mass v / 2) else 0 := by
    by_cases e : k = x
    · subst k
      rw [cost, onsite, if_pos rfl, ev, smul_mulVec, one_mulVec, ip,
        smul_dotProduct, smul_eq_mul, mass, ip]
      norm_num [Complex.mul_re]
      ring
    · have he : exchange 2 x k *ᵥ v = (4 : ℂ)⁻¹ • v := by
        funext σ
        rw [bond_action (Ne.symm e)]
        change 2⁻¹ * (permV (Equiv.swap x k) v) σ - _ = _
        rw [ht x k hx, Pi.smul_apply, smul_eq_mul]
        ring
      rw [cost, ev, he, ip, smul_dotProduct, smul_eq_mul, mass, ip, if_neg e]
      norm_num [Complex.mul_re]
      ring
  have other (x y k : Fin L) (hne : s x ≠ s y) (hk : s y = s k) :
      cost v x k = cost v x y := by
    have e := ex_perm (Equiv.swap y k) ((ht y k hk).trans (one_smul ℂ v).symm) hv x y
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
      (fun hxy : x = y => hne (congrArg s hxy))
      (fun hxk : x = k => hne ((congrArg s hxk).trans hk.symm))] at e
    rw [cost, cost, e]
  have aux (k : Fin L) : cost v i k + cost v j k =
      cost v i j + (if k = i then -(mass v / 2) else 0) +
        (if k = j then -(mass v / 2) else 0) := by
    by_cases e : s i = s k
    · rw [same i k e, other j i k h.symm e, cost_symm v j i, if_neg
        (fun ek : k = j => h (e.trans (congrArg s ek)))]
      ring
    · have f : s j = s k := by omega
      rw [same j k f, other i j k h f, if_neg (fun ek : k = i => e (congrArg s ek.symm))]
      ring
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => aux k)
  simp only [Finset.sum_add_distrib, cost_row hc, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  linarith

lemma energy_cost (v : V L) :
    (ev v (hamiltonian L)).re = ∑ i, cost v i (finRotate L i) := by
  rw [ev, ip, hamiltonian, Matrix.sum_mulVec, sum_dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cost, mass, ev, ip, ip, sub_mulVec, smul_mulVec, one_mulVec, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, Complex.sub_re]
  norm_num [Complex.mul_re]
  ring

lemma ring_below (hL : 6 ≤ L) {a : ℝ} (ha : IsLeast (levelsOfSpin L 0) a)
    (hmin : ∀ v : V L, totalSpinSq L 2 *ᵥ v = 0 → a * mass v ≤ (ev v (hamiltonian L)).re) :
    L * a ≤ (L : ℝ) + 2 ∧ a < L / 4 := by
  obtain ⟨u, hu, _, hc⟩ := ha.1
  simp at hc
  obtain ⟨s, v, hs, hv, he, ht⟩ := sorted_trial hu hc
  let r : ℝ := (L + 2 : ℝ) * (mass v / 2)
  have hr : 0 ≤ r := by
    have := mass_pos hv
    unfold r
    positivity
  have hcost (i : Fin L) :
      L * cost v i (finRotate L i) =
        |(s (finRotate L i)).val - ((s i).val : ℝ)| * r := by
    let j := finRotate L i
    by_cases h : s i = s j
    · have e : exchange 2 i j *ᵥ v = (4 : ℂ)⁻¹ • v := by
        funext σ
        rw [bond_action (next_ne (by omega) i)]
        change 2⁻¹ * (permV (Equiv.swap i j) v) σ - _ = _
        rw [ht i j h, Pi.smul_apply, smul_eq_mul]; ring
      change L * cost v i j = |(s j).val - ((s i).val : ℝ)| * r
      rw [h, sub_self, abs_zero, zero_mul, mul_eq_zero]
      right
      rw [cost, ev, e, ip, smul_dotProduct,
        smul_eq_mul, mass, ip]
      norm_num [Complex.mul_re]
      ring
    · have e : |(s j).val - ((s i).val : ℝ)| = 1 := by
        revert h
        generalize s i = x
        generalize s j = y
        fin_cases x <;> fin_cases y <;> norm_num
      rw [trial_cross hv (killed he) ht h, e, one_mul]
  have hsum : ∑ i, |(s (finRotate L i)).val - ((s i).val : ℝ)| ≤ 2 := by
    suffices ∀ (n : ℕ) (t : Config (n+1)), Monotone t →
        ∑ i, |(t (finRotate (n+1) i)).val - ((t i).val : ℝ)| ≤ 2 by
      cases L with
      | zero => omega
      | succ n => exact this n s hs
    intro n t hm
    let f := fun i => ((t i).val : ℝ)
    have mon (i : Fin n) : f i.castSucc ≤ f i.succ := by
      unfold f
      exact Nat.cast_le.mpr (show (t i.castSucc).val ≤ (t i.succ).val from hm (Fin.castSucc_le_succ i))
    have eq (i : Fin n) : finRotate (n+1) i.castSucc = i.succ :=
      finRotate_of_lt i.isLt
    change ∑ i, |f (finRotate (n+1) i) - f i| ≤ 2
    rw [Fin.sum_univ_castSucc, finRotate_last]
    simp_rw [eq, abs_of_nonneg (sub_nonneg.mpr (mon _))]
    rw [Finset.sum_sub_distrib]
    have g := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
    have lo : 0 ≤ f 0 := by unfold f; positivity
    have hi : f (Fin.last n) ≤ 1 := by
      unfold f
      have hle : ((t (Fin.last n)).val : ℝ) ≤ ((1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      simpa using hle
    rcases le_total (f 0) (f (Fin.last n)) with hh|hh
    · rw [abs_of_nonpos (sub_nonpos.mpr hh)]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hh)]
      linarith
  have hb := mul_le_mul_of_nonneg_left (hmin v he) (Nat.cast_nonneg L)
  rw [energy_cost, Finset.mul_sum] at hb
  simp_rw [hcost] at hb
  rw [← Finset.sum_mul] at hb
  have hh := hb.trans (mul_le_mul_of_nonneg_right hsum hr)
  unfold r at hh
  constructor
  · apply le_of_mul_le_mul_right _ (mass_pos hv)
    linarith only [hh]
  have hl : (6 : ℝ) ≤ L := by exact_mod_cast hL
  have ht' : (L + 2 : ℝ) < L * (L / 4 : ℝ) := by nlinarith
  have := mul_lt_mul_of_pos_right ht' (mass_pos hv)
  apply lt_of_mul_lt_mul_right _ (mass_pos hv).le
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg L)
  linarith

/- Rotation symmetry in the lowest singlet space -/

lemma rot_comm (v : V L) : hamiltonian L *ᵥ permV (finRotate L) v =
    permV (finRotate L) (hamiltonian L *ᵥ v) := by
  simp only [hamiltonian, Matrix.sum_mulVec, sub_mulVec, smul_mulVec, one_mulVec, map_sum,
    map_sub, map_smul]
  symm
  refine Fintype.sum_equiv (finRotate L) _ _ fun i => ?_
  rw [cov_ex]

lemma rot_exists {a : ℝ} (ha : IsLeast (levelsOfSpin L 0) a) :
    ∃ v : V L, v ≠ 0 ∧ totalSpinSq L 2 *ᵥ v = 0 ∧ hamiltonian L *ᵥ v = (a : ℂ) • v ∧
      ∃ c : ℂ, permV (finRotate L) v = c • v := by
  let U := Module.End.eigenspace (totalSpinSq L 2).toLin' 0 ⊓
    Module.End.eigenspace (hamiltonian L).toLin' (a : ℂ)
  have mem (x : V L) : x ∈ U ↔ totalSpinSq L 2 *ᵥ x = 0 ∧
      hamiltonian L *ᵥ x = (a : ℂ) • x := by
    simp [U]
  have : Nontrivial U := by
    obtain ⟨v, hv, he, hc⟩ := ha.1
    simp at hc
    exact ⟨⟨v, (mem v).mpr ⟨hc, he⟩⟩, 0, fun h => hv (congrArg Subtype.val h)⟩
  have inv : ∀ x ∈ U, permV (finRotate L) x ∈ U := by
    intro x hx
    rw [mem] at hx ⊢
    rw [rot_comm, cov_sq, hx.1, hx.2, map_zero, map_smul]
    exact ⟨rfl,rfl⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((permV (finRotate L)).restrict inv)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  have h := (mem x.val).mp x.property
  exact ⟨x.val, fun e => hx.2 (Subtype.ext e), h.1, h.2, c,
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx.1)⟩

lemma connected {α : Type} (f : Fin L → α) (hf : ∀ i, f (finRotate L i) = f i)
    (i j : Fin L) : f i = f j := by
  cases L with
  | zero => exact Fin.elim0 i
  | succ n =>
    have he (k : Fin (n+1)) : f k = f 0 := by
      induction k using Fin.induction with
      | zero => rfl
      | succ k ih =>
        have h : finRotate (n+1) k.castSucc = k.succ := finRotate_of_lt k.isLt
        rw [← h, hf, ih]
    rw [he i, he j]

lemma uniform {v : V L} {c : ℂ} {a : ℝ} (hL : 6 ≤ L) (hv : v ≠ 0)
    (he : hamiltonian L *ᵥ v = (a : ℂ) • v) (hr : permV (finRotate L) v = c • v)
    (i : Fin L) : (ev v (exchange 2 i (finRotate L i))).re = (1/4 - a/L) * mass v := by
  let f := fun j => ev v (exchange 2 j (finRotate L j))
  have hf (j : Fin L) : f (finRotate L j) = f j :=
    ex_perm _ hr hv j (finRotate L j)
  have hu (j : Fin L) : cost v j (finRotate L j) = mass v / 4 - (f i).re := by
    unfold cost
    change mass v / 4 - (f j).re = _
    rw [connected f hf j i]
  have h := energy_cost v
  simp only [hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [ev, he, ip, smul_dotProduct, smul_eq_mul, Complex.re_ofReal_mul] at h
  change a * mass v = _ at h
  change (f i).re = _
  have hl : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  field_simp
  linarith

/- The double commutator for a real profile -/

def fieldOp (f : Fin L → ℝ) : Op L := ∑ i, (f i : ℂ) • Z i

def adOp (A : Op L) : Op L →ₗ[ℂ] Op L where
  toFun B := A * B - B * A
  map_add' B C := by simp only [mul_add, add_mul]; abel
  map_smul' c B := by simp [smul_sub]

lemma ad_mul (A B C : Op L) :
    adOp A (B * C) = adOp A B * C + B * adOp A C := by
  change A * (B * C) - B * C * A = (A * B - B * A) * C + B * (A * C - C * A)
  simp only [mul_sub, sub_mul, mul_assoc]; abel

lemma field_ad (f : Fin L → ℝ) (i : Fin L) (B : Spin) :
    adOp (fieldOp f) (atSite i B) =
      (f i : ℂ) • (Z i * atSite i B - atSite i B * Z i) := by
  change fieldOp f * _ - _ * fieldOp f = _
  rw [fieldOp, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  · intro j _ hj
    rw [smul_mul_assoc, mul_smul_comm, site_comm hj, sub_self]
  · simp

lemma ad_z (f : Fin L → ℝ) (i : Fin L) : adOp (fieldOp f) (Z i) = 0 := by
  rw [field_ad, sub_self, smul_zero]

lemma ad_p (f : Fin L → ℝ) (i : Fin L) : adOp (fieldOp f) (P i) = (f i : ℂ) • P i := by
  have h : sz 2 * sp 2 - sp 2 * sz 2 = sp 2 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [sz, sp, diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [field_ad, site_mul, site_mul]
  congr 1
  change _ = atSite i (sp 2)
  conv => rhs; rw [← h]
  ext σ τ
  simp [atSite]
  split_ifs <;> simp

lemma ad_m (f : Fin L → ℝ) (i : Fin L) : adOp (fieldOp f) (M i) = (-(f i : ℂ)) • M i := by
  have h : sm 2 * sz 2 - sz 2 * sm 2 = sm 2 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [sz, sm, sp, diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have e : atSite i (sm 2 * sz 2) - atSite i (sz 2 * sm 2) = M i := by
    change _ = atSite i (sm 2)
    conv => rhs; rw [← h]
    ext σ τ
    simp [atSite]
    split_ifs <;> simp
  rw [field_ad, site_mul, site_mul, neg_smul, ← smul_neg, ← e, neg_sub]

lemma double_ad (f : Fin L → ℝ) (i j : Fin L) :
    adOp (fieldOp f) (adOp (fieldOp f) (exchange 2 i j)) =
      (((f i - f j)^2 : ℝ) : ℂ) • (exchange 2 i j - Z i * Z j) := by
  have h (k l : Fin L) :
      adOp (fieldOp f) (P k * M l) = ((f k : ℂ) - (f l : ℂ)) • (P k * M l) := by
    rw [ad_mul, ad_p, ad_m, smul_mul_assoc, mul_smul_comm, neg_smul, sub_smul, sub_eq_add_neg]
  have g : adOp (fieldOp f) (M i * P j) = ((f j : ℂ) - (f i : ℂ)) • (M i * P j) := by
    rw [ad_mul, ad_m, ad_p, smul_mul_assoc, mul_smul_comm, neg_smul, sub_smul, sub_eq_add_neg,
      add_comm]
  have z : adOp (fieldOp f) (Z i * Z j) = 0 := by
    rw [ad_mul, ad_z, ad_z, zero_mul, mul_zero, add_zero]
  simp only [exchange, map_add, map_smul, h, g, z, zero_add, Complex.ofReal_pow,
    Complex.ofReal_sub]
  module

def form (a : ℝ) (x y : V L) := (ip x (hamiltonian L *ᵥ y)).re - a * (ip x y).re

lemma double_ev {a : ℝ} {v : V L} (he : hamiltonian L *ᵥ v = (a : ℂ) • v)
    (hL : 2 ≤ L) {D : Op L} (hd : Dᴴ = D) :
    (ev v (adOp D (adOp D (hamiltonian L)))).re = -2 * form a (D *ᵥ v) (D *ᵥ v) := by
  let H := hamiltonian L
  have eq : adOp D (adOp D H) = D * (D * H) - D * (H * D) - D * (H * D) + H * (D * D) := by
    change D * (D * H - H * D) - (D * H - H * D) * D = _
    simp only [mul_sub, sub_mul, mul_assoc]; abel
  change (ev v (adOp D (adOp D H))).re = _
  have aux (w : V L) : ip v (D *ᵥ w) = ip (D *ᵥ v) w := by rw [ip_adj, hd]
  have auh (w : V L) : ip v (H *ᵥ w) = ip ((a : ℂ) • v) w := by
    unfold H
    rw [ip_adj, (ring_hermitian hL).eq, he]
  have add (x y : V L) : ip v (x + y) = ip v x + ip v y := add_dotProduct _ _ _
  have sub (x y : V L) : ip v (x - y) = ip v x - ip v y := sub_dotProduct _ _ _
  have aa (w : V L) : ip ((a : ℂ) • v) w = (a : ℂ) * ip v w := by
    simp [ip, star_smul, dotProduct_smul]
  rw [eq, ev]
  simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, add, sub, aux, auh, aa]
  simp only [H, he, mulVec_smul, ip, form, smul_dotProduct, smul_eq_mul, Complex.add_re,
    Complex.sub_re, Complex.re_ofReal_mul]
  ring

def mode (v : V L) (f : Fin L → ℝ) := fieldOp f *ᵥ v

lemma mode_spin {v : V L} (h : Killed v) (f : Fin L → ℝ) :
    totalSpinSq L 2 *ᵥ mode v f = (2 : ℂ) • mode v f := by
  simp only [mode, fieldOp, Matrix.sum_mulVec, smul_mulVec, Matrix.mulVec_sum, mulVec_smul,
    triplet h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma mode_energy {a : ℝ} {v : V L} {c : ℂ}
    (hL : 6 ≤ L) (hv : v ≠ 0) (hc : totalSpinSq L 2 *ᵥ v = 0)
    (he : hamiltonian L *ᵥ v = (a : ℂ) • v) (hr : permV (finRotate L) v = c • v)
    (f : Fin L → ℝ) :
    form a (mode v f) (mode v f) =
      (1/4 - a/L) * mass v / 3 * ∑ i, (f i - f (finRotate L i))^2 := by
  have hd : (fieldOp f)ᴴ = fieldOp f := by
    simp [fieldOp, Z, conjTranspose_sum, site_adj, sz_adj]
  have h := double_ev he (by omega) hd
  have ho : adOp (fieldOp f) 1 = 0 := by
    change fieldOp f * 1 - 1 * fieldOp f = 0
    simp
  have aux (i : Fin L) :
      (ev v (adOp (fieldOp f) (adOp (fieldOp f) (exchange 2 i (finRotate L i))))).re =
      2 * ((1/4 - a/L) * mass v / 3) * (f i - f (finRotate L i))^2 := by
    have hi := congrArg Complex.re (iso (killed hc) i (finRotate L i))
    have hu := uniform hL hv he hr i
    rw [double_ad, ev, smul_mulVec, sub_mulVec, ip, smul_dotProduct, smul_eq_mul,
      Complex.re_ofReal_mul, sub_dotProduct, Complex.sub_re]
    norm_num [Complex.mul_re] at hi
    rw [← finRotate_apply i] at hi
    unfold ev ip at hi hu
    linear_combination (f i - f (finRotate L i))^2 / 3 * hi +
      2 * (f i - f (finRotate L i))^2 / 3 * hu
  have e (A : Fin L → Op L) : (ev v (∑ i, -A i)).re = -∑ i, (ev v (A i)).re := by
    simp only [ev, ip, Matrix.sum_mulVec, neg_mulVec, sum_dotProduct, neg_dotProduct,
      Complex.re_sum, Complex.neg_re, Finset.sum_neg_distrib]
  simp only [hamiltonian, map_sum, map_sub, map_smul, ho, smul_zero, zero_sub, map_neg,
    e, aux, ← Finset.mul_sum] at h
  unfold mode
  linarith

theorem bound_and_modes : OMA.R_ferromagnetic_spin_ring_singlet_below_triplet_R2.H1 := by
  intro L hL hE
  obtain ⟨a, ha, hmin⟩ := min_sector (by omega : 2 ≤ L) 0 (by simpa using singlet_exists hE)
  have hb := ring_below hL ha (by
    intro w hw
    rw [ev, ip_adj, (ring_hermitian (by omega : 2 ≤ L)).eq]
    exact hmin w (by simpa using hw))
  obtain ⟨v,hv,hc,he,c,hr⟩ := rot_exists ha
  refine ⟨a, v, ha, hv, hc, he, ⟨c, hr⟩, hb.1, hb.2, fun f => ⟨mode_spin (killed hc) f, ?_⟩⟩
  rintro ⟨i,j,hij⟩
  apply sub_pos.mp
  change 0 < form a (mode v f) (mode v f)
  have hstep : ∃ k, f k ≠ f (finRotate L k) := by
    by_contra! hh
    exact hij (connected f (fun k => (hh k).symm) i j)
  obtain ⟨k,hk⟩ := hstep
  have hl : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hp : (0 : ℝ) < 1/4 - a/L := sub_pos.mpr ((div_lt_iff₀ hl).mpr (by linarith only [hb.2]))
  rw [mode_energy hL hv hc he hr]
  exact mul_pos (div_pos (mul_pos hp (mass_pos hv)) (by norm_num))
    (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero (sub_ne_zero.mpr hk)⟩)

end
end SpinRingModes

theorem OMA.solution : OMA.R_ferromagnetic_spin_ring_singlet_below_triplet_R2.H1 := SpinRingModes.bound_and_modes
