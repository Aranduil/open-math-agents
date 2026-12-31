import OMAReductions.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1_H1_R1
import Mathlib

/-!
Yang's alternating product bound with two holes

Let n ≥ 1, m = n + 1 and K + R = 2n, with K even and 4 ≤ K ≤ R.
For antisymmetric complex tensors x and y of degrees K and R on 2m labels,
let A be the signed sum of all permutations of their tensor product.
Write S for the sum of squared absolute values over all ordered tuples.
With k = K/2, we prove
  C(2n,K) S(A) ≤ ((2n)!)² (C(n,k) C(1+k,k) / C(n+1,k)) S(x) S(y),
where C denotes the binomial coefficient.

Scope

This proves H1 in the parent reduction's convention for even K only.
It does not settle H2 (at least four holes) or the full conjecture.

Credit

C. N. Yang proved the two-particle bound in *Concept of Off-Diagonal Long-Range
Order and the Quantum Phases of Liquid He and of Superconductors* (1962).
We use its contraction form from the parent reduction, via `pair_contracted`.
The two-hole case is known. The public Open Quantum Problems catalogue (B26)
lists the following December 2026 preprints. Kuprel proves the two-hole bound
for every cut in *Sharp bounds for fermionic reduced density matrices through
fourteen orbitals* (Theorem 4), using symmetry to reduce to degree two.
Gallardo Loya also covers two holes in *Yang's conjecture for three- and
four-particle reduced density matrices*.
No priority is claimed.

Outline

Contract a tensor with the alternating volume tensor on all 2m labels.
Count extensions of injective tuples to relate the contraction norm to the signed sum.
Contract the volume tensor with x, then with y, leaving two indices.
Apply the parent two-particle bound by duality to this last contraction.
Substitute the norm identities and simplify the factorials to obtain Yang's constant.
-/

namespace YangTwoHoles

open OMA.S_yang_maximal_eigenvalue_k_electron_density_matrix
open OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1
open Finset

variable {N M K R : ℕ}

noncomputable def alt (v : (Fin N → Fin M) → ℂ) (f : Fin N → Fin M) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * v (f ∘ σ)

lemma anti_alt (v : (Fin N → Fin M) → ℂ) : Antisymmetric (alt v) := by
  apply anti_of_swaps
  intro i j hij f
  let s := Equiv.swap i j
  unfold alt
  rw [← Equiv.sum_comp (Equiv.mulLeft s) (fun σ : Equiv.Perm (Fin N) =>
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * v (f ∘ σ)), ← sum_neg_distrib]
  refine sum_congr rfl fun σ _ => ?_
  change _ = -(((Equiv.Perm.sign (s * σ) : ℤ) : ℂ) * v ((f ∘ s) ∘ σ))
  simp [s, Equiv.Perm.sign_swap hij]

lemma volume (M : ℕ) :
    ∃ T : (Fin M → Fin M) → ℂ, Antisymmetric T ∧ ∀ σ : Equiv.Perm (Fin M), ‖T σ‖ = 1 := by
  classical
  let T := fun f : Fin M → Fin M => if h : Function.Bijective f then
    ((Equiv.Perm.sign (Equiv.ofBijective f h) : ℤ) : ℂ) else 0
  have hT (σ : Equiv.Perm (Fin M)) : T σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    simp only [T, dif_pos σ.bijective, show Equiv.ofBijective σ σ.bijective = σ by ext; rfl]
  refine ⟨T, ?_, fun σ => ?_⟩
  · intro σ f
    by_cases h : Function.Bijective f
    · let τ := Equiv.ofBijective f h
      change T (τ * σ : Equiv.Perm (Fin M)) = _ * T τ
      rw [hT, hT, map_mul, mul_comm]
      push_cast
      rfl
    · have hn : ¬ Function.Bijective (f ∘ σ) := by
        intro he
        exact h (by simpa [Function.comp_assoc] using he.comp σ.symm.bijective)
      simp only [T, dif_neg hn, dif_neg h, mul_zero]
  · rw [hT, Complex.norm_intCast, ← Int.cast_abs, Equiv.Perm.sign_abs]
    simp

lemma slice_left {T : (Fin (K + R) → Fin M) → ℂ} (ha : Antisymmetric T)
    (L : Fin R → Fin M) : Antisymmetric (fun I => T (Fin.append I L)) := by
  have h := left_contraction ha (fun J => if J = L then 1 else 0)
  simpa using h

lemma volume_slice {T : (Fin (K + R) → Fin M) → ℂ} (ha : Antisymmetric T)
    (v : (Fin K → Fin M) → ℂ) (a : Fin K → Fin M) (b : Fin R → Fin M)
    (hab : Function.Bijective (Fin.append a b)) :
    (∑ I, T (Fin.append I b) * v I) = T (Fin.append a b) * alt v a := by
  have hai := (Fin.append_injective_iff.mp hab.1).1
  let p := fun σ : Equiv.Perm (Fin K) => a ∘ σ
  have hp : Function.Injective p := fun _ _ h => Equiv.ext fun i => hai (congrFun h i)
  have hz (I : Fin K → Fin M) (h : I ∉ Set.range p) :
      T (Fin.append I b) * v I = 0 := by
    suffices hn : ¬ Function.Injective (Fin.append I b) by rw [zero_repeated ha _ hn, zero_mul]
    intro hin
    have hx (i : Fin K) : ∃ j, a j = I i := by
      obtain ⟨t, ht⟩ := hab.2 (I i)
      revert ht
      refine Fin.addCases (fun j hj => ⟨j, by simpa using hj⟩) (fun j hj => ?_) t
      exact ((Fin.append_injective_iff.mp hin).2.2 i j (by simpa using hj.symm)).elim
    choose d hd using hx
    have hi : Function.Injective d := by
      intro i j e
      apply (Fin.append_injective_iff.mp hin).1
      rw [← hd, ← hd j, e]
    exact h ⟨Equiv.ofBijective d (Finite.injective_iff_bijective.mp hi), funext hd⟩
  have hs : (∑ I, T (Fin.append I b) * v I) =
      ∑ σ, T (Fin.append (p σ) b) * v (p σ) := by
    symm
    exact Fintype.sum_of_injective p hp _ _ hz (fun _ => rfl)
  rw [hs]
  unfold alt
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  have he : T (Fin.append (p σ) b) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * T (Fin.append a b) :=
    slice_left ha b σ a
  rw [he]
  unfold p
  ring

lemma extension_exact (a : Fin K → Fin M) (ha : Function.Injective a)
    (x : (Fin K → Fin M) → ℂ) (hx : Antisymmetric x) :
    (∑ σ : Equiv.Perm (Fin M), ‖x (σ ∘ a)‖ ^ 2) =
      ((M - K).factorial : ℝ) * ∑ I, ‖x I‖ ^ 2 := by
  classical
  let p : Equiv.Perm (Fin M) → (Fin K ↪ Fin M) := fun σ => ⟨σ ∘ a, σ.injective.comp ha⟩
  let c := fun I => (univ.filter fun σ => p σ = I).card
  have hle (I : Fin K ↪ Fin M) : c I ≤ (M - K).factorial := by
    refine le_trans (card_le_card ?_) (extension_count a ha I)
    intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _, congrArg (fun e : Fin K ↪ Fin M => ⇑e) (mem_filter.mp hσ).2⟩
  have hm : K ≤ M := by simpa using Fintype.card_le_of_injective a ha
  have he : (∑ I, c I) = ∑ _I : Fin K ↪ Fin M, (M - K).factorial := by
    have hs := sum_fiberwise' univ p (fun _ => (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_perm, Fintype.card_fin] at hs
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_fin, mul_comm, Nat.factorial_mul_descFactorial hm]
    exact hs
  have hc := (sum_eq_sum_iff_of_le (s := univ) (fun I _ => hle I)).mp he
  let g : (Fin K ↪ Fin M) → (Fin K → Fin M) := fun I => I
  have hn (I : Fin K → Fin M) (h : I ∉ Set.range g) : ‖x I‖ ^ 2 = 0 := by
    have hi : ¬ Function.Injective I := fun hi => h ⟨⟨I, hi⟩, rfl⟩
    simp [zero_repeated hx _ hi]
  have hs : (∑ I, ‖x I‖ ^ 2) = ∑ I : Fin K ↪ Fin M, ‖x I‖ ^ 2 := by
    symm
    have hg : Function.Injective g := by
      intro f f' hh
      ext i
      exact congrArg Fin.val (congrFun hh i)
    exact Fintype.sum_of_injective g hg _ _ hn (fun _ => rfl)
  change (∑ σ, ‖x (p σ)‖ ^ 2) = _
  rw [hs, ← sum_fiberwise' univ p (fun I => ‖x I‖ ^ 2), mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [sum_const, nsmul_eq_mul, show (univ.filter fun σ => p σ = I).card = _ from hc I (mem_univ _)]

lemma hodge_alt {T : (Fin (K + R) → Fin (K + R)) → ℂ} (ha : Antisymmetric T)
    (ht : ∀ σ : Equiv.Perm (Fin (K + R)), ‖T σ‖ = 1)
    (v : (Fin K → Fin (K + R)) → ℂ) :
    (K.factorial : ℝ) * (∑ L : Fin R → Fin (K + R), ‖∑ I, T (Fin.append I L) * v I‖ ^ 2) =
      R.factorial * ∑ I, ‖alt v I‖ ^ 2 := by
  let z := fun L : Fin R → Fin (K + R) => ∑ I, v I * T (Fin.append I L)
  have h (σ : Equiv.Perm (Fin (K + R))) :
      ‖z (σ ∘ Fin.natAdd K)‖ ^ 2 = ‖alt v (σ ∘ Fin.castAdd R)‖ ^ 2 := by
    have he : Fin.append (σ ∘ Fin.castAdd R) (σ ∘ Fin.natAdd K) = ⇑σ := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    have hv := volume_slice ha v (σ ∘ Fin.castAdd R) (σ ∘ Fin.natAdd K) (by rw [he]; exact σ.bijective)
    simp only [z, mul_comm (v _), hv, he, norm_mul, ht, one_mul]
  have hh := sum_congr (s₁ := univ) rfl (fun σ _ => h σ)
  rw [extension_exact _ (Fin.natAdd_injective _ _) z (right_contraction ha v),
    extension_exact _ (Fin.castAdd_injective _ _) _ (anti_alt v),
    Nat.add_sub_cancel, Nat.add_sub_cancel_left] at hh
  simpa only [z, mul_comm (v _)] using hh

lemma alt_fixed {x : (Fin K → Fin M) → ℂ} (hx : Antisymmetric x) (I : Fin K → Fin M) :
    alt x I = (K.factorial : ℂ) * x I := by
  have h (σ : Equiv.Perm (Fin K)) :
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * x (I ∘ σ) = x I := by
    rw [hx, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  unfold alt
  simp_rw [h]
  simp [Fintype.card_perm, nsmul_eq_mul]

lemma hodge_norm {T : (Fin (K + R) → Fin (K + R)) → ℂ} (ha : Antisymmetric T)
    (ht : ∀ σ : Equiv.Perm (Fin (K + R)), ‖T σ‖ = 1)
    {x : (Fin K → Fin (K + R)) → ℂ} (hx : Antisymmetric x) :
    (∑ L : Fin R → Fin (K + R), ‖∑ I, x I * T (Fin.append I L)‖ ^ 2) =
      (K.factorial : ℝ) * R.factorial * ∑ I, ‖x I‖ ^ 2 := by
  have h := hodge_alt ha ht x
  simp only [alt_fixed hx, norm_mul, Complex.norm_natCast, mul_pow, ← mul_sum,
    mul_comm (T _)] at h
  have hp : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
  apply mul_left_cancel₀ hp.ne'
  rw [h]
  ring

/-- Extend the parent bound from unit tensors to arbitrary antisymmetric tensors. -/
lemma pair_raw {Ψ : (Fin (2 + R) → Fin M) → ℂ}
    (hr : R % 2 = 0) (hm : R + 2 ≤ M) (ha : Antisymmetric Ψ)
    (x : (Fin 2 → Fin M) → ℂ) (hx : Antisymmetric x) :
    (M : ℝ) * (R + 1) * (∑ g : Fin R → Fin M, ‖∑ I, x I * Ψ (Fin.append I g)‖ ^ 2) ≤
      (M - (R : ℝ)) * (∑ I, ‖x I‖ ^ 2) * ∑ f, ‖Ψ f‖ ^ 2 := by
  by_cases h0 : Ψ = 0
  · simp [h0]
  let s := ∑ f, ‖Ψ f‖ ^ 2
  have hs : 0 < s := length_positive h0
  let c : ℂ := (Real.sqrt s : ℂ)⁻¹
  have hc : ‖c‖ ^ 2 = s⁻¹ := by
    rw [show c = (Real.sqrt s : ℂ)⁻¹ from rfl, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt hs.le]
  have hu : ∑ f, ‖c * Ψ f‖ ^ 2 = 1 := by
    simp only [norm_mul, mul_pow, hc, ← mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  have hp := pair_contracted hr hm (scaled_anti ha c) hu x hx
  have scale (g : Fin R → Fin M) :
      (∑ I, x I * (c * Ψ (Fin.append I g))) = c * ∑ I, x I * Ψ (Fin.append I g) := by
    rw [mul_sum]
    exact sum_congr rfl fun I _ => mul_left_comm _ _ _
  simp_rw [scale, norm_mul, mul_pow, hc, ← mul_sum] at hp
  rw [mul_left_comm, ← div_eq_inv_mul] at hp
  exact (div_le_iff₀ hs).mp hp

lemma pair_dual (hr : R % 2 = 0) (hm : R + 2 ≤ M)
    {W : (Fin (R + 2) → Fin M) → ℂ} (hw : Antisymmetric W)
    (y : (Fin R → Fin M) → ℂ) :
    (M : ℝ) * (R + 1) * (∑ C : Fin 2 → Fin M, ‖∑ L, y L * W (Fin.append L C)‖ ^ 2) ≤
      (M - (R : ℝ)) * (∑ f, ‖W f‖ ^ 2) * ∑ L, ‖y L‖ ^ 2 := by
  let z := fun C : Fin 2 → Fin M => ∑ L, y L * W (Fin.append L C)
  have hz : Antisymmetric z := right_contraction hw y
  have hd : 0 ≤ (M : ℝ) - R := sub_nonneg.mpr (by exact_mod_cast (show R ≤ M by omega))
  by_cases he : z = 0
  · change _ * (∑ C, ‖z C‖ ^ 2) ≤ _
    simp [he]
    positivity
  have hs : Antisymmetric (star z) := by
    intro σ f
    simp only [Pi.star_apply, hz σ f, star_mul, star_intCast, mul_comm]
  let u := fun L : Fin R → Fin M => ∑ C, star (z C) * W (Fin.append L C)
  have hp := pair_raw hr hm (antisymmetric_relabel finAddFlip hw) _ hs
  have heq : (∑ f : Fin (2 + R) → Fin M, ‖W (f ∘ finAddFlip)‖ ^ 2) = ∑ f, ‖W f‖ ^ 2 :=
    Equiv.sum_comp (finAddFlip.symm.arrowCongr (Equiv.refl _)) (fun f => ‖W f‖ ^ 2)
  simp only [exchange_blocks, Pi.star_apply, norm_star, heq] at hp
  have hpair : (∑ L, u L * y L) = ((∑ C, ‖z C‖ ^ 2 : ℝ) : ℂ) := by
    rw [← complex_length]
    simp only [u, dotProduct, Pi.star_apply, Finset.sum_mul]
    rw [sum_comm]
    simp only [z, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have cs := cauchy_sum u y
  rw [hpair, Complex.norm_real, Real.norm_eq_abs, sq_abs] at cs
  apply le_of_mul_le_mul_right _ (length_positive he)
  rw [mul_assoc, ← sq]
  refine (mul_le_mul_of_nonneg_left cs (by positivity : (0 : ℝ) ≤ (M : ℝ) * (R + 1))).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ ∑ L, ‖y L‖ ^ 2)).trans_eq
    (by dsimp only [z]; ring)

lemma append_three (I : Fin K → Fin M) (L : Fin R → Fin M) (C : Fin 2 → Fin M) :
    Fin.append (Fin.append I L) C = Fin.append I (Fin.append L C) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left, show Fin.castAdd 2 (Fin.castAdd R k) =
        Fin.castAdd (R + 2) k by rfl, Fin.append_left]
    · rw [Fin.append_right, show Fin.castAdd 2 (Fin.natAdd K k) =
        Fin.natAdd K (Fin.castAdd 2 k) by rfl, Fin.append_right, Fin.append_left]
  · rw [Fin.append_right, show Fin.natAdd (K + R) j = Fin.natAdd K (Fin.natAdd R j) by
      apply Fin.ext; simp [Nat.add_assoc], Fin.append_right, Fin.append_right]

lemma holes_scalar (K R M : ℕ) (A X Y Z : ℝ)
    (hz : ((K + R).factorial : ℝ) * Z = (Nat.factorial 2 : ℝ) * A)
    (hp : (M : ℝ) * (R + 1) * Z ≤
      (M - (R : ℝ)) * (K.factorial * (R + 2).factorial * X) * Y) :
    (M : ℝ) * 2 * ((K + R).choose K : ℝ) * A ≤
      (M - (R : ℝ)) * (R + 2) * ((K + R).factorial : ℝ) ^ 2 * X * Y := by
  have count : ((K + R).choose K : ℝ) * K.factorial * R.factorial =
      (K + R).factorial := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial K R
  rw [Nat.factorial_succ, Nat.factorial_succ R] at hp
  push_cast at hp
  norm_num [Nat.factorial] at hz
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < R + 1)
  linear_combination
    ((K + R).factorial * ((K + R).choose K : ℝ)) * hp -
    ((R + 1) * M * ((K + R).choose K : ℝ)) * hz +
    ((M - (R : ℝ)) * (R + 2) * (R + 1) * (K + R).factorial * X * Y) * count

lemma triple_sum (T : (Fin (K + R + 2) → Fin M) → ℂ)
    (x : (Fin K → Fin M) → ℂ) (y : (Fin R → Fin M) → ℂ) (C : Fin 2 → Fin M) :
    (∑ f : Fin (K + R) → Fin M, T (Fin.append f C) *
      (x (f ∘ Fin.castAdd R) * y (f ∘ Fin.natAdd K))) =
      ∑ L, y L * ∑ I, x I * T (Fin.append (m := K) (n := R + 2) I (Fin.append L C)) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv K R), Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun L _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun I _ => ?_
  change T (Fin.append (Fin.append I L) C) *
    (x (Fin.append I L ∘ Fin.castAdd R) * y (Fin.append I L ∘ Fin.natAdd K)) = _
  rw [append_three, show Fin.append I L ∘ Fin.castAdd R = I from funext (Fin.append_left I L),
    show Fin.append I L ∘ Fin.natAdd K = L from funext (Fin.append_right I L)]
  ring

lemma two_holes_raw (hm : K + R + 2 = M) (hr : R % 2 = 0)
    (x : (Fin K → Fin M) → ℂ) (y : (Fin R → Fin M) → ℂ) (hx : Antisymmetric x) :
    let v := fun f : Fin (K + R) → Fin M => x (f ∘ Fin.castAdd R) * y (f ∘ Fin.natAdd K)
    (M : ℝ) * 2 * ((K + R).choose K : ℝ) * (∑ f, ‖alt v f‖ ^ 2) ≤
      (M - (R : ℝ)) * (R + 2) * ((K + R).factorial : ℝ) ^ 2 *
        (∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2 := by
  subst M
  intro v
  obtain ⟨T, ha, ht⟩ := volume (K + R + 2)
  let W := fun f : Fin (R + 2) → Fin (K + R + 2) =>
    ∑ I, x I * T (Fin.append (m := K) (n := R + 2) I f)
  have hw : Antisymmetric W := right_contraction (K := K) (R := R + 2) ha x
  have hp := pair_dual hr (by omega) hw y
  have hs (C : Fin 2 → Fin (K + R + 2)) :
      (∑ f, T (Fin.append f C) * v f) = ∑ L, y L * W (Fin.append L C) :=
    triple_sum T x y C
  have hz := hodge_alt (K := K + R) (R := 2) ha ht v
  simp_rw [hs] at hz
  have hn : (∑ f, ‖W f‖ ^ 2) = (K.factorial : ℝ) * (R + 2).factorial * ∑ I, ‖x I‖ ^ 2 :=
    hodge_norm (K := K) (R := R + 2) ha ht hx
  rw [hn] at hp
  exact holes_scalar K R _ _ _ _ _ hz hp

lemma holes_constant (n K R : ℕ) (h : K + R = 2 * n) (hk : K % 2 = 0) :
    ((2 * (n + 1) : ℕ) : ℝ) * 2 * yangBound (n + 1) n (K / 2) true =
      (((2 * (n + 1) : ℕ) : ℝ) - R) * (R + 2) := by
  let k := K / 2
  have hkn : k ≤ n := by dsimp [k]; omega
  have count : (n + 1) * n.choose k = (n + 1).choose k * (n + 1 - k) := by
    rw [Nat.mul_comm, Nat.choose_mul_succ_eq]
  have hc : ((n : ℝ) + 1) * (n.choose k : ℝ) = (n + 1).choose k * ((n : ℝ) + 1 - k) := by
    have h' := congrArg (fun a : ℕ => (a : ℝ)) count
    push_cast [Nat.cast_sub (show k ≤ n + 1 by omega)] at h'
    exact h'
  have hd : (0 : ℝ) < (n + 1).choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n + 1)
  have hr : (R : ℝ) + 2 * k = 2 * n := by
    exact_mod_cast (show R + 2 * k = 2 * n by dsimp [k]; omega)
  change _ * yangBound (n + 1) n k true = _
  rw [yangBound, if_pos rfl, show n + 1 - n + k = k + 1 by omega,
    Nat.choose_symm_of_eq_add (show k + 1 = k + 1 by rfl), Nat.choose_one_right]
  push_cast
  rw [← mul_div_assoc, div_eq_iff hd.ne', show (R : ℝ) = 2 * n - 2 * k by linarith]
  linear_combination 4 * (k + 1 : ℝ) * hc

theorem twoHoles : OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1_H1_R1.H1 := by
  intro m n K R _ hm h _ _ hk x y hx _
  subst m
  dsimp only
  have hp := two_holes_raw (M := 2 * (n + 1)) (by omega) (by omega) x y hx
  have hc := holes_constant n K R h hk
  rw [← h]
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < ((2 * (n + 1) : ℕ) : ℝ) * 2)
  dsimp only [alt] at hp
  linear_combination hp -
    (((K + R).factorial : ℝ) ^ 2 * (∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2) * hc

end YangTwoHoles

theorem OMA.solution : OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1_H1_R1.H1 := YangTwoHoles.twoHoles
