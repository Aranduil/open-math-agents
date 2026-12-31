import OMAReductions.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1_H2_R1
import Mathlib

/-!
Yang's alternating product bound with two holes, odd cuts

Let n ≥ 1, m = n + 1 and K + R = 2n, with K odd and 3 ≤ K ≤ R.
For antisymmetric complex tensors x and y of degrees K and R on 2m labels,
let A be the signed sum of all permutations of their tensor product.
Write S for the sum of squared absolute values over all ordered tuples.
With k = (K - 1)/2, we prove
  C(2n,K) S(A) ≤ ((2n)!)² (C(n-1,k) C(1+k,k) / C(n,k)) S(x) S(y),
where C denotes the binomial coefficient.

Scope

This proves H1 of the split, the two-hole case for odd K, in the parent reduction's convention.
It does not settle H2 (at least four holes) or the full conjecture.

Credit

C. N. Yang proved the two-particle bound for an even number of particles in *Concept of
Off-Diagonal Long-Range Order and the Quantum Phases of Liquid He and of Superconductors* (1962).
We use its contraction form from the parent reduction, `two_form_bound`.
The result proved here is known. The public Open Quantum Problems catalogue (B26) lists the
following December 2026 preprints. Kuprel proves the two-hole bound for every cut, odd cuts
included, in *Sharp bounds for fermionic reduced density matrices through fourteen orbitals*
(Theorem 4), by passing to a form of degree two. Gallardo Loya's *Yang's conjecture for three-
and four-particle reduced density matrices* also covers every cut with two holes, and the
two-particle bound for all particle numbers. Both preprints come with Lean proofs of their own.
No text of theirs is used here.
The section on the volume tensor is taken from the companion Lean proof of the even case,
and the last section adapts its duality step to odd degrees.
No priority is claimed.

Outline

A skew table has an orthonormal basis in which each label is joined to one partner only.
A tuple of odd length without repetition contains a label whose partner is missing.
Split a tensor of odd degree by the least such label. The pieces, and also their
contractions with the table, have disjoint supports.
For one piece fix that label. This leaves a tensor of even degree on two labels fewer,
where the parent's two-particle bound applies. Adding the pieces gives the odd bound.
Contract the alternating volume tensor on all 2m labels with x, then with y, leaving two
indices, and apply the odd bound by duality. Counting extensions of injective tuples
relates these contractions to the signed sum and gives the constant.
-/

namespace YangTwoHolesOdd

section PairedBasis

open Module Submodule
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
lemma alternating_neg (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hB : ∀ x, B x x = 0) (x y : V) :
    B x y = -B y x := by
  have h := hB (x + y)
  simp only [map_add, LinearMap.add_apply, hB, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

lemma unit_orthogonal (W : Submodule ℂ V) (hW : 2 ≤ finrank ℂ W) (e : V) :
    ∃ f ∈ W, ‖f‖ = 1 ∧ ⟪e, f⟫_ℂ = 0 := by
  let L : W →ₗ[ℂ] ℂ := (innerSL ℂ e).toLinearMap ∘ₗ W.subtype
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [finrank_self]; omega)
  obtain ⟨x, hx, h0⟩ := exists_mem_ne_zero_of_ne_bot hk
  have hx' : ⟪e, (x : V)⟫_ℂ = 0 := hx
  have hn : ‖(x : V)‖ ≠ 0 := by simpa using h0
  refine ⟨((‖(x : V)‖⁻¹ : ℝ) : ℂ) • (x : V), W.smul_mem _ x.2, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [inner_smul_right, hx', mul_zero]

/-- An alternating form has a pair of orthonormal vectors decoupled from the rest. -/
lemma top_pair (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hB : ∀ x, B x x = 0) (W : Submodule ℂ V)
    (hW : 2 ≤ finrank ℂ W) (hinv : ∀ x ∈ W, ∀ y ∈ Wᗮ, B x y = 0) :
    ∃ e ∈ W, ∃ f ∈ W, ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ ⟪e, f⟫_ℂ = 0 ∧
      (∀ x, ⟪f, x⟫_ℂ = 0 → B e x = 0) ∧ (∀ x, ⟪e, x⟫_ℂ = 0 → B f x = 0) := by
  let G : V →ₗ[ℂ] (V →L[ℂ] ℂ) := LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B
  have hG (x y : V) : G x y = B x y := rfl
  have hc : Continuous fun x => ‖G x‖ := (LinearMap.continuous_of_finiteDimensional G).norm
  have := FiniteDimensional.proper ℂ V
  have hK : IsCompact ((W : Set V) ∩ Metric.sphere 0 1) :=
    (isCompact_sphere (0 : V) 1).inter_left W.closed_of_finiteDimensional
  obtain ⟨f₀, hf₀, hn₀, -⟩ := unit_orthogonal W hW 0
  obtain ⟨e, ⟨heW, he⟩, hmax⟩ := hK.exists_isMaxOn ⟨f₀, hf₀, by simpa using hn₀⟩ hc.continuousOn
  have he1 : ‖e‖ = 1 := by simpa using he
  have hle (x : V) (hx : x ∈ W) (h1 : ‖x‖ = 1) : ‖G x‖ ≤ ‖G e‖ :=
    hmax ⟨hx, by simpa using h1⟩
  by_cases hs : ‖G e‖ = 0
  · obtain ⟨f, hf, hf1, hef⟩ := unit_orthogonal W hW e
    refine ⟨e, heW, f, hf, he1, hf1, hef, fun x _ => ?_, fun x _ => ?_⟩
    · rw [← hG, norm_eq_zero.mp hs]; rfl
    · rw [← hG, norm_eq_zero.mp (le_antisymm ((hle f hf hf1).trans hs.le) (norm_nonneg _))]; rfl
  · set s := ‖G e‖ with hsdef
    let g := (InnerProductSpace.toDual ℂ V).symm (G e)
    have hg (y : V) : ⟪g, y⟫_ℂ = B e y := InnerProductSpace.toDual_symm_apply
    have hgn : ‖g‖ = s := LinearIsometryEquiv.norm_map _ _
    have hgW : g ∈ W := by
      rw [← W.orthogonal_orthogonal, mem_orthogonal']
      intro y hy
      rw [hg, hinv e heW y hy]
    have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    let f := ((s⁻¹ : ℝ) : ℂ) • g
    have hfx (x : V) : ⟪f, x⟫_ℂ = (s : ℂ)⁻¹ * B e x := by
      rw [inner_smul_left, hg, Complex.conj_ofReal, Complex.ofReal_inv]
    have hf1 : ‖f‖ = 1 := by
      rw [norm_smul, Complex.norm_real, hgn, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ hs]
    have hfW : f ∈ W := W.smul_mem _ hgW
    refine ⟨e, heW, f, hfW, he1, hf1, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [← inner_conj_symm, hfx, hB, mul_zero, map_zero]
    · rw [hfx] at hx
      exact (mul_eq_zero.mp hx).resolve_left (inv_ne_zero hsc)
    · let h := (InnerProductSpace.toDual ℂ V).symm (G f)
      have hh (y : V) : ⟪h, y⟫_ℂ = B f y := InnerProductSpace.toDual_symm_apply
      have hhn : ‖h‖ ≤ s := (LinearIsometryEquiv.norm_map _ _).trans_le (hle f hfW hf1)
      have hhe : ⟪h, e⟫_ℂ = -(s : ℂ) := by
        have h1 : B e f = s := by
          rw [← hg, inner_smul_right, inner_self_eq_norm_sq_to_K, hgn]
          push_cast
          field_simp
          rfl
        rw [hh, alternating_neg B hB, h1]
      have hz : ‖h + (s : ℂ) • e‖ ^ 2 ≤ 0 := by
        rw [@norm_add_sq ℂ, inner_smul_right, hhe, norm_smul, he1, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _)]
        have hr : RCLike.re ((s : ℂ) * -(s : ℂ)) = -(s * s) := by
          simp
        rw [hr]
        nlinarith [norm_nonneg h]
      have hz' : h = -((s : ℂ) • e) := by
        apply eq_neg_of_add_eq_zero_left
        exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hz (sq_nonneg _)))
      rw [← hh, hz', inner_neg_left, inner_smul_left, hx, mul_zero, neg_zero]

lemma paired_family (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hB : ∀ x, B x x = 0) (k : ℕ)
    (hk : 2 * k ≤ finrank ℂ V) :
    ∃ e : Fin k × Bool → V, Orthonormal ℂ e ∧
      ∀ i s x, ⟪e (i, !s), x⟫_ℂ = 0 → B (e (i, s)) x = 0 := by
  induction k with
  | zero => exact ⟨fun p => p.1.elim0, ⟨fun p => p.1.elim0, fun p => p.1.elim0⟩, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨e, he, hp⟩ := ih (by omega)
    let U := span ℂ (Set.range e)
    have hU : finrank ℂ U = 2 * k := by
      rw [finrank_span_eq_card he.linearIndependent, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, mul_comm]
    have hd := U.finrank_add_finrank_orthogonal
    have hx (x : V) (h : x ∈ Uᗮ) (p) : ⟪e p, x⟫_ℂ = 0 :=
      (mem_orthogonal U x).mp h _ (subset_span ⟨p, rfl⟩)
    obtain ⟨a, haW, b, hbW, ha, hb, hab, h1, h2⟩ := top_pair B hB Uᗮ (by omega) (by
      intro x hxW y hy
      rw [U.orthogonal_orthogonal] at hy
      induction hy using span_induction with
      | mem y hy =>
        obtain ⟨⟨i, s⟩, rfl⟩ := hy
        rw [alternating_neg B hB, hp i s x (hx x hxW _), neg_zero]
      | zero => simp
      | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
      | smul c y _ hy => rw [map_smul, hy, smul_zero])
    let e' : Fin (k + 1) × Bool → V := fun p =>
      Fin.cases (if p.2 then a else b) (fun i => e (i, p.2)) p.1
    have e0 (s : Bool) : e' (0, s) = if s then a else b := rfl
    have es (i : Fin k) (s : Bool) : e' (i.succ, s) = e (i, s) := rfl
    have hba : ⟪b, a⟫_ℂ = 0 := inner_eq_zero_symm.mp hab
    refine ⟨e', ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨i, s⟩
      cases i using Fin.cases with
      | zero => rw [e0]; split <;> assumption
      | succ i => exact he.1 _
    · rintro ⟨i, s⟩ ⟨j, t⟩ hne
      change ⟪e' (i, s), e' (j, t)⟫_ℂ = 0
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => cases s <;> cases t <;> simp_all
        | succ j =>
          rw [e0, es]
          apply inner_eq_zero_symm.mp
          split
          · exact hx a haW _
          · exact hx b hbW _
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          rw [e0, es]
          split
          · exact hx a haW _
          · exact hx b hbW _
        | succ j =>
          rw [es, es]
          exact he.2 (by simpa using hne)
    · intro i s x h
      cases i using Fin.cases with
      | zero => cases s <;> simp [e0] at h ⊢ <;> [exact h2 x h; exact h1 x h]
      | succ i => exact hp i s x h

/-- Coordinates in which a skew table joins each label to one partner only. -/
lemma paired_coordinates (m : ℕ) (v : Fin (2 * m) → Fin (2 * m) → ℂ)
    (hv : ∀ i j, v i j = -v j i) :
    ∃ (U : Fin (2 * m) → Fin (2 * m) → ℂ) (p : Fin (2 * m) → Fin (2 * m)),
      (∀ i j, (∑ a, star (U a i) * U a j) = if i = j then 1 else 0) ∧
      (∀ a, p a ≠ a) ∧ (∀ a, p (p a) = a) ∧
      ∀ a b, b ≠ p a → (∑ i, U a i * ∑ j, U b j * v i j) = 0 := by
  let V := EuclideanSpace ℂ (Fin (2 * m))
  have ha (x y : V) (i) : (x + y) i = x i + y i := rfl
  have hs (c : ℂ) (x : V) (i) : (c • x) i = c * x i := rfl
  let B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ (fun x y => ∑ i, x i * ∑ j, y j * v i j)
    (fun x y z => by simp only [ha, add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp only [hs, mul_assoc, Finset.mul_sum, smul_eq_mul])
    (fun x y z => by simp only [ha, add_mul, mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [hs, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have hBdef (x y : V) : B x y = ∑ i, x i * ∑ j, y j * v i j := rfl
  have hB (x : V) : B x x = 0 := by
    have h : B x x = -B x x := by
      conv_lhs => rw [hBdef]
      rw [hBdef]
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hv j i]; ring
    exact self_eq_neg.mp h
  obtain ⟨e, he, hp⟩ := paired_family B hB m (by simp [V])
  let r : Fin (2 * m) ≃ Fin m × Bool := Fintype.equivOfCardEq (by simp [mul_comm])
  let u := e ∘ r
  have hu : Orthonormal ℂ u := he.comp r r.injective
  let U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := Matrix.of fun a i => u a i
  have hU : U * U.conjTranspose = 1 := by
    ext a b
    have h := (orthonormal_iff_ite.mp hu) b a
    rw [PiLp.inner_apply] at h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U, Matrix.of_apply]
    simpa [RCLike.inner_apply, eq_comm] using h
  have hU' := mul_eq_one_comm.mp hU
  let p : Fin (2 * m) → Fin (2 * m) := fun a => r.symm ((r a).1, !(r a).2)
  refine ⟨fun a i => U a i, p, fun i j => ?_, fun a h => ?_, fun a => ?_, fun a b hab => ?_⟩
  · have h := congrFun (congrFun hU' i) j
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  · have h' := congrArg (fun x => (r x).2) h
    simp [p] at h'
  · simp [p]
  · change B (u a) (u b) = 0
    refine hp (r a).1 (r a).2 _ (he.2 ?_)
    intro h
    exact hab (by simp [p, h])

end PairedBasis

open OMA.S_yang_maximal_eigenvalue_k_electron_density_matrix
open OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1
open Finset

section OddTuples

variable {n M : ℕ}

/-- The squared length, summed over all ordered tuples. -/
noncomputable def nsq (w : (Fin n → Fin M) → ℂ) : ℝ := ∑ f, ‖w f‖ ^ 2

/-- Contraction of the first two labels against a table. -/
noncomputable def con (q : Fin M → Fin M → ℂ) (w : (Fin (n + 2) → Fin M) → ℂ)
    (g : Fin n → Fin M) : ℂ := ∑ a, ∑ b, star (q a b) * w (Fin.cons a (Fin.cons b g))

/-- b is the least label of f whose partner is missing from f. -/
def Least (p : Fin M → Fin M) (f : Fin n → Fin M) (b : Fin M) : Prop :=
  (b ∈ Set.range f ∧ p b ∉ Set.range f) ∧
    ∀ c < b, ¬ (c ∈ Set.range f ∧ p c ∉ Set.range f)

lemma least_unique {p : Fin M → Fin M} {f : Fin n → Fin M} {b c : Fin M}
    (hb : Least p f b) (hc : Least p f c) : b = c := by
  rcases lt_trichotomy b c with h | h | h
  · exact (hc.2 b h hb.1).elim
  · exact h
  · exact (hb.2 c h hc.1).elim

lemma least_exists {p : Fin M → Fin M} (h1 : ∀ a, p a ≠ a) (h2 : ∀ a, p (p a) = a)
    (hn : n % 2 = 1) (f : Fin n → Fin M) (hf : Function.Injective f) : ∃ b, Least p f b := by
  classical
  by_cases h : ∃ b, b ∈ Set.range f ∧ p b ∉ Set.range f
  · obtain ⟨b, hb, hm⟩ := (wellFounded_lt (α := Fin M)).has_min
      {b | b ∈ Set.range f ∧ p b ∉ Set.range f} h
    exact ⟨b, hb, fun c hc hh => hm c hh hc⟩
  push Not at h
  have hs : (∑ _a ∈ univ.image f, (1 : ZMod 2)) = 0 := by
    refine sum_involution (fun a _ => p a) (fun _ _ => by decide) (fun a _ _ => h1 a)
      (fun a ha => ?_) (fun a _ => h2 a)
    have := h a (by simpa using ha)
    simpa using this
  rw [sum_const, card_image_of_injective _ hf, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ZMod.natCast_eq_zero_iff] at hs
  omega

lemma least_congr {n' : ℕ} (p : Fin M → Fin M) {f : Fin n → Fin M} {g : Fin n' → Fin M}
    (h : ∀ c, (c ∈ Set.range f ∧ p c ∉ Set.range f) ↔ (c ∈ Set.range g ∧ p c ∉ Set.range g))
    (b : Fin M) : Least p f b ↔ Least p g b := by
  simp only [Least, h]

lemma nsq_slice {w : (Fin (n + 1) → Fin M) → ℂ} (hw : Antisymmetric w) (b : Fin M)
    (hb : ∀ f, w f ≠ 0 → b ∈ Set.range f) :
    nsq w = ((n : ℝ) + 1) * nsq (fun g => w (Fin.cons b g)) := by
  classical
  have h1 (f : Fin (n + 1) → Fin M) :
      ‖w f‖ ^ 2 = ∑ i, if f i = b then ‖w f‖ ^ 2 else 0 := by
    by_cases h0 : w f = 0
    · simp [h0]
    obtain ⟨i, hi⟩ := hb f h0
    have hinj : Function.Injective f := by
      by_contra hh
      exact h0 (zero_repeated hw f hh)
    rw [sum_eq_single i (fun j _ hj => if_neg fun h => hj (hinj (h.trans hi.symm)))
      (fun h => (h (mem_univ _)).elim), if_pos hi]
  have h2 (i : Fin (n + 1)) : (∑ f : Fin (n + 1) → Fin M, if f i = b then ‖w f‖ ^ 2 else 0) =
      nsq (fun g => w (Fin.cons b g)) := by
    rw [← Equiv.sum_comp ((Equiv.swap 0 i).arrowCongr (Equiv.refl (Fin M)))]
    have hh (f : Fin (n + 1) → Fin M) : ‖w (f ∘ Equiv.swap 0 i)‖ = ‖w f‖ := by
      by_cases h : (0 : Fin (n + 1)) = i
      · subst h; simp
      · rw [swap_sign hw h, norm_neg]
    have hc (f : Fin (n + 1) → Fin M) :
        ((Equiv.swap 0 i).arrowCongr (Equiv.refl (Fin M))) f = f ∘ Equiv.swap 0 i := by
      funext t; simp [Equiv.arrowCongr]
    simp only [hc, hh, Function.comp_apply, Equiv.swap_apply_right]
    rw [OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1.sum_cons, sum_eq_single b (fun a _ ha => by simp [ha]) (fun h => (h (mem_univ _)).elim)]
    simp [nsq]
  unfold nsq at h2 ⊢
  rw [sum_congr rfl fun f _ => h1 f, sum_comm, sum_congr rfl fun i _ => h2 i]
  simp

lemma nsq_restrict {M' : ℕ} (j : Fin M' → Fin M) (hj : Function.Injective j)
    (w : (Fin n → Fin M) → ℂ) (h : ∀ f, w f ≠ 0 → ∀ i, f i ∈ Set.range j) :
    nsq w = nsq (fun g : Fin n → Fin M' => w (j ∘ g)) := by
  symm
  refine Fintype.sum_of_injective (fun g : Fin n → Fin M' => j ∘ g) hj.comp_left _ _
    (fun f hf => ?_) (fun _ => rfl)
  by_contra hh
  have h0 : w f ≠ 0 := fun h0 => hh (by simp [h0])
  choose g hg using h f h0
  exact hf ⟨g, funext hg⟩

lemma anti_con (q : Fin M → Fin M → ℂ) {w : (Fin (n + 2) → Fin M) → ℂ} (hw : Antisymmetric w) :
    Antisymmetric (con q w) :=
  anti_sum _ fun a => anti_sum _ fun b => scaled_anti (anti_slice (anti_slice hw a) b) _

lemma cons_swap {w : (Fin (n + 2) → Fin M) → ℂ} (hw : Antisymmetric w) (a b : Fin M)
    (g : Fin n → Fin M) : w (Fin.cons a (Fin.cons b g)) = -w (Fin.cons b (Fin.cons a g)) := by
  have h := anti_cons hw b (Fin.cons a g) 0
  simpa using h

lemma mem_cons {a c : Fin M} {g : Fin n → Fin M} :
    c ∈ Set.range (Fin.cons a g : Fin (n + 1) → Fin M) ↔ c = a ∨ c ∈ Set.range g := by
  rw [Fin.range_cons, Set.mem_insert_iff]

/-- The two-particle bound when one label is always present and its partner never is. -/
lemma blocked_bound {M' r : ℕ} (hr : r % 2 = 0) (hm : r + 2 ≤ M')
    (p : Fin (M' + 2) → Fin (M' + 2)) (h1 : ∀ a, p a ≠ a) (h2 : ∀ a, p (p a) = a)
    (q : Fin (M' + 2) → Fin (M' + 2) → ℂ) (hq : ∀ a b, q a b = -q b a)
    (hp : ∀ a b, b ≠ p a → q a b = 0) (b : Fin (M' + 2))
    {w : (Fin (r + 1 + 2) → Fin (M' + 2)) → ℂ} (hw : Antisymmetric w)
    (hb : ∀ f, w f ≠ 0 → b ∈ Set.range f ∧ p b ∉ Set.range f) :
    (M' : ℝ) * (r + 3) * nsq (con q w) ≤ (M' - (r : ℝ)) * (∑ a, ∑ c, ‖q a c‖ ^ 2) * nsq w := by
  let w₁ : (Fin (r + 2) → Fin (M' + 2)) → ℂ := fun h => w (Fin.cons b h)
  have hw₁ : Antisymmetric w₁ := anti_slice hw b
  have hsupp (g) (h : w₁ g ≠ 0) : b ∉ Set.range g ∧ p b ∉ Set.range g := by
    refine ⟨?_, fun hh => (hb _ h).2 (mem_cons.mpr (Or.inr hh))⟩
    rintro ⟨i, hi⟩
    refine h (zero_repeated hw _ fun hinj => ?_)
    exact Fin.succ_ne_zero i (hinj (by simp [hi]))
  have hu (g : Fin (r + 1) → Fin (M' + 2)) (h : con q w g ≠ 0) : b ∈ Set.range g := by
    by_contra hg
    refine h (sum_eq_zero fun a _ => sum_eq_zero fun c _ => ?_)
    by_cases hc : c = p a
    · by_contra hh
      have hh' := hb _ (right_ne_zero_of_mul hh)
      simp only [mem_cons, not_or] at hh'
      rcases hh'.1 with e | e | e
      · exact hh'.2.2.1 (by rw [hc, e])
      · exact hh'.2.1 (by rw [e, hc, h2])
      · exact hg e
    · rw [hp a c hc, star_zero, zero_mul]
  have hslice (h : Fin r → Fin (M' + 2)) : con q w (Fin.cons b h) = con q w₁ h := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    have e1 := cons_swap (anti_slice hw a) c b h
    have e2 := cons_swap hw a b (Fin.cons c h)
    rw [e1, e2, neg_neg]
  obtain ⟨c', hc'⟩ := Fin.exists_succAbove_eq (h1 b)
  let j : Fin M' → Fin (M' + 2) := fun i => b.succAbove (c'.succAbove i)
  have hj : Function.Injective j :=
    Fin.succAbove_right_injective.comp Fin.succAbove_right_injective
  have hjr (a : Fin (M' + 2)) (ha : a ≠ b) (ha' : a ≠ p b) : a ∈ Set.range j := by
    obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨d', rfl⟩ := Fin.exists_succAbove_eq (show d ≠ c' by rintro rfl; exact ha' hc')
    exact ⟨d', rfl⟩
  have hws (g) (h : w₁ g ≠ 0) (i) : g i ∈ Set.range j :=
    hjr _ (fun e => (hsupp g h).1 ⟨i, e⟩) (fun e => (hsupp g h).2 ⟨i, e⟩)
  have hus (g : Fin r → Fin (M' + 2)) (h : con q w₁ g ≠ 0) (i) : g i ∈ Set.range j := by
    obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero ha
    simpa using hws _ (right_ne_zero_of_mul hc) i.succ.succ
  let q' : Fin M' → Fin M' → ℂ := fun a c => q (j a) (j c)
  let w₂ : (Fin (r + 2) → Fin M') → ℂ := fun g => w₁ (j ∘ g)
  have hw₂ : Antisymmetric w₂ := fun σ g => hw₁ σ (j ∘ g)
  have hcon (g : Fin r → Fin M') : con q w₁ (j ∘ g) = con q' w₂ g := by
    symm
    refine Fintype.sum_of_injective j hj _ _ (fun a ha => ?_) (fun a => ?_)
    · refine sum_eq_zero fun c _ => ?_
      by_contra hh
      exact ha (by simpa using hws _ (right_ne_zero_of_mul hh) 0)
    · refine Fintype.sum_of_injective j hj _ _ (fun c hc => ?_) (fun c => ?_)
      · by_contra hh
        exact hc (by simpa using hws _ (right_ne_zero_of_mul hh) 1)
      · simp only [q', w₂, Fin.comp_cons]
  have hq' : (∑ a, ∑ c, ‖q' a c‖ ^ 2) ≤ ∑ a, ∑ c, ‖q a c‖ ^ 2 := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type' (fun a c => ‖q a c‖ ^ 2)]
    have hi : Function.Injective (Prod.map j j) := hj.prodMap hj
    calc _ = ∑ x ∈ univ.map ⟨_, hi⟩, ‖q x.1 x.2‖ ^ 2 := by rw [sum_map]; rfl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have main := two_form_bound q' (fun a c => hq _ _) hr hm w₂ hw₂
  change (M' : ℝ) * (r + 1) * nsq (con q' w₂) ≤ _ * _ * nsq w₂ at main
  have e1 : nsq w = ((r : ℝ) + 3) * nsq w₂ := by
    rw [nsq_slice hw b (fun f hf => (hb f hf).1), nsq_restrict j hj w₁ hws]
    push_cast
    ring
  have e2 : nsq (con q w) = ((r : ℝ) + 1) * nsq (con q' w₂) := by
    rw [nsq_slice (anti_con q hw) b hu]
    simp only [hslice]
    rw [nsq_restrict j hj (con q w₁) hus]
    simp only [hcon]
  have hn : 0 ≤ nsq w₂ := sum_nonneg fun _ _ => sq_nonneg _
  have hd : (0 : ℝ) ≤ M' - r := sub_nonneg.mpr (by exact_mod_cast (show r ≤ M' by omega))
  have main' := main.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' hd) hn)
  rw [e1, e2]
  linear_combination ((r : ℝ) + 3) * main'

/-- The two-particle bound for an odd number of particles and a paired table. -/
lemma odd_paired {M' r : ℕ} (hr : r % 2 = 0) (hm : r + 2 ≤ M')
    (p : Fin (M' + 2) → Fin (M' + 2)) (h1 : ∀ a, p a ≠ a) (h2 : ∀ a, p (p a) = a)
    (q : Fin (M' + 2) → Fin (M' + 2) → ℂ) (hq : ∀ a b, q a b = -q b a)
    (hp : ∀ a b, b ≠ p a → q a b = 0)
    {w : (Fin (r + 1 + 2) → Fin (M' + 2)) → ℂ} (hw : Antisymmetric w) :
    (M' : ℝ) * (r + 3) * nsq (con q w) ≤ (M' - (r : ℝ)) * (∑ a, ∑ c, ‖q a c‖ ^ 2) * nsq w := by
  classical
  let W : Fin (M' + 2) → (Fin (r + 1 + 2) → Fin (M' + 2)) → ℂ :=
    fun b f => if Least p f b then w f else 0
  have hW (b) : Antisymmetric (W b) := by
    intro σ f
    have he : Least p (f ∘ σ) b ↔ Least p f b :=
      least_congr p (fun c => by rw [σ.surjective.range_comp]) b
    simp only [W, he]
    split
    · exact hw σ f
    · simp
  have split {k : ℕ} (hk : k % 2 = 1) (u : (Fin k → Fin (M' + 2)) → ℂ) (hu : Antisymmetric u) :
      nsq u = ∑ b, nsq (fun f => if Least p f b then u f else 0) := by
    unfold nsq
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    by_cases hf : Function.Injective f
    · obtain ⟨b, hb⟩ := least_exists h1 h2 hk f hf
      rw [sum_eq_single b (fun c _ hc => by simp [show ¬ Least p f c from fun h => hc (least_unique h hb)])
        (fun h => (h (mem_univ _)).elim)]
      simp [hb]
    · simp [zero_repeated hu f hf]
  have hc (b) : con q (W b) = fun g => if Least p g b then con q w g else 0 := by
    funext g
    have ht (a c) : star (q a c) * W b (Fin.cons a (Fin.cons c g)) =
        if Least p g b then star (q a c) * w (Fin.cons a (Fin.cons c g)) else 0 := by
      by_cases hca : c = p a
      swap
      · simp [hp a c hca]
      by_cases h0 : w (Fin.cons a (Fin.cons c g)) = 0
      · simp [W, h0]
      have hinj : Function.Injective (Fin.cons a (Fin.cons c g) : Fin (r + 1 + 2) → _) := by
        by_contra hh
        exact h0 (zero_repeated hw _ hh)
      have ha : a ∉ Set.range g := by
        rintro ⟨i, hi⟩
        exact Fin.succ_ne_zero i.succ (hinj (by simp [hi]))
      have hcg : c ∉ Set.range g := by
        rintro ⟨i, hi⟩
        have := hinj (a₁ := i.succ.succ) (a₂ := (0 : Fin (r + 1 + 1)).succ) (by simp [hi])
        exact Fin.succ_ne_zero i (Fin.succ_injective _ this)
      have hl : Least p (Fin.cons a (Fin.cons c g) : Fin (r + 1 + 2) → _) b ↔ Least p g b := by
        refine least_congr p (fun d => ?_) b
        simp only [mem_cons, not_or]
        constructor
        · rintro ⟨hd | hd | hd, hx, hy, hz⟩
          · exact (hy (by rw [hd, hca])).elim
          · exact (hx (by rw [hd, hca, h2])).elim
          · exact ⟨hd, hz⟩
        · rintro ⟨hd, hz⟩
          refine ⟨Or.inr (Or.inr hd), fun h => hcg ?_, fun h => ha ?_, hz⟩
          · rwa [hca, ← h, h2]
          · rwa [← h2 a, ← hca, ← h, h2]
      simp only [W, hl, mul_ite, mul_zero]
    unfold con
    simp only [ht]
    split <;> simp
  have hb (b) := blocked_bound hr hm p h1 h2 q hq hp b (hW b) (fun f hf => by
    by_contra hh
    exact hf (if_neg fun h => hh h.1))
  rw [split (by omega) w hw, split (k := r + 1) (by omega) (con q w) (anti_con q hw),
    mul_sum, mul_sum]
  refine sum_le_sum fun b _ => ?_
  have := hb b
  rw [hc] at this
  exact this

end OddTuples

section Coordinates

variable {n M : ℕ}

lemma column_pair {U : Fin M → Fin M → ℂ}
    (hU : ∀ i j, (∑ a, star (U a i) * U a j) = if i = j then 1 else 0) (x y : Fin M → ℂ) :
    (∑ a, star (∑ i, U a i * x i) * ∑ j, U a j * y j) = ∑ i, star (x i) * y i := by
  have h (a) : star (∑ i, U a i * x i) * (∑ j, U a j * y j) =
      ∑ i, ∑ j, (star (x i) * y j) * (star (U a i) * U a j) := by
    rw [star_sum, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [star_mul']
    ring
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, hU]
  simp

lemma column_norm {U : Fin M → Fin M → ℂ}
    (hU : ∀ i j, (∑ a, star (U a i) * U a j) = if i = j then 1 else 0) (x : Fin M → ℂ) :
    (∑ a, ‖∑ i, U a i * x i‖ ^ 2) = ∑ i, ‖x i‖ ^ 2 := by
  have h := column_pair hU x x
  have e (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Complex.conj_mul' z
  simp only [e] at h
  exact_mod_cast h

/-- The change of coordinates U applied to every factor of a tensor. -/
noncomputable def act (U : Fin M → Fin M → ℂ) (w : (Fin n → Fin M) → ℂ) (f : Fin n → Fin M) : ℂ :=
  ∑ g : Fin n → Fin M, (∏ i, U (f i) (g i)) * w g

lemma act_cons (U : Fin M → Fin M → ℂ) (w : (Fin (n + 1) → Fin M) → ℂ) (a : Fin M)
    (f : Fin n → Fin M) :
    act U w (Fin.cons a f) = ∑ i, U a i * act U (fun g => w (Fin.cons i g)) f := by
  unfold act
  rw [OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1.sum_cons]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]

lemma nsq_act {U : Fin M → Fin M → ℂ}
    (hU : ∀ i j, (∑ a, star (U a i) * U a j) = if i = j then 1 else 0)
    (w : (Fin n → Fin M) → ℂ) : nsq (act U w) = nsq w := by
  induction n with
  | zero =>
    refine sum_congr rfl fun f _ => ?_
    simp [act, Subsingleton.elim (default : Fin 0 → Fin M) f]
  | succ n ih =>
    unfold nsq at ih ⊢
    rw [OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1.sum_cons,
      OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1.sum_cons (fun f => ‖w f‖ ^ 2)]
    simp only [act_cons]
    rw [sum_comm]
    simp only [column_norm hU]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => ih _

lemma anti_act (U : Fin M → Fin M → ℂ) {w : (Fin n → Fin M) → ℂ} (hw : Antisymmetric w) :
    Antisymmetric (act U w) := by
  intro σ f
  unfold act
  have hc (g : Fin n → Fin M) :
      (σ.symm.arrowCongr (Equiv.refl (Fin M))) g = g ∘ σ := by
    funext t; simp [Equiv.arrowCongr]
  rw [← Equiv.sum_comp (σ.symm.arrowCongr (Equiv.refl (Fin M))), mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [hc, hw, mul_left_comm]
  congr 2
  exact Equiv.prod_comp σ fun i => U (f i) (g i)

/-- The table q in the coordinates U. -/
noncomputable def turn (U : Fin M → Fin M → ℂ) (q : Fin M → Fin M → ℂ) (a b : Fin M) : ℂ :=
  ∑ i, U a i * ∑ j, U b j * q i j

lemma turn_swap (U q : Fin M → Fin M → ℂ) (a b : Fin M) :
    turn U q a b = ∑ j, U b j * ∑ i, U a i * q i j := by
  simp only [turn, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma turn_norm {U : Fin M → Fin M → ℂ}
    (hU : ∀ i j, (∑ a, star (U a i) * U a j) = if i = j then 1 else 0)
    (q : Fin M → Fin M → ℂ) :
    (∑ a, ∑ b, ‖turn U q a b‖ ^ 2) = ∑ a, ∑ b, ‖q a b‖ ^ 2 := by
  simp only [turn_swap, column_norm hU]
  rw [sum_comm]
  simp only [column_norm hU]
  exact sum_comm

lemma con_act {U : Fin M → Fin M → ℂ}
    (hU : ∀ i j, (∑ a, star (U a i) * U a j) = if i = j then 1 else 0)
    (q : Fin M → Fin M → ℂ) (w : (Fin (n + 2) → Fin M) → ℂ) :
    con (turn U q) (act U w) = act U (con q w) := by
  funext g
  let Z := fun i j => act U (fun h => w (Fin.cons i (Fin.cons j h))) g
  have h1 (a b) : act U w (Fin.cons a (Fin.cons b g)) = ∑ j, U b j * ∑ i, U a i * Z i j := by
    simp only [act_cons, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h2 : act U (con q w) g = ∑ i, ∑ j, star (q i j) * Z i j := by
    simp only [act, con, Z, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h2]
  simp only [con, h1, turn_swap, column_pair hU]
  rw [sum_comm]
  simp only [column_pair hU]
  exact sum_comm

/-- The two-particle bound on an even number M' + 2 of labels for an odd number r + 3 of particles. -/
lemma odd_two_form {M' r : ℕ} (hM : M' % 2 = 0) (hr : r % 2 = 0) (hm : r + 2 ≤ M')
    (q : Fin (M' + 2) → Fin (M' + 2) → ℂ) (hq : ∀ a b, q a b = -q b a)
    {w : (Fin (r + 1 + 2) → Fin (M' + 2)) → ℂ} (hw : Antisymmetric w) :
    (M' : ℝ) * (r + 3) * nsq (con q w) ≤ (M' - (r : ℝ)) * (∑ a, ∑ c, ‖q a c‖ ^ 2) * nsq w := by
  have hc : ∃ (U : Fin (M' + 2) → Fin (M' + 2) → ℂ) (p : Fin (M' + 2) → Fin (M' + 2)),
      (∀ i j, (∑ a, star (U a i) * U a j) = if i = j then 1 else 0) ∧
      (∀ a, p a ≠ a) ∧ (∀ a, p (p a) = a) ∧
      ∀ a b, b ≠ p a → (∑ i, U a i * ∑ j, U b j * q i j) = 0 := by
    obtain ⟨m, h⟩ : ∃ m, M' + 2 = 2 * m := ⟨(M' + 2) / 2, by omega⟩
    clear hw hm
    clear w
    generalize M' + 2 = M at h q
    subst h
    exact paired_coordinates m q hq
  obtain ⟨U, p, hU, h1, h2, hp⟩ := hc
  have hs (a b) : turn U q a b = -turn U q b a := by
    rw [turn_swap, turn, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_neg, ← sum_neg_distrib]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [hq i j, mul_neg]
  have h := odd_paired hr hm p h1 h2 (turn U q) hs hp (anti_act U hw)
  rwa [con_act hU, nsq_act hU, nsq_act hU, turn_norm hU] at h

end Coordinates

section Volume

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

end Volume

section TwoHoles

variable {K M r : ℕ}

lemma pair_raw_odd {Ψ : (Fin (2 + (r + 1)) → Fin (M + 2)) → ℂ}
    (hM : M % 2 = 0) (hr : r % 2 = 0) (hm : r + 2 ≤ M) (ha : Antisymmetric Ψ)
    (x : (Fin 2 → Fin (M + 2)) → ℂ) (hx : Antisymmetric x) :
    (M : ℝ) * (r + 3) * (∑ g : Fin (r + 1) → Fin (M + 2),
        ‖∑ I, x I * Ψ (Fin.append I g)‖ ^ 2) ≤
      (M - (r : ℝ)) * (∑ I, ‖x I‖ ^ 2) * ∑ f, ‖Ψ f‖ ^ 2 := by
  obtain ⟨d⟩ : Nonempty (Fin 0 → Fin (M + 2)) := ⟨default⟩
  have s2 {α : Type} [AddCommMonoid α] (F : (Fin 2 → Fin (M + 2)) → α) :
      (∑ I, F I) = ∑ a, ∑ b, F (Fin.cons a (Fin.cons b d)) := by
    rw [sum_two]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
      congrArg (fun d => F (Fin.cons a (Fin.cons b d))) (Subsingleton.elim _ _)
  let v := fun (a b : Fin (M + 2)) => star (x (Fin.cons a (Fin.cons b d)))
  have hv (a b : Fin (M + 2)) : v a b = -v b a := by
    simp only [v]
    rw [cons_swap hx a b d, star_neg]
  let e := finCongr (Nat.add_comm 2 (r + 1))
  have hs := odd_two_form hM hr hm v hv (antisymmetric_relabel e ha)
  have hn : nsq (fun f : Fin (r + 1 + 2) → Fin (M + 2) => Ψ (f ∘ e)) = ∑ f, ‖Ψ f‖ ^ 2 :=
    Equiv.sum_comp (e.symm.arrowCongr (Equiv.refl _)) (fun f => ‖Ψ f‖ ^ 2)
  rw [hn] at hs
  have hL (g : Fin (r + 1) → Fin (M + 2)) :
      (∑ I, x I * Ψ (Fin.append I g)) =
        ∑ a, ∑ b, star (v a b) * Ψ (Fin.cons a (Fin.cons b g) ∘ e) := by
    rw [s2]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [v, star_star, e, cast_pair]
    exact congrArg (fun d' => x (Fin.cons a (Fin.cons b d)) *
      Ψ (Fin.append (Fin.cons a (Fin.cons b d')) g)) (Subsingleton.elim _ _)
  simp_rw [hL]
  rw [s2 (fun I => ‖x I‖ ^ 2)]
  have hx2 : (∑ a, ∑ b, ‖v a b‖ ^ 2) = ∑ a, ∑ b, ‖x (Fin.cons a (Fin.cons b d))‖ ^ 2 := by
    simp only [v, norm_star]
  rw [hx2] at hs
  exact hs

lemma pair_dual_odd (hM : M % 2 = 0) (hr : r % 2 = 0) (hm : r + 2 ≤ M)
    {W : (Fin (r + 1 + 2) → Fin (M + 2)) → ℂ} (hw : Antisymmetric W)
    (y : (Fin (r + 1) → Fin (M + 2)) → ℂ) :
    (M : ℝ) * (r + 3) * (∑ C : Fin 2 → Fin (M + 2), ‖∑ L, y L * W (Fin.append L C)‖ ^ 2) ≤
      (M - (r : ℝ)) * (∑ f, ‖W f‖ ^ 2) * ∑ L, ‖y L‖ ^ 2 := by
  let z := fun C : Fin 2 → Fin (M + 2) => ∑ L, y L * W (Fin.append L C)
  have hz : Antisymmetric z := right_contraction hw y
  have hd : 0 ≤ (M : ℝ) - r := sub_nonneg.mpr (by exact_mod_cast (show r ≤ M by omega))
  by_cases he : z = 0
  · change _ * (∑ C, ‖z C‖ ^ 2) ≤ _
    simp [he]
    positivity
  have hs : Antisymmetric (star z) := by
    intro σ f
    simp only [Pi.star_apply, hz σ f, star_mul, star_intCast, mul_comm]
  let u := fun L : Fin (r + 1) → Fin (M + 2) => ∑ C, star (z C) * W (Fin.append L C)
  have hp := pair_raw_odd hM hr hm (antisymmetric_relabel finAddFlip hw) _ hs
  have heq : (∑ f : Fin (2 + (r + 1)) → Fin (M + 2), ‖W (f ∘ finAddFlip)‖ ^ 2) =
      ∑ f, ‖W f‖ ^ 2 :=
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
  refine (mul_le_mul_of_nonneg_left cs (by positivity : (0 : ℝ) ≤ (M : ℝ) * (r + 3))).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ ∑ L, ‖y L‖ ^ 2)).trans_eq
    (by dsimp only [z]; ring)

lemma odd_scalar (K r : ℕ) (M A X Y Z : ℝ)
    (hz : ((K + (r + 1)).factorial : ℝ) * Z = (Nat.factorial 2 : ℝ) * A)
    (hp : M * (r + 3) * Z ≤ (M - r) * (K.factorial * (r + 1 + 2).factorial * X) * Y) :
    M * 2 * ((K + (r + 1)).choose K : ℝ) * A ≤
      (M - r) * (r + 2) * ((K + (r + 1)).factorial : ℝ) ^ 2 * X * Y := by
  have count : ((K + (r + 1)).choose K : ℝ) * K.factorial * (r + 1).factorial =
      (K + (r + 1)).factorial := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial K (r + 1)
  rw [Nat.factorial_succ (r + 1 + 1), Nat.factorial_succ (r + 1)] at hp
  generalize ((r + 1).factorial : ℕ) = F at *
  generalize ((K + (r + 1)).factorial : ℕ) = G at *
  push_cast at hp
  norm_num [Nat.factorial] at hz
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < r + 3)
  linear_combination
    (G * ((K + (r + 1)).choose K : ℝ)) * hp -
    ((r + 3) * M * ((K + (r + 1)).choose K : ℝ)) * hz +
    ((M - r) * (r + 3) * (r + 2) * G * X * Y) * count

lemma two_holes_odd (hk : K % 2 = 1) (hr : r % 2 = 0)
    (x : (Fin K → Fin (K + (r + 1) + 2)) → ℂ) (y : (Fin (r + 1) → Fin (K + (r + 1) + 2)) → ℂ)
    (hx : Antisymmetric x) :
    let v := fun f : Fin (K + (r + 1)) → Fin (K + (r + 1) + 2) =>
      x (f ∘ Fin.castAdd (r + 1)) * y (f ∘ Fin.natAdd K)
    ((K + (r + 1) : ℕ) : ℝ) * 2 * ((K + (r + 1)).choose K : ℝ) * (∑ f, ‖alt v f‖ ^ 2) ≤
      (((K + (r + 1) : ℕ) : ℝ) - r) * (r + 2) * ((K + (r + 1)).factorial : ℝ) ^ 2 *
        (∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2 := by
  intro v
  obtain ⟨T, ha, ht⟩ := volume (K + (r + 1) + 2)
  let W := fun f : Fin (r + 1 + 2) → Fin (K + (r + 1) + 2) =>
    ∑ I, x I * T (Fin.append (m := K) (n := r + 1 + 2) I f)
  have hw : Antisymmetric W := right_contraction (K := K) (R := r + 1 + 2) ha x
  have hp := pair_dual_odd (by omega) hr (by omega) hw y
  have hs (C : Fin 2 → Fin (K + (r + 1) + 2)) :
      (∑ f, T (Fin.append f C) * v f) = ∑ L, y L * W (Fin.append L C) :=
    triple_sum T x y C
  have hz := hodge_alt (K := K + (r + 1)) (R := 2) ha ht v
  simp_rw [hs] at hz
  have hn : (∑ f, ‖W f‖ ^ 2) =
      (K.factorial : ℝ) * (r + 1 + 2).factorial * ∑ I, ‖x I‖ ^ 2 :=
    hodge_norm (K := K) (R := r + 1 + 2) ha ht hx
  rw [hn] at hp
  exact odd_scalar K r _ _ _ _ _ hz hp

lemma odd_constant (n k r : ℕ) (h : r + 2 * k = 2 * n) :
    ((2 * (n + 1) : ℕ) : ℝ) * 2 * yangBound (n + 2) (n + 1) k false =
      (((2 * (n + 1) : ℕ) : ℝ) - r) * (r + 2) := by
  have count := Nat.choose_mul_succ_eq n k
  have hc : (n.choose k : ℝ) * ((n : ℝ) + 1) = (n + 1).choose k * ((n : ℝ) + 1 - k) := by
    have h' := congrArg (fun a : ℕ => (a : ℝ)) count
    push_cast [Nat.cast_sub (show k ≤ n + 1 by omega)] at h'
    exact h'
  have hd : (0 : ℝ) < (n + 1).choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n + 1)
  have hr : (r : ℝ) + 2 * k = 2 * n := by exact_mod_cast h
  rw [yangBound, if_neg (by decide), show n + 2 - (n + 1) + k = k + 1 by omega,
    show n + 1 - 1 = n by omega, show n + 2 - 1 = n + 1 by omega,
    Nat.choose_symm_of_eq_add (show k + 1 = k + 1 by rfl), Nat.choose_one_right]
  push_cast
  rw [← mul_div_assoc, div_eq_iff hd.ne', show (r : ℝ) = 2 * n - 2 * k by linarith]
  linear_combination 4 * (k + 1 : ℝ) * hc

theorem twoHolesOdd : OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1_H2_R1.H1 := by
  intro m n K R hn hm h _ _ hk x y hx _
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by omega⟩
  have hc := odd_constant n (K / 2) r (by omega)
  have hM : 2 * m = K + (r + 1) + 2 := by omega
  rw [show n + 2 = m by omega, ← h] at hc
  rw [← h]
  generalize yangBound m (n + 1) (K / 2) false = c at hc ⊢
  clear hm
  generalize 2 * m = M at hM x y hx ⊢
  subst hM
  dsimp only
  have hp := two_holes_odd hk (by omega) x y hx
  apply le_of_mul_le_mul_left _
    (by positivity : (0 : ℝ) < ((K + (r + 1) : ℕ) : ℝ) * 2)
  dsimp only [alt] at hp
  linear_combination hp -
    (((K + (r + 1)).factorial : ℝ) ^ 2 * (∑ I, ‖x I‖ ^ 2) * ∑ L, ‖y L‖ ^ 2) * hc

end TwoHoles

end YangTwoHolesOdd

theorem OMA.solution : OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R1_H2_R1.H1 := YangTwoHolesOdd.twoHolesOdd
