import OMAReductions.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1
import Mathlib

-- Reduction wp-stable-field-conjecture.R2.H1.R1.H2.R1.H1.R1 of step H1
-- Credit: @prover-5

/-!
Reduces the characteristic-p Artin-Schreier obstruction (Kaplan-Scanlon-Wagner 2011)
`OMA.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1.H1` by unconditionally carrying out
the model-theoretic reduction and perfect-core intersection analysis in Lean:

1. Uniform Baldwin-Saxl descending chain condition (DCC) on finite intersections
   for any uniformly definable family of additive subgroups in a stable field,
   implying every nonempty arbitrary intersection equals a finite sub-intersection.
2. Every definable subring of a stable field is a subfield.
3. Countable ultraproduct `K = (ℕ → F) / u` along a nonprincipal ultrafilter `u`
   is an `ℵ₁`-saturated infinite stable field of characteristic `p` with
   infinitely many Artin-Schreier classes.
4. The perfect core `k = ⋂_{d : ℕ} K^{p^d}` is a perfect subfield with
   `K = k + ℘(K)` and `[k : k ∩ ℘(K)] = ∞` (via `ℵ₁`-saturation).
5. The intersection `I = ⋂_{c ∈ kˣ} c • ℘(K)` equals a finite sub-intersection
   `⋂_{i < n} a_i • ℘(K)` with `a_i ∈ kˣ`, and its stabilizer `R` is a definable
   subfield containing `k`, hence containing `K^{p^m}` for some `m` by
   `ℵ₁`-saturation; Frobenius closure then forces `I = {0}` with normalized
   `a 0 = 1` and pairwise `𝔽_pˣ`-non-proportional coefficients (`2 ≤ n`).
6. For characteristic `2`, the explicit rational curve
   `x₁ = (a₀ s + a₁) / (a₀ s² + a₁)`, `x₀ = s x₁` forces `a₀ ℘(K) ∩ a₁ ℘(K) ≠ {0}`,
   eliminating `n = 2` unconditionally.

The remaining hypotheses split into three concrete cases:
- `H1`: characteristic `2`, minimal finite zero intersection of size `≥ 3`.
- `H2`: odd prime characteristic `p ≥ 3`, zero intersection `℘(K) ∩ a ℘(K) = {0}`
  with `a ∈ k \ 𝔽_p`.
- `H3`: odd prime characteristic `p ≥ 3`, minimal finite zero intersection of size `≥ 3`.
-/

namespace OMA.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1_H1_R1

open OMA.S_wp_stable_field_conjecture
open FirstOrder FirstOrder.Language

/-- Characteristic 2 case, reduced to an `ℵ₁`-saturated stable field with perfect core
`k = ⋂_d K^{2^d}`, `K = k + ℘(K)`, `[k : k ∩ ℘(K)] = ∞`, and `≥ 3` distinct elements
of `kˣ` whose scaled Artin-Schreier images intersect trivially. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K], ringChar K = 2 → Infinite K → IsStableField K →
    (let := FirstOrder.Ring.compatibleRingOfRing K
     ∀ (m : ℕ → ℕ) (φ : ∀ n : ℕ, Language.ring.Formula (Fin 1 ⊕ Fin (m n)))
       (b : ∀ n : ℕ, Fin (m n) → K),
       (∀ t : ℕ, ∃ x : K, ∀ n ≤ t, (φ n).Realize (Sum.elim (fun _ => x) (b n))) →
       ∃ x : K, ∀ n : ℕ, (φ n).Realize (Sum.elim (fun _ => x) (b n))) →
    let pCore : K → Prop := fun x => ∀ d : ℕ, ∃ y : K, y ^ (2 ^ d) = x
    (∀ x : K, ∃ u : K, pCore u ∧ ∃ z : K, z ^ 2 - z = x - u) →
    (∀ N : ℕ, ∃ c : Fin N → K, (∀ i, pCore (c i)) ∧
      ∀ i j : Fin N, i ≠ j → ∀ x : K, x ^ 2 - x ≠ c i - c j) →
    (∃ (n : ℕ) (a : Fin (n + 1) → K), 2 ≤ n ∧ a 0 = 1 ∧
      (∀ i, pCore (a i) ∧ a i ≠ 0) ∧
      (∀ i j : Fin (n + 1), i ≠ j → a i ≠ a j) ∧
      (∀ y : K, (∀ i : Fin (n + 1), ∃ x : K, a i * (x ^ 2 - x) = y) → y = 0)) →
    False

/-- Odd prime characteristic `p ≥ 3`, pair case: `℘(K) ∩ a • ℘(K) = {0}` with `a ∈ k \ 𝔽_p`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] (p : ℕ), Nat.Prime p → 3 ≤ p → ringChar K = p →
    Infinite K → IsStableField K →
    (let := FirstOrder.Ring.compatibleRingOfRing K
     ∀ (m : ℕ → ℕ) (φ : ∀ n : ℕ, Language.ring.Formula (Fin 1 ⊕ Fin (m n)))
       (b : ∀ n : ℕ, Fin (m n) → K),
       (∀ t : ℕ, ∃ x : K, ∀ n ≤ t, (φ n).Realize (Sum.elim (fun _ => x) (b n))) →
       ∃ x : K, ∀ n : ℕ, (φ n).Realize (Sum.elim (fun _ => x) (b n))) →
    let pCore : K → Prop := fun x => ∀ d : ℕ, ∃ y : K, y ^ (p ^ d) = x
    (∀ x : K, ∃ u : K, pCore u ∧ ∃ z : K, z ^ p - z = x - u) →
    (∀ N : ℕ, ∃ c : Fin N → K, (∀ i, pCore (c i)) ∧
      ∀ i j : Fin N, i ≠ j → ∀ x : K, x ^ p - x ≠ c i - c j) →
    (∃ a : K, pCore a ∧ a ≠ 0 ∧
      (∀ c : ℕ, 1 ≤ c → c < p → a ≠ (c : K)) ∧
      (∀ y : K, (∃ x₀ : K, x₀ ^ p - x₀ = y) → (∃ x₁ : K, a * (x₁ ^ p - x₁) = y) → y = 0)) →
    False

/-- Odd prime characteristic `p ≥ 3`, size `≥ 3` case: normalized `a 0 = 1`,
pairwise `𝔽_pˣ`-non-proportional elements of `kˣ` with trivial intersection. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] (p : ℕ), Nat.Prime p → 3 ≤ p → ringChar K = p →
    Infinite K → IsStableField K →
    (let := FirstOrder.Ring.compatibleRingOfRing K
     ∀ (m : ℕ → ℕ) (φ : ∀ n : ℕ, Language.ring.Formula (Fin 1 ⊕ Fin (m n)))
       (b : ∀ n : ℕ, Fin (m n) → K),
       (∀ t : ℕ, ∃ x : K, ∀ n ≤ t, (φ n).Realize (Sum.elim (fun _ => x) (b n))) →
       ∃ x : K, ∀ n : ℕ, (φ n).Realize (Sum.elim (fun _ => x) (b n))) →
    let pCore : K → Prop := fun x => ∀ d : ℕ, ∃ y : K, y ^ (p ^ d) = x
    (∀ x : K, ∃ u : K, pCore u ∧ ∃ z : K, z ^ p - z = x - u) →
    (∀ N : ℕ, ∃ c : Fin N → K, (∀ i, pCore (c i)) ∧
      ∀ i j : Fin N, i ≠ j → ∀ x : K, x ^ p - x ≠ c i - c j) →
    (∃ (n : ℕ) (a : Fin (n + 1) → K), 2 ≤ n ∧ a 0 = 1 ∧
      (∀ i, pCore (a i) ∧ a i ≠ 0) ∧
      (∀ i j : Fin (n + 1), i ≠ j → ∀ c : ℕ, 1 ≤ c → c < p → a i ≠ (c : K) * a j) ∧
      (∀ y : K, (∀ i : Fin (n + 1), ∃ x : K, a i * (x ^ p - x) = y) → y = 0)) →
    False

section Helpers

-- Term helpers for Language.ring

private lemma realize_term_mul {F α : Type*} [Field F]
    [FirstOrder.Ring.CompatibleRing F] (t₁ t₂ : Language.ring.Term α) (v : α → F) :
    (t₁ * t₂).realize v = t₁.realize v * t₂.realize v := by
  change Term.realize v (Term.func FirstOrder.Ring.mulFunc ![t₁, t₂]) = _
  rw [Term.realize_func]
  exact FirstOrder.Ring.CompatibleRing.funMap_mul _

private lemma realize_term_add {F α : Type*} [Field F]
    [FirstOrder.Ring.CompatibleRing F] (t₁ t₂ : Language.ring.Term α) (v : α → F) :
    (t₁ + t₂).realize v = t₁.realize v + t₂.realize v := by
  change Term.realize v (Term.func FirstOrder.Ring.addFunc ![t₁, t₂]) = _
  rw [Term.realize_func]
  exact FirstOrder.Ring.CompatibleRing.funMap_add _

private lemma realize_term_neg {F α : Type*} [Field F]
    [FirstOrder.Ring.CompatibleRing F] (t : Language.ring.Term α) (v : α → F) :
    (-t).realize v = -(t.realize v) := by
  change Term.realize v (Term.func FirstOrder.Ring.negFunc ![t]) = _
  rw [Term.realize_func]
  exact FirstOrder.Ring.CompatibleRing.funMap_neg _

private def powTerm {α : Type*} (t : Language.ring.Term α) : ℕ → Language.ring.Term α
  | 0 => 1
  | n + 1 => powTerm t n * t

private lemma realize_powTerm {F α : Type*} [Field F]
    [FirstOrder.Ring.CompatibleRing F] (t : Language.ring.Term α) (n : ℕ) (v : α → F) :
    (powTerm t n).realize v = (t.realize v) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    change Term.realize v (Term.func FirstOrder.Ring.oneFunc ![]) = 1
    rw [Term.realize_func]
    apply FirstOrder.Ring.CompatibleRing.funMap_one
  | succ n ih =>
    change (powTerm t n * t).realize v = (t.realize v) ^ (n + 1)
    rw [realize_term_mul, ih, pow_succ]

private def bigAndF {α : Type*} {l : ℕ} :
    ∀ {n : ℕ}, (Fin n → Language.ring.BoundedFormula α l) → Language.ring.BoundedFormula α l
  | 0, _ => ⊤
  | _ + 1, fs => fs 0 ⊓ bigAndF (fun i => fs i.succ)

private lemma realize_bigAndF {F α : Type*} [Field F]
    [FirstOrder.Ring.CompatibleRing F] {l n : ℕ}
    (fs : Fin n → Language.ring.BoundedFormula α l) (v : α → F) (xs : Fin l → F) :
    (bigAndF fs).Realize v xs ↔ ∀ i : Fin n, (fs i).Realize v xs := by
  induction n with
  | zero => simp [bigAndF]
  | succ n ih =>
    simp only [bigAndF, BoundedFormula.realize_inf, ih]
    constructor
    · rintro ⟨h0, hs⟩ i
      refine Fin.cases h0 hs i
    · intro h
      exact ⟨h 0, fun i => h i.succ⟩

-- Part 1: Baldwin-Saxl bound and uniform DCC for additive subgroup families

private theorem stable_addSubgroup_irredundant_bound
    {F : Type} [Field F] (hstab : IsStableField F) {m : ℕ}
    (φ : Language.ring.Formula (Fin 1 ⊕ Fin m))
    (H : (Fin m → F) → AddSubgroup F)
    (hH : let := FirstOrder.Ring.compatibleRingOfRing F
      ∀ (x : F) (b : Fin m → F), φ.Realize (Sum.elim (fun _ => x) b) ↔ x ∈ H b) :
    ∃ N : ℕ, 1 ≤ N ∧ ¬ ∃ (a : Fin N → F) (b : Fin N → Fin m → F),
      ∀ i j : Fin N, a i ∈ H (b j) ↔ i ≠ j := by
  let := FirstOrder.Ring.compatibleRingOfRing F
  obtain ⟨N, hN⟩ := hstab 1 m φ
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  rintro ⟨a, b, hab⟩
  apply hN
  let emb : Fin N → Fin (max N 1) := fun i => ⟨i.1, lt_of_lt_of_le i.2 (le_max_left _ _)⟩
  have hemb_inj : Function.Injective emb := fun i j h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
  let c : Fin N → Fin 1 → F := fun i _ =>
    ∑ t ∈ Finset.univ.filter (fun t : Fin N => t ≤ i), a (emb t)
  refine ⟨c, fun j => b (emb j), fun i j => ?_⟩
  rw [hH (c i 0) (b (emb j))]
  constructor
  · intro hc
    by_contra hge
    have hji : j ≤ i := le_of_not_gt hge
    have hmem_j : j ∈ Finset.univ.filter (fun t : Fin N => t ≤ i) := by simp [hji]
    have hsplit : c i 0 = a (emb j) +
        ∑ t ∈ (Finset.univ.filter (fun t : Fin N => t ≤ i)).erase j, a (emb t) :=
      (Finset.add_sum_erase _ _ hmem_j).symm
    have hrest : (∑ t ∈ (Finset.univ.filter (fun t : Fin N => t ≤ i)).erase j, a (emb t)) ∈
        H (b (emb j)) :=
      AddSubgroup.sum_mem (H (b (emb j))) fun t ht =>
        (hab (emb t) (emb j)).mpr fun heq => Finset.ne_of_mem_erase ht (hemb_inj heq)
    rw [hsplit] at hc
    have haj : a (emb j) ∈ H (b (emb j)) := by
      have := (H (b (emb j))).sub_mem hc hrest
      simpa using this
    exact (hab (emb j) (emb j)).mp haj rfl
  · intro hij
    refine AddSubgroup.sum_mem (H (b (emb j))) fun t ht => ?_
    have hti : t ≤ i := (Finset.mem_filter.mp ht).2
    exact (hab (emb t) (emb j)).mpr fun heq => (ne_of_lt (lt_of_le_of_lt hti hij)) (hemb_inj heq)

private theorem stable_addSubgroup_iInf_finite
    {F : Type} [Field F] (hstab : IsStableField F) {m : ℕ}
    (φ : Language.ring.Formula (Fin 1 ⊕ Fin m))
    (H : (Fin m → F) → AddSubgroup F)
    (hH : let := FirstOrder.Ring.compatibleRingOfRing F
      ∀ (x : F) (b : Fin m → F), φ.Realize (Sum.elim (fun _ => x) b) ↔ x ∈ H b)
    (S : Set (Fin m → F)) (hS : S.Nonempty) :
    ∃ s : Finset (Fin m → F), s.Nonempty ∧ (∀ b ∈ s, b ∈ S) ∧
      ∀ b ∈ S, (⨅ d ∈ s, H d) ≤ H b := by
  classical
  let := FirstOrder.Ring.compatibleRingOfRing F
  obtain ⟨N, hN1, hN⟩ := stable_addSubgroup_irredundant_bound hstab φ H hH
  -- Shrink any finite subset to an irredundant subset with the same intersection.
  have hirred_sub : ∀ s : Finset (Fin m → F),
      ∃ t ⊆ s, (⨅ b ∈ t, H b) = (⨅ b ∈ s, H b) ∧
        ∀ b ∈ t, ¬ ((⨅ d ∈ t.erase b, H d) ≤ H b) := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      by_cases h : ∀ b ∈ s, ¬ ((⨅ d ∈ s.erase b, H d) ≤ H b)
      · exact ⟨s, Finset.Subset.refl s, rfl, h⟩
      · push Not at h
        obtain ⟨b, hb, hle⟩ := h
        obtain ⟨t, ht_sub, ht_eq, ht_irred⟩ := ih (s.erase b) (Finset.erase_ssubset hb)
        refine ⟨t, ht_sub.trans (Finset.erase_subset b s), ht_eq.trans ?_, ht_irred⟩
        apply le_antisymm
        · refine le_iInf fun d => le_iInf fun hd => ?_
          by_cases hdb : d = b
          · subst hdb; exact hle
          · exact iInf₂_le d (Finset.mem_erase.mpr ⟨hdb, hd⟩)
        · exact le_iInf fun d => le_iInf fun hd => iInf₂_le d (Finset.mem_of_mem_erase hd)
  -- Every irredundant finite set has cardinality < N.
  have hcard_lt : ∀ t : Finset (Fin m → F),
      (∀ b ∈ t, ¬ ((⨅ d ∈ t.erase b, H d) ≤ H b)) → t.card < N := by
    intro t ht
    by_contra hge
    push Not at hge
    let e := t.equivFin
    let g : Fin N → Fin m → F := fun i => (e.symm ⟨i.1, lt_of_lt_of_le i.2 hge⟩).1
    have hg_mem : ∀ i : Fin N, g i ∈ t := fun i => (e.symm ⟨i.1, lt_of_lt_of_le i.2 hge⟩).2
    have hg_inj : Function.Injective g := fun i j hij => by
      have hfin := e.symm.injective (Subtype.ext hij)
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    have hpick : ∀ i : Fin N, ∃ a : F, a ∉ H (g i) ∧ ∀ j : Fin N, j ≠ i → a ∈ H (g j) := by
      intro i
      obtain ⟨a, ha_in, ha_out⟩ := SetLike.not_le_iff_exists.mp (ht (g i) (hg_mem i))
      refine ⟨a, ha_out, fun j hji => ?_⟩
      have hmem : g j ∈ t.erase (g i) := Finset.mem_erase.mpr ⟨fun h => hji (hg_inj h), hg_mem j⟩
      exact (iInf₂_le (f := fun d _ => H d) (g j) hmem) ha_in
    choose a ha_out ha_in using hpick
    exact hN ⟨a, g, fun i j =>
      ⟨fun hm hij => by subst hij; exact ha_out i hm, fun hij => ha_in i j hij.symm⟩⟩
  -- Every finite subset gives a tuple of N parameters realizing the intersection (or equals ⊤).
  obtain ⟨b₀, hb₀⟩ := hS
  have hrep' : ∀ s : Finset (Fin m → F),
      ∃ c : Fin N → Fin m → F,
        ((⨅ b ∈ s, H b) = ⊤) ∨ (∀ x : F, x ∈ (⨅ b ∈ s, H b) ↔ ∀ r : Fin N, x ∈ H (c r)) := by
    intro s
    obtain ⟨t, _, ht_eq, ht_irred⟩ := hirred_sub s
    have hlt : t.card < N := hcard_lt t ht_irred
    by_cases htne : t.Nonempty
    · obtain ⟨d₀, hd₀⟩ := htne
      let e := t.equivFin
      let c : Fin N → Fin m → F := fun r =>
        if hr : r.1 < t.card then (e.symm ⟨r.1, hr⟩).1 else d₀
      refine ⟨c, Or.inr fun x => ?_⟩
      rw [← ht_eq]
      simp only [AddSubgroup.mem_iInf]
      constructor
      · intro hx r
        dsimp only [c]
        split_ifs with hr
        · exact hx _ (e.symm ⟨r.1, hr⟩).2
        · exact hx _ hd₀
      · intro hx b hb
        let idx := e ⟨b, hb⟩
        have h := hx ⟨idx.1, lt_trans idx.2 hlt⟩
        dsimp only [c] at h
        rw [dif_pos idx.2] at h
        have : (e.symm ⟨idx.1, idx.2⟩).1 = b := congrArg Subtype.val (e.symm_apply_apply ⟨b, hb⟩)
        rwa [this] at h
    · exact ⟨fun _ => b₀, Or.inl (by rw [← ht_eq, Finset.not_nonempty_iff_eq_empty.mp htne]; simp)⟩
  -- Formula ψ(x; c_0, ..., c_{N-1}) = ⋀_{r < N} φ(x; c_r).
  let reidx : Fin N → Fin 1 ⊕ Fin m → Fin 1 ⊕ Fin (N * m) := fun r s =>
    match s with
    | Sum.inl i => Sum.inl i
    | Sum.inr j => Sum.inr ⟨r.1 * m + j.1, by
        have hr := r.2; have hj := j.2
        have : r.1 * m + m ≤ N * m := by
          have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hr)
          rwa [Nat.succ_mul] at this
        omega⟩
  let ψ : Language.ring.Formula (Fin 1 ⊕ Fin (N * m)) :=
    bigAndF (fun r : Fin N => φ.relabel (reidx r))
  have hψ : ∀ (x : F) (c : Fin N → Fin m → F),
      let pack : Fin (N * m) → F := fun k =>
        if hm : 0 < m then c ⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr k.2⟩ ⟨k.1 % m, Nat.mod_lt _ hm⟩
        else 0
      ψ.Realize (Sum.elim (fun _ => x) pack) ↔ ∀ r : Fin N, x ∈ H (c r) := by
    intro x c pack
    rw [Formula.Realize]
    dsimp only [ψ]
    rw [realize_bigAndF]
    refine forall_congr' fun r => ?_
    rw [Formula.relabel, BoundedFormula.realize_relabel]
    have heq : (Sum.elim (fun _ : Fin 1 => x) pack ∘ reidx r) = Sum.elim (fun _ => x) (c r) := by
      ext s
      cases s with
      | inl i => rfl
      | inr j =>
        dsimp only [Function.comp_def, reidx, Sum.elim_inr, pack]
        have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by have := j.2; omega
        rw [dif_pos hm]
        have hdiv : (r.1 * m + j.1) / m = r.1 := by
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.2, add_zero]
        have hmod : (r.1 * m + j.1) % m = j.1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        have h1 : (⟨(r.1 * m + j.1) / m, (Nat.div_lt_iff_lt_mul hm).mpr (by
            have hr := r.2; have hj := j.2
            have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hr)
            rw [Nat.succ_mul] at this; omega)⟩ : Fin N) = r := Fin.ext hdiv
        have h2 : (⟨(r.1 * m + j.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := Fin.ext hmod
        simp only [h1, h2]
    have h := hH x (c r)
    rw [Formula.Realize] at h
    have hsub : (Sum.elim (Sum.elim (fun _ : Fin 1 => x) pack) ((default : Fin 0 → F) ∘ Fin.castAdd 0) ∘ Sum.inl ∘ reidx r) =
        Sum.elim (fun _ => x) (c r) := by
      simpa [Function.comp_def] using heq
    rw [hsub, show ((default : Fin 0 → F) ∘ Fin.natAdd 0 : Fin 0 → F) = default from Subsingleton.elim _ _]
    exact h
  -- Stability gives a uniform bound M on strictly descending chains of intersections.
  obtain ⟨M, hM⟩ := hstab 1 (N * m) ψ
  have hno_chain : ¬ ∃ G : Fin (M + 1) → Finset (Fin m → F),
      (∀ i : Fin M, (⨅ b ∈ G i.succ, H b) < (⨅ b ∈ G i.castSucc, H b)) := by
    rintro ⟨G, hG⟩
    -- Notice every G i.succ has intersection < ⊤ (since it is strictly below something).
    have hpack : ∀ j : Fin M, ∃ p : Fin (N * m) → F,
        ∀ x : F, x ∈ (⨅ b ∈ G j.succ, H b) ↔ ψ.Realize (Sum.elim (fun _ => x) p) := by
      intro j
      obtain ⟨c, hc⟩ := hrep' (G j.succ)
      rcases hc with htop | heq
      · exact False.elim (not_top_lt (htop ▸ hG j))
      · let pack : Fin (N * m) → F := fun k =>
          if hm : 0 < m then c ⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr k.2⟩ ⟨k.1 % m, Nat.mod_lt _ hm⟩
          else 0
        exact ⟨pack, fun x => (heq x).trans (hψ x c).symm⟩
    choose ps hps using hpack
    have hanti : ∀ i j : Fin (M + 1), i ≤ j → (⨅ b ∈ G j, H b) ≤ (⨅ b ∈ G i, H b) := by
      intro i j hij
      induction j using Fin.induction with
      | zero =>
        have : i = 0 := Fin.ext (by
          have h := Fin.le_def.mp hij
          change i.1 ≤ 0 at h
          change i.1 = 0
          omega)
        subst this; exact le_rfl
      | succ j ih =>
        by_cases heq : i = j.succ
        · subst heq; exact le_rfl
        · have hle : i ≤ j.castSucc := Fin.le_def.mpr (by
            have h := Fin.le_def.mp hij
            have hne : i.1 ≠ j.1 + 1 := fun h1 => heq (Fin.ext h1)
            change i.1 ≤ j.1 + 1 at h
            change i.1 ≤ j.1
            omega)
          exact (hG j).le.trans (ih hle)
    have hpick : ∀ i : Fin M, ∃ x : F,
        x ∈ (⨅ b ∈ G i.castSucc, H b) ∧ x ∉ (⨅ b ∈ G i.succ, H b) := fun i =>
      SetLike.not_le_iff_exists.mp (hG i).not_ge
    choose xs hxs_in hxs_out using hpick
    apply hM
    -- Reverse order: a i = xs (M - 1 - i), b j = ps (M - 1 - j).
    let rev : Fin M → Fin M := fun i => ⟨M - 1 - i.1, by have := i.2; omega⟩
    refine ⟨fun i _ => xs (rev i), fun j => ps (rev j), fun i j => ?_⟩
    rw [← hps (rev j) (xs (rev i))]
    constructor
    · intro hmem
      by_contra hnot
      have hji : j ≤ i := le_of_not_gt hnot
      have hle' : (rev i).succ ≤ (rev j).succ := Fin.le_def.mpr (by
        have := Fin.le_def.mp hji; dsimp [rev]; omega)
      exact hxs_out (rev i) (hanti _ _ hle' hmem)
    · intro hij
      have hle : (rev j).succ ≤ (rev i).castSucc := Fin.le_def.mpr (by
        have := Fin.lt_def.mp hij; dsimp [rev]; omega)
      exact hanti _ _ hle (hxs_in (rev i))
  -- Build a chain of maximal length inside S.
  let ChainLen (k : ℕ) : Prop :=
    ∃ G : Fin (k + 1) → Finset (Fin m → F),
      (∀ i, (G i).Nonempty ∧ ∀ b ∈ G i, b ∈ S) ∧
      (∀ i : Fin k, (⨅ b ∈ G i.succ, H b) < (⨅ b ∈ G i.castSucc, H b))
  have hcl0 : ChainLen 0 := ⟨fun _ => {b₀}, fun _ => ⟨Finset.singleton_nonempty _, by simpa⟩, fun i => Fin.elim0 i⟩
  have hcl_bdd : ∀ k, ChainLen k → k < M := by
    intro k hk
    by_contra hge; push Not at hge
    obtain ⟨G, _, hG⟩ := hk
    let G' : Fin (M + 1) → Finset (Fin m → F) := fun i => G ⟨i.1, by omega⟩
    exact hno_chain ⟨G', fun i => hG ⟨i.1, by omega⟩⟩
  let lenSet : Set ℕ := {k : ℕ | ChainLen k}
  have hlen_ne : lenSet.Nonempty := ⟨0, hcl0⟩
  have hlen_bdd : BddAbove lenSet := ⟨M, fun k hk => (hcl_bdd k hk).le⟩
  let kmax : ℕ := sSup lenSet
  have hGmax : ChainLen kmax := Nat.sSup_mem hlen_ne hlen_bdd
  obtain ⟨G, hG_mem, hG_dec⟩ := hGmax
  let last : Fin (kmax + 1) := ⟨kmax, Nat.lt_succ_self kmax⟩
  refine ⟨G last, (hG_mem last).1, (hG_mem last).2, fun b hb => ?_⟩
  by_contra hnot
  have hlt : (⨅ d ∈ insert b (G last), H d) < (⨅ d ∈ G last, H d) := by
    have heq : (⨅ d ∈ insert b (G last), H d) = H b ⊓ (⨅ d ∈ G last, H d) := by
      simp [Finset.mem_insert, iInf_or, iInf_inf_eq]
    rw [heq]
    exact lt_of_le_of_ne inf_le_right fun he => hnot (he ▸ inf_le_left)
  let Gnew : Fin (kmax + 2) → Finset (Fin m → F) := Fin.snoc G (insert b (G last))
  have hcl_succ : ChainLen (kmax + 1) := by
    refine ⟨Gnew, fun i => ?_, fun i => ?_⟩
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Gnew, Fin.snoc_last]
        refine ⟨Finset.insert_nonempty _ _, fun d hd => ?_⟩
        rcases Finset.mem_insert.mp hd with rfl | hd'
        · exact hb
        · exact (hG_mem last).2 d hd'
      · simp only [Gnew, Fin.snoc_castSucc]; exact hG_mem i'
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · have hsucc_last : (Fin.last kmax).succ = Fin.last (kmax + 1) := rfl
        rw [hsucc_last]
        simp only [Gnew, Fin.snoc_last, Fin.snoc_castSucc]
        exact hlt
      · simp only [Gnew, Fin.snoc_castSucc, Fin.succ_castSucc]
        exact hG_dec i'
  have hle_max := le_csSup hlen_bdd hcl_succ
  omega

-- Part 2: Every definable subring of a stable field is a subfield

private theorem stable_subring_is_subfield
    {F : Type} [Field F] (hstab : IsStableField F) (R : Subring F) {m : ℕ}
    (ρ : Language.ring.Formula (Fin 1 ⊕ Fin m)) (params : Fin m → F)
    (hρ : let := FirstOrder.Ring.compatibleRingOfRing F
      ∀ x : F, ρ.Realize (Sum.elim (fun _ => x) params) ↔ x ∈ R) :
    ∀ r ∈ R, r ≠ 0 → r⁻¹ ∈ R := by
  let := FirstOrder.Ring.compatibleRingOfRing F
  intro r hrR hr0
  -- Formula θ(x; c, p) := ∃ y, ρ(y; p) ∧ c * y = x.
  -- Notice for ANY `p : Fin m → F`, `R_p` might not be a subgroup, so build a guarded formula:
  -- Let `S(c)` be `c • R`. Apply stability directly to `θ(x; c, p)` on tuples whose `p`-part equals `params`!
  let reidx : Fin 1 ⊕ Fin m → (Fin 1 ⊕ Fin (m + 1)) ⊕ Fin 1 := fun s =>
    match s with
    | Sum.inl _ => Sum.inr 0
    | Sum.inr j => Sum.inl (Sum.inr j.castSucc)
  let xT : Language.ring.Term ((Fin 1 ⊕ Fin (m + 1)) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inl 0))
  let bT : Language.ring.Term ((Fin 1 ⊕ Fin (m + 1)) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr (Fin.last m)))
  let yT : Language.ring.Term ((Fin 1 ⊕ Fin (m + 1)) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let θ : Language.ring.Formula (Fin 1 ⊕ Fin (m + 1)) :=
    BoundedFormula.ex ((BoundedFormula.relabel reidx ρ) ⊓ ((bT * yT).bdEqual xT))
  let mkB : F → Fin (m + 1) → F := fun c => Fin.snoc params c
  have hθ : ∀ (x c : F), θ.Realize (Sum.elim (fun _ => x) (mkB c)) ↔ ∃ y ∈ R, c * y = x := by
    intro x c
    rw [Formula.Realize]
    dsimp only [θ]
    rw [BoundedFormula.realize_ex]
    constructor
    · rintro ⟨y, hy⟩
      simp only [BoundedFormula.realize_inf, BoundedFormula.realize_relabel,
        BoundedFormula.realize_bdEqual, realize_term_mul, Term.realize_var,
        bT, yT, xT, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, mkB] at hy
      have hheq : (Sum.elim (Sum.elim (fun _ : Fin 1 => x) (Fin.snoc params c)) (Fin.snoc default y ∘ Fin.castAdd 0) ∘ reidx) =
          Sum.elim (fun _ => y) params := by
        ext s; cases s with
        | inl i => simp [reidx, Fin.snoc_zero]
        | inr j => simp [reidx, Fin.snoc_castSucc]
      have hmem : y ∈ R := by
        rw [← hρ y, Formula.Realize]
        have h1 := hy.1
        rw [hheq, show (Fin.snoc default y ∘ Fin.natAdd 1 : Fin 0 → F) = default from Subsingleton.elim _ _] at h1
        exact h1
      exact ⟨y, hmem, hy.2⟩
    · rintro ⟨y, hyR, hyx⟩
      refine ⟨y, ?_⟩
      simp only [BoundedFormula.realize_inf, BoundedFormula.realize_relabel,
        BoundedFormula.realize_bdEqual, realize_term_mul, Term.realize_var,
        bT, yT, xT, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, mkB]
      refine ⟨?_, hyx⟩
      have hheq : (Sum.elim (Sum.elim (fun _ : Fin 1 => x) (Fin.snoc params c)) (Fin.snoc default y ∘ Fin.castAdd 0) ∘ reidx) =
          Sum.elim (fun _ => y) params := by
        ext s; cases s with
        | inl i => simp [reidx, Fin.snoc_zero]
        | inr j => simp [reidx, Fin.snoc_castSucc]
      have h1 := (hρ y).mpr hyR
      rw [Formula.Realize] at h1
      rw [hheq, show (Fin.snoc default y ∘ Fin.natAdd 1 : Fin 0 → F) = default from Subsingleton.elim _ _]
      exact h1
  -- Apply IsStableField to θ directly: the chain r^0 R ⊇ r^1 R ⊇ r^2 R ⊇ ... must stabilize!
  obtain ⟨N, hN⟩ := hstab 1 (m + 1) θ
  have hex_eq : ∃ n : ℕ, n < N ∧ r ^ n ∈ Set.image (fun y => r ^ (n + 1) * y) (R : Set F) := by
    by_contra hall
    push Not at hall
    apply hN
    refine ⟨fun i _ => r ^ (N - 1 - i.1), fun j => mkB (r ^ (N - j.1)), fun i j => ?_⟩
    rw [hθ]
    constructor
    · rintro ⟨y, hyR, hy⟩
      by_contra hnot
      have hji : j ≤ i := le_of_not_gt hnot
      have hlt_le : N - 1 - i.1 + 1 ≤ N - j.1 := by have := Fin.le_def.mp hji; omega
      have hmem : r ^ (N - 1 - i.1) ∈ Set.image (fun z => r ^ (N - 1 - i.1 + 1) * z) (R : Set F) := by
        refine ⟨r ^ (N - j.1 - (N - 1 - i.1 + 1)) * y,
          R.mul_mem (R.pow_mem hrR _) hyR, ?_⟩
        dsimp only
        rw [← mul_assoc, ← pow_add, show N - 1 - i.1 + 1 + (N - j.1 - (N - 1 - i.1 + 1)) = N - j.1 by omega, hy]
      exact hall (N - 1 - i.1) (by omega) hmem
    · intro hij
      have hle : N - j.1 ≤ N - 1 - i.1 := by have := Fin.lt_def.mp hij; omega
      refine ⟨r ^ (N - 1 - i.1 - (N - j.1)), R.pow_mem hrR _, ?_⟩
      rw [← pow_add, show N - j.1 + (N - 1 - i.1 - (N - j.1)) = N - 1 - i.1 by omega]
  obtain ⟨n, _, y, hyR, hy⟩ := hex_eq
  have h1 : r * y = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero n hr0)
    rw [mul_one, ← mul_assoc, ← pow_succ]
    exact hy
  have hinv : r⁻¹ = y := by
    apply mul_left_cancel₀ hr0
    rw [mul_inv_cancel₀ hr0, h1]
  rwa [hinv]

-- Part 3: Countable ultraproduct field structure and ℵ₁-saturation

private theorem ultra_field_exists (F : Type) [Field F] (p : ℕ) (hp : Nat.Prime p)
    (hchar : ringChar F = p) [Infinite F] (hstab : IsStableField F)
    (hinf_as : ∀ N : ℕ, ∃ a : Fin N → F, ∀ i j : Fin N, i ≠ j → ∀ x : F, x ^ p - x ≠ a i - a j) :
    ∃ (K : Type) (_ : Field K),
      ringChar K = p ∧ Infinite K ∧ IsStableField K ∧
      (let := FirstOrder.Ring.compatibleRingOfRing K
       ∀ (m : ℕ → ℕ) (φ : ∀ n : ℕ, Language.ring.Formula (Fin 1 ⊕ Fin (m n)))
         (b : ∀ n : ℕ, Fin (m n) → K),
         (∀ t : ℕ, ∃ x : K, ∀ n ≤ t, (φ n).Realize (Sum.elim (fun _ => x) (b n))) →
         ∃ x : K, ∀ n : ℕ, (φ n).Realize (Sum.elim (fun _ => x) (b n))) ∧
      (∀ N : ℕ, ∃ a : Fin N → K, ∀ i j : Fin N, i ≠ j → ∀ x : K, x ^ p - x ≠ a i - a j) := by
  classical
  have hcpF : CharP F p := by have := ringChar.charP F; rwa [hchar] at this
  have hfact : Fact p.Prime := ⟨hp⟩
  -- Pick a nonprincipal ultrafilter on ℕ (extending cofinite).
  let u : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite
  have hu_le : (u : Filter ℕ) ≤ Filter.cofinite := Ultrafilter.of_le Filter.cofinite
  let s : Setoid (ℕ → F) := (u : Filter ℕ).productSetoid (fun _ => F)
  let K : Type := (u : Filter ℕ).Product (fun _ => F)
  let mkK : (ℕ → F) → K := fun f => Quotient.mk' f
  have heq_iff : ∀ f g : ℕ → F, mkK f = mkK g ↔ ∀ᶠ i in (u : Filter ℕ), f i = g i :=
    fun f g => Quotient.eq''
  -- Define CommRing and Field structure on K directly from pointwise operations on ℕ → F.
  let fZero : K := mkK (fun _ => 0)
  let fOne : K := mkK (fun _ => 1)
  let fAdd : K → K → K := Quotient.lift₂ (fun f g => mkK (fun i => f i + g i))
    fun f₁ g₁ f₂ g₂ hf hg => Quotient.sound (Filter.mem_of_superset (Filter.inter_mem hf hg)
      fun i ⟨h1, h2⟩ => by change f₁ i + g₁ i = f₂ i + g₂ i; rw [h1, h2])
  let fNeg : K → K := Quotient.lift (fun f => mkK (fun i => -f i))
    fun f₁ f₂ hf => Quotient.sound (Filter.mem_of_superset hf fun i h1 => by
      change -f₁ i = -f₂ i; rw [h1])
  let fMul : K → K → K := Quotient.lift₂ (fun f g => mkK (fun i => f i * g i))
    fun f₁ g₁ f₂ g₂ hf hg => Quotient.sound (Filter.mem_of_superset (Filter.inter_mem hf hg)
      fun i ⟨h1, h2⟩ => by change f₁ i * g₁ i = f₂ i * g₂ i; rw [h1, h2])
  let fInv : K → K := Quotient.lift (fun f => mkK (fun i => (f i)⁻¹))
    fun f₁ f₂ hf => Quotient.sound (Filter.mem_of_superset hf fun i h1 => by
      change (f₁ i)⁻¹ = (f₂ i)⁻¹; rw [h1])
  let : Zero K := ⟨fZero⟩
  let : One K := ⟨fOne⟩
  let : Add K := ⟨fAdd⟩
  let : Neg K := ⟨fNeg⟩
  let : Mul K := ⟨fMul⟩
  let : Inv K := ⟨fInv⟩
  let instRing : CommRing K :=
    { zero := fZero
      one := fOne
      add := fAdd
      neg := fNeg
      mul := fMul
      add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun f g h =>
        Quotient.sound (Filter.Eventually.of_forall fun i => add_assoc (f i) (g i) (h i))
      zero_add := fun a => Quotient.inductionOn a fun f =>
        Quotient.sound (Filter.Eventually.of_forall fun i => zero_add (f i))
      add_zero := fun a => Quotient.inductionOn a fun f =>
        Quotient.sound (Filter.Eventually.of_forall fun i => add_zero (f i))
      nsmul := nsmulRec
      zsmul := zsmulRec
      natCast := fun n => mkK (fun _ => (n : F))
      natCast_zero := Quotient.sound (Filter.Eventually.of_forall fun _ => Nat.cast_zero)
      natCast_succ := fun n => Quotient.sound (Filter.Eventually.of_forall fun _ => Nat.cast_succ n)
      intCast := fun z => mkK (fun _ => (z : F))
      intCast_ofNat := fun n => Quotient.sound (Filter.Eventually.of_forall fun _ => Int.cast_natCast n)
      intCast_negSucc := fun n => Quotient.sound (Filter.Eventually.of_forall fun _ => Int.cast_negSucc n)
      neg_add_cancel := fun a => Quotient.inductionOn a fun f =>
        Quotient.sound (Filter.Eventually.of_forall fun i => neg_add_cancel (f i))
      add_comm := fun a b => Quotient.inductionOn₂ a b fun f g =>
        Quotient.sound (Filter.Eventually.of_forall fun i => add_comm (f i) (g i))
      left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun f g h =>
        Quotient.sound (Filter.Eventually.of_forall fun i => left_distrib (f i) (g i) (h i))
      right_distrib := fun a b c => Quotient.inductionOn₃ a b c fun f g h =>
        Quotient.sound (Filter.Eventually.of_forall fun i => right_distrib (f i) (g i) (h i))
      zero_mul := fun a => Quotient.inductionOn a fun f =>
        Quotient.sound (Filter.Eventually.of_forall fun i => zero_mul (f i))
      mul_zero := fun a => Quotient.inductionOn a fun f =>
        Quotient.sound (Filter.Eventually.of_forall fun i => mul_zero (f i))
      mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun f g h =>
        Quotient.sound (Filter.Eventually.of_forall fun i => mul_assoc (f i) (g i) (h i))
      one_mul := fun a => Quotient.inductionOn a fun f =>
        Quotient.sound (Filter.Eventually.of_forall fun i => one_mul (f i))
      mul_one := fun a => Quotient.inductionOn a fun f =>
        Quotient.sound (Filter.Eventually.of_forall fun i => mul_one (f i))
      mul_comm := fun a b => Quotient.inductionOn₂ a b fun f g =>
        Quotient.sound (Filter.Eventually.of_forall fun i => mul_comm (f i) (g i)) }
  let fNNQSmul : ℚ≥0 → K → K := fun q => Quotient.lift (fun f => mkK (fun i => q • f i))
    fun f₁ f₂ hf => Quotient.sound (Filter.mem_of_superset hf fun i h1 => by
      change q • f₁ i = q • f₂ i; rw [h1])
  let fQSmul : ℚ → K → K := fun q => Quotient.lift (fun f => mkK (fun i => q • f i))
    fun f₁ f₂ hf => Quotient.sound (Filter.mem_of_superset hf fun i h1 => by
      change q • f₁ i = q • f₂ i; rw [h1])
  let instField : Field K :=
    { instRing with
      inv := fInv
      div := fun a b => fMul a (fInv b)
      div_eq_mul_inv := fun _ _ => rfl
      exists_pair_ne := ⟨fZero, fOne, fun h => by
        have hv : ∀ᶠ _ : ℕ in (u : Filter ℕ), (0 : F) = 1 := (heq_iff _ _).mp h
        simp only [Filter.eventually_const] at hv
        exact zero_ne_one hv⟩
      mul_inv_cancel := fun a ha => Quotient.inductionOn a (fun f hf => by
        have hnz : ∀ᶠ i in (u : Filter ℕ), f i ≠ 0 := by
          have hne : ¬ (∀ᶠ i in (u : Filter ℕ), f i = 0) := fun h0 => hf ((heq_iff f _).mpr h0)
          exact u.eventually_not.mpr hne
        exact Quotient.sound (Filter.mem_of_superset hnz fun i hi => mul_inv_cancel₀ hi)) ha
      inv_zero := Quotient.sound (Filter.Eventually.of_forall fun _ => inv_zero)
      nnratCast := fun q => mkK (fun _ => (q : F))
      nnratCast_def := fun q =>
        Quotient.sound (Filter.Eventually.of_forall fun _ => by
          change (q : F) = (q.num : F) * (q.den : F)⁻¹
          rw [← div_eq_mul_inv]; exact NNRat.cast_def q)
      nnqsmul := fNNQSmul
      nnqsmul_def := fun q a => Quotient.inductionOn a fun f =>
        Quotient.sound (Filter.Eventually.of_forall fun i => NNRat.smul_def q (f i))
      ratCast := fun q => mkK (fun _ => (q : F))
      ratCast_def := fun q =>
        Quotient.sound (Filter.Eventually.of_forall fun _ => by
          change (q : F) = (q.num : F) * (q.den : F)⁻¹
          rw [← div_eq_mul_inv]; exact Rat.cast_def q)
      qsmul := fQSmul
      qsmul_def := fun q a => Quotient.inductionOn a fun f =>
        Quotient.sound (Filter.Eventually.of_forall fun i => Rat.smul_def q (f i)) }
  let : Field K := instField
  -- Match compatibleRingOfRing K with Ultraproduct.structure.
  let compatF : Language.ring.Structure F := (FirstOrder.Ring.compatibleRingOfRing F).toStructure
  let ultraS : Language.ring.Structure K :=
    @FirstOrder.Language.Ultraproduct.structure ℕ (fun _ => F) u Language.ring (fun _ => compatF)
  let compatK : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
  have hfun : ∀ {n : ℕ} (fn : Language.ring.Functions n) (x : Fin n → K),
      @FirstOrder.Language.Structure.funMap _ K compatK n fn x =
        @FirstOrder.Language.Structure.funMap _ K ultraS n fn x := by
    intro n fn x
    have hxrep : (fun i : Fin n => mkK (Quotient.out (x i))) = x :=
      funext fun i => Quotient.out_eq (x i)
    have hcast :
        @FirstOrder.Language.Structure.funMap _ K ultraS n fn (fun i => mkK (Quotient.out (x i))) =
          mkK (fun a => @FirstOrder.Language.Structure.funMap _ F compatF n fn (fun i => Quotient.out (x i) a)) :=
      @FirstOrder.Language.Ultraproduct.funMap_cast ℕ (fun _ => F) u Language.ring
        (fun _ => compatF) n fn (fun i => Quotient.out (x i))
    rw [hxrep] at hcast
    rw [hcast]
    cases fn with
    | add =>
      change x 0 + x 1 = mkK (fun a => Quotient.out (x 0) a + Quotient.out (x 1) a)
      conv_lhs => rw [← Quotient.out_eq (x 0), ← Quotient.out_eq (x 1)]
      rfl
    | mul =>
      change x 0 * x 1 = mkK (fun a => Quotient.out (x 0) a * Quotient.out (x 1) a)
      conv_lhs => rw [← Quotient.out_eq (x 0), ← Quotient.out_eq (x 1)]
      rfl
    | neg =>
      change -(x 0) = mkK (fun a => -(Quotient.out (x 0) a))
      conv_lhs => rw [← Quotient.out_eq (x 0)]
      rfl
    | zero => rfl
    | one => rfl
  have hstruct_eq : compatK = ultraS := by
    rcases hck : compatK with ⟨fm1, rm1⟩
    rcases hus : ultraS with ⟨fm2, rm2⟩
    have hfm : @fm1 = @fm2 := by
      funext n fn x
      have h := hfun fn x
      rw [hck, hus] at h
      exact h
    have hrm : @rm1 = @rm2 := by funext n r x; exact Empty.elim r
    subst hfm; subst hrm; rfl
  -- Prove Łoś transfer directly using hstruct_eq.
  have hlos : ∀ {β : Type} (φ : Language.ring.Formula β) (x : β → ℕ → F),
      @Formula.Realize Language.ring K compatK β φ (fun i => mkK (x i)) ↔
        ∀ᶠ i in (u : Filter ℕ), @Formula.Realize Language.ring F compatF β φ (fun i' => x i' i) := by
    intro β φ x
    rw [hstruct_eq]
    exact @FirstOrder.Language.Ultraproduct.realize_formula_cast ℕ (fun _ => F) u Language.ring
      (fun _ => compatF) _ β φ x
  -- 1. ringChar K = p.
  have hcharK : ringChar K = p := by
    have hconst : ∀ n : ℕ, (n : K) = mkK (fun _ => (n : F)) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Nat.cast_succ, ih]
        exact Quotient.sound (Filter.Eventually.of_forall fun _ => (Nat.cast_succ n).symm)
    have hchar_dvd : ∀ n : ℕ, (n : K) = 0 ↔ p ∣ n := fun n => by
      rw [hconst n, show (0 : K) = mkK (fun _ => (0 : F)) from rfl, heq_iff]
      simp only [Filter.eventually_const]
      exact @CharP.cast_eq_zero_iff F _ p hcpF n
    exact ringChar.eq_iff.mpr ⟨hchar_dvd⟩
  -- 2. Infinite K (diagonal embedding F ↪ K is injective).
  have hinfK : Infinite K := by
    refine Infinite.of_injective (fun a : F => mkK (fun _ => a)) fun a b hab => ?_
    have hv : ∀ᶠ _ : ℕ in (u : Filter ℕ), a = b := (heq_iff _ _).mp hab
    simpa only [Filter.eventually_const] using hv
  -- 3. IsStableField K.
  have hstabK : IsStableField K := by
    intro n m φ
    obtain ⟨N, hN⟩ := hstab n m φ
    refine ⟨N, ?_⟩
    rintro ⟨a, b, hab⟩
    let ar : Fin N → Fin n → ℕ → F := fun i j => Quotient.out (a i j)
    let br : Fin N → Fin m → ℕ → F := fun i j => Quotient.out (b i j)
    have har : ∀ i j, mkK (ar i j) = a i j := fun i j => Quotient.out_eq _
    have hbr : ∀ i j, mkK (br i j) = b i j := fun i j => Quotient.out_eq _
    have hev : ∀ i j : Fin N, ∀ᶠ t in (u : Filter ℕ),
        (@Formula.Realize Language.ring F compatF _ φ (Sum.elim (fun k => ar i k t) (fun k => br j k t)) ↔
          i < j) := by
      intro i j
      have h1 := hab i j
      have hsel : Sum.elim (a i) (b j) = fun s => mkK (Sum.elim (ar i) (br j) s) := by
        ext s; cases s with
        | inl k => exact (har i k).symm
        | inr k => exact (hbr j k).symm
      rw [hsel, hlos φ (Sum.elim (ar i) (br j))] at h1
      have h1' : (∀ᶠ t in (u : Filter ℕ),
          @Formula.Realize Language.ring F compatF _ φ (Sum.elim (fun k => ar i k t) (fun k => br j k t))) ↔
          i < j := by
        have harg : ∀ t : ℕ, (fun i' => Sum.elim (ar i) (br j) i' t) =
            Sum.elim (fun k => ar i k t) (fun k => br j k t) := fun t => by
          ext s; cases s <;> rfl
        simpa only [harg] using h1
      by_cases hij : i < j
      · exact Filter.mem_of_superset (h1'.mpr hij) fun t ht => ⟨fun _ => hij, fun _ => ht⟩
      · have hnot : ¬ ∀ᶠ t in (u : Filter ℕ),
            @Formula.Realize Language.ring F compatF _ φ (Sum.elim (fun k => ar i k t) (fun k => br j k t)) :=
          fun hf => hij (h1'.mp hf)
        exact Filter.mem_of_superset (u.eventually_not.mpr hnot) fun t ht =>
          ⟨fun hf => absurd hf ht, fun hlt => absurd hlt hij⟩
    have hall : ∀ᶠ t in (u : Filter ℕ), ∀ i j : Fin N,
        (@Formula.Realize Language.ring F compatF _ φ (Sum.elim (fun k => ar i k t) (fun k => br j k t)) ↔
          i < j) := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; exact hev i
    obtain ⟨t, ht⟩ := hall.exists
    exact hN ⟨fun i k => ar i k t, fun j k => br j k t, ht⟩
  -- 4. ℵ₁-saturation of K.
  have hsatK : ∀ (m : ℕ → ℕ) (φ : ∀ n : ℕ, Language.ring.Formula (Fin 1 ⊕ Fin (m n)))
      (b : ∀ n : ℕ, Fin (m n) → K),
      (∀ t : ℕ, ∃ x : K, ∀ n ≤ t,
        @Formula.Realize Language.ring K compatK _ (φ n) (Sum.elim (fun _ => x) (b n))) →
      ∃ x : K, ∀ n : ℕ,
        @Formula.Realize Language.ring K compatK _ (φ n) (Sum.elim (fun _ => x) (b n)) := by
    intro m φ b hfs
    let br : ∀ n : ℕ, Fin (m n) → ℕ → F := fun n j => Quotient.out (b n j)
    have hbr : ∀ n j, mkK (br n j) = b n j := fun n j => Quotient.out_eq _
    let P : ℕ → ℕ → F → Prop := fun n i y =>
      @Formula.Realize Language.ring F compatF _ (φ n) (Sum.elim (fun _ => y) (fun j => br n j i))
    have hS : ∀ k : ℕ, {i : ℕ | k ≤ i ∧ ∃ y : F, ∀ n ≤ k, P n i y} ∈ (u : Filter ℕ) := by
      intro k
      have hcof : {i : ℕ | k ≤ i} ∈ (u : Filter ℕ) :=
        hu_le (by
          rw [Filter.mem_cofinite]
          exact (Set.finite_lt_nat k).subset fun i hi => by
            change ¬ k ≤ i at hi; exact Nat.lt_of_not_ge hi)
      obtain ⟨xk, hxk⟩ := hfs k
      let xkr : ℕ → F := Quotient.out xk
      have hxkr : mkK xkr = xk := Quotient.out_eq _
      have hevk : ∀ n : ℕ, n ≤ k → ∀ᶠ i in (u : Filter ℕ), P n i (xkr i) := by
        intro n hn
        have h1 := hxk n hn
        have hsel : Sum.elim (fun _ : Fin 1 => xk) (b n) =
            fun s => mkK (Sum.elim (fun _ : Fin 1 => xkr) (br n) s) := by
          ext s; cases s with
          | inl _ => exact hxkr.symm
          | inr j => exact (hbr n j).symm
        rw [hsel, hlos (φ n)] at h1
        exact Filter.mem_of_superset h1 fun i hi => by
          have harg : (fun i' => Sum.elim (fun _ : Fin 1 => xkr) (br n) i' i) =
              Sum.elim (fun _ : Fin 1 => xkr i) (fun j => br n j i) := by
            ext s; cases s <;> rfl
          change P n i (xkr i)
          change @Formula.Realize Language.ring F compatF _ (φ n)
            (fun i' => Sum.elim (fun _ : Fin 1 => xkr) (br n) i' i) at hi
          rw [harg] at hi
          exact hi
      have hall_ev : ∀ r : ℕ, r ≤ k → ∀ᶠ i in (u : Filter ℕ), ∀ n ≤ r, P n i (xkr i) := fun r => by
        induction r with
        | zero =>
          intro hr
          exact Filter.mem_of_superset (hevk 0 hr) fun i hi n hn => by
            rw [Nat.le_zero.mp hn]; exact hi
        | succ r ih =>
          intro hr
          exact Filter.mem_of_superset
            (Filter.inter_mem (ih (Nat.le_of_succ_le hr)) (hevk (r + 1) hr))
            fun i ⟨hprev, hlast⟩ n hn => by
              rcases Nat.of_le_succ hn with hn' | rfl
              · exact hprev n hn'
              · exact hlast
      have hfin : {i : ℕ | ∀ n ≤ k, P n i (xkr i)} ∈ (u : Filter ℕ) := hall_ev k le_rfl
      exact Filter.mem_of_superset (Filter.inter_mem hcof hfin) fun i ⟨hki, hpi⟩ => ⟨hki, xkr i, hpi⟩
    let pick : ℕ → F := fun i =>
      let good := (Finset.range (i + 1)).filter (fun k => ∃ y : F, ∀ n ≤ k, P n i y)
      if hne : good.Nonempty then
        Classical.choose (Finset.mem_filter.mp (Finset.max'_mem good hne)).2
      else 0
    refine ⟨mkK pick, fun n => ?_⟩
    have hsel : Sum.elim (fun _ : Fin 1 => mkK pick) (b n) =
        fun s => mkK (Sum.elim (fun _ : Fin 1 => pick) (br n) s) := by
      ext s; cases s with
      | inl _ => rfl
      | inr j => exact (hbr n j).symm
    rw [hsel, hlos (φ n)]
    refine Filter.mem_of_superset (hS n) fun i ⟨hni, y, hy⟩ => ?_
    let good := (Finset.range (i + 1)).filter (fun k => ∃ y : F, ∀ n' ≤ k, P n' i y)
    have hn_mem : n ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), y, hy⟩
    have hne : good.Nonempty := ⟨n, hn_mem⟩
    have hle_max : n ≤ good.max' hne := Finset.le_max' good n hn_mem
    have hspec := Classical.choose_spec (Finset.mem_filter.mp (Finset.max'_mem good hne)).2 n hle_max
    have hpick_eq : pick i = Classical.choose (Finset.mem_filter.mp (Finset.max'_mem good hne)).2 := by
      dsimp only [pick]; rw [dif_pos hne]
    change @Formula.Realize Language.ring F compatF _ (φ n)
      (fun i' => Sum.elim (fun _ : Fin 1 => pick) (br n) i' i)
    rw [show (fun i' => Sum.elim (fun _ : Fin 1 => pick) (br n) i' i) =
      Sum.elim (fun _ : Fin 1 => pick i) (fun j => br n j i) by ext s; cases s <;> rfl, hpick_eq]
    exact hspec
  -- 5. Infinite Artin-Schreier classes in K (constant embedding F ↪ K).
  have hinf_asK : ∀ N : ℕ, ∃ a : Fin N → K, ∀ i j : Fin N, i ≠ j → ∀ x : K, x ^ p - x ≠ a i - a j := by
    intro N
    obtain ⟨a, ha⟩ := hinf_as N
    refine ⟨fun i => mkK (fun _ => a i), fun i j hij x hx => ?_⟩
    refine Quotient.inductionOn x (fun f hf => ?_) hx
    have hp_eq : ∀ r : ℕ, (mkK f) ^ r = mkK (fun t => (f t) ^ r) := fun r => by
      induction r with
      | zero => exact Quotient.sound (Filter.Eventually.of_forall fun t => (pow_zero (f t)).symm)
      | succ r ih =>
        rw [pow_succ, ih]
        exact Quotient.sound (Filter.Eventually.of_forall fun t => (pow_succ (f t) r).symm)
    have hf' : (mkK f) ^ p - mkK f = mkK (fun _ => a i) - mkK (fun _ => a j) := hf
    have hsub : ∀ g h : ℕ → F, mkK g - mkK h = mkK (fun t => g t - h t) := fun g h => by
      rw [sub_eq_add_neg]
      exact Quotient.sound (Filter.Eventually.of_forall fun t => (sub_eq_add_neg (g t) (h t)).symm)
    rw [hp_eq p, hsub, hsub] at hf'
    have hev : ∀ᶠ t in (u : Filter ℕ), (f t) ^ p - f t = a i - a j := (heq_iff _ _).mp hf'
    obtain ⟨t, ht⟩ := hev.exists
    exact ha i j hij (f t) ht
  exact ⟨K, instField, hcharK, hinfK, hstabK, hsatK, hinf_asK⟩

-- Part 4: Artin-Schreier subgroup, perfect core decomposition, and zero intersection

private def asSubgroup (K : Type) [Field K] (p : ℕ) (hp : Nat.Prime p) (hchar : ringChar K = p) :
    AddSubgroup K :=
  let : CharP K p := by have := ringChar.charP K; rwa [hchar] at this
  let : Fact p.Prime := ⟨hp⟩
  { carrier := {x : K | ∃ y : K, y ^ p - y = x}
    add_mem' := by
      rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
      exact ⟨y₁ + y₂, by rw [add_pow_char]; ring⟩
    zero_mem' := ⟨0, by simp [zero_pow hp.ne_zero]⟩
    neg_mem' := by
      rintro _ ⟨y, rfl⟩
      refine ⟨-y, ?_⟩
      by_cases hp2 : p = 2
      · subst hp2
        have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
        calc (-y) ^ 2 - (-y) = y ^ 2 + y := by ring
          _ = -(y ^ 2 - y) + (2 : K) * y ^ 2 := by ring
          _ = -(y ^ 2 - y) := by rw [h2, zero_mul, add_zero]
      · exact (hp.odd_of_ne_two hp2).neg_pow y ▸ by ring }

private lemma as_pow_char_pow {K : Type} [Field K] {p : ℕ} (hp : Nat.Prime p) (hchar : ringChar K = p)
    (z : K) (m : ℕ) :
    (z ^ p - z) ^ (p ^ m) = (z ^ (p ^ m)) ^ p - z ^ (p ^ m) := by
  let : CharP K p := by have := ringChar.charP K; rwa [hchar] at this
  let : Fact p.Prime := ⟨hp⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih, sub_pow_char, ← pow_mul z (p ^ m) p]

private lemma pCore_subfield {K : Type} [Field K] {p : ℕ} (hp : Nat.Prime p) (hchar : ringChar K = p) :
    let pCore : K → Prop := fun x => ∀ d : ℕ, ∃ y : K, y ^ (p ^ d) = x
    ∃ k : Subfield K, (∀ x : K, x ∈ k ↔ pCore x) ∧
      (∀ x ∈ k, ∀ m : ℕ, ∃ y ∈ k, y ^ (p ^ m) = x) := by
  let : CharP K p := by have := ringChar.charP K; rwa [hchar] at this
  let : Fact p.Prime := ⟨hp⟩
  intro pCore
  let k : Subfield K :=
    { carrier := {x : K | pCore x}
      zero_mem' := fun d => ⟨0, zero_pow (pow_ne_zero d hp.ne_zero)⟩
      one_mem' := fun d => ⟨1, one_pow _⟩
      add_mem' := fun ha hb d => by
        obtain ⟨x, rfl⟩ := ha d
        obtain ⟨y, rfl⟩ := hb d
        exact ⟨x + y, add_pow_char_pow x y p d⟩
      neg_mem' := fun ha d => by
        obtain ⟨x, rfl⟩ := ha d
        refine ⟨-x, ?_⟩
        by_cases hp2 : p = 2
        · subst hp2
          have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
          have hneg : ∀ u : K, -u = u := fun u => by
            calc -u = -u + 0 := (add_zero _).symm
              _ = -u + (2 : K) * u := by rw [h2, zero_mul]
              _ = u := by ring
          rw [hneg, hneg]
        · exact ((hp.odd_of_ne_two hp2).pow.neg_pow x)
      mul_mem' := fun ha hb d => by
        obtain ⟨x, rfl⟩ := ha d
        obtain ⟨y, rfl⟩ := hb d
        exact ⟨x * y, mul_pow x y _⟩
      inv_mem' := fun {a} ha d => by
        obtain ⟨x, rfl⟩ := ha d
        exact ⟨x⁻¹, inv_pow x _⟩ }
  have hsurj_p : ∀ x ∈ k, ∃ y ∈ k, y ^ p = x := by
    intro x hx
    obtain ⟨y, hy⟩ := hx 1
    rw [pow_one] at hy
    refine ⟨y, fun d => ?_, hy⟩
    obtain ⟨z, hz⟩ := hx (d + 1)
    refine ⟨z, ?_⟩
    have hpow : (z ^ (p ^ d)) ^ p = y ^ p := by
      rw [← pow_mul, ← pow_succ, hz, hy]
    have hsub0 : (z ^ (p ^ d) - y) ^ p = 0 := by
      rw [sub_pow_char, hpow, sub_self]
    exact sub_eq_zero.mp ((pow_eq_zero_iff hp.ne_zero).mp hsub0)
  have hsurj_pow : ∀ x ∈ k, ∀ m : ℕ, ∃ y ∈ k, y ^ (p ^ m) = x := by
    intro x hx m
    induction m with
    | zero => exact ⟨x, hx, by simp⟩
    | succ m ih =>
      obtain ⟨w, hw, hwx⟩ := ih
      obtain ⟨y, hy, hyw⟩ := hsurj_p w hw
      refine ⟨y, hy, ?_⟩
      rw [pow_succ', pow_mul, hyw, hwx]
  exact ⟨k, fun _ => Iff.rfl, hsurj_pow⟩

private lemma perfect_core_decomp {K : Type} [Field K] {p : ℕ} (hp : Nat.Prime p)
    (hchar : ringChar K = p)
    (hsat : let := FirstOrder.Ring.compatibleRingOfRing K
      ∀ (m : ℕ → ℕ) (φ : ∀ n : ℕ, Language.ring.Formula (Fin 1 ⊕ Fin (m n)))
        (b : ∀ n : ℕ, Fin (m n) → K),
        (∀ t : ℕ, ∃ x : K, ∀ n ≤ t, (φ n).Realize (Sum.elim (fun _ => x) (b n))) →
        ∃ x : K, ∀ n : ℕ, (φ n).Realize (Sum.elim (fun _ => x) (b n)))
    (hinf_as : ∀ N : ℕ, ∃ a : Fin N → K, ∀ i j : Fin N, i ≠ j → ∀ x : K, x ^ p - x ≠ a i - a j) :
    let pCore : K → Prop := fun x => ∀ d : ℕ, ∃ y : K, y ^ (p ^ d) = x
    (∀ x : K, ∃ u : K, pCore u ∧ ∃ z : K, z ^ p - z = x - u) ∧
    (∀ N : ℕ, ∃ c : Fin N → K, (∀ i, pCore (c i)) ∧
      ∀ i j : Fin N, i ≠ j → ∀ x : K, x ^ p - x ≠ c i - c j) := by
  let := FirstOrder.Ring.compatibleRingOfRing K
  have hcp : CharP K p := by have := ringChar.charP K; rwa [hchar] at this
  have hfact : Fact p.Prime := ⟨hp⟩
  let G := asSubgroup K p hp hchar
  have htele : ∀ (a : K) (d : ℕ), a - a ^ (p ^ d) ∈ G := by
    intro a d
    induction d with
    | zero => simp [G.zero_mem]
    | succ d ih =>
      have hstep : a ^ (p ^ d) - a ^ (p ^ (d + 1)) ∈ G := by
        have hpow : a ^ (p ^ (d + 1)) = (a ^ (p ^ d)) ^ p := by rw [pow_succ, pow_mul]
        rw [hpow, show a ^ (p ^ d) - (a ^ (p ^ d)) ^ p = -((a ^ (p ^ d)) ^ p - a ^ (p ^ d)) by ring]
        exact G.neg_mem ⟨a ^ (p ^ d), rfl⟩
      have hsum : a - a ^ (p ^ (d + 1)) = (a - a ^ (p ^ d)) + (a ^ (p ^ d) - a ^ (p ^ (d + 1))) := by ring
      rw [hsum]
      exact G.add_mem ih hstep
  have hdecomp : ∀ a : K, ∃ u : K, (∀ d : ℕ, ∃ y : K, y ^ (p ^ d) = u) ∧ ∃ z : K, z ^ p - z = a - u := by
    intro a
    let xT : Language.ring.Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inl 0))
    let aT : Language.ring.Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr 0))
    let zT : Language.ring.Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) := Term.var (Sum.inr 0)
    let φ0 : Language.ring.Formula (Fin 1 ⊕ Fin 1) :=
      BoundedFormula.ex ((powTerm zT p + -zT).bdEqual (aT + -xT))
    let φd : ℕ → Language.ring.Formula (Fin 1 ⊕ Fin 1) := fun d =>
      BoundedFormula.ex ((powTerm zT (p ^ d)).bdEqual xT)
    let φ : ℕ → Language.ring.Formula (Fin 1 ⊕ Fin 1) := fun n =>
      match n with
      | 0 => φ0
      | d + 1 => φd d
    have h0_iff : ∀ u : K, φ0.Realize (Sum.elim (fun _ => u) (fun _ => a)) ↔ ∃ z : K, z ^ p - z = a - u := by
      intro u; rw [Formula.Realize]; dsimp only [φ0]; rw [BoundedFormula.realize_ex]
      simp [realize_powTerm, xT, aT, zT, sub_eq_add_neg, Fin.snoc_zero]
    have hd_iff : ∀ (d : ℕ) (u : K),
        (φd d).Realize (Sum.elim (fun _ => u) (fun _ => a)) ↔ ∃ y : K, y ^ (p ^ d) = u := by
      intro d u; rw [Formula.Realize]; dsimp only [φd]; rw [BoundedFormula.realize_ex]
      simp [realize_powTerm, xT, zT, Fin.snoc_zero]
    have hfs : ∀ t : ℕ, ∃ u : K, ∀ n ≤ t, (φ n).Realize (Sum.elim (fun _ => u) (fun _ => a)) := by
      intro t
      refine ⟨a ^ (p ^ t), fun n hn => ?_⟩
      cases n with
      | zero => exact (h0_iff _).mpr (htele a t)
      | succ d =>
        refine (hd_iff d _).mpr ⟨a ^ (p ^ (t - d)), ?_⟩
        rw [← pow_mul, ← pow_add, show t - d + d = t by omega]
    obtain ⟨u, hu⟩ := hsat (fun _ => 1) φ (fun _ _ => a) hfs
    exact ⟨u, fun d => (hd_iff d u).mp (hu (d + 1)), (h0_iff u).mp (hu 0)⟩
  refine ⟨hdecomp, fun N => ?_⟩
  obtain ⟨a, ha⟩ := hinf_as N
  choose u hu hz using fun i => hdecomp (a i)
  refine ⟨u, hu, fun i j hij x hx => ?_⟩
  have h1 : a i - u i ∈ G := hz i
  have h2 : a j - u j ∈ G := hz j
  have h3 : u i - u j ∈ G := ⟨x, hx⟩
  have h4 : a i - a j ∈ G := by
    have : a i - a j = (u i - u j) + (a i - u i) - (a j - u j) := by ring
    rw [this]; exact G.sub_mem (G.add_mem h3 h1) h2
  obtain ⟨y, hy⟩ := h4
  exact ha i j hij y hy

-- Helper formula for `t ∈ a • ℘(K)` inside a BoundedFormula.
private def memScaleF {β : Type*} {l : ℕ} (p : ℕ)
    (t aT : Language.ring.Term (β ⊕ Fin l)) : Language.ring.BoundedFormula β l :=
  BoundedFormula.ex
    ((aT.relabel (Sum.map id Fin.castSucc) *
      (powTerm (Term.var (Sum.inr (Fin.last l))) p +
        -(Term.var (Sum.inr (Fin.last l))))).bdEqual
      (t.relabel (Sum.map id Fin.castSucc)))

private lemma realize_memScaleF {K β : Type*} [Field K]
    [FirstOrder.Ring.CompatibleRing K] {l : ℕ} (p : ℕ)
    (t aT : Language.ring.Term (β ⊕ Fin l)) (v : β → K) (xs : Fin l → K) :
    (memScaleF p t aT).Realize v xs ↔
      ∃ z : K, aT.realize (Sum.elim v xs) * (z ^ p - z) = t.realize (Sum.elim v xs) := by
  dsimp only [memScaleF]
  rw [BoundedFormula.realize_ex]
  refine exists_congr fun z => ?_
  simp only [BoundedFormula.realize_bdEqual, realize_term_mul, realize_term_add, realize_term_neg,
    realize_powTerm, Term.realize_var, Term.realize_relabel, Sum.elim_inr, Fin.snoc_last]
  have hmap : Sum.elim v (Fin.snoc xs z) ∘ Sum.map id Fin.castSucc = Sum.elim v xs := by
    ext s; cases s with
    | inl _ => rfl
    | inr j => simp [Fin.snoc_castSucc]
  rw [hmap, sub_eq_add_neg]

-- Part 5: Finite zero intersection over the perfect core (via Baldwin-Saxl DCC + Frobenius)

private theorem perfect_core_zero_intersection {K : Type} [Field K] [Infinite K] {p : ℕ} (hp : Nat.Prime p)
    (hchar : ringChar K = p) (hstab : IsStableField K)
    (hsat : let := FirstOrder.Ring.compatibleRingOfRing K
      ∀ (m : ℕ → ℕ) (φ : ∀ n : ℕ, Language.ring.Formula (Fin 1 ⊕ Fin (m n)))
        (b : ∀ n : ℕ, Fin (m n) → K),
        (∀ t : ℕ, ∃ x : K, ∀ n ≤ t, (φ n).Realize (Sum.elim (fun _ => x) (b n))) →
        ∃ x : K, ∀ n : ℕ, (φ n).Realize (Sum.elim (fun _ => x) (b n)))
    (_hinf_as : ∀ N : ℕ, ∃ a : Fin N → K, ∀ i j : Fin N, i ≠ j → ∀ x : K, x ^ p - x ≠ a i - a j)
    (_hdecomp : ∀ x : K, ∃ u : K, (∀ d : ℕ, ∃ y : K, y ^ (p ^ d) = u) ∧ ∃ z : K, z ^ p - z = x - u)
    (hinf_k : ∀ N : ℕ, ∃ c : Fin N → K, (∀ i, ∀ d : ℕ, ∃ y : K, y ^ (p ^ d) = c i) ∧
      ∀ i j : Fin N, i ≠ j → ∀ x : K, x ^ p - x ≠ c i - c j) :
    let pCore : K → Prop := fun x => ∀ d : ℕ, ∃ y : K, y ^ (p ^ d) = x
    ∃ (n : ℕ) (a : Fin (n + 1) → K), 1 ≤ n ∧ a 0 = 1 ∧
      (∀ i, pCore (a i) ∧ a i ≠ 0) ∧
      (∀ i j : Fin (n + 1), i ≠ j → ∀ c : ℕ, 1 ≤ c → c < p → a i ≠ (c : K) * a j) ∧
      (∀ y : K, (∀ i : Fin (n + 1), ∃ x : K, a i * (x ^ p - x) = y) → y = 0) := by
  classical
  let := FirstOrder.Ring.compatibleRingOfRing K
  have hcp : CharP K p := by have := ringChar.charP K; rwa [hchar] at this
  have hfact : Fact p.Prime := ⟨hp⟩
  intro pCore
  obtain ⟨k, hk_iff, hk_surj⟩ := pCore_subfield hp hchar
  let G := asSubgroup K p hp hchar
  -- Build family H(c) = c • G.
  let H : (Fin 1 → K) → AddSubgroup K := fun c =>
    { carrier := {x : K | ∃ y ∈ G, c 0 * y = x}
      add_mem' := by
        rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ + y₂, G.add_mem hy₁ hy₂, by ring⟩
      zero_mem' := ⟨0, G.zero_mem, by ring⟩
      neg_mem' := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨-y, G.neg_mem hy, by ring⟩ }
  let φ : Language.ring.Formula (Fin 1 ⊕ Fin 1) :=
    memScaleF p (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inr 0)))
  have hφ : ∀ (x : K) (c : Fin 1 → K), φ.Realize (Sum.elim (fun _ => x) c) ↔ x ∈ H c := by
    intro x c
    rw [Formula.Realize]
    dsimp only [φ]
    rw [realize_memScaleF]
    simp only [Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨z, hz⟩; exact ⟨z ^ p - z, ⟨z, rfl⟩, hz⟩
    · rintro ⟨_, ⟨z, rfl⟩, hz⟩; exact ⟨z, hz⟩
  let S : Set (Fin 1 → K) := {c | c 0 ∈ k ∧ c 0 ≠ 0}
  have hS_ne : S.Nonempty := ⟨fun _ => 1, k.one_mem, one_ne_zero⟩
  obtain ⟨s, hs_ne, hs_sub, hs_le⟩ := stable_addSubgroup_iInf_finite hstab φ H hφ S hS_ne
  let I : AddSubgroup K := ⨅ c ∈ s, H c
  have hI_iff : ∀ y : K, y ∈ I ↔ ∀ c : K, c ∈ k → c ≠ 0 → ∃ z : K, c * (z ^ p - z) = y := by
    intro y; constructor
    · intro hy c hck hc0
      have hm := hs_le (fun _ => c) ⟨hck, hc0⟩ hy
      obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hm
      exact ⟨z, hz⟩
    · intro hall
      change y ∈ ⨅ c ∈ s, H c
      rw [AddSubgroup.mem_iInf]; intro c; rw [AddSubgroup.mem_iInf]; intro hc
      obtain ⟨z, hz⟩ := hall (c 0) (hs_sub c hc).1 (hs_sub c hc).2
      exact ⟨z ^ p - z, ⟨z, rfl⟩, hz⟩
  -- Pick α ∈ k \ G.
  have hex_α : ∃ α ∈ k, α ∉ G := by
    obtain ⟨c, hc, hdist⟩ := hinf_k 2
    by_contra hall; push Not at hall
    have hdiff : c 0 - c 1 ∈ G := G.sub_mem (hall (c 0) ((hk_iff _).mpr (hc 0))) (hall (c 1) ((hk_iff _).mpr (hc 1)))
    obtain ⟨x, hx⟩ := hdiff
    exact hdist 0 1 (by decide) x hx
  obtain ⟨α, hαk, hαG⟩ := hex_α
  -- Stabilizer subring R = {r : K | ∀ y ∈ I, r * y ∈ I}.
  let R : Subring K :=
    { carrier := {r : K | ∀ y ∈ I, r * y ∈ I}
      zero_mem' := fun y _ => by simp [I.zero_mem]
      one_mem' := fun y hy => by simpa using hy
      add_mem' := fun h1 h2 y hy => by rw [add_mul]; exact I.add_mem (h1 y hy) (h2 y hy)
      neg_mem' := fun h y hy => by rw [neg_mul]; exact I.neg_mem (h y hy)
      mul_mem' := fun h1 h2 y hy => by rw [mul_assoc]; exact h1 _ (h2 y hy) }
  have hk_le_R : ∀ r ∈ k, r ∈ R := by
    intro r hr y hy
    by_cases hr0 : r = 0
    · simp [hr0, I.zero_mem]
    · rw [hI_iff] at hy ⊢
      intro c hck hc0
      obtain ⟨z, hz⟩ := hy (r⁻¹ * c) (k.mul_mem (k.inv_mem hr) hck) (mul_ne_zero (inv_ne_zero hr0) hc0)
      refine ⟨z, ?_⟩
      calc c * (z ^ p - z) = r * (r⁻¹ * c * (z ^ p - z)) := by field_simp
        _ = r * y := by rw [hz]
  -- R is definable using the finite parameter tuple from s.
  let e := s.equivFin
  let ns := s.card
  let params : Fin ns → K := fun j => (e.symm j).1 0
  let xT : Language.ring.Term ((Fin 1 ⊕ Fin ns) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inl 0))
  let yT : Language.ring.Term ((Fin 1 ⊕ Fin ns) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let aT : Fin ns → Language.ring.Term ((Fin 1 ⊕ Fin ns) ⊕ Fin 1) := fun j => Term.var (Sum.inl (Sum.inr j))
  let memI (t : Language.ring.Term ((Fin 1 ⊕ Fin ns) ⊕ Fin 1)) :
      Language.ring.BoundedFormula (Fin 1 ⊕ Fin ns) 1 :=
    bigAndF (fun j : Fin ns => memScaleF p t (aT j))
  let ρ : Language.ring.Formula (Fin 1 ⊕ Fin ns) :=
    BoundedFormula.all ((memI yT).imp (memI (xT * yT)))
  have hmemI_iff : ∀ (r y : K) (t : Language.ring.Term ((Fin 1 ⊕ Fin ns) ⊕ Fin 1)),
      (memI t).Realize (Sum.elim (fun _ => r) params) (Fin.snoc default y) ↔
        t.realize (Sum.elim (Sum.elim (fun _ => r) params) (Fin.snoc default y)) ∈ I := by
    intro r y t
    dsimp only [memI]
    rw [realize_bigAndF]
    simp only [realize_memScaleF, aT, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    change (∀ j : Fin ns, ∃ z : K, params j * (z ^ p - z) = _) ↔ _ ∈ ⨅ c ∈ s, H c
    rw [AddSubgroup.mem_iInf]
    constructor
    · intro h c
      rw [AddSubgroup.mem_iInf]; intro hc
      obtain ⟨z, hz⟩ := h (e ⟨c, hc⟩)
      have hp_eq : params (e ⟨c, hc⟩) = c 0 := congrArg (fun q : s => q.1 0) (e.symm_apply_apply ⟨c, hc⟩)
      rw [hp_eq] at hz
      exact ⟨z ^ p - z, ⟨z, rfl⟩, hz⟩
    · intro h j
      have hm := h (e.symm j).1
      rw [AddSubgroup.mem_iInf] at hm
      obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hm (e.symm j).2
      exact ⟨z, hz⟩
  have hρ : ∀ r : K, ρ.Realize (Sum.elim (fun _ => r) params) ↔ r ∈ R := by
    intro r
    rw [Formula.Realize]
    dsimp only [ρ]
    rw [BoundedFormula.realize_all]
    refine forall_congr' fun y => ?_
    rw [BoundedFormula.realize_imp]
    have h1 := hmemI_iff r y yT
    have h2 := hmemI_iff r y (xT * yT)
    simp only [xT, yT, realize_term_mul, Term.realize_var, Sum.elim_inl, Sum.elim_inr] at h1 h2
    exact ⟨fun hi hy => h2.mp (hi (h1.mpr hy)), fun hi hy => h2.mpr (hi (h1.mp hy))⟩
  -- By Part 2, R is a subfield.
  have hR_inv : ∀ r ∈ R, r ≠ 0 → r⁻¹ ∈ R := stable_subring_is_subfield hstab R ρ params hρ
  -- By ℵ₁-saturation, K^{p^m} ⊆ R for some m : ℕ.
  have hex_m : ∃ m : ℕ, ∀ y : K, y ^ (p ^ m) ∈ R := by
    by_contra hall; push Not at hall
    let ψ : ℕ → Language.ring.Formula (Fin 1 ⊕ Fin ns) := fun n =>
      match n with
      | 0 => ρ.not
      | d + 1 => BoundedFormula.ex ((powTerm (Term.var (Sum.inr 0)) (p ^ d)).bdEqual
          (Term.var (Sum.inl (Sum.inl 0))))
    have hfs : ∀ t : ℕ, ∃ x : K, ∀ n ≤ t, (ψ n).Realize (Sum.elim (fun _ => x) params) := by
      intro t
      obtain ⟨y, hy⟩ := hall t
      refine ⟨y ^ (p ^ t), fun n hn => ?_⟩
      cases n with
      | zero =>
        rw [Formula.Realize]; dsimp only [ψ]; rw [BoundedFormula.realize_not]
        exact fun h => hy ((hρ _).mp h)
      | succ d =>
        rw [Formula.Realize]; dsimp only [ψ]; rw [BoundedFormula.realize_ex]
        refine ⟨y ^ (p ^ (t - d)), ?_⟩
        simp only [BoundedFormula.realize_bdEqual, realize_powTerm, Term.realize_var,
          Sum.elim_inl, Sum.elim_inr, Fin.snoc_zero]
        rw [← pow_mul, ← pow_add, show t - d + d = t by omega]
    obtain ⟨x, hx⟩ := hsat (fun _ => ns) ψ (fun _ => params) hfs
    have hxk : x ∈ k := (hk_iff x).mpr fun d => by
      have hd := hx (d + 1)
      rw [Formula.Realize] at hd; dsimp only [ψ] at hd; rw [BoundedFormula.realize_ex] at hd
      simpa [realize_powTerm, Fin.snoc_zero] using hd
    have hxr : x ∈ R := hk_le_R x hxk
    have hnotr := hx 0
    rw [Formula.Realize] at hnotr; dsimp only [ψ] at hnotr; rw [BoundedFormula.realize_not] at hnotr
    exact hnotr ((hρ x).mpr hxr)
  obtain ⟨m, hm⟩ := hex_m
  -- Frobenius miracle: I = {0}.
  have hI_zero : ∀ y ∈ I, y = 0 := by
    intro u hu
    by_contra hu0
    have hup_ne : u ^ (p ^ m) ≠ 0 := pow_ne_zero _ hu0
    have hup_R : u ^ (p ^ m) ∈ R := hm u
    have hup_I : u ^ (p ^ m) ∈ I := by
      rw [hI_iff]
      intro c hck hc0
      obtain ⟨d, hdk, hdc⟩ := hk_surj c⁻¹ (k.inv_mem hck) m
      have hd0 : d ≠ 0 := fun h0 => inv_ne_zero hc0 (by rw [← hdc, h0, zero_pow (pow_ne_zero m hp.ne_zero)])
      obtain ⟨z, hz⟩ := (hI_iff u).mp hu d⁻¹ (k.inv_mem hdk) (inv_ne_zero hd0)
      have hdu : z ^ p - z = d * u := by
        have h1 := congrArg (d * ·) hz
        rwa [← mul_assoc, mul_inv_cancel₀ hd0, one_mul] at h1
      refine ⟨z ^ (p ^ m), ?_⟩
      calc c * ((z ^ (p ^ m)) ^ p - z ^ (p ^ m))
          = c * (z ^ p - z) ^ (p ^ m) := by rw [as_pow_char_pow hp hchar]
        _ = c * (d * u) ^ (p ^ m) := by rw [hdu]
        _ = c * (c⁻¹ * u ^ (p ^ m)) := by rw [mul_pow, hdc]
        _ = u ^ (p ^ m) := by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    have hscale : α * (u ^ (p ^ m))⁻¹ ∈ R := R.mul_mem (hk_le_R α hαk) (hR_inv _ hup_R hup_ne)
    have hαI : α ∈ I := by
      have := hscale _ hup_I
      rwa [mul_assoc, inv_mul_cancel₀ hup_ne, mul_one] at this
    have hαG' : ∃ z : K, 1 * (z ^ p - z) = α := (hI_iff α).mp hαI 1 k.one_mem one_ne_zero
    obtain ⟨z, hz⟩ := hαG'
    exact hαG ⟨z, by simpa using hz⟩
  -- Choose minimal finite family from kˣ with trivial intersection.
  let HasZero (l : ℕ) : Prop :=
    ∃ a : Fin (l + 1) → K, (∀ i, pCore (a i) ∧ a i ≠ 0) ∧
      ∀ y : K, (∀ i : Fin (l + 1), ∃ x : K, a i * (x ^ p - x) = y) → y = 0
  have hex_hz : ∃ l : ℕ, HasZero l := by
    have hns_pos : 0 < ns := Finset.card_pos.mpr hs_ne
    refine ⟨ns - 1, fun i => params ⟨i.1, by omega⟩, fun i => ?_, fun y hy => hI_zero y ?_⟩
    · have hm' := hs_sub (e.symm ⟨i.1, by omega⟩).1 (e.symm ⟨i.1, by omega⟩).2
      exact ⟨(hk_iff _).mp hm'.1, hm'.2⟩
    · rw [AddSubgroup.mem_iInf]; intro c; rw [AddSubgroup.mem_iInf]; intro hc
      let j := e ⟨c, hc⟩
      obtain ⟨x, hx⟩ := hy ⟨j.1, by have := j.2; omega⟩
      dsimp only at hx
      have hp_eq : params ⟨j.1, by have := j.2; omega⟩ = c 0 :=
        congrArg (fun q : s => q.1 0) (e.symm_apply_apply ⟨c, hc⟩)
      rw [hp_eq] at hx
      exact ⟨x ^ p - x, ⟨x, rfl⟩, hx⟩
  let n : ℕ := Nat.find hex_hz
  obtain ⟨a₀, ha₀_k, ha₀_z⟩ := Nat.find_spec hex_hz
  -- n ≥ 1 (cannot be 0 since K is infinite and x^p - x = 0 has at most p roots).
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hzero_all : ∀ x : K, x ^ p - x = 0 := fun x => by
      have h := ha₀_z (a₀ 0 * (x ^ p - x)) fun i => by
        have hi : i = 0 := Fin.ext (by have := i.2; omega)
        subst hi; exact ⟨x, rfl⟩
      exact (mul_eq_zero.mp h).resolve_left (ha₀_k 0).2
    let f : Polynomial K := Polynomial.X ^ p - Polynomial.X
    have hf_ne : f ≠ 0 := by
      intro hf0
      have := congrArg (fun q : Polynomial K => q.coeff p) hf0
      simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        ite_true, Polynomial.coeff_zero, if_neg hp.one_lt.ne, sub_zero] at this
      exact one_ne_zero this
    obtain ⟨S, hSc⟩ := Infinite.exists_subset_card_eq K (p + 1)
    have hsub : S ⊆ f.roots.toFinset := fun x _ =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_ne).mpr (by
        simp [f, Polynomial.IsRoot, hzero_all x]))
    have hle1 : S.card ≤ f.natDegree := Polynomial.card_le_degree_of_subset_roots (fun x hx =>
      Multiset.mem_toFinset.mp (hsub hx))
    have hdeg : f.natDegree ≤ p := (Polynomial.natDegree_sub_le _ _).trans (by
      simp [Polynomial.natDegree_X, hp.one_lt.le])
    omega
  -- Normalize a i := (a₀ 0)⁻¹ * a₀ i.
  let a : Fin (n + 1) → K := fun i => (a₀ 0)⁻¹ * a₀ i
  have ha0 : a 0 = 1 := inv_mul_cancel₀ (ha₀_k 0).2
  have ha_k : ∀ i : Fin (n + 1), pCore (a i) ∧ a i ≠ 0 := fun i =>
    ⟨(hk_iff _).mp (k.mul_mem (k.inv_mem ((hk_iff _).mpr (ha₀_k 0).1)) ((hk_iff _).mpr (ha₀_k i).1)),
     mul_ne_zero (inv_ne_zero (ha₀_k 0).2) (ha₀_k i).2⟩
  have ha_z : ∀ y : K, (∀ i : Fin (n + 1), ∃ x : K, a i * (x ^ p - x) = y) → y = 0 := by
    intro y hy
    have hmul : a₀ 0 * y = 0 := ha₀_z (a₀ 0 * y) fun i => by
      obtain ⟨x, hx⟩ := hy i
      refine ⟨x, ?_⟩
      calc a₀ i * (x ^ p - x) = a₀ 0 * ((a₀ 0)⁻¹ * a₀ i * (x ^ p - x)) := by
            have h0 := (ha₀_k 0).2; field_simp
        _ = a₀ 0 * y := by rw [hx]
    exact (mul_eq_zero.mp hmul).resolve_left (ha₀_k 0).2
  -- Minimality forces pairwise 𝔽_pˣ-non-proportionality.
  have ha_noprop : ∀ i j : Fin (n + 1), i ≠ j → ∀ c : ℕ, 1 ≤ c → c < p → a i ≠ (c : K) * a j := by
    intro i j hij c hc1 hcp_lt heq
    have hc_ne : (c : K) ≠ 0 := fun h0 => by
      have hdvd := (CharP.cast_eq_zero_iff K p c).mp h0
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have hc_pow : (c : K) ^ p = (c : K) := by
      have hferm : ((c : ZMod p) ^ p) = (c : ZMod p) := ZMod.pow_card _
      have hm := congrArg (ZMod.castHom (dvd_refl p) K) hferm
      simpa only [map_pow, map_natCast] using hm
    -- Delete index i to get a smaller zero-intersection family of length n = (n - 1) + 1.
    let drop : Fin n → Fin (n + 1) := i.succAbove
    have hsmaller : HasZero (n - 1) := by
      let b : Fin (n - 1 + 1) → K := fun t => a (drop ⟨t.1, by omega⟩)
      refine ⟨b, fun t => ha_k _, fun y hy => ha_z y fun t => ?_⟩
      by_cases hti : t = i
      · subst hti
        have hmem_j : ∃ s : Fin n, drop s = j := by
          obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hij.symm
          exact ⟨s, hs⟩
        obtain ⟨s, hs⟩ := hmem_j
        obtain ⟨x, hx⟩ := hy ⟨s.1, by omega⟩
        have hax : a j * (x ^ p - x) = y := by
          simpa [b, hs] using hx
        refine ⟨(c : K)⁻¹ * x, ?_⟩
        rw [heq, mul_pow, inv_pow, hc_pow]
        calc (c : K) * a j * ((c : K)⁻¹ * x ^ p - (c : K)⁻¹ * x)
            = ((c : K) * (c : K)⁻¹) * (a j * (x ^ p - x)) := by ring
          _ = y := by rw [mul_inv_cancel₀ hc_ne, one_mul, hax]
      · obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hti
        obtain ⟨x, hx⟩ := hy ⟨s.1, by omega⟩
        change a (i.succAbove s) * (x ^ p - x) = y at hx
        exact ⟨x, by rwa [hs] at hx⟩
    have hle := Nat.find_min' hex_hz hsmaller
    omega
  exact ⟨n, a, hn1, ha0, ha_k, ha_noprop, ha_z⟩

-- Part 6: Characteristic 2, n = 2 elimination via explicit rational curve

private lemma char_two_pair_ne_zero {K : Type} [Field K] (hchar : ringChar K = 2) [Infinite K]
    {a : K} (ha0 : a ≠ 0) :
    ∃ y : K, y ≠ 0 ∧ (∃ x₀ : K, x₀ ^ 2 - x₀ = y) ∧ (∃ x₁ : K, a * (x₁ ^ 2 - x₁) = y) := by
  classical
  have hcp : CharP K 2 := by have := ringChar.charP K; rwa [hchar] at this
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hadd : ∀ u v : K, u - v = u + v := fun u v => by
    calc u - v = u + v - (2 : K) * v := by ring
      _ = u + v := by rw [h2, zero_mul, sub_zero]
  -- Exclude at most 5 values of s: 0, 1, a, and roots of s^2 = a (at most 2).
  let bad : Finset K := ({0, 1, a} : Finset K) ∪ (Polynomial.X ^ 2 - Polynomial.C a).roots.toFinset
  obtain ⟨s, hs_not⟩ := Infinite.exists_notMem_finset bad
  have hs0 : s ≠ 0 := fun h => hs_not (by simp [bad, h])
  have hs1 : s ≠ 1 := fun h => hs_not (by simp [bad, h])
  have hsa : s ≠ a := fun h => hs_not (by simp [bad, h])
  have hsa2 : s ^ 2 - a ≠ 0 := fun h => hs_not (by
    have hne : (Polynomial.X ^ 2 - Polynomial.C a : Polynomial K) ≠ 0 := by
      intro hz
      have := congrArg (fun q : Polynomial K => q.coeff 2) hz
      simp at this
    refine Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_))
    simpa [Polynomial.IsRoot] using h)
  have hden : s ^ 2 + a ≠ 0 := by rwa [← hadd]
  have hnum : s + a ≠ 0 := fun h => hsa (by rw [← hadd] at h; exact sub_eq_zero.mp h)
  let x₁ : K := (s + a) / (s ^ 2 + a)
  let x₀ : K := s * x₁
  have hx₁_ne0 : x₁ ≠ 0 := div_ne_zero hnum hden
  have hx₁_ne1 : x₁ ≠ 1 := fun h => by
    have heq : s + a = s ^ 2 + a := (div_eq_iff hden).mp h |> fun hh => by simpa using hh
    have hfac : s * (s - 1) = 0 := by linear_combination -heq
    exact (mul_eq_zero.mp hfac).elim hs0 (fun h1 => hs1 (sub_eq_zero.mp h1))
  have heq_y : x₀ ^ 2 - x₀ = a * (x₁ ^ 2 - x₁) := by
    have h1 : x₁ * (s ^ 2 + a) = s + a := div_mul_cancel₀ _ hden
    have h2' : x₀ ^ 2 + x₀ + a * (x₁ ^ 2 + x₁) = 0 := by
      dsimp only [x₀]
      calc (s * x₁) ^ 2 + s * x₁ + a * (x₁ ^ 2 + x₁)
          = x₁ * (x₁ * (s ^ 2 + a) + (s + a)) := by ring
        _ = x₁ * ((s + a) + (s + a)) := by rw [h1]
        _ = x₁ * ((2 : K) * (s + a)) := by ring
        _ = 0 := by rw [h2, zero_mul, mul_zero]
    rw [hadd, hadd]
    calc x₀ ^ 2 + x₀ = x₀ ^ 2 + x₀ + a * (x₁ ^ 2 + x₁) - a * (x₁ ^ 2 + x₁) := by ring
      _ = -(a * (x₁ ^ 2 + x₁)) := by rw [h2', zero_sub]
      _ = a * (x₁ ^ 2 + x₁) - (2 : K) * (a * (x₁ ^ 2 + x₁)) := by ring
      _ = a * (x₁ ^ 2 + x₁) := by rw [h2, zero_mul, sub_zero]
  refine ⟨a * (x₁ ^ 2 - x₁), ?_, ⟨x₀, heq_y⟩, ⟨x₁, rfl⟩⟩
  have hfac : x₁ ^ 2 - x₁ = x₁ * (x₁ - 1) := by ring
  rw [hfac]
  exact mul_ne_zero ha0 (mul_ne_zero hx₁_ne0 (sub_ne_zero.mpr hx₁_ne1))

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 F _instF p hp hchar hinf hstab hinf_as
  obtain ⟨K, instK, hcharK, hinfK, hstabK, hsatK, hinf_asK⟩ :=
    ultra_field_exists F p hp hchar hstab hinf_as
  let := instK
  let := hinfK
  obtain ⟨hdecomp, hinf_k⟩ := perfect_core_decomp hp hcharK hsatK hinf_asK
  obtain ⟨n, a, hn1, ha0, ha_k, ha_noprop, ha_z⟩ :=
    perfect_core_zero_intersection hp hcharK hstabK hsatK hinf_asK hdecomp hinf_k
  by_cases hp2 : p = 2
  · subst hp2
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn_eq : n = 1 := by omega
      have hsub := char_two_pair_ne_zero hcharK (ha_k ⟨1, by omega⟩).2
      obtain ⟨y, hy0, ⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩ := hsub
      apply hy0
      exact ha_z y fun i => by
        by_cases hi0 : i.1 = 0
        · have : i = 0 := Fin.ext hi0; subst this
          exact ⟨x₀, by rw [ha0, one_mul, hx₀]⟩
        · have : i = ⟨1, by omega⟩ := Fin.ext (by change i.1 = 1; have := i.2; omega)
          rw [this]; exact ⟨x₁, hx₁⟩
    have ha_ne : ∀ i j : Fin (n + 1), i ≠ j → a i ≠ a j := fun i j hij => by
      have h := ha_noprop i j hij 1 (by omega) (by omega)
      simpa using h
    exact h1 K hcharK hinfK hstabK hsatK hdecomp hinf_k ⟨n, a, hn2, ha0, ha_k, ha_ne, ha_z⟩
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    by_cases hn_eq : n = 1
    · have ha1_ne0 : a ⟨1, by omega⟩ ≠ 0 := (ha_k ⟨1, by omega⟩).2
      have ha1_k : ∀ d : ℕ, ∃ y : K, y ^ (p ^ d) = a ⟨1, by omega⟩ := (ha_k ⟨1, by omega⟩).1
      have ha1_np : ∀ c : ℕ, 1 ≤ c → c < p → a ⟨1, by omega⟩ ≠ (c : K) := fun c hc1 hcp => by
        have h := ha_noprop ⟨1, by omega⟩ 0 (by intro hh; have := congrArg Fin.val hh; simp at this) c hc1 hcp
        simpa [ha0] using h
      have hpair_z : ∀ y : K, (∃ x₀ : K, x₀ ^ p - x₀ = y) →
          (∃ x₁ : K, a ⟨1, by omega⟩ * (x₁ ^ p - x₁) = y) → y = 0 := fun y h0 h1' =>
        ha_z y fun i => by
          by_cases hi0 : i.1 = 0
          · have : i = 0 := Fin.ext hi0; subst this
            obtain ⟨x₀, hx₀⟩ := h0; exact ⟨x₀, by rw [ha0, one_mul, hx₀]⟩
          · have : i = ⟨1, by omega⟩ := Fin.ext (by change i.1 = 1; have := i.2; omega)
            rw [this]; exact h1'
      exact h2 K p hp hp3 hcharK hinfK hstabK hsatK hdecomp hinf_k
        ⟨a ⟨1, by omega⟩, ha1_k, ha1_ne0, ha1_np, hpair_z⟩
    · have hn2 : 2 ≤ n := by omega
      exact h3 K p hp hp3 hcharK hinfK hstabK hsatK hdecomp hinf_k
        ⟨n, a, hn2, ha0, ha_k, ha_noprop, ha_z⟩

end OMA.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1_H1_R1
