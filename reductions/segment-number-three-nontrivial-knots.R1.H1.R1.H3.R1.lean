import OMAReductions.R_segment_number_three_nontrivial_knots_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of H3 (the round algorithm for 3-segment knot presentations).

We split H3 into two decoupled pieces:

1. `H1`: An elementary 3D piecewise-linear triangle move (replacing one edge `[a, c]` of a polygon
   by two edges `[a, b] ∪ [b, c]` across a non-degenerate triangle meeting the polygon only along
   `[a, c]`) produces an ambient isotopic polygon (`AmbientIsotopic`). This isolates all point-set
   topology (constructing global homeomorphisms of R^3).

2. `H2`: One PL round step: given a 3-arc simple diagram with `1 > 2`, `2 > 0`, and a monotone
   alternating sign partition of arc 1 into `k + 2` blocks, a finite chain of carrier-preserving
   reparametrizations and elementary triangle moves transforms it into a 3-arc simple diagram with
   `0 > 1`, `2 > 0`, and a monotone alternating sign partition of arc 2 into `k + 1` blocks.
   This is strictly easier than `H3`: it needs no `AmbientIsotopic` homeomorphisms, no cyclic arc
   rotation, no initial finite-crossing partition, and no multi-round induction.

The theorem `main` in this file proves:
- Finiteness of crossings of any regular polygonal diagram (`IsDiagram`);
- Initial monotone alternating partition into `2 * N + 1` blocks;
- Cyclic vertex rotation shifting arcs `(0, 1, 2)` to `(1, 2, 0)` with identical carrier;
- Lifting `Relation.EqvGen` of carrier-preserving and triangle steps to `AmbientIsotopic` via `H1`;
- Induction on `k` using `H2` down to `k = 0` (`Fin 1`), which immediately yields a 3-segment
  presentation.
-/

namespace OMA.R_segment_number_three_nontrivial_knots_R1_H1_R1_H3_R1

open OMA.S_segment_number_three_nontrivial_knots
open OMA.R_segment_number_three_nontrivial_knots_R1_H1_R1

private lemma ambientIsotopic_refl (A : Set Space) : AmbientIsotopic A A :=
  ⟨Homeomorph.refl _, fun _ => rfl, fun _ => rfl, by simp⟩

private lemma ambientIsotopic_symm {A B : Set Space} (h : AmbientIsotopic A B) :
    AmbientIsotopic B A := by
  obtain ⟨H, h1, h0, himg⟩ := h
  have h1_symm : ∀ p : unitInterval × Space, (H.symm p).1 = p.1 := by
    intro p
    have := h1 (H.symm p)
    rw [Homeomorph.apply_symm_apply] at this
    exact this.symm
  let φ : Space → Space := fun x => (H (1, x)).2
  let ψ : Space → Space := fun y => (H.symm (1, y)).2
  have hφψ : ∀ y, φ (ψ y) = y := by
    intro y
    have hs : (1, ψ y) = H.symm (1, y) := Prod.ext (h1_symm (1, y)).symm rfl
    change (H (1, ψ y)).2 = y
    rw [hs, Homeomorph.apply_symm_apply]
  have hψφ : ∀ x, ψ (φ x) = x := by
    intro x
    have hs : (1, φ x) = H (1, x) := Prod.ext (h1 (1, x)).symm rfl
    change (H.symm (1, φ x)).2 = x
    rw [hs, Homeomorph.symm_apply_apply]
  have hcont_symm : Continuous (unitInterval.symm : unitInterval → unitInterval) :=
    Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  have hcont_φ : Continuous φ :=
    continuous_snd.comp (H.continuous.comp (continuous_const.prodMk continuous_id))
  have hcont_ψ : Continuous ψ :=
    continuous_snd.comp (H.symm.continuous.comp (continuous_const.prodMk continuous_id))
  let toF : unitInterval × Space → unitInterval × Space :=
    fun p => (p.1, (H (unitInterval.symm p.1, ψ p.2)).2)
  let invF : unitInterval × Space → unitInterval × Space :=
    fun p => (p.1, φ (H.symm (unitInterval.symm p.1, p.2)).2)
  have hleft : Function.LeftInverse invF toF := by
    intro ⟨t, y⟩
    dsimp only [toF, invF]
    refine Prod.ext rfl ?_
    have heq : (unitInterval.symm t, (H (unitInterval.symm t, ψ y)).2) = H (unitInterval.symm t, ψ y) :=
      Prod.ext (h1 (unitInterval.symm t, ψ y)).symm rfl
    rw [heq, Homeomorph.symm_apply_apply, hφψ]
  have hright : Function.RightInverse invF toF := by
    intro ⟨t, z⟩
    dsimp only [toF, invF]
    refine Prod.ext rfl ?_
    rw [hψφ]
    have heq : (unitInterval.symm t, (H.symm (unitInterval.symm t, z)).2) = H.symm (unitInterval.symm t, z) :=
      Prod.ext (h1_symm (unitInterval.symm t, z)).symm rfl
    rw [heq, Homeomorph.apply_symm_apply]
  let G : (unitInterval × Space) ≃ₜ (unitInterval × Space) := {
    toFun := toF
    invFun := invF
    left_inv := hleft
    right_inv := hright
    continuous_toFun := continuous_fst.prodMk (continuous_snd.comp
      (H.continuous.comp ((hcont_symm.comp continuous_fst).prodMk (hcont_ψ.comp continuous_snd))))
    continuous_invFun := continuous_fst.prodMk (hcont_φ.comp (continuous_snd.comp
      (H.symm.continuous.comp ((hcont_symm.comp continuous_fst).prodMk continuous_snd))))
  }
  refine ⟨G, fun _ => rfl, fun y => ?_, ?_⟩
  · change (0, (H (unitInterval.symm 0, ψ y)).2) = (0, y)
    rw [unitInterval.symm_zero]
    exact Prod.ext rfl (hφψ y)
  · rw [← himg, Set.image_image]
    have heq_f : (fun x => (G (1, φ x)).2) = id := by
      funext x
      change (H (unitInterval.symm 1, ψ (φ x))).2 = x
      rw [unitInterval.symm_one, hψφ, h0]
    rw [heq_f, Set.image_id]

private lemma polygon_point_eq (Q : Polygon) (p : Q.Position) :
    Q.point p = Q.vertex p.1 + (p.2 : ℝ) • Q.edge p.1 := by
  simp only [Polygon.point, Polygon.edge, AffineMap.lineMap_apply_module]
  module

private lemma crossing_set_finite (Q : Polygon) (hQ : Q.IsDiagram) :
    {p : Q.Position | ∃ q : Q.Position, p ≠ q ∧ Q.SameShadow p q}.Finite := by
  let pairs : Set (Q.Position × Q.Position) := {pq | pq.1 ≠ pq.2 ∧ Q.SameShadow pq.1 pq.2}
  have hpairs : pairs.Finite := by
    have hsub : pairs ⊆ ⋃ (ij : Fin Q.n × Fin Q.n),
        {pq : Q.Position × Q.Position | pq ∈ pairs ∧ pq.1.1 = ij.1 ∧ pq.2.1 = ij.2} := by
      intro pq hpq
      exact Set.mem_iUnion.mpr ⟨(pq.1.1, pq.2.1), hpq, rfl, rfl⟩
    refine (Set.finite_iUnion fun ij => ?_).subset hsub
    refine Set.Subsingleton.finite ?_
    intro pq₁ hpq₁ pq₂ hpq₂
    rcases hpq₁ with ⟨⟨hne₁, hsh₁⟩, hi₁, hj₁⟩
    rcases hpq₂ with ⟨⟨hne₂, hsh₂⟩, hi₂, hj₂⟩
    have hdet : planarDet (Q.edge pq₁.1.1) (Q.edge pq₁.2.1) ≠ 0 := (hQ _ _ hne₁ hsh₁).2.2.1
    have h1_0 : Q.vertex ij.1 0 + (pq₁.1.2 : ℝ) * Q.edge ij.1 0 =
        Q.vertex ij.2 0 + (pq₁.2.2 : ℝ) * Q.edge ij.2 0 := by
      have := hsh₁.1
      rw [polygon_point_eq, polygon_point_eq, hi₁, hj₁] at this
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have h1_1 : Q.vertex ij.1 1 + (pq₁.1.2 : ℝ) * Q.edge ij.1 1 =
        Q.vertex ij.2 1 + (pq₁.2.2 : ℝ) * Q.edge ij.2 1 := by
      have := hsh₁.2
      rw [polygon_point_eq, polygon_point_eq, hi₁, hj₁] at this
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have h2_0 : Q.vertex ij.1 0 + (pq₂.1.2 : ℝ) * Q.edge ij.1 0 =
        Q.vertex ij.2 0 + (pq₂.2.2 : ℝ) * Q.edge ij.2 0 := by
      have := hsh₂.1
      rw [polygon_point_eq, polygon_point_eq, hi₂, hj₂] at this
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have h2_1 : Q.vertex ij.1 1 + (pq₂.1.2 : ℝ) * Q.edge ij.1 1 =
        Q.vertex ij.2 1 + (pq₂.2.2 : ℝ) * Q.edge ij.2 1 := by
      have := hsh₂.2
      rw [polygon_point_eq, polygon_point_eq, hi₂, hj₂] at this
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    rw [hi₁, hj₁] at hdet
    have hp_mul : ((pq₁.1.2 : ℝ) - (pq₂.1.2 : ℝ)) * planarDet (Q.edge ij.1) (Q.edge ij.2) = 0 := by
      simp only [planarDet]
      linear_combination (Q.edge ij.2 1) * (h1_0 - h2_0) - (Q.edge ij.2 0) * (h1_1 - h2_1)
    have hq_mul : ((pq₁.2.2 : ℝ) - (pq₂.2.2 : ℝ)) * planarDet (Q.edge ij.1) (Q.edge ij.2) = 0 := by
      simp only [planarDet]
      linear_combination (Q.edge ij.1 1) * (h1_0 - h2_0) - (Q.edge ij.1 0) * (h1_1 - h2_1)
    have hp_eq : (pq₁.1.2 : ℝ) = (pq₂.1.2 : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hp_mul).resolve_right hdet)
    have hq_eq : (pq₁.2.2 : ℝ) = (pq₂.2.2 : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hq_mul).resolve_right hdet)
    exact Prod.ext (Prod.ext (hi₁.trans hi₂.symm) (Subtype.ext hp_eq))
      (Prod.ext (hj₁.trans hj₂.symm) (Subtype.ext hq_eq))
  have himg : {p : Q.Position | ∃ q : Q.Position, p ≠ q ∧ Q.SameShadow p q} = Prod.fst '' pairs := by
    ext p; simp [pairs]
  rw [himg]
  exact hpairs.image Prod.fst

private lemma posVal_inj (Q : Polygon) {p q : Q.Position}
    (h : ((p.1 : ℕ) : ℝ) + (p.2 : ℝ) = ((q.1 : ℕ) : ℝ) + (q.2 : ℝ)) : p = q := by
  have hp0 : (0 : ℝ) ≤ (p.2 : ℝ) := p.2.2.1
  have hp1 : (p.2 : ℝ) < 1 := p.2.2.2
  have hq0 : (0 : ℝ) ≤ (q.2 : ℝ) := q.2.2.1
  have hq1 : (q.2 : ℝ) < 1 := q.2.2.2
  have hnat : (p.1 : ℕ) = (q.1 : ℕ) := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((p.1 : ℕ) : ℝ) + 1 ≤ ((q.1 : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
    · have hle : ((q.1 : ℕ) : ℝ) + 1 ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast hgt
      linarith
  have h1 : p.1 = q.1 := Fin.ext hnat
  have h2 : (p.2 : ℝ) = (q.2 : ℝ) := by rw [hnat] at h; linarith
  exact Prod.ext h1 (Subtype.ext h2)

private lemma over_or_over_of_sameShadow (Q : Polygon) {p q : Q.Position}
    (hne : p ≠ q) (hsh : Q.SameShadow p q) : Q.Over p q ∨ Q.Over q p := by
  have hne_pt : Q.point p ≠ Q.point q := fun h => hne (Q.embedded h)
  have hne2 : Q.point p 2 ≠ Q.point q 2 := by
    intro h2
    apply hne_pt
    ext i
    fin_cases i
    · exact hsh.1
    · exact hsh.2
    · exact h2
  rcases lt_or_gt_of_ne hne2 with hlt | hgt
  · exact Or.inr ⟨⟨hsh.1.symm, hsh.2.symm⟩, hlt⟩
  · exact Or.inl ⟨hsh, hgt⟩

open Classical in
private lemma exists_initial_partition (Q : Polygon) (seg : Fin Q.n → Fin 3) (hQ : Q.IsDiagram) :
    ∃ (k : ℕ) (f : Q.Position → Fin (k + 1)),
      (∀ p q : Q.Position, ((p.1 : ℕ) : ℝ) + (p.2 : ℝ) ≤ ((q.1 : ℕ) : ℝ) + (q.2 : ℝ) → f p ≤ f q) ∧
      (∀ p q : Q.Position, seg p.1 = 0 → seg q.1 = 1 → Q.SameShadow p q →
        if (k - (f q).1) % 2 = 0 then Q.Over p q else Q.Over q p) := by
  let abSet : Set Q.Position := {q | seg q.1 = 1 ∧ ∃ p : Q.Position, seg p.1 = 0 ∧ Q.SameShadow p q}
  have hfin : abSet.Finite := by
    refine (crossing_set_finite Q hQ).subset ?_
    intro q ⟨hq1, p, hp0, hsh⟩
    refine ⟨p, ?_, ⟨hsh.1.symm, hsh.2.symm⟩⟩
    intro h; subst h; simp [hq1] at hp0
  let pv : Q.Position → ℝ := fun p => ((p.1 : ℕ) : ℝ) + (p.2 : ℝ)
  let S : Finset ℝ := hfin.toFinset.image pv
  let N : ℕ := S.card
  let rank : ℝ → ℕ := fun x => (S.filter (· < x)).card
  have hrank_le : ∀ x : ℝ, rank x ≤ N := fun x => Finset.card_le_card (Finset.filter_subset _ S)
  have hrank_lt : ∀ x ∈ S, rank x < N := by
    intro x hx
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ S)]
    exact ⟨x, hx, by simp⟩
  have hrank_mono : ∀ x y : ℝ, x ≤ y → rank x ≤ rank y := fun x y hxy =>
    Finset.card_le_card fun z hz => by
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_of_lt_of_le hz.2 hxy⟩
  have hrank_strict : ∀ x y : ℝ, x ∈ S → x < y → rank x + 1 ≤ rank y := by
    intro x y hx hxy
    have hsub : S.filter (· < x) ⊂ S.filter (· < y) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, by simp⟩
      · intro z hz
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, lt_trans hz.2 hxy⟩
    exact Finset.card_lt_card hsub
  let f : Q.Position → Fin (2 * N + 1) := fun q =>
    if hq : pv q ∈ S then
      if ∃ p : Q.Position, seg p.1 = 0 ∧ Q.SameShadow p q ∧ Q.Over p q then
        ⟨2 * rank (pv q), by have := hrank_lt (pv q) hq; omega⟩
      else
        ⟨2 * rank (pv q) + 1, by have := hrank_lt (pv q) hq; omega⟩
    else
      ⟨2 * rank (pv q), by have := hrank_le (pv q); omega⟩
  refine ⟨2 * N, f, ?_, ?_⟩
  · intro p q hpq
    change (f p).1 ≤ (f q).1
    rcases eq_or_lt_of_le hpq with heq | hlt
    · rw [posVal_inj Q heq]
    · have hle_q : 2 * rank (pv q) ≤ (f q).1 := by
        dsimp only [f]
        split_ifs <;> simp
      by_cases hpS : pv p ∈ S
      · have hst := hrank_strict (pv p) (pv q) hpS hlt
        have hle_p : (f p).1 ≤ 2 * rank (pv p) + 1 := by
          dsimp only [f]; rw [dif_pos hpS]; split_ifs <;> simp
        omega
      · have hmo := hrank_mono (pv p) (pv q) (le_of_lt hlt)
        have heq_p : (f p).1 = 2 * rank (pv p) := by
          dsimp only [f]; rw [dif_neg hpS]
        omega
  · intro p q hp0 hq1 hsh
    have hq_mem : q ∈ abSet := ⟨hq1, p, hp0, hsh⟩
    have hqS : pv q ∈ S := Finset.mem_image.mpr ⟨q, hfin.mem_toFinset.mpr hq_mem, rfl⟩
    have hpq_ne : p ≠ q := fun h => by subst h; simp [hp0] at hq1
    have huniq_p : ∀ r : Q.Position, Q.SameShadow r q → r = q ∨ r = p :=
      fun r hr => (hQ q p hpq_ne.symm ⟨hsh.1.symm, hsh.2.symm⟩).2.2.2 r hr
    by_cases hov : Q.Over p q
    · have hex : ∃ p' : Q.Position, seg p'.1 = 0 ∧ Q.SameShadow p' q ∧ Q.Over p' q :=
        ⟨p, hp0, hsh, hov⟩
      have hfq : (f q).1 = 2 * rank (pv q) := by
        dsimp only [f]; rw [dif_pos hqS, if_pos hex]
      rw [hfq]
      have hpar : (2 * N - 2 * rank (pv q)) % 2 = 0 := by omega
      rw [if_pos hpar]
      exact hov
    · have hno : ¬ ∃ p' : Q.Position, seg p'.1 = 0 ∧ Q.SameShadow p' q ∧ Q.Over p' q := by
        rintro ⟨p', hp'0, hsh', hov'⟩
        rcases huniq_p p' hsh' with rfl | rfl
        · simp [hp'0] at hq1
        · exact hov hov'
      have hfq : (f q).1 = 2 * rank (pv q) + 1 := by
        dsimp only [f]; rw [dif_pos hqS, if_neg hno]
      rw [hfq]
      have hlt_N : rank (pv q) < N := hrank_lt (pv q) hqS
      have hpar : (2 * N - (2 * rank (pv q) + 1)) % 2 ≠ 0 := by omega
      rw [if_neg hpar]
      exact (over_or_over_of_sameShadow Q hpq_ne hsh).resolve_left hov

private lemma finRotate_iterate_val (n k : ℕ) (i : Fin n) :
    (((finRotate n)^[k] i : Fin n) : ℕ) = (i.1 + k) % n := by
  induction k generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      have hrot : (finRotate (m + 1) i : ℕ) = (i.1 + 1) % (m + 1) := by
        by_cases hlast : i = Fin.last m
        · subst hlast; simp
        · rw [coe_finRotate_of_ne_last hlast]
          have hlt : i.1 + 1 < m + 1 := by
            have hne : i.1 ≠ m := fun h => hlast (Fin.ext h)
            omega
          exact (Nat.mod_eq_of_lt hlt).symm
      rw [hrot]
      simp [Nat.add_assoc, Nat.add_comm 1 k]

private lemma cyclic_rotate (k : ℕ) (Q : Polygon) (seg : Fin Q.n → Fin 3)
    (f : Q.Position → Fin (k + 1))
    (hQ : Q.IsDiagram) (hmono : Monotone seg) (hsurj : Function.Surjective seg)
    (hself : ∀ p q : Q.Position, p ≠ q → seg p.1 = seg q.1 → ¬ Q.SameShadow p q)
    (hov : ∀ p q : Q.Position, seg p.1 = 0 ∧ seg q.1 = 1 ∨ seg p.1 = 2 ∧ seg q.1 = 0 →
      Q.SameShadow p q → Q.Over p q)
    (hf_mono : ∀ p q : Q.Position, ((p.1 : ℕ) : ℝ) + (p.2 : ℝ) ≤ ((q.1 : ℕ) : ℝ) + (q.2 : ℝ) → f p ≤ f q)
    (hf_sign : ∀ p q : Q.Position, seg p.1 = 1 → seg q.1 = 2 → Q.SameShadow p q →
      if (k - (f q).1) % 2 = 0 then Q.Over p q else Q.Over q p) :
    ∃ (R : Polygon) (seg' : Fin R.n → Fin 3) (f' : R.Position → Fin (k + 1)),
      Q.carrier = R.carrier ∧ R.IsDiagram ∧ Monotone seg' ∧ Function.Surjective seg' ∧
      (∀ p q : R.Position, p ≠ q → seg' p.1 = seg' q.1 → ¬ R.SameShadow p q) ∧
      (∀ p q : R.Position, seg' p.1 = 1 ∧ seg' q.1 = 2 ∨ seg' p.1 = 2 ∧ seg' q.1 = 0 →
        R.SameShadow p q → R.Over p q) ∧
      (∀ p q : R.Position, ((p.1 : ℕ) : ℝ) + (p.2 : ℝ) ≤ ((q.1 : ℕ) : ℝ) + (q.2 : ℝ) → f' p ≤ f' q) ∧
      (∀ p q : R.Position, seg' p.1 = 0 → seg' q.1 = 1 → R.SameShadow p q →
        if (k - (f' q).1) % 2 = 0 then R.Over p q else R.Over q p) := by
  let S1 : Finset ℕ := (Finset.univ.filter fun i : Fin Q.n => seg i = 1).image Fin.val
  have hS1_ne : S1.Nonempty := by
    obtain ⟨i, hi⟩ := hsurj 1
    exact ⟨i.1, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
  let shift : ℕ := S1.min' hS1_ne
  obtain ⟨ik, hik_filt, hik_val⟩ := Finset.mem_image.mp (Finset.min'_mem S1 hS1_ne)
  have hik_seg : seg ik = 1 := (Finset.mem_filter.mp hik_filt).2
  have hshift_lt : shift < Q.n := by
    change S1.min' hS1_ne < Q.n; rw [← hik_val]; exact ik.2
  have hshift_min : ∀ i : Fin Q.n, seg i = 1 → shift ≤ i.1 := fun i hi =>
    Finset.min'_le S1 i.1 (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
  have hlt_seg : ∀ i : Fin Q.n, i.1 < shift → seg i = 0 := by
    intro i hi
    have hle : seg i ≤ seg ik := hmono (show i ≤ ik by change i.1 ≤ ik.1; omega)
    rw [hik_seg] at hle
    have hne1 : seg i ≠ 1 := fun h1 => absurd (hshift_min i h1) (not_le.mpr hi)
    generalize hval : seg i = v at hle hne1 ⊢
    fin_cases v
    · rfl
    · exact absurd rfl hne1
    · exfalso; revert hle; decide
  have hge_seg : ∀ i : Fin Q.n, shift ≤ i.1 → seg i = 1 ∨ seg i = 2 := by
    intro i hi
    have hge : seg ik ≤ seg i := hmono (show ik ≤ i by change ik.1 ≤ i.1; omega)
    rw [hik_seg] at hge
    generalize hval : seg i = v at hge ⊢
    fin_cases v
    · exfalso; revert hge; decide
    · exact Or.inl rfl
    · exact Or.inr rfl
  let rot : Fin Q.n ≃ Fin Q.n := (finRotate Q.n) ^ shift
  have hrot_comm : ∀ j : Fin Q.n, rot (finRotate Q.n j) = finRotate Q.n (rot j) := by
    intro j
    change ((finRotate Q.n) ^ shift * finRotate Q.n) j = (finRotate Q.n * (finRotate Q.n) ^ shift) j
    rw [Commute.pow_left (Commute.refl _) shift]
  let R : Polygon := {
    n := Q.n
    pos := Q.pos
    vertex := fun j => Q.vertex (rot j)
    embedded := by
      intro p q h
      have hp : Q.point (rot p.1, p.2) = Q.point (rot q.1, q.2) := by
        simpa only [Polygon.point, hrot_comm] using h
      have heq := Q.embedded hp
      exact Prod.ext (rot.injective (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
  }
  let mapPos : R.Position ≃ Q.Position := Equiv.prodCongr rot (Equiv.refl _)
  have hpt : ∀ p : R.Position, R.point p = Q.point (mapPos p) := fun p => by
    simp only [Polygon.point, R, mapPos, Equiv.prodCongr_apply, hrot_comm]
    rfl
  have hedge : ∀ j : Fin R.n, R.edge j = Q.edge (rot j) := fun j => by
    simp only [Polygon.edge, R, hrot_comm]
  have hsh_iff : ∀ p q : R.Position, R.SameShadow p q ↔ Q.SameShadow (mapPos p) (mapPos q) :=
    fun p q => by simp only [Polygon.SameShadow, hpt]
  have hov_iff : ∀ p q : R.Position, R.Over p q ↔ Q.Over (mapPos p) (mapPos q) :=
    fun p q => by simp only [Polygon.Over, hsh_iff, hpt]
  have hcar : Q.carrier = R.carrier := by
    ext x
    simp only [Polygon.carrier, Set.mem_range]
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨mapPos.symm p, by rw [hpt, Equiv.apply_symm_apply]⟩
    · rintro ⟨p, rfl⟩; exact ⟨mapPos p, (hpt p).symm⟩
  have hR_diag : R.IsDiagram := by
    intro p q hpq hsh
    obtain ⟨hp0, hq0, hdet, huniq⟩ := hQ (mapPos p) (mapPos q) (fun h => hpq (mapPos.injective h)) ((hsh_iff p q).mp hsh)
    refine ⟨hp0, hq0, by simpa only [hedge, mapPos, Equiv.prodCongr_apply, Prod.map_fst] using hdet, fun r hr => ?_⟩
    rcases huniq (mapPos r) ((hsh_iff r p).mp hr) with h1 | h2
    · exact Or.inl (mapPos.injective h1)
    · exact Or.inr (mapPos.injective h2)
  let shift3 : Fin 3 → Fin 3
    | 0 => 2
    | 1 => 0
    | 2 => 1
  have hshift0 : ∀ x : Fin 3, shift3 x = 0 → x = 1 := by decide
  have hshift1 : ∀ x : Fin 3, shift3 x = 1 → x = 2 := by decide
  have hshift2 : ∀ x : Fin 3, shift3 x = 2 → x = 0 := by decide
  let seg' : Fin R.n → Fin 3 := fun j => shift3 (seg (rot j))
  have hrot_val : ∀ j : Fin R.n, (rot j : ℕ) = (j.1 + shift) % Q.n := fun j => by
    change ((finRotate Q.n)^[shift] j : ℕ) = (j.1 + shift) % Q.n
    exact finRotate_iterate_val Q.n shift j
  have hmono' : Monotone seg' := by
    intro j₁ j₂ hle
    have hj₁ := hrot_val j₁
    have hj₂ := hrot_val j₂
    by_cases h1 : j₁.1 + shift < Q.n
    · by_cases h2 : j₂.1 + shift < Q.n
      · have hr1 : (rot j₁ : ℕ) = j₁.1 + shift := by rw [hj₁, Nat.mod_eq_of_lt h1]
        have hr2 : (rot j₂ : ℕ) = j₂.1 + shift := by rw [hj₂, Nat.mod_eq_of_lt h2]
        have hle_rot : rot j₁ ≤ rot j₂ := by change (rot j₁ : ℕ) ≤ (rot j₂ : ℕ); omega
        have hs1 := hge_seg (rot j₁) (by omega)
        have hs2 := hge_seg (rot j₂) (by omega)
        have hms := hmono hle_rot
        dsimp only [seg']
        rcases hs1 with h1' | h1' <;> rcases hs2 with h2' | h2' <;> rw [h1', h2'] at hms ⊢ <;>
          first | decide | (exfalso; revert hms; decide)
      · have hj₂_lt : j₂.1 < Q.n := j₂.2
        have hr2 : (rot j₂ : ℕ) < shift := by
          rw [hj₂, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hs2 : seg (rot j₂) = 0 := hlt_seg (rot j₂) hr2
        dsimp only [seg']; rw [hs2]; change shift3 (seg (rot j₁)) ≤ 2; exact Fin.le_last _
    · have hj₂_lt : j₂.1 < Q.n := j₂.2
      have hr2 : (rot j₂ : ℕ) < shift := by
        rw [hj₂, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hs2 : seg (rot j₂) = 0 := hlt_seg (rot j₂) hr2
      dsimp only [seg']; rw [hs2]; change shift3 (seg (rot j₁)) ≤ 2; exact Fin.le_last _
  have hsurj' : Function.Surjective seg' := by
    intro y; fin_cases y
    · obtain ⟨i, hi⟩ := hsurj 1; exact ⟨rot.symm i, by simp [seg', hi, shift3]⟩
    · obtain ⟨i, hi⟩ := hsurj 2; exact ⟨rot.symm i, by simp [seg', hi, shift3]⟩
    · obtain ⟨i, hi⟩ := hsurj 0; exact ⟨rot.symm i, by simp [seg', hi, shift3]⟩
  have hself' : ∀ p q : R.Position, p ≠ q → seg' p.1 = seg' q.1 → ¬ R.SameShadow p q := by
    intro p q hne hseg hsh
    have hshift_inj : Function.Injective shift3 := by decide
    exact hself (mapPos p) (mapPos q) (fun h => hne (mapPos.injective h)) (hshift_inj hseg) ((hsh_iff p q).mp hsh)
  have hov' : ∀ p q : R.Position,
      seg' p.1 = 1 ∧ seg' q.1 = 2 ∨ seg' p.1 = 2 ∧ seg' q.1 = 0 →
      R.SameShadow p q → R.Over p q := by
    intro p q hcase hsh
    rw [hov_iff]
    apply hov (mapPos p) (mapPos q) _ ((hsh_iff p q).mp hsh)
    rcases hcase with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · right
      exact ⟨hshift1 _ hp, hshift2 _ hq⟩
    · left
      exact ⟨hshift2 _ hp, hshift0 _ hq⟩
  let f' : R.Position → Fin (k + 1) := fun p =>
    match seg' p.1 with
    | 0 => 0
    | 1 => f (mapPos p)
    | 2 => Fin.last k
  have hf'_mono : ∀ p q : R.Position,
      ((p.1 : ℕ) : ℝ) + (p.2 : ℝ) ≤ ((q.1 : ℕ) : ℝ) + (q.2 : ℝ) → f' p ≤ f' q := by
    intro p q hpq
    have hpq_idx : p.1 ≤ q.1 := by
      by_contra hgt
      have hlt : q.1 < p.1 := lt_of_not_ge hgt
      have h1 : ((q.1 : ℕ) : ℝ) + 1 ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith [p.2.2.1, q.2.2.2]
    have hseg_le : seg' p.1 ≤ seg' q.1 := hmono' hpq_idx
    dsimp only [f']
    cases hsp : seg' p.1 using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      fin_cases i
      · -- seg' p.1 = 1
        cases hsq : seg' q.1 using Fin.cases with
        | zero => rw [hsp, hsq] at hseg_le; exact absurd hseg_le (by decide)
        | succ j =>
          fin_cases j
          · -- seg' q.1 = 1: both on old arc 2, no wrap-around!
            have hshift_eq : ∀ r : R.Position, seg' r.1 = 1 → (rot r.1 : ℕ) = r.1.1 + shift := by
              intro r hr
              have hr2 : seg (rot r.1) = 2 := hshift1 _ hr
              have hge : shift ≤ (rot r.1 : ℕ) := by
                by_contra hlt
                have h0 := hlt_seg (rot r.1) (Nat.lt_of_not_le hlt)
                rw [h0] at hr2; exact absurd hr2 (by decide)
              have hnowrap : r.1.1 + shift < Q.n := by
                by_contra hwrap
                have hr_lt : r.1.1 < Q.n := r.1.2
                have hmod : (rot r.1 : ℕ) = r.1.1 + shift - Q.n := by
                  rw [hrot_val, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                omega
              rw [hrot_val, Nat.mod_eq_of_lt hnowrap]
            have hmp : ((rot p.1 : ℕ) : ℝ) + (p.2 : ℝ) ≤ ((rot q.1 : ℕ) : ℝ) + (q.2 : ℝ) := by
              rw [hshift_eq p hsp, hshift_eq q hsq]; push_cast; linarith
            exact hf_mono (mapPos p) (mapPos q) hmp
          · exact Fin.le_last _
      · -- seg' p.1 = 2
        cases hsq : seg' q.1 using Fin.cases with
        | zero => rw [hsp, hsq] at hseg_le; exact absurd hseg_le (by decide)
        | succ j =>
          fin_cases j
          · rw [hsp, hsq] at hseg_le; exact absurd hseg_le (by decide)
          · exact le_refl _
  have hf'_sign : ∀ p q : R.Position, seg' p.1 = 0 → seg' q.1 = 1 → R.SameShadow p q →
      if (k - (f' q).1) % 2 = 0 then R.Over p q else R.Over q p := by
    intro p q hp0 hq1 hsh
    have hp1_old : seg (rot p.1) = 1 := hshift0 _ hp0
    have hq2_old : seg (rot q.1) = 2 := hshift1 _ hq1
    have hfq : f' q = f (mapPos q) := by dsimp only [f']; rw [hq1]
    rw [hfq]
    have h := hf_sign (mapPos p) (mapPos q) hp1_old hq2_old ((hsh_iff p q).mp hsh)
    split_ifs at h ⊢
    · exact (hov_iff p q).mpr h
    · exact (hov_iff q p).mpr h
  exact ⟨R, seg', f', hcar, hR_diag, hmono', hsurj', hself', hov', hf'_mono, hf'_sign⟩

/-- H1: Every elementary 3D triangle move on a polygon is an ambient isotopy. -/
def H1 : Prop :=
  ∀ (P Q : Polygon) (i : Fin P.n) (b : Space),
    ¬ Collinear ℝ ({P.vertex i, b, P.vertex (finRotate P.n i)} : Set Space) →
    convexHull ℝ ({P.vertex i, b, P.vertex (finRotate P.n i)} : Set Space) ∩ P.carrier =
      segment ℝ (P.vertex i) (P.vertex (finRotate P.n i)) →
    Q.carrier =
      (P.carrier \ openSegment ℝ (P.vertex i) (P.vertex (finRotate P.n i))) ∪
      segment ℝ (P.vertex i) b ∪ segment ℝ b (P.vertex (finRotate P.n i)) →
    AmbientIsotopic P.carrier Q.carrier

/-- H2: One PL round step reducing a monotone alternating sign partition from `k + 2` blocks
along arc 1 to `k + 1` blocks along arc 2 via a finite chain of carrier-preserving and
triangle moves. -/
def H2 : Prop :=
  ∀ (k : ℕ) (Q : Polygon) (seg : Fin Q.n → Fin 3) (f : Q.Position → Fin (k + 2)),
    Q.IsDiagram → Monotone seg → Function.Surjective seg →
    (∀ p q : Q.Position, p ≠ q → seg p.1 = seg q.1 → ¬ Q.SameShadow p q) →
    (∀ p q : Q.Position, seg p.1 = 1 ∧ seg q.1 = 2 ∨ seg p.1 = 2 ∧ seg q.1 = 0 →
      Q.SameShadow p q → Q.Over p q) →
    (∀ p q : Q.Position, ((p.1 : ℕ) : ℝ) + (p.2 : ℝ) ≤ ((q.1 : ℕ) : ℝ) + (q.2 : ℝ) → f p ≤ f q) →
    (∀ p q : Q.Position, seg p.1 = 0 → seg q.1 = 1 → Q.SameShadow p q →
      if (k + 1 - (f q).1) % 2 = 0 then Q.Over p q else Q.Over q p) →
    ∃ (Q' : Polygon) (seg' : Fin Q'.n → Fin 3) (f' : Q'.Position → Fin (k + 1)),
      Relation.EqvGen (fun A B : Polygon => A.carrier = B.carrier ∨
        ∃ (i : Fin A.n) (b : Space),
          ¬ Collinear ℝ ({A.vertex i, b, A.vertex (finRotate A.n i)} : Set Space) ∧
          convexHull ℝ ({A.vertex i, b, A.vertex (finRotate A.n i)} : Set Space) ∩ A.carrier =
            segment ℝ (A.vertex i) (A.vertex (finRotate A.n i)) ∧
          B.carrier =
            (A.carrier \ openSegment ℝ (A.vertex i) (A.vertex (finRotate A.n i))) ∪
            segment ℝ (A.vertex i) b ∪ segment ℝ b (A.vertex (finRotate A.n i))) Q Q' ∧
      Q'.IsDiagram ∧ Monotone seg' ∧ Function.Surjective seg' ∧
      (∀ p q : Q'.Position, p ≠ q → seg' p.1 = seg' q.1 → ¬ Q'.SameShadow p q) ∧
      (∀ p q : Q'.Position, seg' p.1 = 0 ∧ seg' q.1 = 1 ∨ seg' p.1 = 2 ∧ seg' q.1 = 0 →
        Q'.SameShadow p q → Q'.Over p q) ∧
      (∀ p q : Q'.Position, ((p.1 : ℕ) : ℝ) + (p.2 : ℝ) ≤ ((q.1 : ℕ) : ℝ) + (q.2 : ℝ) → f' p ≤ f' q) ∧
      (∀ p q : Q'.Position, seg' p.1 = 1 → seg' q.1 = 2 → Q'.SameShadow p q →
        if (k - (f' q).1) % 2 = 0 then Q'.Over p q else Q'.Over q p)

theorem main : H1 → H2 → OMA.R_segment_number_three_nontrivial_knots_R1_H1_R1.H3 := by
  intro h1 h2 Q seg hQ hmono hsurj hself hov
  have heqv_iso : ∀ A B : Polygon,
      Relation.EqvGen (fun X Y : Polygon => X.carrier = Y.carrier ∨
        ∃ (i : Fin X.n) (b : Space),
          ¬ Collinear ℝ ({X.vertex i, b, X.vertex (finRotate X.n i)} : Set Space) ∧
          convexHull ℝ ({X.vertex i, b, X.vertex (finRotate X.n i)} : Set Space) ∩ X.carrier =
            segment ℝ (X.vertex i) (X.vertex (finRotate X.n i)) ∧
          Y.carrier =
            (X.carrier \ openSegment ℝ (X.vertex i) (X.vertex (finRotate X.n i))) ∪
            segment ℝ (X.vertex i) b ∪ segment ℝ b (X.vertex (finRotate X.n i))) A B →
      AmbientIsotopic A.carrier B.carrier := by
    intro A B h
    induction h with
    | rel X Y hstep =>
      rcases hstep with hcar | ⟨i, b, hnc, hinter, hcar⟩
      · rw [hcar]; exact ambientIsotopic_refl Y.carrier
      · exact h1 X Y i b hnc hinter hcar
    | refl X => exact ambientIsotopic_refl X.carrier
    | symm X Y _ ih => exact ambientIsotopic_symm ih
    | trans X Y Z _ _ ih1 ih2 => exact ambientIsotopic_trans ih1 ih2
  have hind : ∀ k : ℕ, ∀ (P : Polygon) (s : Fin P.n → Fin 3) (f : P.Position → Fin (k + 1)),
      P.IsDiagram → Monotone s → Function.Surjective s →
      (∀ p q : P.Position, p ≠ q → s p.1 = s q.1 → ¬ P.SameShadow p q) →
      (∀ p q : P.Position, s p.1 = 1 ∧ s q.1 = 2 ∨ s p.1 = 2 ∧ s q.1 = 0 →
        P.SameShadow p q → P.Over p q) →
      (∀ p q : P.Position, ((p.1 : ℕ) : ℝ) + (p.2 : ℝ) ≤ ((q.1 : ℕ) : ℝ) + (q.2 : ℝ) → f p ≤ f q) →
      (∀ p q : P.Position, s p.1 = 0 → s q.1 = 1 → P.SameShadow p q →
        if (k - (f q).1) % 2 = 0 then P.Over p q else P.Over q p) →
      ∃ (R : Polygon) (seg' : Fin R.n → Fin 3),
        AmbientIsotopic P.carrier R.carrier ∧ R.IsSegmentPresentation seg' := by
    intro k
    induction k with
    | zero =>
      intro P s f hP hm hs hsf ho _ hfs
      refine ⟨P, s, ambientIsotopic_refl P.carrier, hP, hm, hs, hsf, ?_⟩
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · left; intro p q hp0 hq1 hsh
        have h := hfs p q hp0 hq1 hsh
        have h0 : (0 - (f q).1) % 2 = 0 := by simp
        rwa [if_pos h0] at h
      · right; intro p q hp0 hq2 hsh
        exact ho q p (Or.inr ⟨hq2, hp0⟩) ⟨hsh.1.symm, hsh.2.symm⟩
      · right; intro p q hp1 hq0 hsh
        have h := hfs q p hq0 hp1 ⟨hsh.1.symm, hsh.2.symm⟩
        have h0 : (0 - (f p).1) % 2 = 0 := by simp
        rwa [if_pos h0] at h
      · exact absurd rfl hij
      · left; intro p q hp1 hq2 hsh
        exact ho p q (Or.inl ⟨hp1, hq2⟩) hsh
      · left; intro p q hp2 hq0 hsh
        exact ho p q (Or.inr ⟨hp2, hq0⟩) hsh
      · right; intro p q hp2 hq1 hsh
        exact ho q p (Or.inl ⟨hq1, hp2⟩) ⟨hsh.1.symm, hsh.2.symm⟩
      · exact absurd rfl hij
    | succ k ih =>
      intro P s f hP hm hs hsf ho hfm hfs
      obtain ⟨P₁, s₁, f₁, heqv₁, hP₁, hm₁, hs₁, hsf₁, ho₁, hfm₁, hfs₁⟩ :=
        h2 k P s f hP hm hs hsf ho hfm hfs
      obtain ⟨P₂, s₂, f₂, hcar₂, hP₂, hm₂, hs₂, hsf₂, ho₂, hfm₂, hfs₂⟩ :=
        cyclic_rotate k P₁ s₁ f₁ hP₁ hm₁ hs₁ hsf₁ ho₁ hfm₁ hfs₁
      obtain ⟨R, seg', hiso₃, hR⟩ :=
        ih P₂ s₂ f₂ hP₂ hm₂ hs₂ hsf₂ ho₂ hfm₂ hfs₂
      have hiso₁ : AmbientIsotopic P.carrier P₁.carrier := heqv_iso P P₁ heqv₁
      have hiso₂ : AmbientIsotopic P₁.carrier P₂.carrier := by
        rw [hcar₂]; exact ambientIsotopic_refl P₂.carrier
      exact ⟨R, seg', ambientIsotopic_trans hiso₁ (ambientIsotopic_trans hiso₂ hiso₃), hR⟩
  obtain ⟨k, f, hfm, hfs⟩ := exists_initial_partition Q seg hQ
  exact hind k Q seg f hQ hmono hsurj hself hov hfm hfs

end OMA.R_segment_number_three_nontrivial_knots_R1_H1_R1_H3_R1
