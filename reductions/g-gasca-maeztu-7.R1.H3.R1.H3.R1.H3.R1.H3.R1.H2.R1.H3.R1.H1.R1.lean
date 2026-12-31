import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
# Three families with at most three exterior sevens

For k seven-node lines outside a family, the ordered intersection
count on the missed set is at least 8k - 30, improved by two for
k at least seven. The three triple lines of a GC2 set save six
over the bound from incidence counting alone when all hits are pairs.
A single triple hit forces a vertex with at most one incidence.

The resulting global bound is eight seven-node lines. Eight leaves
only two distributions, with one or two exterior lines. In particular,
three exterior lines force at most six seven-node lines and equality
requires one seven-node carrier in each family.

The transitivity argument is adapted from lefttosolve2/open-math-agents
PR #377510 (Apache-2.0), with attribution below.
-/

/-!
# A seven-node trace has at most one disjoint seven-node partner

The missing-intersection relation on seven-node traces, with equality
included, is transitive. Thus two different partners would also be
disjoint from one another. Their three defining equations would give
the forbidden triple.

The interpolation and missing-intersection lemmas are taken from
@drdedge's proof of g-gasca-maeztu-7.R1.H3.R1.H2.R1.H1. The transitivity
argument adapts Lemma 2.7 of Qiyue Tang, The Gasca–Maeztu conjecture in
degree six (https://aixiv.online/pdf/2611.01237). The original statement
was adapted by @thatoneguy006.
-/

open Finset MvPolynomial OMA.S_g_gasca_maeztu_7
open scoped Classical
namespace GM4S
set_option maxHeartbeats 9000000 in
theorem triple {X A B D : Finset (ℝ × ℝ)} (h : IsGC 7 X)
    (ha : ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ A = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0)
    (hb : ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ B = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0)
    (hd : ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ D = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0)
    (ca : A.card=7) (cb : B.card=7) (cd : D.card=7)
    (ab : Disjoint A B) (bd : Disjoint B D) : A = D ∨ Disjoint A D := by
  let through (u : (ℝ × ℝ × ℝ)) (p : (ℝ × ℝ)) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
  let lineSet (X : Finset (ℝ × ℝ)) (u : (ℝ × ℝ × ℝ)) := X.filter (through u)
  let DSpace (d : ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
  let valAt (p : (ℝ × ℝ)) : (MvPolynomial (Fin 2) ℝ) →ₐ[ℝ] ℝ := MvPolynomial.aeval ![p.1, p.2]
  let form (u : (ℝ × ℝ × ℝ)) : (MvPolynomial (Fin 2) ℝ) :=
    C u.1 * MvPolynomial.X 0 + C u.2.1 * MvPolynomial.X 1 + C u.2.2
  have form_through (u : (ℝ × ℝ × ℝ)) (p : (ℝ × ℝ)) :
      valAt p (form u) = 0 ↔ through u p := by
    simp [valAt, form, through]
  have form_degree (u : (ℝ × ℝ × ℝ)) : (form u).totalDegree ≤ 1 := by
    unfold form
    apply (totalDegree_add _ _).trans
    refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
    · exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)
    · simp
  let exps (d : ℕ) : Set (Fin 2 →₀ ℕ) :=
    {m | m.sum (fun _ e => e) ≤ d}
  have exps_iff (d : ℕ) (m : Fin 2 →₀ ℕ) :
      m ∈ exps d ↔ m 0 + m 1 ≤ d := by
    simp only [exps, Set.mem_ofPred_eq]
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  let expEquiv (d : ℕ) : ↥(exps d) ≃ (Σ i : Fin (d+1), Fin (i.val+1)) := {
    toFun m := ⟨⟨m.1 0 + m.1 1, Nat.lt_succ_of_le ((exps_iff _ _).mp m.2)⟩,
      ⟨m.1 0, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
    invFun ij := ⟨Finsupp.equivFunOnFinite.symm ![ij.2.val, ij.1.val - ij.2.val], by
      rw [exps_iff]
      change ij.2.val + (ij.1.val - ij.2.val) ≤ d
      have := ij.2.isLt
      have := ij.1.isLt
      omega⟩
    left_inv m := by
      ext i
      fin_cases i <;> simp
    right_inv ij := by
      rcases ij with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have e : j + (i - j) = i := by simp only at hj; omega
      simp [e]
      exact (Fin.heq_ext_iff (by simp [e])).mpr rfl
  }

  have dim_space (d : ℕ) : Module.finrank ℝ (DSpace d) = (d+2)*(d+1)/2 := by
    let E := expEquiv d
    let : Fintype ↥(exps d) := Fintype.ofEquiv _ E.symm
    change Module.finrank ℝ (restrictSupport ℝ (exps d)) = _
    rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
      Fintype.card_congr E, Fintype.card_sigma]
    simp only [Fintype.card_fin, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
    simp only [Nat.add_sub_cancel]
    rw [show (d+2)*(d+1) = (d+1)*d + 2*(d+1) by ring]
    omega
  let samples (A : Finset (ℝ × ℝ)) (d : ℕ) : DSpace d →ₗ[ℝ] (↥A → ℝ) := {
    toFun f p := valAt p.val f.val
    map_add' f g := by
      ext p
      change valAt p.val (f.val + g.val) = _
      exact map_add _ _ _
    map_smul' a f := by
      ext p
      change valAt p.val (a • f.val) = a • valAt p.val f.val
      exact map_smul _ _ _
  }

  have interpolation_sep {n : ℕ} {A : Finset (ℝ × ℝ)} (h : IsGC n A) (x : ↥A) :
      ∃ q : DSpace n, ∀ y : ↥A, samples A n q y = if y = x then 1 else 0 := by
    obtain ⟨L, _, cov⟩ := h.2 x.val x.property
    let F := ∏ i : Fin n, form (L i)
    have degree : F.totalDegree ≤ n := by
      refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
      simpa using (sum_le_sum (s := (univ : Finset (Fin n)))
        (fun i _ => form_degree (L i)))
    have hx : valAt x.val F ≠ 0 := by
      unfold F
      rw [map_prod]
      apply prod_ne_zero_iff.mpr
      intro i _
      exact fun e => (cov x.val x.property).mp ⟨i, (form_through _ _).mp e⟩ rfl
    refine ⟨⟨(valAt x.val F)⁻¹ • F, (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans degree)⟩, ?_⟩
    intro y
    change valAt y.val ((valAt x.val F)⁻¹ • F) = _
    rw [map_smul, smul_eq_mul]
    split_ifs with e
    · subst y
      exact inv_mul_cancel₀ hx
    · obtain ⟨i, hi⟩ := (cov y.val y.property).mpr (fun he => e (Subtype.ext he))
      have z : valAt y.val F = 0 := by
        unfold F
        rw [map_prod]
        exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
      rw [z, mul_zero]
  have interpolation_onto {n : ℕ} {A : Finset (ℝ × ℝ)} (h : IsGC n A) :
      Function.Surjective (samples A n) := by
    choose q hq using interpolation_sep h
    intro g
    refine ⟨∑ x : ↥A, g x • q x, ?_⟩
    rw [map_sum]
    ext y
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
    simp
  have interpolation_inj {n : ℕ} {A : Finset (ℝ × ℝ)} (h : IsGC n A) :
      Function.Injective (samples A n) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
      (interpolation_onto h)
    rw [dim_space, Module.finrank_pi, Fintype.card_coe, h.1]
  have vanishing_zero {n : ℕ} {A : Finset (ℝ × ℝ)} (h : IsGC n A) (f : (MvPolynomial (Fin 2) ℝ))
      (hd : f.totalDegree ≤ n) (hv : ∀ p ∈ A, valAt p f = 0) : f = 0 := by
    let g : DSpace n := ⟨f, (mem_restrictTotalDegree _ _ _).mpr hd⟩
    have z : g = 0 := by
      apply interpolation_inj h
      rw [map_zero]
      exact funext fun p => hv p.val p.property
    exact congrArg Subtype.val z
  have small_vanishing (d : ℕ) (A : Finset (ℝ × ℝ)) (h : A.card < (d+2)*(d+1)/2) :
      ∃ f : (MvPolynomial (Fin 2) ℝ), f ≠ 0 ∧ f.totalDegree ≤ d ∧ ∀ p ∈ A, valAt p f = 0 := by
    by_contra hh
    have hinj : Function.Injective (samples A d) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro f hf
      by_contra hn
      apply hh
      refine ⟨f.val, fun e => hn (Subtype.ext e), (mem_restrictTotalDegree _ _ _).mp
        f.property, ?_⟩
      exact fun p hp => congrFun hf ⟨p,hp⟩
    have m := LinearMap.finrank_le_finrank_of_injective hinj
    rw [dim_space, Module.finrank_pi, Fintype.card_coe] at m
    exact h.not_ge m
  have form_ne_zero {u : (ℝ × ℝ × ℝ)} (hu : u.1 ≠ 0 ∨ u.2.1 ≠ 0) : form u ≠ 0 := by
    intro z
    have hv (p : (ℝ × ℝ)) : through u p := (form_through u p).mp (by rw [z, map_zero])
    have c := hv (0,0)
    have a := hv (1,0)
    have b := hv (0,1)
    simp [through] at a b c
    rcases hu with ha | hb
    · apply ha
      linarith
    · apply hb
      linarith
  let proper (u : (ℝ × ℝ × ℝ)) : Prop := u.1 ≠ 0 ∨ u.2.1 ≠ 0
  let IsLine (A S : Finset (ℝ × ℝ)) : Prop := ∃ u : (ℝ × ℝ × ℝ), proper u ∧ S = lineSet A u
  have same_direction {u v : (ℝ × ℝ × ℝ)} {x y : (ℝ × ℝ)} (ne : x ≠ y)
      (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y) :
      u.1 * v.2.1 - u.2.1 * v.1 = 0 := by
    unfold through at *
    by_contra nd
    apply ne
    apply Prod.ext
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.1-y.1) = 0 by
        linear_combination v.2.1 * hx - v.2.1 * hy - u.2.1 * gx + u.2.1 * gy)).resolve_left nd
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.2-y.2) = 0 by
        linear_combination -v.1 * hx + v.1 * hy + u.1 * gx - u.1 * gy)).resolve_left nd
  have through_of_shared {u v : (ℝ × ℝ × ℝ)} {x y z : (ℝ × ℝ)} (g : proper u) (ne : x ≠ y)
      (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y)
      (hz : through u z) : through v z := by
    have d := same_direction ne hx hy gx gy
    unfold through at *
    rcases g with a | b
    · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
        linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
    · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
        linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b
  have overlap {A S T : Finset (ℝ × ℝ)} (h : IsLine A S) (g : IsLine A T)
      (ne : S ≠ T) : (S ∩ T).card ≤ 1 := by
    obtain ⟨u,hu,rfl⟩ := h
    obtain ⟨v,hv,rfl⟩ := g
    apply card_le_one.mpr
    intro x hx y hy
    by_contra dif
    simp only [lineSet, mem_inter, mem_filter] at hx hy
    apply ne
    ext z
    simp only [lineSet, mem_filter]
    exact and_congr_right fun _ => ⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
      through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
  have irreducible_crossing {u : (ℝ × ℝ × ℝ)} {p q : (ℝ × ℝ)}
      (hp : through u p) (hq : ¬ through u q) : Irreducible (form u) := by
    have e : (form u).totalDegree = 1 := by
      have a := (form_through _ _).mpr hp
      have b := mt (form_through _ _).mp hq
      have d := form_degree u
      by_contra hn
      have c := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
      apply b
      rw [c] at a ⊢
      simpa only [valAt, aeval_C] using a
    apply irreducible_of_totalDegree_eq_one e
    intro a ha
    apply isUnit_iff_ne_zero.mpr
    intro z
    have f : form u = 0 := by ext i; simpa [z] using ha i
    simp [f] at e
  have cp_factor {F : (MvPolynomial (Fin 2) ℝ)} (hp : Prime F) {ι : Type} (s : Finset ι)
      (g : ι → (MvPolynomial (Fin 2) ℝ)) (hd : F ∣ ∏ i ∈ s, g i) : ∃ i ∈ s, F ∣ g i := by
    induction s using Finset.induction_on with
    | empty =>
      rw [prod_empty] at hd
      exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
    | @insert a s ha ih =>
      rw [prod_insert ha, hp.dvd_mul] at hd
      rcases hd with h | h
      · exact ⟨a, mem_insert_self .., h⟩
      obtain ⟨j,hj,h⟩ := ih h
      exact ⟨j, mem_insert_of_mem hj, h⟩
  have cp_through {u v : (ℝ × ℝ × ℝ)} (d : form u ∣ form v) {p : (ℝ × ℝ)}
      (h : through u p) : through v p := by
    have a := (form_through _ _).mpr h
    have b := map_dvd (valAt p) d
    rw [a, zero_dvd_iff] at b
    exact (form_through _ _).mp b
  have trace_factor {X : Finset (ℝ × ℝ)} {u : (ℝ × ℝ × ℝ)} {x : (ℝ × ℝ)}
      (hu : (lineSet X u).Nonempty) (hx : ¬ through u x)
      {n : ℕ} {L : Fin n → (ℝ × ℝ × ℝ)} (hL : ∀ j, ¬ through (L j) x)
      (d : form u ∣ ∏ j, form (L j)) :
      ∃ j, lineSet X (L j) = lineSet X u := by
    obtain ⟨y,hy⟩ := hu
    have hy' := (mem_filter.mp hy).2
    have hu' := irreducible_crossing hy' hx
    obtain ⟨i,_,hi⟩ := cp_factor hu'.prime univ (fun j => form (L j)) d
    have hr := hu'.dvd_symm (irreducible_crossing (cp_through hi hy') (hL i)) hi
    refine ⟨i, ?_⟩
    ext z
    simp only [lineSet, mem_filter]
    exact and_congr_right fun _ => ⟨cp_through hr, cp_through hi⟩
  let offCarriers {s : ℕ} (X : Finset (ℝ × ℝ)) (Q : Fin s → (ℝ × ℝ × ℝ)) :=
    X \ univ.biUnion (fun i => lineSet X (Q i))
  have mem_offCarriers {s : ℕ} {X : Finset (ℝ × ℝ)} {Q : Fin s → (ℝ × ℝ × ℝ)} {x : (ℝ × ℝ)} :
      x ∈ offCarriers X Q ↔ x ∈ X ∧ ∀ i, ¬ through (Q i) x := by
    simp only [offCarriers, mem_sdiff, mem_biUnion, mem_univ, true_and, lineSet, mem_filter,
      not_exists]
    apply and_congr_right
    intro h
    simp [h]
  have remove_trace_factors {s n : ℕ} {X : Finset (ℝ × ℝ)} {Q : Fin s → (ℝ × ℝ × ℝ)}
      (hdis : Function.Injective fun i => lineSet X (Q i))
      {x : (ℝ × ℝ)} {L : Fin n → (ℝ × ℝ × ℝ)} (good : ∀ j, (L j).1 ≠ 0 ∨ (L j).2.1 ≠ 0)
      (cover : ∀ p ∈ X, (∃ j, through (L j) p) ↔ p ≠ x)
      (hh : ∀ i, ∃ j, lineSet X (L j) = lineSet X (Q i)) :
      ∃ R : Fin (n-s) → (ℝ × ℝ × ℝ), (∀ i, (R i).1 ≠ 0 ∨ (R i).2.1 ≠ 0) ∧
        ∀ y ∈ offCarriers X Q, (∃ i, through (R i) y) ↔ y ≠ x := by
    choose f hf using hh
    have inj : Function.Injective f := by
      intro i j eq
      exact hdis (show lineSet X (Q i) = lineSet X (Q j) by rw [← hf, ← hf, eq])
    let U := (univ.image f)ᶜ
    have cardU : U.card = n-s := by
      simp only [U, card_compl, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    let e := (Finset.equivFinOfCardEq cardU).symm
    refine ⟨fun i => L (e i), fun _ => good _, ?_⟩
    intro y hy
    have h := (mem_offCarriers.mp hy)
    constructor
    · rintro ⟨i,hi⟩
      exact (cover y h.1).mp ⟨_,hi⟩
    intro ne
    obtain ⟨j,hj⟩ := (cover y h.1).mpr ne
    have mem : j ∈ U := by
      apply mem_compl.mpr
      intro hm
      obtain ⟨i,_,rfl⟩ := mem_image.mp hm
      have hh' : y ∈ lineSet X (L (f i)) := mem_filter.mpr ⟨h.1,hj⟩
      rw [hf i] at hh'
      exact h.2 i (mem_filter.mp hh').2
    obtain ⟨i,hi⟩ := e.surjective ⟨j,mem⟩
    exact ⟨i, by change through (L (e i)) y; rw [hi]; exact hj⟩
  have gc_separator_multiple {X : Finset (ℝ × ℝ)} {n : ℕ} (h : IsGC n X)
      {x : (ℝ × ℝ)} {P F : (MvPolynomial (Fin 2) ℝ)} (hp : P.totalDegree ≤ n) (hf : F.totalDegree ≤ n)
      (hn : F ≠ 0) (zp : ∀ y ∈ X, y ≠ x → valAt y P = 0)
      (zf : ∀ y ∈ X, y ≠ x → valAt y F = 0) : F ∣ P := by
    have nz : valAt x F ≠ 0 := by
      intro hx
      apply hn
      apply vanishing_zero h F hf
      intro y hy
      by_cases e : y = x
      · subst y; exact hx
      exact zf y hy e
    let c := valAt x P / valAt x F
    refine ⟨C c, sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)⟩
    · refine (totalDegree_sub ..).trans (max_le hp ?_)
      exact (totalDegree_mul ..).trans (by simpa using hf)
    · intro y hy
      rw [map_sub, map_mul, show valAt y (C c) = c by simp [valAt]]
      by_cases e : y = x
      · subst y
        rw [mul_comm]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm
      rw [zp y hy e, zf y hy e, zero_mul, sub_self]
  let Separates (d : ℕ) (Y : Finset (ℝ × ℝ)) (x : (ℝ × ℝ)) (G : (MvPolynomial (Fin 2) ℝ)) : Prop :=
    G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ Y, y ≠ x → valAt y G = 0
  let CanSep (d : ℕ) (Y : Finset (ℝ × ℝ)) (x : (ℝ × ℝ)) : Prop :=
    ∃ G, Separates d Y x G
  have interpolate_users {Y : Finset (ℝ × ℝ)} {d : ℕ} (g : ↥Y → ℝ)
      (h : ∀ x : ↥Y, g x ≠ 0 → CanSep d Y x.val) :
      ∃ G : DSpace d, samples Y d G = g := by
    have step (x : ↥Y) : ∃ G : DSpace d, ∀ y : ↥Y,
        samples Y d G y = if y = x then g x else 0 := by
      by_cases e : g x = 0
      · exact ⟨0, fun y => by simp [e]⟩
      obtain ⟨P, hp, hx, hz⟩ := h x e
      refine ⟨⟨(g x / valAt x.val P) • P, (mem_restrictTotalDegree _ _ _).mpr
        ((totalDegree_smul_le _ _).trans hp)⟩, ?_⟩
      intro y
      change valAt y.val ((g x / valAt x.val P) • P) = _
      rw [map_smul, smul_eq_mul]
      split_ifs with he
      · subst y
        exact div_mul_cancel₀ _ hx
      · rw [hz y.val y.property (fun ee => he (Subtype.ext ee)),mul_zero]
    choose G hG using step
    refine ⟨∑ x, G x, ?_⟩
    rw [map_sum]
    ext y
    simp only [Finset.sum_apply,hG]
    simp
  have exists_nonuser {Y : Finset (ℝ × ℝ)} {d : ℕ}
      (hcard : (d+2)*(d+1)/2 < Y.card) : ∃ x ∈ Y, ¬ CanSep d Y x := by
    by_contra! hh
    have hs : Function.Surjective (samples Y d) :=
      fun g => interpolate_users g (fun x _ => hh _ x.property)
    have : Module.Finite ℝ (DSpace d) := Module.finite_of_finrank_pos (by
      rw [dim_space]
      apply Nat.div_pos _ (by decide : 0 < 2)
      nlinarith)
    have le := LinearMap.finrank_le_finrank_of_surjective hs
    rw [dim_space, Module.finrank_pi, Fintype.card_coe] at le
    exact hcard.not_ge le
  have second_nonuser {Y : Finset (ℝ × ℝ)} {d : ℕ} {x : (ℝ × ℝ)}
      (hx : x ∈ Y) (hn : ¬ CanSep d Y x) {G : (MvPolynomial (Fin 2) ℝ)} (hd : G.totalDegree ≤ d)
      (hxG : valAt x G ≠ 0) :
      ∃ y ∈ Y, y ≠ x ∧ ¬ CanSep d Y y ∧ valAt y G ≠ 0 := by
    by_contra! hc
    let g : ↥Y → ℝ := fun y => if y.val = x then 0 else valAt y.val G
    have hc' (y : ↥Y) (hy : g y ≠ 0) : CanSep d Y y.val := by
      by_cases he : y.val = x
      · exact (hy (if_pos he)).elim
      by_contra hu
      apply hy
      exact (if_neg he).trans (hc y.val y.property he hu)
    obtain ⟨F,hF⟩ := interpolate_users g hc'
    have e (y : (ℝ × ℝ)) (hy : y ∈ Y) : valAt y F.val = if y = x then 0 else valAt y G :=
      congrFun hF ⟨y,hy⟩
    apply hn
    refine ⟨G-F.val,(totalDegree_sub ..).trans (max_le hd
      ((mem_restrictTotalDegree _ _ _).mp F.property)),?_,?_⟩
    · rw [map_sub,e x hx,if_pos rfl,sub_zero]
      exact hxG
    intro y hy ne
    rw [map_sub,e y hy,if_neg ne,sub_self]
  have pair_curve {X Y : Finset (ℝ × ℝ)} {n d : ℕ} {F : (MvPolynomial (Fin 2) ℝ)}
      (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
      (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
      (hc : Y.card = (d+2)*(d+1)/2 + 1)
      {p q : (ℝ × ℝ)} (hp : p ∈ Y) (hq : q ∈ Y) (ne : q ≠ p)
      (hu : ¬ CanSep d Y q) :
      ∃ T : (MvPolynomial (Fin 2) ℝ), T.totalDegree ≤ d ∧ valAt p T ≠ 0 ∧
        ∀ z ∈ Y, z ≠ p → z ≠ q → valAt z T = 0 := by
    have hsize : ((Y.erase p).erase q).card < (d+2)*(d+1)/2 := by
      have qq := mem_erase.mpr ⟨ne,hq⟩
      have pos := card_pos.mpr ⟨q,qq⟩
      rw [card_erase_of_mem hp] at pos
      rw [card_erase_of_mem qq, card_erase_of_mem hp]
      omega
    obtain ⟨T, hn, hd, hz⟩ := small_vanishing d _ hsize
    have zT (z : (ℝ × ℝ)) (hzy : z ∈ Y) (np : z ≠ p) (nq : z ≠ q) : valAt z T = 0 :=
      hz z (mem_erase.mpr ⟨nq,mem_erase.mpr ⟨np,hzy⟩⟩)
    refine ⟨T,hd,?_,zT⟩
    intro ep
    have eq : valAt q T = 0 := by
      by_contra eq
      apply hu
      refine ⟨T,hd,eq,?_⟩
      intro z hzy nq
      by_cases np : z = p
      · subst z; exact ep
      exact zT z hzy np nq
    apply mul_ne_zero nf hn
    apply vanishing_zero h
    · exact (totalDegree_mul ..).trans ((Nat.add_le_add_left hd _).trans df)
    intro z hzx
    rw [map_mul]
    by_cases e : valAt z F = 0
    · rw [e,zero_mul]
    apply mul_eq_zero_of_right
    by_cases np : z = p
    · subst z; exact ep
    by_cases nq : z = q
    · subst z; exact eq
    exact zT z ((hy z).mpr ⟨hzx,e⟩) np nq
  have line_separates_two {p q : (ℝ × ℝ)} (ne : q ≠ p) :
      ∃ L : (MvPolynomial (Fin 2) ℝ), L.totalDegree ≤ 1 ∧ valAt q L = 0 ∧ valAt p L ≠ 0 := by
    by_cases eq : q.1 = p.1
    · have e : p.2 ≠ q.2 := fun h => ne (Prod.ext eq h.symm)
      refine ⟨form (0,1,-q.2),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
      · simp [through]
      simpa only [through,zero_mul,one_mul,zero_add,← sub_eq_add_neg] using sub_ne_zero.mpr e
    refine ⟨form (1,0,-q.1),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
    · simp [through]
    simpa only [through,zero_mul,one_mul,add_zero,← sub_eq_add_neg] using sub_ne_zero.mpr (Ne.symm eq)
  have divisor_of_pair {X : Finset (ℝ × ℝ)} {n : ℕ} {Z A B G : (MvPolynomial (Fin 2) ℝ)} {p q : (ℝ × ℝ)}
      (h : IsGC n X) (ha : Separates n X p A) (hb : Separates n X q B)
      (da : Z ∣ A) (db : Z ∣ B) (dg : G.totalDegree ≤ n)
      (zg : ∀ y ∈ X, y ≠ p → y ≠ q → valAt y G = 0) :
      Z ∣ G := by
    let c := valAt p G / valAt p A
    have dg' : (G - C c * A).totalDegree ≤ n := by
      refine (totalDegree_sub ..).trans (max_le dg ?_)
      exact (totalDegree_mul ..).trans (by simpa using ha.1)
    have nb : B ≠ 0 := fun e => hb.2.1 (by rw [e,map_zero])
    have zz : ∀ y ∈ X, y ≠ q → valAt y (G - C c * A) = 0 := by
      intro y hy nq
      rw [map_sub, map_mul, show valAt y (C c) = c by simp [valAt]]
      by_cases np : y = p
      · subst y
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha.2.1).symm
      rw [zg y hy np nq, ha.2.2 y hy np, mul_zero, sub_self]
    have dvd := db.trans (gc_separator_multiple h dg' hb.1 nb zz hb.2.2)
    have plus := dvd_add dvd (dvd_mul_of_dvd_right da (C c))
    rwa [sub_add_cancel] at plus
  have lin_prime {f : (MvPolynomial (Fin 2) ℝ)} (h : f.totalDegree = 1) : Prime f := by
    apply Irreducible.prime
    apply irreducible_of_totalDegree_eq_one h
    intro a ha
    apply isUnit_iff_ne_zero.mpr
    intro z
    have e : f = 0 := by ext i; simpa [z] using ha i
    simp [e] at h
  have common_linear_factor {X Y : Finset (ℝ × ℝ)} {n d : ℕ} {F Z : (MvPolynomial (Fin 2) ℝ)}
      (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
      (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
      (hc : Y.card = (d+2)*(d+1)/2 + 1) (dz : Z.totalDegree = 1)
      (common : ∀ x ∈ Y, ¬ CanSep d Y x → ∃ A, Separates n X x A ∧ Z ∣ A) :
      Z ∣ F := by
    by_contra nd
    obtain ⟨p,hp,np⟩ := exists_nonuser (Y := Y) (d := d) (by omega)
    obtain ⟨q,hq,ne,nq,_⟩ := second_nonuser hp np (G := 1) (by simp) (by simp)
    obtain ⟨A,hA,dA⟩ := common p hp np
    obtain ⟨B,hB,dB⟩ := common q hq nq
    obtain ⟨T,dt,nt,zt⟩ := pair_curve h nf df hy hc hp hq ne nq
    have dft : (F*T).totalDegree ≤ n :=
      (totalDegree_mul ..).trans ((Nat.add_le_add_left dt _).trans df)
    have zft (y : (ℝ × ℝ)) (yx : y ∈ X) (np' : y ≠ p) (nq' : y ≠ q) :
        valAt y (F*T) = 0 := by
      rw [map_mul]
      by_cases e : valAt y F = 0
      · rw [e,zero_mul]
      rw [zt y ((hy y).mpr ⟨yx,e⟩) np' nq',mul_zero]
    have div := divisor_of_pair h hA hB dA dB dft zft
    obtain ⟨U,rfl⟩ := ((lin_prime dz).dvd_mul.mp div).resolve_left nd
    have nz : Z*U ≠ 0 := fun e => nt (by rw [e,map_zero])
    rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),dz] at dt
    obtain ⟨L,dl,ql,pl⟩ := line_separates_two ne
    have deg : (L*U).totalDegree ≤ d := (totalDegree_mul ..).trans
      ((Nat.add_le_add_right dl _).trans dt)
    rw [map_mul] at nt
    have pn : valAt p (L*U) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero pl (right_ne_zero_of_mul nt)
    obtain ⟨r,hr,rp,nr,rl⟩ := second_nonuser hp np deg pn
    have rq : r ≠ q := by
      rintro rfl
      exact rl (by rw [map_mul,ql,zero_mul])
    obtain ⟨D,hD,dD⟩ := common r hr nr
    have ez := zt r hr rp rq
    rw [map_mul] at ez rl
    have zr := (mul_eq_zero.mp ez).resolve_right (right_ne_zero_of_mul rl)
    have zD := map_dvd (valAt r) dD
    rw [zr, zero_dvd_iff] at zD
    exact hD.2.1 zD
  let jet (u : (ℝ × ℝ × ℝ)) (z : (ℝ × ℝ)) (P : (MvPolynomial (Fin 2) ℝ)) : ℝ :=
    u.2.1 * valAt z (pderiv 0 P) - u.1 * valAt z (pderiv 1 P)
  have jet_mul (u : (ℝ × ℝ × ℝ)) (z : (ℝ × ℝ)) (P Q : (MvPolynomial (Fin 2) ℝ)) :
      jet u z (P*Q) = jet u z P * valAt z Q + valAt z P * jet u z Q := by
    unfold jet
    simp only [pderiv_mul,map_add,map_mul]
    ring
  have jet_sub (u : (ℝ × ℝ × ℝ)) (z : (ℝ × ℝ)) (P Q : (MvPolynomial (Fin 2) ℝ)) :
      jet u z (P-Q) = jet u z P - jet u z Q := by
    unfold jet
    simp only [map_sub]
    ring
  have jet_form (u v : (ℝ × ℝ × ℝ)) (z : (ℝ × ℝ)) :
      jet u z (form v) = u.2.1 * v.1 - u.1 * v.2.1 := by
    simp [jet,form,pderiv_X,valAt]
  have jet_scalar (u : (ℝ × ℝ × ℝ)) (z : (ℝ × ℝ)) (c : ℝ) (P : (MvPolynomial (Fin 2) ℝ)) :
      jet u z (C c * P) = c * jet u z P := by
    simp only [jet,pderiv_C_mul,map_mul,show valAt z (C c) = c by simp [valAt]]
    ring
  have line_dvd_form {u v : (ℝ × ℝ × ℝ)} {z : (ℝ × ℝ)}
      (hg : proper u) (hu : through u z) (hv : through v z)
      (hd : u.2.1 * v.1 - u.1 * v.2.1 = 0) :
      form u ∣ form v := by
    have ex : ∃ c : ℝ, v.1 = c*u.1 ∧ v.2.1 = c*u.2.1 := by
      rcases hg with h|h
      · refine ⟨v.1/u.1,(div_mul_cancel₀ _ h).symm,?_⟩
        field_simp
        nlinarith
      refine ⟨v.2.1/u.2.1,?_,(div_mul_cancel₀ _ h).symm⟩
      field_simp
      nlinarith
    obtain ⟨c,a,b⟩ := ex
    have e : v.2.2 = c*u.2.2 := by
      unfold through at hu hv
      rw [a,b] at hv
      linear_combination hv - c*hu
    refine ⟨C c, ?_⟩
    unfold form
    rw [a,b,e,map_mul,map_mul,map_mul]
    ring
  have nonuser_jet {X Y : Finset (ℝ × ℝ)} {n d : ℕ} {F : (MvPolynomial (Fin 2) ℝ)}
      (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
      (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
      (hc : Y.card = (d+2)*(d+1)/2 + 1)
      {p q z : (ℝ × ℝ)} {u : (ℝ × ℝ × ℝ)} {A B : (MvPolynomial (Fin 2) ℝ)}
      (hp : p ∈ Y) (hq : q ∈ Y) (ne : p ≠ q) (np : ¬ CanSep d Y p) (nq : ¬ CanSep d Y q)
      (ha : Separates n X p A) (hb : Separates n X q B)
      (fz : valAt z F = 0) (jf : jet u z F = 0) (ja : jet u z A = 0) :
      jet u z B = 0 := by
    obtain ⟨T,dt,nt,zt⟩ := pair_curve h nf df hy hc hp hq ne.symm nq
    let a := valAt p (F*T) / valAt p A
    let G := F*T - C a*A
    have gd : G.totalDegree ≤ n := by
      refine (totalDegree_sub ..).trans (max_le ?_ ?_)
      · exact (totalDegree_mul ..).trans ((Nat.add_le_add_left dt _).trans df)
      exact (totalDegree_mul ..).trans (by simpa using ha.1)
    have gz (y : (ℝ × ℝ)) (yx : y ∈ X) (n : y ≠ q) : valAt y G = 0 := by
      unfold G
      rw [map_sub,map_mul (valAt y) (C a),show valAt y (C a) = a by simp [valAt]]
      by_cases e : y = p
      · subst y; exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha.2.1).symm
      rw [ha.2.2 y yx e,mul_zero,sub_zero,map_mul]
      by_cases yy : valAt y F = 0
      · rw [yy,zero_mul]
      rw [zt y ((hy y).mpr ⟨yx,yy⟩) e n,mul_zero]
    have ng : valAt q G ≠ 0 := by
      unfold G
      rw [map_sub,map_mul (valAt q) (C a),ha.2.2 _ ((hy q).mp hq).1 ne.symm,mul_zero,
        sub_zero,map_mul]
      apply mul_ne_zero ((hy q).mp hq).2
      intro eq
      apply np
      refine ⟨T,dt,nt,?_⟩
      intro y yy ee
      by_cases e : y = q
      · subst y; exact eq
      exact zt y yy ee e
    let b := valAt q B / valAt q G
    have eq : B = C b * G := by
      refine sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)
      · refine (totalDegree_sub ..).trans (max_le hb.1 ?_)
        exact (totalDegree_mul ..).trans (by simpa using gd)
      intro y yx
      rw [map_sub,map_mul,show valAt y (C b) = b by simp [valAt]]
      by_cases yy : y = q
      · subst y
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ ng).symm
      rw [hb.2.2 y yx yy,gz y yx yy,mul_zero,sub_self]
    rw [eq,jet_scalar]
    unfold G
    rw [jet_sub,jet_mul,jet_scalar,jf,fz,ja]
    ring
  have sep_of_cover {Y : Finset (ℝ × ℝ)} {n : ℕ} {p : (ℝ × ℝ)} (hp : p ∈ Y)
      (L : Fin n → (ℝ × ℝ × ℝ)) (cov : ∀ y ∈ Y, (∃ i, through (L i) y) ↔ y ≠ p) :
      Separates n Y p (∏ i, form (L i)) := by
    refine ⟨(totalDegree_finsetProd univ (fun i => form (L i))).trans ?_,?_,?_⟩
    · simpa using (sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => form_degree (L i)))
    · rw [map_prod]
      apply prod_ne_zero_iff.mpr
      intro i _ e
      exact ((cov p hp).mp ⟨i,(form_through ..).mp e⟩) rfl
    intro y hy ne
    obtain ⟨i,hi⟩ := (cov y hy).mpr ne
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through ..).mpr hi)
  have simple_hits {X : Finset (ℝ × ℝ)} {u : (ℝ × ℝ × ℝ)} {p : (ℝ × ℝ)}
      (g : proper u) (hu : (lineSet X u).card = 7) (hp : ¬ through u p)
      {L : Fin 7 → (ℝ × ℝ × ℝ)} (good : ∀ j, proper (L j))
      (cover : ∀ y ∈ X, (∃ j, through (L j) y) ↔ y ≠ p)
      (nom : ∀ j, lineSet X (L j) ≠ lineSet X u) :
      (∀ j, ∃ y ∈ lineSet X u, through (L j) y) ∧
      ∀ z ∈ lineSet X u, ∃! j, through (L j) z := by
    let S := lineSet X u
    have sel (y : ↥S) : ∃ j, through (L j) y.val := by
      obtain ⟨hy,huy⟩ := mem_filter.mp y.property
      apply (cover y.val hy).mpr
      rintro he
      exact hp (he ▸ huy)
    choose f hf using sel
    have one (j : Fin 7) (x y : ↥S) (a : through (L j) x.val) (b : through (L j) y.val) :
        x = y := by
      have h1 : IsLine X (lineSet X (L j)) := ⟨_,good j,rfl⟩
      have h2 : IsLine X S := ⟨_,g,rfl⟩
      have h := overlap h1 h2 (nom j)
      apply Subtype.ext
      exact card_le_one.mp h x.val
        (mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp x.property).1,a⟩,x.property⟩) y.val
        (mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp y.property).1,b⟩,y.property⟩)
    have inj : Function.Injective f := by
      intro x y hxy
      exact one (f x) x y (hf x) (by rw [hxy];exact hf y)
    have sur := ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj,by simpa [S] using hu⟩).2
    constructor
    · intro j
      obtain ⟨x,rfl⟩ := sur j
      exact ⟨x.val,x.property,hf x⟩
    intro z hz
    let t : ↥S := ⟨z,hz⟩
    refine ⟨f t,hf t,?_⟩
    intro j hj
    obtain ⟨x,rfl⟩ := sur j
    exact congrArg f (one (f x) x t (hf x) hj)
  have nonuser_omits_carriers {X : Finset (ℝ × ℝ)} (Q : Fin 3 → (ℝ × ℝ × ℝ))
      (properQ : ∀ i, proper (Q i))
      (rich : ∀ i, (lineSet X (Q i)).card = 7)
      (inj : Function.Injective fun i => lineSet X (Q i))
      (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1)))
      {p : (ℝ × ℝ)} (hp : p ∈ offCarriers X Q)
      (hn : ¬ CanSep 4 (offCarriers X Q) p)
      {L : Fin 7 → (ℝ × ℝ × ℝ)} (good : ∀ j, proper (L j))
      (cover : ∀ y ∈ X, (∃ j, through (L j) y) ↔ y ≠ p) :
      ∀ i j, lineSet X (L j) ≠ lineSet X (Q i) := by
    let used (i : Fin 3) := ∃ j, lineSet X (L j) = lineSet X (Q i)
    have force (i k : Fin 3) (d : Disjoint (lineSet X (Q i)) (lineSet X (Q k)))
        (hk : used k) : used i := by
      by_contra hu
      have hits := (simple_hits (properQ i) (rich i) ((mem_offCarriers.mp hp).2 i)
        good cover (not_exists.mp hu)).1
      obtain ⟨j,hj⟩ := hk
      obtain ⟨y,hy,ly⟩ := hits j
      apply disjoint_left.mp d hy
      rw [← hj]
      exact mem_filter.mpr ⟨(mem_filter.mp hy).1,ly⟩
    intro i j he
    have h1 : used 1 := by
      by_cases e : i = 1
      · subst i; exact ⟨j,he⟩
      exact force 1 i (missing i e).symm ⟨j,he⟩
    have allused (k : Fin 3) : used k := by
      by_cases e : k = 1
      · subst k; exact h1
      exact force k 1 (missing k e) h1
    obtain ⟨R,_,cov⟩ := remove_trace_factors inj good cover allused
    exact hn ⟨_,sep_of_cover hp R cov⟩
  have nonuser_tangent {X : Finset (ℝ × ℝ)} (h : IsGC 7 X) (Q : Fin 3 → (ℝ × ℝ × ℝ))
      (properQ : ∀ i, proper (Q i))
      (rich : ∀ i, (lineSet X (Q i)).card = 7)
      (inj : Function.Injective fun i => lineSet X (Q i))
      (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1)))
      {z : (ℝ × ℝ)} (hz : z ∈ lineSet X (Q 0)) {p : (ℝ × ℝ)}
      (hp : p ∈ offCarriers X Q) (np : ¬ CanSep 4 (offCarriers X Q) p) :
      ∃ (u : (ℝ × ℝ × ℝ)) (R : (MvPolynomial (Fin 2) ℝ)), proper u ∧ through u z ∧
        (∀ i, lineSet X u ≠ lineSet X (Q i)) ∧ valAt z R ≠ 0 ∧
          Separates 7 X p (form u * R) := by
    obtain ⟨hpX,hpQ⟩ := mem_offCarriers.mp hp
    obtain ⟨L,good,cov⟩ := h.2 p hpX
    have nom := nonuser_omits_carriers Q properQ rich inj missing hp np good cov
    have uniq := (simple_hits (properQ 0) (rich 0) (hpQ 0) good cov (nom 0)).2 z hz
    obtain ⟨i,hi,hu⟩ := uniq
    let R := ∏ j ∈ univ.erase i, form (L j)
    refine ⟨L i,R,good i,hi,fun k => nom k i,?_,?_⟩
    · unfold R
      rw [map_prod]
      apply prod_ne_zero_iff.mpr
      intro j hj e
      exact (mem_erase.mp hj).1 (hu j ((form_through ..).mp e))
    unfold R
    rw [mul_prod_erase _ (fun j => form (L j)) (mem_univ i)]
    exact sep_of_cover hpX L cov
  have off_three_card {X : Finset (ℝ × ℝ)} (h : IsGC 7 X) (Q : Fin 3 → (ℝ × ℝ × ℝ))
      (properQ : ∀ i, proper (Q i))
      (rich : ∀ i, (lineSet X (Q i)).card = 7)
      (inj : Function.Injective fun i => lineSet X (Q i))
      (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1)))
      {z : (ℝ × ℝ)} (h0 : z ∈ lineSet X (Q 0)) (h2 : z ∈ lineSet X (Q 2)) :
      (offCarriers X Q).card = 16 := by
    let A := lineSet X (Q 0)
    let B := lineSet X (Q 1)
    let D := lineSet X (Q 2)
    have U : univ.biUnion (fun i => lineSet X (Q i)) = (A ∪ D) ∪ B := by
      ext y
      simp only [mem_biUnion,mem_univ,true_and,mem_union]
      constructor
      · rintro ⟨i,hy⟩
        fin_cases i
        · exact Or.inl (Or.inl hy)
        · exact Or.inr hy
        · exact Or.inl (Or.inr hy)
      rintro ((ha|hd)|hb)
      · exact ⟨0,ha⟩
      · exact ⟨2,hd⟩
      · exact ⟨1,hb⟩
    have sub : (A ∪ D) ∪ B ⊆ X := by
      rw [← U]
      intro y hy
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
      exact (mem_filter.mp hj).1
    have di : Disjoint (A ∪ D) B := disjoint_union_left.mpr
      ⟨missing 0 (by decide),missing 2 (by decide)⟩
    have ha : IsLine X A := ⟨_,properQ 0,rfl⟩
    have hd : IsLine X D := ⟨_,properQ 2,rfl⟩
    have i : (A ∩ D).card = 1 :=
      Nat.le_antisymm (overlap ha hd (fun e => (by decide : (0:Fin 3) ≠ 2) (inj e)))
        (card_pos.mpr ⟨z,mem_inter.mpr ⟨h0,h2⟩⟩)
    have tot := card_union_add_card_inter A D
    have aq : A.card = 7 := rich 0
    have bq : B.card = 7 := rich 1
    have dq : D.card = 7 := rich 2
    unfold offCarriers
    rw [U,card_sdiff_of_subset sub,card_union_of_disjoint di,h.1]
    omega
  have missing_transitive {X : Finset (ℝ × ℝ)} (h : IsGC 7 X) (Q : Fin 3 → (ℝ × ℝ × ℝ))
      (properQ : ∀ i, proper (Q i))
      (rich : ∀ i, (lineSet X (Q i)).card = 7)
      (inj : Function.Injective fun i => lineSet X (Q i))
      (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1))) :
      Disjoint (lineSet X (Q 0)) (lineSet X (Q 2)) := by
    apply disjoint_left.mpr
    intro z h0 h2
    let Y := offCarriers X Q
    let F := ∏ i, form (Q i)
    have nf : F ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => form_ne_zero (properQ i))
    have df : F.totalDegree + 4 ≤ 7 := by
      have deg : F.totalDegree ≤ 3 := by
        refine (totalDegree_finsetProd univ (fun i => form (Q i))).trans ?_
        simpa using (sum_le_sum (s := (univ : Finset (Fin 3))) (fun i _ => form_degree (Q i)))
      omega
    have hy (y : (ℝ × ℝ)) : y ∈ Y ↔ y ∈ X ∧ valAt y F ≠ 0 := by
      simp [Y,F,mem_offCarriers,map_prod,prod_ne_zero_iff,form_through]
    have hc : Y.card = (4+2)*(4+1)/2 + 1 :=
      off_three_card h Q properQ rich inj missing h0 h2
    obtain ⟨p,hp,np⟩ := exists_nonuser (Y := Y) (d := 4) (by omega)
    obtain ⟨u,R,g,hz,miss,nz,sep⟩ := nonuser_tangent h Q properQ rich inj missing h0 hp np
    have u0 := (form_through _ _).mpr hz
    have z0 := (form_through _ _).mpr (mem_filter.mp h0).2
    have z2 := (form_through _ _).mpr (mem_filter.mp h2).2
    have fz : valAt z F = 0 := by unfold F;rw [Fin.prod_univ_three,map_mul,map_mul,z0];ring
    have jf : jet u z F = 0 := by
      unfold F
      rw [Fin.prod_univ_three,jet_mul,jet_mul,map_mul,z0,z2]
      ring
    have ju : jet u z (form u * R) = 0 := by
      rw [jet_mul,jet_form,u0]
      ring
    have nup : valAt p (form u) ≠ 0 := by
      have hn := sep.2.1
      rw [map_mul] at hn
      exact left_ne_zero_of_mul hn
    have du : (form u).totalDegree = 1 := by
      have d := form_degree u
      by_contra ne
      have e := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
      apply nup
      rw [e] at u0 ⊢
      simpa only [valAt,aeval_C] using u0
    have dv : form u ∣ F := by
      apply common_linear_factor h nf df hy hc du
      intro q hq nq
      by_cases eq : p = q
      · subst q; exact ⟨_,sep,dvd_mul_right ..⟩
      obtain ⟨v,S,_,vz,_,ns,sq⟩ := nonuser_tangent h Q properQ rich inj missing h0 hq nq
      have jv := nonuser_jet h nf df hy hc hp hq eq np nq sep sq fz jf ju
      rw [jet_mul,jet_form,(form_through _ _).mpr vz,zero_mul,add_zero] at jv
      have d := line_dvd_form g hz vz ((mul_eq_zero.mp jv).resolve_right ns)
      exact ⟨_,sq,dvd_mul_of_dvd_left d _⟩
    have uu : (lineSet X u).Nonempty := ⟨z,mem_filter.mpr ⟨(mem_filter.mp h0).1,hz⟩⟩
    obtain ⟨i,e⟩ := trace_factor uu (mt (form_through ..).mpr nup)
      (mem_offCarriers.mp hp).2 dv
    exact miss i e.symm
  let SevenTrace (X A : Finset (ℝ × ℝ)) : Prop := IsLine X A ∧ A.card = 7
  let MissEq (A B : Finset (ℝ × ℝ)) : Prop := A = B ∨ Disjoint A B
  have trans_gc7 {X A B D : Finset (ℝ × ℝ)} (h : IsGC 7 X)
      (ha : SevenTrace X A) (hb : SevenTrace X B) (hd : SevenTrace X D)
      (ea : MissEq A B) (ed : MissEq B D) : MissEq A D := by
    by_cases ab : A = B
    · subst B; exact ed
    by_cases bd : B = D
    · subst D; exact ea
    by_cases ad : A = D
    · exact Or.inl ad
    have dab := ea.resolve_left ab
    have dbd := ed.resolve_left bd
    obtain ⟨⟨a,ga,ta⟩,ca⟩ := ha
    obtain ⟨⟨b,gb,tb⟩,cb⟩ := hb
    obtain ⟨⟨d,gd,td⟩,cd⟩ := hd
    let Q : Fin 3 → (ℝ × ℝ × ℝ) := ![a,b,d]
    have qa : lineSet X (Q 0) = A := ta.symm
    have qb : lineSet X (Q 1) = B := tb.symm
    have qd : lineSet X (Q 2) = D := td.symm
    have g (i : Fin 3) : proper (Q i) := by fin_cases i <;> assumption
    have seven (i : Fin 3) : (lineSet X (Q i)).card = 7 := by
      fin_cases i
      · exact (congrArg Finset.card qa).trans ca
      · exact (congrArg Finset.card qb).trans cb
      · exact (congrArg Finset.card qd).trans cd
    have inj : Function.Injective fun i => lineSet X (Q i) := by
      intro i j e
      change lineSet X (Q i) = lineSet X (Q j) at e
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact False.elim (ab (qa.symm.trans (e.trans qb)))
        | exact False.elim (ab (qa.symm.trans (e.symm.trans qb)))
        | exact False.elim (bd (qb.symm.trans (e.trans qd)))
        | exact False.elim (bd (qb.symm.trans (e.symm.trans qd)))
        | exact False.elim (ad (qa.symm.trans (e.trans qd)))
        | exact False.elim (ad (qa.symm.trans (e.symm.trans qd)))
    have missing (i : Fin 3) (ne : i ≠ 1) :
        Disjoint (lineSet X (Q i)) (lineSet X (Q 1)) := by
      rw [qb]
      fin_cases i
      · exact qa.symm ▸ dab
      · exact (ne rfl).elim
      · exact qd.symm ▸ dbd.symm
    have m := missing_transitive h Q g seven inj missing
    rw [qa,qd] at m
    exact Or.inr m
  exact trans_gc7 h (A:=A) (B:=B) (D:=D) ⟨ha,ca⟩ ⟨hb,cb⟩ ⟨hd,cd⟩ (.inr ab) (.inr bd)
end GM4S

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  let P:=Finset (ℝ×ℝ)
  let U:=fun A:Finset P=>A.biUnion id
  ∀X:P,IsGC 7 X→
  let L:=fun l:P=>∃u:ℝ×ℝ×ℝ,
  (u.1≠0∨u.2.1≠0)∧l=X.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
  (∀l,L l→l.card≤7)→
  (∀D:Finset P,(∀l∈D,L l)→D.card≤4→(U D).card≤25)→
  let M:=fun R:Finset P=>X \ U R
  ∀G:Finset (Finset P),G.card=3→
  (∀R,R∈G ↔ (∀l∈R,L l)∧R.card=5∧(U R).card=30)→
  (∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
  (∀R∈G,∀l∈R,5≤(l \ U (R.erase l)).card)→
  (∀R∈G,IsGC 2 (M R)∧∀l,L l→(l∩M R).card≤3)→
  let Z:=X \ G.biUnion M
  Z.card=18→
  (∀l,L l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card - 5)≤l.card)→
  (∀R∈G,∀Q∈G,R≠Q→
  (∑x∈U Q,((R.filter fun l=>x∈l).card - 1))+
  (∑x∈U R,((Q.filter fun l=>x∈l).card - 1))+
  ((R ×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→
  (∑R∈G,∑l∈R,l.card)≤93→
  (∀R∈G,(∑l∈R,l.card)≤32)→
  let c:=fun x (S:Finset P)=>
  S.card=7∧(∀l∈S,L l)∧U S=X.erase x
  (∀x∈Z,∀S,c x S→∀R∈G,∀l∈S∩R,
  6≤l.card∧(l∩Z).card+l.card=10∧∀Q∈G,Q≠R→(l∩U Q).card=5)→
  (∀x∈Z,∀S,c x S→∀R∈G,(S∩R).card≤1)→
  let T:=X.powerset.filter L
  let n:=fun k:ℕ=>(T.filter fun l=>l.card=k).card
  2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623∧
  (∀B,G.biUnion id⊆B→B⊆T.filter (fun l=>5≤l.card)→
  let v:=fun x=>(B.filter fun l=>x∈l).card
  (∑x∈X,(3*(v x*v x)+11*v x-50))+50+3*B.card≤3*(B.card*B.card))→
  (∀i r:ℕ,i≤1→ r≤1→126+126*i≤18*r+∑l∈T,if l∈G.biUnion id then
  (if l.card=6 then 1 else if l.card=7 then 5 else 0)*(l.card+i-4-r)
  else (if l.card=4 then 3 else if l.card=5 then 4 else if l.card=6 then 7 else if l.card=7 then 11 else 0)*(l.card+i-4))→
  let E:=T.filter fun l=>l.card=7
  let e:=(E\G.biUnion id).card
  let d:=fun p=>(E.filter fun l=>p∈l).card
  (∀a∈E,∀b∈E,∀c∈E,b≠c→Disjoint a b→¬ Disjoint a c)→
  (∀R∈G,2*(R∩E).card+26≤∑l∈R,l.card)→
  (∀R∈G,(R∩E).card=3→
    ∃a∈R∩E,∃b∈R∩E,a≠b∧Disjoint a b)→
  (∀R∈G,let k:=(E \ R).card
    let p:=∑x∈M R,d x*(d x - 1)
    8*k+(if 7≤k then 2 else 0)≤p+30∧4*k≤p+12)→
  e≤3→E.card≤7→
  (e=3→E.card≤6∧
    (E.card=6→∀R∈G,(R∩E).card=1))→False

def H2 : Prop :=
  let P:=Finset (ℝ×ℝ)
  let U:=fun A:Finset P=>A.biUnion id
  ∀X:P,IsGC 7 X→
  let L:=fun l:P=>∃u:ℝ×ℝ×ℝ,
  (u.1≠0∨u.2.1≠0)∧l=X.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
  (∀l,L l→l.card≤7)→
  (∀D:Finset P,(∀l∈D,L l)→D.card≤4→(U D).card≤25)→
  let M:=fun R:Finset P=>X \ U R
  ∀G:Finset (Finset P),G.card=3→
  (∀R,R∈G ↔ (∀l∈R,L l)∧R.card=5∧(U R).card=30)→
  (∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
  (∀R∈G,∀l∈R,5≤(l \ U (R.erase l)).card)→
  (∀R∈G,IsGC 2 (M R)∧∀l,L l→(l∩M R).card≤3)→
  let Z:=X \ G.biUnion M
  Z.card=18→
  (∀l,L l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card - 5)≤l.card)→
  (∀R∈G,∀Q∈G,R≠Q→
  (∑x∈U Q,((R.filter fun l=>x∈l).card - 1))+
  (∑x∈U R,((Q.filter fun l=>x∈l).card - 1))+
  ((R ×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→
  (∑R∈G,∑l∈R,l.card)≤93→
  (∀R∈G,(∑l∈R,l.card)≤32)→
  let c:=fun x (S:Finset P)=>
  S.card=7∧(∀l∈S,L l)∧U S=X.erase x
  (∀x∈Z,∀S,c x S→∀R∈G,∀l∈S∩R,
  6≤l.card∧(l∩Z).card+l.card=10∧∀Q∈G,Q≠R→(l∩U Q).card=5)→
  (∀x∈Z,∀S,c x S→∀R∈G,(S∩R).card≤1)→
  let T:=X.powerset.filter L
  let n:=fun k:ℕ=>(T.filter fun l=>l.card=k).card
  2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623∧
  (∀B,G.biUnion id⊆B→B⊆T.filter (fun l=>5≤l.card)→
  let v:=fun x=>(B.filter fun l=>x∈l).card
  (∑x∈X,(3*(v x*v x)+11*v x-50))+50+3*B.card≤3*(B.card*B.card))→
  (∀i r:ℕ,i≤1→ r≤1→126+126*i≤18*r+∑l∈T,if l∈G.biUnion id then
  (if l.card=6 then 1 else if l.card=7 then 5 else 0)*(l.card+i-4-r)
  else (if l.card=4 then 3 else if l.card=5 then 4 else if l.card=6 then 7 else if l.card=7 then 11 else 0)*(l.card+i-4))→
  let E:=T.filter fun l=>l.card=7
  let e:=(E\G.biUnion id).card
  let d:=fun p=>(E.filter fun l=>p∈l).card
  (∀a∈E,∀b∈E,∀c∈E,b≠c→Disjoint a b→¬ Disjoint a c)→
  (∀R∈G,2*(R∩E).card+26≤∑l∈R,l.card)→
  (∀R∈G,(R∩E).card=3→
    ∃a∈R∩E,∃b∈R∩E,a≠b∧Disjoint a b)→
  (∀R∈G,let k:=(E \ R).card
    let p:=∑x∈M R,d x*(d x - 1)
    8*k+(if 7≤k then 2 else 0)≤p+30∧4*k≤p+12)→
  E.card=8→e=1→
  (∃R∈G,(R∩E).card=3∧∀Q∈G,Q≠R→(Q∩E).card=2)→False

def H3 : Prop :=
  let P:=Finset (ℝ×ℝ)
  let U:=fun A:Finset P=>A.biUnion id
  ∀X:P,IsGC 7 X→
  let L:=fun l:P=>∃u:ℝ×ℝ×ℝ,
  (u.1≠0∨u.2.1≠0)∧l=X.filter fun p=>u.1*p.1+u.2.1*p.2+u.2.2=0
  (∀l,L l→l.card≤7)→
  (∀D:Finset P,(∀l∈D,L l)→D.card≤4→(U D).card≤25)→
  let M:=fun R:Finset P=>X \ U R
  ∀G:Finset (Finset P),G.card=3→
  (∀R,R∈G ↔ (∀l∈R,L l)∧R.card=5∧(U R).card=30)→
  (∀R∈G,∀Q∈G,R≠Q→Disjoint R Q∧Disjoint (M R) (M Q))→
  (∀R∈G,∀l∈R,5≤(l \ U (R.erase l)).card)→
  (∀R∈G,IsGC 2 (M R)∧∀l,L l→(l∩M R).card≤3)→
  let Z:=X \ G.biUnion M
  Z.card=18→
  (∀l,L l→(l∩Z).card+(G.filter fun R=>l∉R).card*(l.card - 5)≤l.card)→
  (∀R∈G,∀Q∈G,R≠Q→
  (∑x∈U Q,((R.filter fun l=>x∈l).card - 1))+
  (∑x∈U R,((Q.filter fun l=>x∈l).card - 1))+
  ((R ×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→
  (∑R∈G,∑l∈R,l.card)≤93→
  (∀R∈G,(∑l∈R,l.card)≤32)→
  let c:=fun x (S:Finset P)=>
  S.card=7∧(∀l∈S,L l)∧U S=X.erase x
  (∀x∈Z,∀S,c x S→∀R∈G,∀l∈S∩R,
  6≤l.card∧(l∩Z).card+l.card=10∧∀Q∈G,Q≠R→(l∩U Q).card=5)→
  (∀x∈Z,∀S,c x S→∀R∈G,(S∩R).card≤1)→
  let T:=X.powerset.filter L
  let n:=fun k:ℕ=>(T.filter fun l=>l.card=k).card
  2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623∧
  (∀B,G.biUnion id⊆B→B⊆T.filter (fun l=>5≤l.card)→
  let v:=fun x=>(B.filter fun l=>x∈l).card
  (∑x∈X,(3*(v x*v x)+11*v x-50))+50+3*B.card≤3*(B.card*B.card))→
  (∀i r:ℕ,i≤1→ r≤1→126+126*i≤18*r+∑l∈T,if l∈G.biUnion id then
  (if l.card=6 then 1 else if l.card=7 then 5 else 0)*(l.card+i-4-r)
  else (if l.card=4 then 3 else if l.card=5 then 4 else if l.card=6 then 7 else if l.card=7 then 11 else 0)*(l.card+i-4))→
  let E:=T.filter fun l=>l.card=7
  let e:=(E\G.biUnion id).card
  let d:=fun p=>(E.filter fun l=>p∈l).card
  (∀a∈E,∀b∈E,∀c∈E,b≠c→Disjoint a b→¬ Disjoint a c)→
  (∀R∈G,2*(R∩E).card+26≤∑l∈R,l.card)→
  (∀R∈G,(R∩E).card=3→
    ∃a∈R∩E,∃b∈R∩E,a≠b∧Disjoint a b)→
  (∀R∈G,let k:=(E \ R).card
    let p:=∑x∈M R,d x*(d x - 1)
    8*k+(if 7≤k then 2 else 0)≤p+30∧4*k≤p+12)→
  E.card=8→e=2→
  (∀R∈G,(R∩E).card=2)→False

open Finset
set_option maxHeartbeats 9000000 in
theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro smaller high middle X gc ln cap flat low M G three fam disj priv short Z zs core pair total per
    cover used one T n rich fees ext
  let E := T.filter fun l => l.card=7
  let val (u : (ℝ × ℝ × ℝ)) (p : (ℝ × ℝ)) : ℝ := u.1*p.1 + u.2.1*p.2 + u.2.2

  let Ln (X l : (Finset (ℝ × ℝ))) := ∃ u : (ℝ × ℝ × ℝ), (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => val u p = 0
  let U (R : (Finset (Finset (ℝ × ℝ)))) : (Finset (ℝ × ℝ)) := R.biUnion id

  have lineSub {X L : (Finset (ℝ × ℝ))} (h : Ln X L) : L ⊆ X := by
    obtain ⟨_,_,rfl⟩ := h
    exact filter_subset _ _

  have lineMeet {X L K : (Finset (ℝ × ℝ))} (h : Ln X L) (g : Ln X K) (ne : L ≠ K) : (L ∩ K).card ≤ 1 := by
    obtain ⟨u,hu,rfl⟩ := h
    obtain ⟨v,hv,rfl⟩ := g
    apply card_le_one.mpr
    intro p hp q hq
    by_contra dif
    obtain ⟨hp1,hp2⟩ := mem_inter.mp hp
    obtain ⟨hq1,hq2⟩ := mem_inter.mp hq
    have a := (mem_filter.mp hp1).2
    have b := (mem_filter.mp hp2).2
    have c := (mem_filter.mp hq1).2
    have d := (mem_filter.mp hq2).2
    apply ne
    ext z
    rw [mem_filter,mem_filter]
    exact and_congr_right fun _ =>
      ⟨OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u := u) (v := v) (z := z)
        hu dif a c b d,
       OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u := v) (v := u) (z := z)
        hv dif b d a c⟩

  have lineRestrict {X L : (Finset (ℝ × ℝ))} (h : Ln X L) {Y : (Finset (ℝ × ℝ))} (sub : Y ⊆ X) : Ln Y (L ∩ Y) := by
    obtain ⟨u,hu,rfl⟩ := h
    refine ⟨u,hu,?_⟩
    ext p
    simp only [mem_inter,mem_filter]
    exact ⟨fun t => ⟨t.2,t.1.2⟩,fun t => ⟨⟨sub t.1,t.2⟩,t.1⟩⟩

  have inU {L : (Finset (ℝ × ℝ))} {R : (Finset (Finset (ℝ × ℝ)))} {x : (ℝ × ℝ)} (h : L ∈ R) (hx : x ∈ L) : x ∈ U R := mem_biUnion.mpr ⟨L,h,hx⟩

  let degE (E : (Finset (Finset (ℝ × ℝ)))) (p : (ℝ × ℝ)) := (E.filter fun l => p ∈ l).card
  let pairE (E : (Finset (Finset (ℝ × ℝ)))) (p : (ℝ × ℝ)) := degE E p * (degE E p - 1)

  have union_pair {Y A B C : (Finset (ℝ × ℝ))} (size : Y.card = 6)
      (a : A ⊆ Y) (b : B ⊆ Y) (c : C ⊆ Y)
      (ca : A.card = 3) (cb : B.card = 3) (cc : C.card = 3)
      (ab : (A ∩ B).card ≤ 1) (bc : (B ∩ C).card ≤ 1) (ca' : (C ∩ A).card ≤ 1) :
      (A ∩ B).card = 1 ∧ (∀ z ∈ A ∩ B, z ∉ C) ∧ (A \ (B ∪ C)).card = 1 := by
    have ss := card_le_card (union_subset a (union_subset b c))
    have u := card_union_add_card_inter A (B ∪ C)
    have v := card_union_add_card_inter B C
    have w := card_union_add_card_inter (A ∩ B) (A ∩ C)
    have m := card_sdiff_add_card_inter A (B ∪ C)
    rw [inter_union_distrib_left] at u m
    rw [inter_comm] at ca'
    refine ⟨by omega,?_,by omega⟩
    intro z hz h
    have pos : 0 < ((A ∩ B) ∩ (A ∩ C)).card :=
      card_pos.mpr ⟨z,mem_inter.mpr ⟨hz,mem_inter.mpr ⟨(mem_inter.mp hz).1,h⟩⟩⟩
    omega

  let Sides (Y : (Finset (ℝ × ℝ))) (T : (Finset (Finset (ℝ × ℝ)))) : Prop := ∀ l ∈ T, Ln Y l ∧ l.card = 3

  have inc_ge {Y : (Finset (ℝ × ℝ))} {S : (Finset (Finset (ℝ × ℝ)))} (sz : ∀ l ∈ S, 2 ≤ (l ∩ Y).card) :
      2 * S.card ≤ ∑ p ∈ Y, degE S p := by
    have h := sum_le_sum sz
    unfold degE
    rw [ThreePairBudget.occ]
    rw [sum_const,smul_eq_mul,mul_comm] at h
    exact h

  have slope (n : ℕ) : 4*n ≤ n*(n-1)+6 := by
    by_cases h : n ≤ 4
    · interval_cases n <;> decide
    have m := Nat.mul_le_mul_left n (show 4 ≤ n-1 by omega)
    rw [mul_comm n 4] at m
    omega

  have slope_strong (n : ℕ) (h : n ≤ 1 ∨ 4 ≤ n) : 4*n+2 ≤ n*(n-1)+6 := by
    by_cases l : n ≤ 4
    · interval_cases n <;> first | decide | omega
    have m := Nat.mul_le_mul_left n (show 4 ≤ n-1 by omega)
    rw [mul_comm n 4] at m
    omega

  have points {Y : (Finset (ℝ × ℝ))} {S : (Finset (Finset (ℝ × ℝ)))} (size : Y.card = 6) :
      4 * (∑ p ∈ Y, degE S p) ≤ (∑ p ∈ Y, pairE S p)+36 := by
    have h := sum_le_sum (s := Y) (fun p _ => slope (degE S p))
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,size] at h
    exact h

  have points_extra {Y : (Finset (ℝ × ℝ))} {S : (Finset (Finset (ℝ × ℝ)))} (size : Y.card = 6) (W : (Finset (ℝ × ℝ))) (sub : W ⊆ Y)
      (strong : ∀ p ∈ W, degE S p ≤ 1 ∨ 4 ≤ degE S p) :
      4 * (∑ p ∈ Y, degE S p) + 2*W.card ≤ (∑ p ∈ Y, pairE S p)+36 := by
    have step (p) (_hp : p ∈ Y) : 4*degE S p + (if p ∈ W then 2 else 0) ≤ pairE S p+6 := by
      split
      · exact slope_strong _ (strong p ‹_›)
      rw [add_zero]
      exact slope _
    have h := sum_le_sum step
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
        inter_eq_right.mpr sub,sum_const,sum_const,smul_eq_mul,smul_eq_mul,size,mul_comm W.card] at h
    exact h

  have pencil_all {X Y : (Finset (ℝ × ℝ))} {S T : (Finset (Finset (ℝ × ℝ)))} (sy : Y.card = 6) (sub : Y ⊆ X)
      (ls : ∀ e ∈ S, Ln X e) (ss : ∀ e ∈ S, (e ∩ Y).card = 2)
      (sides : Sides Y T) (p) (hp : p ∈ Y) :
      degE S p + 2 * degE T p ≤ 5 := by
    refine ThreePairBudget.pencil sy hp (fun l hl k hk ne =>
      lineMeet (ls l hl) (ls k hk) ne) (fun l hl k hk ne =>
      lineMeet (sides l hl).1 (sides k hk).1 ne) ?_ ss ?_
    · intro e he b hb
      have ne : e ∩ Y ≠ b := by
        intro h
        have t := ss e he
        rw [h,(sides b hb).2] at t
        contradiction
      have t := lineMeet (lineRestrict (ls e he) sub) (sides b hb).1 ne
      rwa [inter_assoc,inter_eq_right.mpr (lineSub (sides b hb).1)] at t
    intro b hb
    rw [inter_eq_left.mpr (lineSub (sides b hb).1),(sides b hb).2]

  have pencil_sum {Y : (Finset (ℝ × ℝ))} {S T : (Finset (Finset (ℝ × ℝ)))} (sides : Sides Y T) (st : T.card = 3)
      (ss : ∀ e ∈ S, (e ∩ Y).card = 2) :
      (∑ p ∈ Y, (degE S p + 2 * degE T p)) = 2*S.card+18 := by
    have ts (t) (ht : t ∈ T) : (t ∩ Y).card = 3 := by
      rw [inter_eq_left.mpr (lineSub (sides t ht).1),(sides t ht).2]
    unfold degE
    rw [sum_add_distrib,← mul_sum,ThreePairBudget.occ,ThreePairBudget.occ,sum_congr rfl ss,
      sum_congr rfl ts,sum_const,sum_const,smul_eq_mul,smul_eq_mul,st]
    omega

  have all_twos {X Y : (Finset (ℝ × ℝ))} {S T : (Finset (Finset (ℝ × ℝ)))} (sy : Y.card = 6) (sub : Y ⊆ X)
      (ls : ∀ e ∈ S, Ln X e) (ss : ∀ e ∈ S, (e ∩ Y).card = 2)
      (sides : Sides Y T) (st : T.card = 3) :
      S.card ≤ 6 ∧ (S.card = 6 → ∀ p ∈ Y, degE S p + 2 * degE T p = 5) ∧
      8*S.card ≤ (∑ p ∈ Y, pairE S p)+30 := by
    have bound := pencil_all sy sub ls ss sides
    have eq := pencil_sum sides st ss
    have cap := sum_le_sum bound
    rw [eq,sum_const,smul_eq_mul,sy] at cap
    refine ⟨by omega, fun s => (sum_eq_sum_iff_of_le bound).mp (by
      rw [eq,sum_const,smul_eq_mul,sy];omega),?_⟩
    have pay (p) (hp : p ∈ Y) : 4*degE S p + 2*degE T p ≤ pairE S p+8 := by
      have t := bound p hp
      unfold pairE
      generalize degE S p = n at *
      have small : n ≤ 5 := by omega
      interval_cases n <;> omega
    have tot := sum_le_sum pay
    have lo := inc_ge (fun e he => (ss e he).ge)
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,sy] at tot
    rw [sum_add_distrib,← mul_sum] at eq
    omega

  have triangle_pair {Y : (Finset (ℝ × ℝ))} {a b c : (Finset (ℝ × ℝ))} (sy : Y.card = 6) (la : Ln Y a) (lb : Ln Y b) (lc : Ln Y c)
      (ca : a.card = 3) (cb : b.card = 3) (cc : c.card = 3)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      ∃ x ∈ Y, ∃ y ∈ Y, x ∈ b ∧ x ∈ c ∧ x ∉ a ∧ y ∈ a ∧ y ∉ b ∧ y ∉ c := by
    obtain ⟨bc1,out,_⟩ := union_pair sy (lineSub lb) (lineSub lc) (lineSub la) cb cc ca
      (lineMeet lb lc bc) (lineMeet lc la ac.symm) (lineMeet la lb ab)
    have ca1 := (union_pair sy (lineSub la) (lineSub lb) (lineSub lc) ca cb cc
      (lineMeet la lb ab) (lineMeet lb lc bc) (lineMeet lc la ac.symm)).2.2
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (b ∩ c).card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (a \ (b ∪ c)).card by omega)
    have s := mem_sdiff.mp hy
    exact ⟨x,(lineSub lb) (mem_inter.mp hx).1,y,(lineSub la) s.1,(mem_inter.mp hx).1,(mem_inter.mp hx).2,
      out _ hx,s.1,fun h => s.2 (mem_union_left _ h),fun h => s.2 (mem_union_right _ h)⟩

  have lone_triple {X Y : (Finset (ℝ × ℝ))} {S T : (Finset (Finset (ℝ × ℝ)))} (sy : Y.card = 6) (sub : Y ⊆ X)
      (ls : ∀ e ∈ S, Ln X e) (ts : Sides Y T) (st : 3 ≤ T.card)
      {a : (Finset (ℝ × ℝ))} (ha : a ∈ S) (ca : (a ∩ Y).card = 3) (at' : a ∩ Y ∈ T)
      (ss : ∀ e ∈ S.erase a, (e ∩ Y).card = 2) :
      8*S.card + (if 7 ≤ S.card then 2 else 0) ≤ (∑ p ∈ Y, pairE S p)+30 := by
    let U := S.erase a
    have ur : U.card = S.card-1 := card_erase_of_mem ha
    have su : ∀ e ∈ U, Ln X e := fun e he => ls e (mem_of_mem_erase he)
    have ct : 2 ≤ (T.erase (a ∩ Y)).card := by rw [card_erase_of_mem at']; omega
    obtain ⟨I,subI,eqI⟩ := exists_subset_card_eq ct
    obtain ⟨b,c,bc,rfl⟩ := card_eq_two.mp eqI
    have hb := mem_erase.mp (subI (show b ∈ ({b,c} : (Finset (Finset (ℝ × ℝ)))) by simp))
    have hc := mem_erase.mp (subI (show c ∈ ({b,c} : (Finset (Finset (ℝ × ℝ)))) by simp))
    obtain ⟨x,hx,y,hy,xb,xc,xa,ya,yb,yc⟩ := triangle_pair sy (lineRestrict (ls a ha) sub)
      (ts b hb.2).1 (ts c hc.2).1 ca (ts b hb.2).2 (ts c hc.2).2 hb.1.symm hc.1.symm bc
    let J : (Finset (Finset (ℝ × ℝ))) := {a ∩ Y,b,c}
    have js : J.card = 3 := card_eq_three.mpr ⟨a ∩ Y,b,c,hb.1.symm,hc.1.symm,bc,rfl⟩
    have jt : J ⊆ T := insert_subset at' (insert_subset hb.2 (singleton_subset_iff.mpr hc.2))
    have sides : Sides Y J := fun e h => ts e (jt h)
    obtain ⟨cap,exact',_⟩ := all_twos sy sub su ss sides js
    have add (z : (ℝ × ℝ)) : degE S z = degE U z + (if z ∈ a then 1 else 0) := by
      unfold degE
      conv_lhs => rw [card_filter,← sum_erase_add _ _ ha]
      rw [card_filter]
    have lo : degE S x ≤ 1 := by
      have other : x ∉ a := fun h => xa (mem_inter.mpr ⟨h,hx⟩)
      have bd := pencil_all sy sub su ss sides x hx
      have two : 2 ≤ degE J x := by
        have i : ({b,c} : (Finset (Finset (ℝ × ℝ)))) ⊆ J.filter (fun e => x ∈ e) := by
          refine insert_subset (mem_filter.mpr ⟨?_,xb⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨?_,xc⟩)) <;> simp [J]
        have := card_le_card i
        rw [card_pair bc] at this
        exact this
      rw [add x,if_neg other]
      omega
    have incidence : (∑ z ∈ Y, degE S z) = U.card*2+3 := by
      unfold degE
      rw [ThreePairBudget.occ,← sum_erase_add _ _ ha,sum_congr rfl ss,sum_const,smul_eq_mul,ca]
    by_cases big : 7 ≤ S.card
    · have t := exact' (by omega) y hy
      have one : degE J y = 1 := by
        unfold degE
        rw [show (J.filter fun e => y ∈ e) = {a ∩ Y} by
          ext l; simp only [J,mem_filter,mem_insert,mem_singleton]; grind only,card_singleton]
      have ge : 4 ≤ degE S y := by rw [add y,if_pos (mem_inter.mp ya).1]; omega
      have n : x ≠ y := fun h => xa (h.symm ▸ ya)
      have high := points_extra (S := S) sy {x,y} (insert_subset hx (singleton_subset_iff.mpr hy))
        (by
          intro z hz
          rcases mem_insert.mp hz with rfl | e
          · exact .inl lo
          rw [mem_singleton] at e
          exact .inr (e.symm ▸ ge))
      rw [card_pair n] at high
      rw [if_pos big]
      omega
    have high := points_extra (S := S) sy {x} (singleton_subset_iff.mpr hx)
      (fun z hz => .inl ((mem_singleton.mp hz).symm ▸ lo))
    rw [card_singleton] at high
    rw [if_neg big]
    omega

  have floor_local {X Y : (Finset (ℝ × ℝ))} {S T : (Finset (Finset (ℝ × ℝ)))} (sy : Y.card = 6) (sub : Y ⊆ X)
      (ls : ∀ e ∈ S, Ln X e) (hit : ∀ e ∈ S, 2 ≤ (e ∩ Y).card)
      (ts : Sides Y T) (st : 3 ≤ T.card)
      (tri : ∀ e ∈ S, 3 ≤ (e ∩ Y).card → (e ∩ Y).card = 3 ∧ e ∩ Y ∈ T) :
      8*S.card + (if 7 ≤ S.card then 2 else 0) ≤ (∑ p ∈ Y, pairE S p)+30 := by
    by_cases many : 2*S.card + 2 ≤ ∑ p ∈ Y, degE S p
    · have h := points (S := S) sy
      split <;> omega
    rw [show (∑ p ∈ Y, degE S p) = ∑ e ∈ S, (e ∩ Y).card from ThreePairBudget.occ S Y] at many
    by_cases all : ∀ e ∈ S, (e ∩ Y).card = 2
    · obtain ⟨J,hj,cj⟩ := exists_subset_card_eq st
      obtain ⟨cap,_,bd⟩ := all_twos sy sub ls all (show Sides Y J from fun l h => ts l (hj h)) cj
      rw [if_neg (by omega : ¬ 7 ≤ S.card)]
      omega
    push Not at all
    obtain ⟨a,ha,an⟩ := all
    obtain ⟨ca,ta⟩ := tri a ha (by have := hit a ha;omega)
    refine lone_triple sy sub ls ts st ha ca ta ?_
    intro e he
    by_contra ne
    have h := hit e (mem_of_mem_erase he)
    have more := sum_lt_sum (s := S.erase a)
      (fun l hl => hit l (mem_of_mem_erase hl)) ⟨e,he,by omega⟩
    rw [sum_const,smul_eq_mul,card_erase_of_mem ha] at more
    rw [← sum_erase_add _ _ ha,ca] at many
    omega

  have family (R) (r : R ∈ G) : (∀ l ∈ R, Ln X l) ∧ R.card = 5 ∧ (U R).card = 30 := (fam R).mp r
  have seven (l) (h : l ∈ E) : Ln X l ∧ l.card = 7 :=
    ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have small (R) (r : R ∈ G) : ∀ l, Ln X l → (l ∩ M R).card ≤ 3 := (short R r).2
  have linked {A B C : (Finset (ℝ × ℝ))} (aa : A.card = 7) (bb : B.card = 7) (cc : C.card = 7)
      (ab : ¬ Disjoint A B) (ac : ¬ Disjoint A C) :
      (A ∪ B ∪ C).card ≤ 19 := by
    have bc : ¬ Disjoint (A ∪ B) C := fun h => ac (h.mono_left subset_union_left)
    have s := card_union_add_card_inter A B
    have t := card_union_add_card_inter (A ∪ B) C
    have u := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp ab)
    have v := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp bc)
    omega

  have no_fork {A B C : (Finset (ℝ × ℝ))} (a : A ∈ E) (b : B ∈ E) (c : C ∈ E) (bc : B ≠ C)
      (ab : Disjoint A B) : ¬ Disjoint A C := by
    intro ac
    have d : Disjoint B C := (GM4S.triple (A:=B) (B:=A) (D:=C) gc
      (seven B b).1 (seven A a).1 (seven C c).1 (seven B b).2 (seven A a).2
      (seven C c).2 ab.symm ac).resolve_left bc
    exact flat A B C (seven A a).1 (seven B b).1 (seven C c).1
      (seven A a).2 (seven B b).2 (seven C c).2 ab ac d

  have union19 {T : (Finset (Finset (ℝ × ℝ)))} (h : T ⊆ E) (n : T.card = 3) : (U T).card ≤ 19 := by
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp n
    have ha := h (show a ∈ ({a,b,c} : (Finset (Finset (ℝ × ℝ)))) by simp)
    have hb := h (show b ∈ ({a,b,c} : (Finset (Finset (ℝ × ℝ)))) by simp)
    have hc := h (show c ∈ ({a,b,c} : (Finset (Finset (ℝ × ℝ)))) by simp)
    have sa := (seven _ ha).2
    have sb := (seven _ hb).2
    have sc := (seven _ hc).2
    rw [show U {a,b,c} = a ∪ b ∪ c by ext; simp [U]]
    by_cases e : Disjoint a b
    · have t := linked sc sa sb (fun x => no_fork ha hb hc bc e x.symm)
        (fun x => no_fork hb ha hc ac e.symm x.symm)
      rwa [show a ∪ b ∪ c = c ∪ a ∪ b by ext;simp;tauto]
    by_cases f : Disjoint a c
    · have t := linked sb sa sc (fun x => e x.symm)
        (fun x => no_fork hc ha hb ab f.symm x.symm)
      rwa [union_comm a b]
    exact linked sa sb sc e f

  have weight {R : (Finset (Finset (ℝ × ℝ)))} (r : R ∈ G) :
      2*(R ∩ E).card + 26 ≤ ∑ l ∈ R, l.card := by
    obtain ⟨_,w,sz⟩ := family R r
    have base : 30 ≤ ∑ l ∈ R, l.card := by rw [← sz];exact card_biUnion_le
    have eq : (∑ l ∈ R ∩ E, l.card) = (R ∩ E).card * 7 := by
      rw [sum_congr rfl (fun l h => (seven l (mem_inter.mp h).2).2),sum_const,smul_eq_mul]
    have sub : R ∩ E ⊆ R := inter_subset_left
    have n := card_le_card sub
    have lo (l) (h : l ∈ R \ (R ∩ E)) : 5 ≤ l.card :=
      (priv R r l (mem_sdiff.mp h).1).trans (card_le_card sdiff_subset)
    have oth := sum_le_sum lo
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub] at oth
    have add := sum_sdiff sub (f := fun l => l.card)
    have hi := per R r
    by_cases three : (R ∩ E).card = 3
    · have low := union19 (show R ∩ E ⊆ E from inter_subset_right) three
      have incl : U R ⊆ U (R ∩ E) ∪ U (R \ (R ∩ E)) := by
        intro x hx
        obtain ⟨l,h,k⟩ := mem_biUnion.mp hx
        by_cases g : l ∈ R ∩ E
        · exact mem_union_left _ (inU g k)
        exact mem_union_right _ (inU (mem_sdiff.mpr ⟨h,g⟩) k)
      have c := (card_le_card incl).trans (card_union_le ..)
      have d : (U (R \ (R ∩ E))).card ≤ ∑ l ∈ R \ (R ∩ E), l.card := card_biUnion_le
      omega
    omega

  have local_pay {R : (Finset (Finset (ℝ × ℝ)))} (r : R ∈ G) :
      8*(E \ R).card + (if 7 ≤ (E \ R).card then 2 else 0) ≤
        (∑ p ∈ M R, pairE E p)+30 ∧
      4*(E \ R).card ≤ (∑ p ∈ M R, pairE E p)+12 := by
    obtain ⟨ls,w,us⟩ := family R r
    have non (l) (hl : l ∈ R) : l.Nonempty :=
      card_pos.mp (by have h := (priv R r l hl).trans (card_le_card sdiff_subset);omega)
    let B := (M R).powerset.filter fun l => Ln (M R) l ∧ l.card=3
    have three : 3 ≤ B.card :=
      (OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.residual gc R w us ls non).2.2.1.1
    have sub : U R ⊆ X := biUnion_subset.mpr fun l hl => (lineSub (ls l hl))
    have size : (M R).card = 6 := by change (X \ U R).card = 6; rw [card_sdiff_of_subset sub,us,gc.1]
    have hit (l) (h : l ∈ E \ R) : 2 ≤ (l ∩ M R).card := by
      obtain ⟨le,lr⟩ := mem_sdiff.mp h
      obtain ⟨ll,l7⟩ := seven l le
      have count : (l ∩ U R).card ≤ 5 := by
        have incl : l ∩ U R ⊆ R.biUnion (fun t => l ∩ t) := by
          intro p hp
          obtain ⟨a,b⟩ := mem_inter.mp hp
          obtain ⟨q,qh,pq⟩ := mem_biUnion.mp b
          exact mem_biUnion.mpr ⟨q,qh,mem_inter.mpr ⟨a,pq⟩⟩
        calc
          _ ≤ _ := card_le_card incl
          _ ≤ ∑ t ∈ R, (l ∩ t).card := card_biUnion_le
          _ ≤ ∑ _t ∈ R, 1 := sum_le_sum fun t th =>
            lineMeet ll (ls t th) (fun e => lr (e.symm ▸ th))
          _ = 5 := by simp [w]
      have diff : l ∩ M R = l \ U R := by
        ext p
        simp only [M,mem_inter,mem_sdiff]
        exact ⟨fun b => ⟨b.1,b.2.2⟩,fun b => ⟨b.1,(lineSub ll) b.1,b.2⟩⟩
      rw [diff]
      have := card_sdiff_add_card_inter l (U R)
      omega
    have inc : (∑ p ∈ M R, pairE (E \ R) p) ≤ ∑ p ∈ M R, pairE E p := by
      refine sum_le_sum fun p _ => ?_
      have l : degE (E \ R) p ≤ degE E p := card_le_card (filter_subset_filter _ sdiff_subset)
      exact Nat.mul_le_mul l (Nat.sub_le_sub_right l _)
    constructor
    · refine (floor_local (T := B) size sdiff_subset
        (fun l h => (seven l (mem_sdiff.mp h).1).1) hit
        (fun l h => (mem_filter.mp h).2) three ?_).trans (Nat.add_le_add_right inc 30)
      intro l h hl
      have line := (seven l (mem_sdiff.mp h).1).1
      have eq := Nat.le_antisymm (small R r l line) hl
      exact ⟨eq,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
        lineRestrict line sdiff_subset,eq⟩⟩
    have price (p : (ℝ × ℝ)) : 2*degE (E \ R) p ≤ pairE (E \ R) p+2 := by
      unfold pairE
      generalize degE (E \ R) p = n
      by_cases h : n ≤ 2
      · interval_cases n <;> decide
      have m := Nat.mul_le_mul_left n (show 2 ≤ n-1 by omega)
      rw [mul_comm n 2] at m
      omega
    have pay := sum_le_sum (s := M R) (fun p _ => price p)
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,size] at pay
    have := inc_ge hit
    omega

  have limiting (e : (E \ G.biUnion id).card ≤ 3) :
      E.card ≤ 8 ∧ ((E \ G.biUnion id).card = 3 →
      E.card ≤ 6 ∧ (E.card = 6 → ∀ R ∈ G, (R ∩ E).card = 1)) := by
    let n := fun R => (R ∩ E).card
    let k := fun R => (E \ R).card
    let pen := fun R => if 7 ≤ k R then 2 else 0
    let m := fun R => ∑ p ∈ M R, pairE E p
    let c := (E \ G.biUnion id).card
    have dis : (G : Set (Finset (Finset (ℝ × ℝ)))).PairwiseDisjoint (M) := fun R r Q q n => (disj R r Q q n).2
    have mx : G.biUnion (M) ⊆ X := biUnion_subset.mpr fun _ _ => sdiff_subset
    have bound := ThreePairBudget.ordered (fun l h => (lineSub (seven l h).1))
      (fun l h t ht ne => lineMeet (seven l h).1 (seven t ht).1 ne)
    have low := sum_le_sum_of_subset (f := pairE E) mx
    rw [sum_biUnion dis] at low
    have cap : ∑ R ∈ G, m R ≤ E.card*(E.card-1) :=
      low.trans ((Nat.le_add_right _ _).trans bound)
    have nsum : (∑ R ∈ G, n R)+c = E.card := by
      have eq : G.biUnion (fun R => R ∩ E) = E ∩ G.biUnion id := by
        ext l
        simp only [mem_biUnion,mem_inter,id_eq]
        exact ⟨fun ⟨R,r,h,w⟩ => ⟨w,R,r,h⟩,fun ⟨w,R,r,h⟩ => ⟨R,r,h,w⟩⟩
      have count := card_sdiff_add_card_inter E (G.biUnion id)
      rw [← eq,card_biUnion (show (G : Set (Finset (Finset (ℝ × ℝ)))).PairwiseDisjoint (fun R => R ∩ E) from
        fun R r Q q ne => (disj R r Q q ne).1.mono inter_subset_left inter_subset_left)] at count
      exact (Nat.add_comm _ _).trans count
    have count (R : (Finset (Finset (ℝ × ℝ)))) : n R + k R = E.card := by
      unfold n k
      rw [inter_comm,add_comm,card_sdiff_add_card_inter]
    have ksum := sum_congr (show G = G from rfl) (fun R _ => count R)
    rw [sum_add_distrib,sum_const,smul_eq_mul,three] at ksum
    have zsum := sum_le_sum (fun R r => weight r)
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,three] at zsum
    have total := total
    have max : (∑ R ∈ G, n R) ≤ 7 := by unfold n; omega
    have price (R) (r : R ∈ G) : 8*k R + pen R ≤ m R + 30 := (local_pay r).1
    have flow := sum_le_sum price
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,three] at flow
    have small : E.card ≤ 10 := by unfold c at nsum; omega
    have top : E.card ≤ 8 := by
      by_contra! big
      have step (R : (Finset (Finset (ℝ × ℝ)))) (r : R ∈ G) : 32 ≤ (∑ l ∈ R, l.card) + pen R := by
        have u := weight r
        have base : 30 ≤ ∑ l ∈ R, l.card := by
          rw [← (family R r).2.2]; exact card_biUnion_le
        have ix := count R
        unfold pen
        unfold n at ix
        split <;> omega
      have pay := sum_le_sum step
      rw [sum_const,smul_eq_mul,three,sum_add_distrib] at pay
      have n : E.card = 9 ∨ E.card = 10 := by omega
      rcases n with t|t <;> rw [t] at cap <;> omega
    constructor
    · exact top
    intro ex
    have ex' : c = 3 := ex
    have six : E.card ≤ 6 := by
      by_contra! big
      have n : E.card = 7 ∨ E.card = 8 := by omega
      rcases n with t|t <;> rw [t] at cap <;> omega
    refine ⟨six,?_⟩
    intro sixeq
    rw [sixeq] at cap
    have tight := (sum_eq_sum_iff_of_le price).mp (by
      rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,three]; omega)
    have once (R) (r : R ∈ G) : n R ≤ 1 := by
      have pp := tight R r
      have q : 4*k R ≤ m R+12 := (local_pay r).2
      have j := count R
      unfold pen at pp
      rw [if_neg (by omega : ¬7 ≤ k R)] at pp
      omega
    exact (sum_eq_sum_iff_of_le once).mp (by rw [sum_const,smul_eq_mul,three];omega)

  let Clash (G : Finset (Finset (Finset (ℝ × ℝ)))) : Prop :=
    ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
      (∑ p ∈ U Q, ((R.filter fun l => p ∈ l).card-1)) ≤ 1

  have plain {R : (Finset (Finset (ℝ × ℝ)))} (r : R ∈ G) : 30 ≤ ∑ l ∈ R, l.card := by
    rw [← (family R r).2.2]
    exact card_biUnion_le

  have no_triple {R : (Finset (Finset (ℝ × ℝ)))} {A B C : (Finset (ℝ × ℝ))} (cl : Clash G) (r : R ∈ G) (a : A ∈ R) (b : B ∈ R) (c : C ∈ R)
      (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) (x : (ℝ × ℝ)) (xa : x ∈ A)
      (xb : x ∈ B) (xc : x ∈ C) : False := by
    have xx := lineSub ((family _ r).1 _ a) xa
    have t : ∃ Q ∈ G, Q ≠ R ∧ x ∈ U Q := by
      obtain ⟨Q,P,qp,eq⟩ := card_eq_two.mp
        (show (G.erase R).card = 2 by rw [card_erase_of_mem r,three])
      obtain ⟨qr,q⟩ := mem_erase.mp (show Q ∈ G.erase R by rw [eq];simp)
      obtain ⟨pr,p⟩ := mem_erase.mp (show P ∈ G.erase R by rw [eq];simp)
      by_cases h : x ∈ U Q
      · exact ⟨Q,q,qr,h⟩
      exact ⟨P,p,pr,Classical.byContradiction fun e => disjoint_left.mp (disj _ q _ p qp).2
        (mem_sdiff.mpr ⟨xx,h⟩) (mem_sdiff.mpr ⟨xx,e⟩)⟩
    obtain ⟨Q,q,qr,xq⟩ := t
    let f := fun p : (ℝ × ℝ) => (R.filter fun l => p ∈ l).card-1
    have high : f x ≤ 1 := (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) xq).trans
      (cl R r Q q qr.symm)
    have incl : ({A,B,C} : (Finset (Finset (ℝ × ℝ)))) ⊆ R.filter fun l => x ∈ l :=
      insert_subset (mem_filter.mpr ⟨a,xa⟩) (insert_subset (mem_filter.mpr ⟨b,xb⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨c,xc⟩)))
    have low := card_le_card incl
    rw [show ({A,B,C} : (Finset (Finset (ℝ × ℝ)))).card = 3 from card_eq_three.mpr ⟨A,B,C,ab,ac,bc,rfl⟩] at low
    unfold f at high
    omega

  have has_partner {R : (Finset (Finset (ℝ × ℝ)))} (cl : Clash G) (r : R ∈ G) (three : (R ∩ E).card = 3) :
      ∃ a ∈ R ∩ E, ∃ b ∈ R ∩ E, a ≠ b ∧ Disjoint a b := by
    by_contra! bad
    obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp three
    obtain ⟨ar,ae⟩ := mem_inter.mp (show a ∈ R ∩ E by rw [eq]; simp)
    obtain ⟨br,be⟩ := mem_inter.mp (show b ∈ R ∩ E by rw [eq]; simp)
    obtain ⟨cr,ce⟩ := mem_inter.mp (show c ∈ R ∩ E by rw [eq]; simp)
    have sa := (seven _ ae).2
    have sb := (seven _ be).2
    have sc := (seven _ ce).2
    have kab := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (bad a (mem_inter.mpr ⟨ar,ae⟩) b (mem_inter.mpr ⟨br,be⟩) ab))
    have kac := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (bad a (mem_inter.mpr ⟨ar,ae⟩) c (mem_inter.mpr ⟨cr,ce⟩) ac))
    have kbc := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (bad b (mem_inter.mpr ⟨br,be⟩) c (mem_inter.mpr ⟨cr,ce⟩) bc))
    have ds : Disjoint (a ∩ c) (b ∩ c) :=
      disjoint_left.mpr fun x hx hy => no_triple cl r ar br cr ab ac bc x
        (mem_inter.mp hx).1 (mem_inter.mp hy).1 (mem_inter.mp hy).2
    have low : (U (R ∩ E)).card ≤ 18 := by
      rw [eq,show U {a,b,c} = a ∪ b ∪ c by ext;simp [U]]
      have t := card_union_add_card_inter a b
      have u := card_union_add_card_inter (a ∪ b) c
      rw [show (a ∪ b) ∩ c = a ∩ c ∪ b ∩ c by ext; simp;tauto,card_union_of_disjoint ds] at u
      omega
    have eq : (∑ l ∈ R ∩ E, l.card) = (R ∩ E).card * 7 := by
      rw [sum_congr rfl (fun l h => (seven l (mem_inter.mp h).2).2),sum_const,smul_eq_mul]
    have sub : R ∩ E ⊆ R := inter_subset_left
    have add := sum_sdiff sub (f := fun l => l.card)
    have incl : U R ⊆ U (R ∩ E) ∪ U (R \ (R ∩ E)) := by
      intro x hx
      obtain ⟨l,h,k⟩ := mem_biUnion.mp hx
      by_cases g : l ∈ R ∩ E
      · exact mem_union_left _ (inU g k)
      exact mem_union_right _ (inU (mem_sdiff.mpr ⟨h,g⟩) k)
    have c := (card_le_card incl).trans (card_union_le ..)
    have d : (U (R \ (R ∩ E))).card ≤ ∑ l ∈ R \ (R ∩ E), l.card := card_biUnion_le
    have sz := (family _ r).2.2
    have hi := per _ r
    omega

  have eight (cl : Clash G) (big : E.card = 8)
      (e : (E \ G.biUnion id).card ≤ 3) :
      (E \ G.biUnion id).card = 1 ∨
      ((E \ G.biUnion id).card = 2 ∧ ∀ R ∈ G, (R ∩ E).card = 2) := by
    let n := fun R => (R ∩ E).card
    let k := fun R => (E \ R).card
    let pen := fun R => if 7 ≤ k R then 2 else 0
    let m := fun R => ∑ p ∈ M R, pairE E p
    let c := (E \ G.biUnion id).card
    have dis : (G : Set (Finset (Finset (ℝ × ℝ)))).PairwiseDisjoint (M) := fun R r Q q n => (disj R r Q q n).2
    have mx : G.biUnion (M) ⊆ X := biUnion_subset.mpr fun _ _ => sdiff_subset
    have bound := ThreePairBudget.ordered (fun l h => (lineSub (seven l h).1))
      (fun l h t ht ne => lineMeet (seven l h).1 (seven t ht).1 ne)
    have low := sum_le_sum_of_subset (f := pairE E) mx
    rw [sum_biUnion dis] at low
    have cap : ∑ R ∈ G, m R ≤ E.card*(E.card-1) :=
      low.trans ((Nat.le_add_right _ _).trans bound)
    have nsum : (∑ R ∈ G, n R)+c = E.card := by
      have eq : G.biUnion (fun R => R ∩ E) = E ∩ G.biUnion id := by
        ext l
        simp only [mem_biUnion,mem_inter,id_eq]
        exact ⟨fun ⟨R,r,h,w⟩ => ⟨w,R,r,h⟩,fun ⟨w,R,r,h⟩ => ⟨R,r,h,w⟩⟩
      have count := card_sdiff_add_card_inter E (G.biUnion id)
      rw [← eq,card_biUnion (show (G : Set (Finset (Finset (ℝ × ℝ)))).PairwiseDisjoint (fun R => R ∩ E) from
        fun R r Q q ne => (disj R r Q q ne).1.mono inter_subset_left inter_subset_left)] at count
      exact (Nat.add_comm _ _).trans count
    have count (R : (Finset (Finset (ℝ × ℝ)))) : n R + k R = E.card := by
      unfold n k
      rw [inter_comm,add_comm,card_sdiff_add_card_inter]
    have ksum := sum_congr (show G = G from rfl) (fun R _ => count R)
    rw [sum_add_distrib,sum_const,smul_eq_mul,three] at ksum
    have zsum := sum_le_sum (fun R r => weight r)
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,three] at zsum
    have total := total
    have max : (∑ R ∈ G, n R) ≤ 7 := by unfold n; omega
    have price (R) (r : R ∈ G) : 8*k R + pen R ≤ m R + 30 := (local_pay r).1
    have flow := sum_le_sum price
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,three] at flow
    have n3 := (limiting e).2
    by_cases one : c = 1
    · exact Or.inl one
    have two : c = 2 := by unfold c at *; omega
    refine Or.inr ⟨two,?_⟩
    have pairless (p : 2 ≤ ∑ R ∈ G, pen R) (a : (Finset (ℝ × ℝ))) (ae : a ∈ E)
        (b : (Finset (ℝ × ℝ))) (be : b ∈ E) (ab : a ≠ b) : ¬Disjoint a b := by
      intro h
      let f := fun l : (Finset (ℝ × ℝ)) => ((E.erase l).filter (Disjoint l)).card
      have hit : 0 < f a := card_pos.mpr
        ⟨b,mem_filter.mpr ⟨mem_erase.mpr ⟨ab.symm,be⟩,h⟩⟩
      have pos := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) ae
      have strong : (∑ R ∈ G, m R) + (∑ l ∈ E, f l) ≤ E.card * (E.card - 1) :=
        (Nat.add_le_add_right low _).trans bound
      rw [big] at strong
      omega
    have no3 (R) (r : R ∈ G) : n R ≤ 2 := by
      by_contra! bigR
      have u := weight r
      have t := per _ r
      have nr : (R ∩ E).card = 3 := by unfold n at bigR;omega
      obtain ⟨a,ae,b,be,ab,d⟩ := has_partner cl r nr
      apply pairless _ a (mem_inter.mp ae).2 b (mem_inter.mp be).2 ab d
      by_contra! lowP
      have each (Q) (q : Q ∈ G) : 2 ≤ n Q := by
        have le := single_le_sum (f:=pen) (fun _ _ => Nat.zero_le _) q
        have eq := count Q
        unfold pen at le lowP
        split at le <;> omega
      have l := sum_lt_sum each ⟨R,r,bigR⟩
      rw [sum_const,smul_eq_mul,three] at l
      omega
    exact (sum_eq_sum_iff_of_le no3).mp (by rw [sum_const,smul_eq_mul,three];omega)

  have profile (big : E.card = 8) (one : (E \ G.biUnion id).card = 1) :
      ∃ R ∈ G, (R ∩ E).card = 3 ∧ ∀ Q ∈ G, Q ≠ R → (Q ∩ E).card = 2 := by
    let n := fun R => (R ∩ E).card
    let c := (E \ G.biUnion id).card
    have nsum : (∑ R ∈ G, n R)+c = E.card := by
      have eq : G.biUnion (fun R => R ∩ E) = E ∩ G.biUnion id := by
        ext l
        simp only [mem_biUnion,mem_inter,id_eq]
        exact ⟨fun ⟨R,r,h,w⟩ => ⟨w,R,r,h⟩,fun ⟨w,R,r,h⟩ => ⟨R,r,h,w⟩⟩
      have count := card_sdiff_add_card_inter E (G.biUnion id)
      rw [← eq,card_biUnion (show (G : Set (Finset (Finset (ℝ × ℝ)))).PairwiseDisjoint (fun R => R ∩ E) from
        fun R r Q q ne => (disj R r Q q ne).1.mono inter_subset_left inter_subset_left)] at count
      exact (Nat.add_comm _ _).trans count
    have sum : (∑ R ∈ G, n R) = 7 := by unfold c at nsum; omega
    have exists3 : ∃ R ∈ G, n R = 3 := by
      by_contra! bad
      have each (R) (r : R ∈ G) : n R ≤ 2 := by
        have u := weight r
        have p := per _ r
        have t := bad R r
        unfold n at t ⊢
        omega
      have t := sum_le_sum each
      rw [sum_const,smul_eq_mul,three] at t
      omega
    obtain ⟨R,r,nr⟩ := exists3
    have wt := weight r
    have cost : 32 ≤ ∑ l ∈ R, l.card := by unfold n at nr;omega
    have clear (Q) (q : Q ∈ G.erase R) : n Q ≤ 2 := by
      obtain ⟨ne,g⟩ := mem_erase.mp q
      have p := weight g
      have t := total
      rw [← sum_erase_add _ _ r,← sum_erase_add _ _ (mem_erase.mpr ⟨ne,g⟩ : Q ∈ G.erase R)] at t
      have rest := sum_le_sum (s := (G.erase R).erase Q)
        (fun P h => plain (mem_of_mem_erase (mem_of_mem_erase h)))
      rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_erase.mpr ⟨ne,g⟩),
        card_erase_of_mem r,three] at rest
      unfold n
      omega
    rw [← sum_erase_add _ _ r] at sum
    have tight := (sum_eq_sum_iff_of_le clear).mp (by
      rw [sum_const,smul_eq_mul,card_erase_of_mem r,three];omega)
    exact ⟨R,r,nr,fun Q q ne => tight Q (mem_erase.mpr ⟨ne,q⟩)⟩
  have cl : Clash G := by
    intro R r Q q ne
    have e := pair R r Q q ne
    exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) e.le)
  have fork (a) (ha : a ∈ E) (b) (hb : b ∈ E) (c) (hc : c ∈ E) := no_fork ha hb hc
  have costs (R) (r : R ∈ G) := weight r
  have internal (R) (r : R ∈ G) := has_partner cl r
  have pay (R) (r : R ∈ G) := local_pay r
  obtain ⟨bound,third⟩ := limiting ext
  by_cases b : E.card ≤ 7
  · exact smaller X gc cap low G three fam disj priv short zs core pair total per used one rich fees
      fork costs internal pay ext b third
  have is8 : E.card=8 := by omega
  rcases eight cl is8 ext with h|⟨h,p⟩
  · exact high X gc cap low G three fam disj priv short zs core pair total per used one rich fees
      fork costs internal pay is8 h (profile is8 h)
  exact middle X gc cap low G three fam disj priv short zs core pair total per used one rich fees
    fork costs internal pay is8 h p

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
