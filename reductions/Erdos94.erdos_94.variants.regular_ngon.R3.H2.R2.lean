import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R3
import Mathlib

-- Credit: @kumagi
/-!
# Erdős 94: accounting for the Cauchy–Schwarz gap
See https://www.erdosproblems.com/94 (the sharp regular-polygon variant).
The pinned isosceles count is classical, cf. Lefmann and Thiele (1995).
Retain the exact variance and count witnesses on perpendicular bisectors.
Here bases and pairs of pins are ordered. An even polygon needs an
additional n² on the left of the comparison with half the dispersion.
-/

open Finset Filter EuclideanGeometry Erdos94
namespace OMA.R_Erdos94_erdos_94_variants_regular_ngon_R3_H2_R2

/-- Regular polygon lower benchmark, proved below. -/
def H1 : Prop := ∀ n : ℕ,
    (if n % 2 = 1 then (n : ℝ) ^ 2 * ((n : ℝ) - 1) / 2
      else (n : ℝ) ^ 3 / 2 - 3 * (n : ℝ) ^ 2 / 4) ≤
      ∑ u ∈ distanceSet (regularNGon n), (distanceMultiplicity (regularNGon n) u : ℝ) ^ 2

/-- Charge excess bisector witnesses to differences of pinned rows.
Empty bisectors contribute a credit of one. Only positive total
debt and a distance touching more than two thirds of n−1 vertices
require a further estimate. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℝ²,
    P.card = n → ConvexIndep (P : Set ℝ²) → ¬ Cospherical (P : Set ℝ²) →
    let d (p : ℝ²) (u : ℝ) := ∑ q ∈ P, if dist p q = u then (1 : ℝ) else 0
    let b (e : ℝ² × ℝ²) := ∑ p ∈ P, if dist p e.1 = dist p e.2 then (1 : ℝ) else 0
    (∃ u ∈ distanceSet P, (2*(n:ℝ)-2)/3 <
      ((P.filter fun p => d p u ≠ 0).card : ℝ)) →
    0 < (n : ℝ) * (∑ e ∈ P.offDiag, (b e - 1)) + (if n % 2 = 1 then 0 else (n : ℝ)^2) →
    (n : ℝ) * (∑ e ∈ P.offDiag, (b e - 1)) + (if n % 2 = 1 then 0 else (n : ℝ)^2) ≤
      (∑ u ∈ distanceSet P, ∑ p ∈ P, ∑ q ∈ P, (d p u - d q u)^2) / 2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos94.erdos_94.variants.regular_ngon.R1.H1.lean (via LTS Wiki)
-- Credit: @LordMike, shortened from @ivillar. Inlined the cosine and vertex maps.
section benchmark
open Real

lemma c_eq (n : ℕ) (hn : n ≠ 0) {x y : ℤ} (h : (x : ZMod n) = (y : ZMod n)) : (fun x : ℤ => cos (2 * Real.pi * x / n)) x = (fun x : ℤ => cos (2 * Real.pi * x / n)) y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨m, hm⟩ := h
  have hy : y = x + n * m := by linarith
  rw [hy]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have : 2 * Real.pi * ((x + n * m : ℤ) : ℝ) / n = 2 * Real.pi * x / n + (m : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp
  dsimp only
  rw [this, cos_add_int_mul_two_pi]

lemma c_neg (n : ℕ) (x : ℤ) : (fun x : ℤ => cos (2 * Real.pi * x / n)) (-x) = (fun x : ℤ => cos (2 * Real.pi * x / n)) x := by
  push_cast
  rw [show 2 * Real.pi * -(x : ℝ) / n = -(2 * Real.pi * x / n) by ring, cos_neg]


lemma dist_g (n : ℕ) (a b : ℕ) : dist ((fun k : ℕ => (!₂[cos (2 * Real.pi * k / n), sin (2 * Real.pi * k / n)] : ℝ²)) a) ((fun k : ℕ => (!₂[cos (2 * Real.pi * k / n), sin (2 * Real.pi * k / n)] : ℝ²)) b) = sqrt (2 - 2 * (fun x : ℤ => cos (2 * Real.pi * x / n)) ((a : ℤ) - b)) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp [Fin.sum_univ_two, dist_eq, sq_abs]
  have h1 := sin_sq_add_cos_sq (2 * Real.pi * a / n)
  have h2 := sin_sq_add_cos_sq (2 * Real.pi * b / n)
  rw [show 2 * Real.pi * ((a : ℝ) - b) / n = 2 * Real.pi * a / n - 2 * Real.pi * b / n by ring,
    cos_sub]
  nlinarith [h1, h2]

section counting

variable {n : ℕ} [NeZero n]

lemma dist_eq_of (a b a' b' : ZMod n) (h : a' - b' = a - b ∨ a' - b' = -(a - b)) :
    dist ((fun k : ℕ => (!₂[cos (2 * Real.pi * k / n), sin (2 * Real.pi * k / n)] : ℝ²)) a'.val) ((fun k : ℕ => (!₂[cos (2 * Real.pi * k / n), sin (2 * Real.pi * k / n)] : ℝ²)) b'.val) = dist ((fun k : ℕ => (!₂[cos (2 * Real.pi * k / n), sin (2 * Real.pi * k / n)] : ℝ²)) a.val) ((fun k : ℕ => (!₂[cos (2 * Real.pi * k / n), sin (2 * Real.pi * k / n)] : ℝ²)) b.val) := by
  rw [dist_g, dist_g]
  congr 3
  rcases h with h | h
  · apply c_eq n (NeZero.ne n)
    push_cast
    simp only [ZMod.natCast_zmod_val]
    exact h
  · rw [← c_neg n ((a.val : ℤ) - b.val)]
    apply c_eq n (NeZero.ne n)
    push_cast
    simp only [ZMod.natCast_zmod_val]
    rw [h]

lemma g_inj (a b : ZMod n) (h : (fun k : ℕ => (!₂[cos (2 * Real.pi * k / n), sin (2 * Real.pi * k / n)] : ℝ²)) a.val = (fun k : ℕ => (!₂[cos (2 * Real.pi * k / n), sin (2 * Real.pi * k / n)] : ℝ²)) b.val) : a = b := by
  have hd : dist ((fun k : ℕ => (!₂[cos (2 * Real.pi * k / n), sin (2 * Real.pi * k / n)] : ℝ²)) a.val) ((fun k : ℕ => (!₂[cos (2 * Real.pi * k / n), sin (2 * Real.pi * k / n)] : ℝ²)) b.val) = 0 := by rw [h, dist_self]
  rw [dist_g, sqrt_eq_zero'] at hd
  have hc : (fun x : ℤ => cos (2 * Real.pi * x / n)) ((a.val : ℤ) - b.val) = 1 := by
    have := cos_le_one (2 * Real.pi * (((a.val : ℤ) - b.val : ℤ) : ℝ) / n)
    linarith
  rw [cos_eq_one_iff] at hc
  obtain ⟨m, hm⟩ := hc
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [eq_div_iff hn] at hm
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have hmul : (2 * Real.pi) * ((m : ℝ) * n - ((a.val : ℝ) - b.val)) = 0 := by
    push_cast at hm
    linear_combination hm
  have hm' : (m : ℝ) * n = (a.val : ℝ) - b.val := by
    rcases mul_eq_zero.mp hmul with h1 | h1
    · exact absurd h1 h2pi
    · linarith
  have hm'' : m * (n : ℤ) = (a.val : ℤ) - b.val := by exact_mod_cast hm'
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with h1 | h1 | h1
    · nlinarith
    · exact h1
    · nlinarith
  apply ZMod.val_injective
  subst hm0
  omega

lemma card_diff_mem (A : Finset (ZMod n)) :
    (univ.filter (fun p : ZMod n × ZMod n => p.1 - p.2 ∈ A)).card = n * A.card := by
  let e : ZMod n × ZMod n ≃ ZMod n × ZMod n :=
    { toFun := fun p => (p.1, p.1 - p.2), invFun := fun p => (p.1, p.1 - p.2),
      left_inv := fun p => by simp, right_inv := fun p => by simp }
  have h : univ.filter (fun p : ZMod n × ZMod n => p.1 - p.2 ∈ A) =
      (univ ×ˢ A).map e.toEmbedding := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map, mem_product,
      Equiv.coe_toEmbedding, Prod.exists]
    constructor
    · intro hxy
      exact ⟨x, x - y, hxy, by simp [e]⟩
    · rintro ⟨a, b, hb, hab⟩
      simp only [e, Equiv.coe_fn_mk, Prod.mk.injEq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      simpa using hb
  rw [h, card_map, card_product, card_univ, ZMod.card]

lemma two_val (s : ZMod n) (h0 : s ≠ 0) (h : s = -s) : 2 * s.val = n := by
  have h2 : ((2 * s.val : ℕ) : ZMod n) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have hlt := ZMod.val_lt s
  have hpos : 0 < s.val := by
    rcases Nat.eq_zero_or_pos s.val with h' | h'
    · exact absurd ((ZMod.val_eq_zero s).mp h') h0
    · exact h'
  obtain ⟨k, hk⟩ := h2
  have hk1 : k = 1 := by
    rcases k with _ | _ | k
    · omega
    · rfl
    · nlinarith
  subst hk1
  omega

lemma card_selfneg_le :
    (univ.filter (fun s : ZMod n => s ≠ 0 ∧ s = -s)).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  have h1 := two_val a ha.1 ha.2
  have h2 := two_val b hb.1 hb.2
  apply ZMod.val_injective
  omega

lemma card_selfneg_odd (hodd : n % 2 = 1) :
    (univ.filter (fun s : ZMod n => s ≠ 0 ∧ s = -s)).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro s _ hs
  have := two_val s hs.1 hs.2
  omega

lemma regularNGon_eq : regularNGon n = univ.image (fun t : ZMod n => (fun k : ℕ => (!₂[cos (2 * Real.pi * k / n), sin (2 * Real.pi * k / n)] : ℝ²)) t.val) := by
  unfold regularNGon
  have h : (range n) = univ.image (fun t : ZMod n => t.val) := by
    ext k
    simp only [mem_range, mem_image, mem_univ, true_and]
    constructor
    · intro hk
      exact ⟨k, ZMod.val_cast_of_lt hk⟩
    · rintro ⟨t, rfl⟩
      exact ZMod.val_lt t
  rw [h, image_image]
  rfl

end counting

theorem bound (n : ℕ) [NeZero n] :
    (if n % 2 = 1 then (n : ℝ) ^ 2 * ((n : ℝ) - 1) / 2
      else (n : ℝ) ^ 3 / 2 - 3 * (n : ℝ) ^ 2 / 4) ≤
      ∑ u ∈ distanceSet (regularNGon n), (distanceMultiplicity (regularNGon n) u : ℝ) ^ 2 := by
  set P := regularNGon n with hP
  set S := P.offDiag with hS
  set f : ℝ² × ℝ² → ℝ := fun q => dist q.1 q.2 with hf
  set N : ℝ → ℕ := fun u => (S.filter (fun q => f q = u)).card with hN
  have hD : distanceSet P = S.image f := rfl
  have hm : ∀ u, (distanceMultiplicity P u : ℝ) = (N u : ℝ) / 2 := by
    intro u
    have he := even_card_offDiag_filter_dist_eq P u
    unfold distanceMultiplicity
    rw [Nat.cast_div (even_iff_two_dvd.mp he) (by norm_num)]
    norm_num
    rfl
  have hsum : ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 =
      ((∑ u ∈ S.image f, N u ^ 2 : ℕ) : ℝ) / 4 := by
    rw [hD, Nat.cast_sum, sum_div]
    apply sum_congr rfl
    intro u _
    rw [hm u]
    push_cast
    ring
  have h2 : ∑ u ∈ S.image f, N u ^ 2 = ∑ q ∈ S, N (f q) := by
    rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image f) (g := f)
      (fun q hq => mem_image_of_mem f hq) (fun q => N (f q))]
    apply sum_congr rfl
    intro u _
    rw [sum_congr rfl (fun q hq => by rw [(mem_filter.mp hq).2]),
      sum_const, smul_eq_mul, sq]
  set T := (univ : Finset (ZMod n)).offDiag with hT
  set G : ZMod n × ZMod n → ℝ² × ℝ² := fun p => ((fun k : ℕ => (!₂[cos (2 * Real.pi * k / n), sin (2 * Real.pi * k / n)] : ℝ²)) p.1.val, (fun k : ℕ => (!₂[cos (2 * Real.pi * k / n), sin (2 * Real.pi * k / n)] : ℝ²)) p.2.val) with hG
  have hGinj : Function.Injective G := by
    intro p p' h
    simp only [G, Prod.mk.injEq] at h
    exact Prod.ext (g_inj _ _ h.1) (g_inj _ _ h.2)
  have hSimg : S = T.image G := by
    ext ⟨x, y⟩
    rw [hS, mem_offDiag, hP, regularNGon_eq, mem_image, mem_image,
      mem_image]
    constructor
    · rintro ⟨⟨a, -, rfl⟩, ⟨b, -, rfl⟩, hab⟩
      refine ⟨(a, b), ?_, rfl⟩
      rw [hT, mem_offDiag]
      refine ⟨mem_univ _, mem_univ _, fun h => hab ?_⟩
      simp only at h ⊢
      rw [h]
    · rintro ⟨⟨a, b⟩, hab, he⟩
      simp only [G, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [hT, mem_offDiag] at hab
      exact ⟨⟨a, mem_univ _, rfl⟩, ⟨b, mem_univ _, rfl⟩,
        fun h => hab.2.2 (g_inj _ _ h)⟩
  have h3 : ∑ q ∈ S, N (f q) = ∑ p ∈ T, N (f (G p)) := by
    rw [hSimg, sum_image (fun p _ p' _ h => hGinj h)]
  have h4 : ∀ p ∈ T, n * ({p.1 - p.2, -(p.1 - p.2)} : Finset (ZMod n)).card ≤ N (f (G p)) := by
    intro p hp
    have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (mem_offDiag.mp hp).2.2
    rw [← card_diff_mem, ← card_image_of_injective _ hGinj]
    apply card_le_card
    intro q hq
    rw [mem_image] at hq
    obtain ⟨p', hp', rfl⟩ := hq
    rw [mem_filter] at hp'
    have hp'2 := hp'.2
    simp only [mem_insert, mem_singleton] at hp'2
    rw [mem_filter]
    constructor
    · rw [hSimg]
      apply mem_image_of_mem
      rw [hT, mem_offDiag]
      refine ⟨mem_univ _, mem_univ _, ?_⟩
      intro h
      rw [h, sub_self] at hp'2
      rcases hp'2 with h' | h'
      · exact hne h'.symm
      · exact hne (neg_eq_zero.mp h'.symm)
    · exact dist_eq_of _ _ _ _ hp'2
  have h5 : ∑ p ∈ T, ({p.1 - p.2, -(p.1 - p.2)} : Finset (ZMod n)).card +
      (T.filter (fun p => p.1 - p.2 = -(p.1 - p.2))).card = 2 * T.card := by
    rw [card_filter, ← sum_add_distrib, card_eq_sum_ones, mul_sum]
    apply sum_congr rfl
    intro p _
    by_cases h : p.1 - p.2 = -(p.1 - p.2)
    · rw [if_pos h, ← h]
      simp
    · rw [if_neg h, card_pair h]
      norm_num
  have hTc : T.card = n * n - n := by
    rw [hT, offDiag_card, card_univ, ZMod.card]
  have h6 : (T.filter (fun p => p.1 - p.2 = -(p.1 - p.2))).card =
      n * (univ.filter (fun s : ZMod n => s ≠ 0 ∧ s = -s)).card := by
    rw [← card_diff_mem]
    congr 1
    ext p
    simp only [hT, mem_filter, mem_offDiag, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨sub_ne_zero.mpr h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨sub_ne_zero.mp h1, h2⟩
  set X := ∑ p ∈ T, ({p.1 - p.2, -(p.1 - p.2)} : Finset (ZMod n)).card with hX
  set a := (univ.filter (fun s : ZMod n => s ≠ 0 ∧ s = -s)).card with ha
  have hge : n * X ≤ ∑ u ∈ S.image f, N u ^ 2 := by
    rw [h2, h3, hX, mul_sum]
    exact sum_le_sum h4
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have hXr : (X : ℝ) + n * a = 2 * ((n : ℝ) * n - n) := by
    have := h5
    rw [h6, hTc] at this
    have hc : ((X + n * a : ℕ) : ℝ) = ((2 * (n * n - n) : ℕ) : ℝ) := by rw [this]
    push_cast [Nat.cast_sub hnn] at hc
    linarith
  have hger : (n : ℝ) * X ≤ ((∑ u ∈ S.image f, N u ^ 2 : ℕ) : ℝ) := by exact_mod_cast hge
  rw [hsum]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs with hodd
  · have ha0 : a = 0 := card_selfneg_odd hodd
    rw [ha0] at hXr
    push_cast at hXr
    nlinarith
  · have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast card_selfneg_le
    nlinarith [mul_le_mul_of_nonneg_left ha1 hn0]

theorem H1_holds : H1 := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [regularNGon, distanceSet]
  have : NeZero n := ⟨hn.ne'⟩
  exact bound n
end benchmark

theorem distance_mem (P : Finset ℝ²) {p q : ℝ²} (hp : p ∈ P) (hq : q ∈ P) :
    dist p q ∈ distanceSet P ↔ p ≠ q := by
  constructor
  · rintro h rfl
    obtain ⟨⟨x,y⟩,hxy,e⟩ := mem_image.mp h
    exact (mem_offDiag.mp hxy).2.2 (dist_eq_zero.mp (e.trans (dist_self _)))
  · intro h
    exact mem_image.mpr ⟨(p,q), mem_offDiag.mpr ⟨hp,hq,h⟩, rfl⟩

theorem pin_sum (P : Finset ℝ²) (u : ℝ) (hu : u ∈ distanceSet P) :
    (∑ p ∈ P, ∑ q ∈ P, if dist p q = u then (1:ℝ) else 0) =
      2 * (distanceMultiplicity P u : ℝ) := by
  classical
  have hn : u ≠ 0 := by
    obtain ⟨⟨p,q⟩,h,rfl⟩ := mem_image.mp hu
    exact dist_ne_zero.mpr (mem_offDiag.mp h).2.2
  rw [← Finset.sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag]
  simp only [dist_self, Ne.symm hn, if_false, sum_const_zero, zero_add]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold distanceMultiplicity
  exact_mod_cast (Nat.mul_div_cancel' (even_iff_two_dvd.mp
    (even_card_offDiag_filter_dist_eq P u))).symm

theorem one_pin (P : Finset ℝ²) {p : ℝ²} (hp : p ∈ P) :
    (∑ u ∈ distanceSet P, (∑ q ∈ P, if dist p q = u then (1:ℝ) else 0)^2) =
      (P.card:ℝ) - 1 +
        ∑ e ∈ P.offDiag, if dist p e.1 = dist p e.2 then (1:ℝ) else 0 := by
  classical
  have item (q r : ℝ²) (hq : q ∈ P) :
      (∑ u ∈ distanceSet P, (if dist p q = u then (1:ℝ) else 0) *
        (if dist p r = u then 1 else 0)) =
      (if dist p q = dist p r then (1:ℝ) else 0) -
        (if p = q ∧ p = r then (1:ℝ) else 0) := by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, distance_mem P hp hq]
    by_cases e : p = q
    · subst q
      simp
    simp [e, eq_comm]
  simp only [sq, Finset.sum_mul_sum]
  rw [sum_comm]
  have step (q) (hq : q ∈ P) :
      (∑ u ∈ distanceSet P, ∑ r ∈ P, (if dist p q = u then (1:ℝ) else 0) *
        (if dist p r = u then 1 else 0)) =
      ∑ r ∈ P, ((if dist p q = dist p r then (1:ℝ) else 0) -
        (if p = q ∧ p = r then (1:ℝ) else 0)) := by
    rw [sum_comm]
    exact sum_congr rfl fun r _ => item q r hq
  rw [sum_congr rfl step]
  simp only [sum_sub_distrib, ite_and]
  rw [← Finset.sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag]
  simp [hp]
  ring

theorem apex_count (P : Finset ℝ²) :
    (∑ u ∈ distanceSet P, ∑ p ∈ P,
      (∑ q ∈ P, if dist p q = u then (1:ℝ) else 0)^2) =
    (P.card:ℝ) * (P.card-1:ℝ) +
      ∑ e ∈ P.offDiag, ∑ p ∈ P, if dist p e.1 = dist p e.2 then (1:ℝ) else 0 := by
  rw [sum_comm, sum_congr rfl (fun p hp => one_pin P hp), sum_add_distrib, sum_const,
    nsmul_eq_mul, sum_comm (s := P) (t := P.offDiag)]

theorem row_gap {α : Type} (P : Finset α) (f : α → ℝ) :
    (∑ p ∈ P, f p)^2 + (∑ p ∈ P, ∑ q ∈ P, (f p - f q)^2) / 2 =
    P.card * ∑ p ∈ P, f p ^ 2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem gap (P : Finset ℝ²) :
    let d (p : ℝ²) (u : ℝ) := ∑ q ∈ P, if dist p q = u then (1:ℝ) else 0
    let b (e : ℝ² × ℝ²) := ∑ p ∈ P, if dist p e.1 = dist p e.2 then (1:ℝ) else 0
    4 * (∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ)^2) +
      (∑ u ∈ distanceSet P, ∑ p ∈ P, ∑ q ∈ P, (d p u - d q u)^2) / 2 =
      2 * (P.card:ℝ)^2 * ((P.card:ℝ)-1) + P.card * ∑ e ∈ P.offDiag, (b e - 1) := by
  intro d b
  have point (u) (hu : u ∈ distanceSet P) :
      4 * (distanceMultiplicity P u : ℝ)^2 +
        (∑ p ∈ P, ∑ q ∈ P, (d p u - d q u)^2)/2 =
      P.card * ∑ p ∈ P, (d p u)^2 := by
    have h := row_gap P (fun p => d p u)
    have he : ∑ p ∈ P, d p u = 2 * (distanceMultiplicity P u : ℝ) := pin_sum P u hu
    rw [he] at h
    linarith
  rw [Finset.mul_sum, Finset.sum_div, ← sum_add_distrib, sum_congr rfl point, ← Finset.mul_sum]
  have off : (P.offDiag.card:ℝ) = P.card * ((P.card:ℝ)-1) := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  unfold d b
  rw [apex_count, sum_sub_distrib, sum_const, nsmul_eq_mul, off]
  ring

theorem extreme_noncollinear {S : Set ℝ²} (h : ConvexIndep S)
    {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ¬ Collinear ℝ ({a,b,c} : Set ℝ²) := by
  have no {x y z : ℝ²} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (xy : x ≠ y) (zy : z ≠ y) (w : Wbtw ℝ x y z) : False :=
    h y hy (segment_subset_convexHull (show x ∈ S \ {y} from ⟨hx,xy⟩) (show z ∈ S \ {y} from ⟨hz,zy⟩) w.mem_segment)
  intro col
  rcases col.wbtw_or_wbtw_or_wbtw with t | t | t
  · exact no ha hb hc ab bc.symm t
  · exact no hb hc ha bc ac t
  · exact no hc ha hb ac.symm ab.symm t

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos94.erdos_94.variants.no_three_on_a_line.lean (via LTS Wiki)
-- Credit: @Vigants, after @B221393. Perpendicular-bisector argument adapted to convex input.
open AffineSubspace in
theorem witness_cap (P : Finset ℝ²) (hi : ConvexIndep (P : Set ℝ²))
    (e : ℝ² × ℝ²) (he : e ∈ P.offDiag) :
    (∑ p ∈ P, if dist p e.1 = dist p e.2 then (1:ℝ) else 0) ≤ 2 := by
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
  suffices (P.filter fun p => dist p e.1 = dist p e.2).card ≤ 2 by exact_mod_cast this
  by_contra! h
  obtain ⟨a,A,b,B,c,C,x,y,z⟩ := two_lt_card.mp h
  simp only [mem_filter] at A B C
  have nc := extreme_noncollinear hi A.1 B.1 C.1 x y z
  apply (mem_offDiag.mp he).2.2
  exact perpBisector_eq_top.mp (eq_top_mono (affineSpan_le.mpr (by
    simp [Set.insert_subset_iff, mem_perpBisector_iff_dist_eq, A.2,B.2,C.2]))
    (Affine.Simplex.span_eq_top ⟨_, affineIndependent_iff_not_collinear_set.mpr nc⟩ Fact.out))

theorem support_CS {α : Type} (P : Finset α) (f : α → ℝ) :
    (∑ p ∈ P, f p)^2 ≤ ((P.filter fun p => f p ≠ 0).card : ℝ) * ∑ p ∈ P, (f p)^2 := by
  let S := P.filter fun p => f p ≠ 0
  have e : ∑ p ∈ S, f p = ∑ p ∈ P, f p :=
    sum_subset (filter_subset _ _) (by simp_all [S])
  rw [← e]
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)) (by positivity))

theorem support_energy (P : Finset ℝ²) (hi : ConvexIndep (P : Set ℝ²))
    (M : ℝ) (hm : 0 ≤ M)
    (hs : ∀ u ∈ distanceSet P,
      ((P.filter fun p => (∑ q ∈ P, if dist p q = u then (1:ℝ) else 0) ≠ 0).card : ℝ) ≤ M) :
    4 * (∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ)^2) ≤
      M * (3 * P.card * ((P.card:ℝ)-1)) := by
  have a := apex_count P
  have b := sum_le_sum (fun e he => witness_cap P hi e he)
  rw [sum_const, nsmul_eq_mul, offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul] at b
  let d (p : ℝ²) (u : ℝ) := ∑ q ∈ P, if dist p q = u then (1:ℝ) else 0
  have t : (∑ u ∈ distanceSet P, ∑ p ∈ P, (d p u)^2) ≤ 3 * P.card * ((P.card:ℝ)-1) := by
    unfold d
    linarith only [a,b]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t hm)
  rw [Finset.mul_sum, Finset.mul_sum]
  apply sum_le_sum
  intro u hu
  have s := support_CS P (fun p => d p u)
  have eq : ∑ p ∈ P, d p u = 2 * (distanceMultiplicity P u : ℝ) := pin_sum P u hu
  rw [eq] at s
  rw [show 4 * (distanceMultiplicity P u : ℝ)^2 =
      (2 * (distanceMultiplicity P u : ℝ))^2 by ring]
  exact s.trans (mul_le_mul_of_nonneg_right (hs u hu) (by positivity))

theorem main : H1 → H2 → OMA.R_Erdos94_erdos_94_variants_regular_ngon_R3.H2 := by
  intro ha hb
  unfold H2 at hb
  unfold OMA.R_Erdos94_erdos_94_variants_regular_ngon_R3.H2
  filter_upwards [hb, eventually_ge_atTop 2] with n h hn
  intro P hp hi ho
  subst n
  apply le_trans _ (ha P.card)
  have cost := h P rfl hi ho
  dsimp only at cost
  by_cases large : ∃ u ∈ distanceSet P, (2*(P.card:ℝ)-2)/3 <
      ((P.filter fun p => (∑ q ∈ P, if dist p q = u then (1:ℝ) else 0) ≠ 0).card : ℝ)
  case neg =>
    push Not at large
    have pn : (2:ℝ) ≤ P.card := by exact_mod_cast hn
    have en := support_energy P hi ((2*(P.card:ℝ)-2)/3) (by linarith) large
    split_ifs <;> nlinarith [show (0:ℝ) ≤ P.card * (P.card - 2:ℝ) from
      mul_nonneg (by positivity) (by linarith)]
  specialize cost large
  have pay := fun (x y : ℝ) (h : 0 < x → x ≤ y) (hy : 0 ≤ y) =>
    (le_or_gt x 0).elim (fun h0 => h0.trans hy) h
  have paid := pay _ _ cost (by positivity)
  have eq := gap P
  dsimp only at eq
  split_ifs at paid ⊢ <;> linarith only [paid,eq]

end OMA.R_Erdos94_erdos_94_variants_regular_ngon_R3_H2_R2
