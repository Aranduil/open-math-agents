import OMAReductions.R_topp_2_quadratic_kinetic_voronoi_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_topp_2_quadratic_kinetic_voronoi_R1_H2_R1_H1

open OMA.S_topp_2_quadratic_kinetic_voronoi
open Set Filter Topology

noncomputable section

variable {n : ℕ}

def gap (x a b : Pt) : ℝ := dist x b ^ 2 - dist x a ^ 2

lemma gap_zero {x a b : Pt} : gap x a b = 0 ↔ dist x b = dist x a := by
  rw [gap, sub_eq_zero, sq_eq_sq₀ dist_nonneg dist_nonneg]

lemma gap_pos {x a b : Pt} : 0 < gap x a b ↔ dist x a < dist x b := by
  rw [gap, sub_pos, sq_lt_sq₀ dist_nonneg dist_nonneg]

lemma gap_nonneg {x a b : Pt} : 0 ≤ gap x a b ↔ dist x a ≤ dist x b := by
  rw [gap, sub_nonneg, sq_le_sq₀ dist_nonneg dist_nonneg]

lemma d2 (x a : Pt) : dist x a ^ 2 = (x 0 - a 0) ^ 2 + (x 1 - a 1) ^ 2 := by
  simp [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

def normal (a b : Pt) : Pt := !₂[a 1 - b 1, b 0 - a 0]

def mid (a b : Pt) : Pt := (1 / 2 : ℝ) • (a + b)

def bis (a b : Pt) (u : ℝ) : Pt := mid a b + u • normal a b

lemma normal_ne {a b : Pt} (h : a ≠ b) : normal a b ≠ 0 := by
  intro e
  have e0 := congrArg (fun p : Pt => p 0) e
  have e1 := congrArg (fun p : Pt => p 1) e
  simp [normal] at e0 e1
  exact h (by ext l; fin_cases l <;> simp [sub_eq_zero.mp e0, sub_eq_zero.mp e1])

lemma shift_gap (x a b c : Pt) (u : ℝ) :
    gap (x + u • normal a b) a c = gap x a c - u * (2 * orient a b c) := by
  simp [gap, d2, normal, orient]
  ring

lemma bis_gap (a b c : Pt) (u : ℝ) :
    gap (bis a b u) a c = gap (mid a b) a c - u * (2 * orient a b c) :=
  shift_gap _ _ _ _ _

lemma bis_zero (a b : Pt) (u : ℝ) : gap (bis a b u) a b = 0 := by
  rw [bis_gap]
  simp [gap, d2, mid, orient]
  ring

lemma swap (a b c : Pt) : orient b a c = -orient a b c := by
  unfold orient
  ring

lemma on_bis {x a b : Pt} (h : a ≠ b) (e : gap x a b = 0) :
    ∃ u, x = bis a b u := by
  have eq : (x 0 - mid a b 0) * (b 0 - a 0) +
      (x 1 - mid a b 1) * (b 1 - a 1) = 0 := by
    simp [gap, d2, mid] at e ⊢
    linear_combination -e / 2
  by_cases hn : b 0 - a 0 = 0
  · have hv : a 1 - b 1 ≠ 0 := by
      intro hv
      apply h
      ext l
      fin_cases l <;> simp [sub_eq_zero.mp hn, sub_eq_zero.mp hv]
    have he := (mul_eq_zero.mp (by simpa [hn] using eq :
        (x 1 - mid a b 1) * (b 1 - a 1) = 0)).resolve_right
        (sub_ne_zero.mpr (sub_ne_zero.mp hv).symm)
    refine ⟨(x 0 - mid a b 0) / (a 1 - b 1), ?_⟩
    ext l
    fin_cases l <;> simp [bis, normal, hn, div_mul_cancel₀ _ hv]
    linarith
  · refine ⟨(x 1 - mid a b 1) / (b 0 - a 0), ?_⟩
    ext l
    fin_cases l <;> simp [bis, normal, div_mul_cancel₀ _ hn]
    field_simp
    linear_combination eq

def center (a b c : Pt) : Pt :=
  bis a b (gap (mid a b) a c / (2 * orient a b c))

lemma center_left (a b c : Pt) : gap (center a b c) a b = 0 := bis_zero _ _ _

lemma center_right {a b c : Pt} (ho : orient a b c ≠ 0) :
    gap (center a b c) a c = 0 := by
  rw [center, bis_gap, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero ho), sub_self]

lemma center_unique {x a b c : Pt} (hab : a ≠ b) (ho : orient a b c ≠ 0)
    (eb : gap x a b = 0) (ec : gap x a c = 0) : x = center a b c := by
  obtain ⟨u, rfl⟩ := on_bis hab eb
  rw [bis_gap] at ec
  exact congrArg (bis a b) ((eq_div_iff (mul_ne_zero two_ne_zero ho)).mpr
    (sub_eq_zero.mp ec).symm)

def Near (P : Fin n → Pt) (i : Fin n) (x : Pt) : Prop :=
  ∀ k, 0 ≤ gap x (P i) (P k)

def Triple (i j k : Fin n) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k

def Clean (P : Fin n → Pt) : Prop :=
  ∀ i j k, Triple i j k → ∀ x, Near P i x →
    gap x (P i) (P j) = 0 → gap x (P i) (P k) = 0 →
    ∀ l, l ≠ i → l ≠ j → l ≠ k → 0 < gap x (P i) (P l)

structure Regular (P : Fin n → Pt) : Prop where
  inj : Function.Injective P
  flat : ∀ i j k, Triple i j k → orient (P i) (P j) (P k) ≠ 0
  clean : Clean P

def RaySide (P : Fin n → Pt) (i j : Fin n) : Prop :=
  ∀ k, k ≠ i → k ≠ j → orient (P i) (P j) (P k) < 0

def Vertex (P : Fin n → Pt) (i j k : Fin n) : Prop :=
  Near P i (center (P i) (P j) (P k))

variable {P : Fin n → Pt} {i j k : Fin n} {x : Pt}

lemma not_side (h : Regular P) (ij : i ≠ j) (hs : ¬ RaySide P i j) :
    ∃ k, 0 < 2 * orient (P i) (P j) (P k) := by
  unfold RaySide at hs
  push Not at hs
  obtain ⟨k, ki, kj, hk⟩ := hs
  exact ⟨k, mul_pos zero_lt_two (lt_of_le_of_ne hk (h.flat i j k ⟨ij, ki.symm, kj.symm⟩).symm)⟩

lemma reach (hx : Near P i x) (j : Fin n) (s : ℝ)
    (hd : ∃ k, 0 < s * (2 * orient (P i) (P j) (P k))) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ k, Triple i j k ∧
      Near P i (x + (t * s) • normal (P i) (P j)) ∧
      gap (x + (t * s) • normal (P i) (P j)) (P i) (P k) = 0 := by
  let b := fun k => s * (2 * orient (P i) (P j) (P k))
  let a := fun k => gap x (P i) (P k)
  let S := Finset.univ.filter fun k => 0 < b k
  have mem (k) : k ∈ S ↔ 0 < b k := by simp [S]
  obtain ⟨l, hl⟩ := hd
  obtain ⟨k, hk, hm⟩ := Finset.exists_min_image S (fun k => a k / b k)
    ⟨l, (mem l).2 hl⟩
  have hb := (mem k).1 hk
  have ht : 0 ≤ a k / b k := div_nonneg (hx k) hb.le
  have tri : Triple i j k := by
    unfold Triple
    refine ⟨?_, ?_, ?_⟩ <;> intro eq <;> subst_vars <;>
      simp [b, orient, mul_comm] at hb
  refine ⟨_, ht, k, tri, ?_, ?_⟩
  · intro m
    rw [shift_gap, mul_assoc, sub_nonneg]
    change a k / b k * b m ≤ a m
    by_cases hp : 0 < b m
    · exact (le_div_iff₀ hp).mp (hm m ((mem m).2 hp))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hp)).trans (hx m)
  · rw [shift_gap, mul_assoc]
    exact sub_eq_zero.mpr (div_mul_cancel₀ (a k) hb.ne').symm

def Hull (P : Fin n → Pt) (i j : Fin n) := RaySide P i j ∨ RaySide P j i

lemma pair_bound (h : Regular P) (ij : i ≠ j) (hs : ¬ Hull P i j) :
    ∃ R : ℝ, ∀ y, Near P i y → gap y (P i) (P j) = 0 → ‖y‖ ≤ R := by
  obtain ⟨k, hk⟩ := not_side h ij (fun e => hs (.inl e))
  obtain ⟨l, hl⟩ := not_side h ij.symm (fun e => hs (.inr e))
  rw [swap] at hl
  have hl' : 2 * orient (P i) (P j) (P l) < 0 := by linarith
  let a := mid (P i) (P j)
  let d := normal (P i) (P j)
  let f := fun k => gap a (P i) (P k) / (2 * orient (P i) (P j) (P k))
  refine ⟨‖a‖ + max (f k) (-(f l)) * ‖d‖, ?_⟩
  intro y hy ey
  obtain ⟨u, rfl⟩ := on_bis (h.inj.ne ij) ey
  have h1 := hy k
  have h2 := hy l
  rw [bis_gap, sub_nonneg] at h1 h2
  have lo : f l ≤ u := (div_le_iff_of_neg hl').mpr h2
  have hi : u ≤ f k := (le_div_iff₀ hk).mpr h1
  have hu : |u| ≤ max (f k) (-(f l)) :=
    abs_le.mpr ⟨neg_le.mpr ((neg_le_neg lo).trans (le_max_right _ _)),
      hi.trans (le_max_left _ _)⟩
  apply (norm_add_le a (u • d)).trans
  rw [norm_smul, Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (norm_nonneg _))

def Label (P : Fin n → Pt) (s : Finset (Fin n)) (x : Pt) : Prop :=
  ∃ r : ℝ, (∀ i ∈ s, dist x (P i) = r) ∧ ∀ k ∉ s, r < dist x (P k)

def Far (P : Fin n → Pt) (s : Finset (Fin n)) : Prop :=
  ∀ R : ℝ, ∃ x, R < ‖x‖ ∧ Label P s x

variable {s : Finset (Fin n)}

lemma label_iff (hi : i ∈ s) :
    Label P s x ↔ (∀ j ∈ s, gap x (P i) (P j) = 0) ∧
      ∀ l ∉ s, 0 < gap x (P i) (P l) := by
  simp only [gap_zero, gap_pos]
  constructor
  · rintro ⟨r, he, hl⟩
    rw [he i hi]
    exact ⟨he, hl⟩
  · exact fun h => ⟨_, h⟩

lemma label_near (hi : i ∈ s) (hx : Label P s x) : Near P i x := by
  intro k
  obtain ⟨he, hl⟩ := (label_iff hi).mp hx
  by_cases hk : k ∈ s
  · exact (he k hk).ge
  · exact (hl k hk).le

lemma ray_far (h : Regular P) (ij : i ≠ j) (hs : RaySide P i j) :
    Far P {i, j} := by
  intro R
  let a := mid (P i) (P j)
  let d := normal (P i) (P j)
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (normal_ne (h.inj.ne ij))
  have ev : ∀ᶠ u : ℝ in atTop, ∀ k, k ∉ ({i, j} : Finset _) →
      0 < gap (bis (P i) (P j) u) (P i) (P k) := by
    refine eventually_all.mpr fun k => ?_
    by_cases hk : k ∈ ({i, j} : Finset _)
    · exact Eventually.of_forall fun _ hh => (hh hk).elim
    have hk' := hk
    simp at hk'
    have ho : 2 * orient (P i) (P j) (P k) < 0 :=
      mul_neg_of_pos_of_neg zero_lt_two (hs k hk'.1 hk'.2)
    filter_upwards [eventually_gt_atTop (gap a (P i) (P k) /
        (2 * orient (P i) (P j) (P k)))] with u hu _
    rw [bis_gap, sub_pos]
    exact (div_lt_iff_of_neg ho).mp hu
  obtain ⟨u, hu, he⟩ := ((eventually_gt_atTop ((R + ‖a‖) / ‖d‖)).and ev).exists
  refine ⟨bis (P i) (P j) u, ?_, (label_iff (i := i) (by simp)).mpr ⟨?_, he⟩⟩
  · have h1 := (div_lt_iff₀ hd).mp hu
    have h2 := norm_sub_norm_le (u • d) (-a)
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs, add_comm] at h2
    change R < ‖a + u • d‖
    linarith [mul_le_mul_of_nonneg_right (le_abs_self u) hd.le]
  · simp [bis_zero, gap_zero.mpr (show dist (bis (P i) (P j) u) (P i) =
        dist (bis (P i) (P j) u) (P i) from rfl)]

lemma far_pair (h : Regular P) (ij : i ≠ j) : Far P {i, j} ↔ Hull P i j := by
  constructor
  · intro hf
    by_contra e
    obtain ⟨R, hb⟩ := pair_bound h ij e
    obtain ⟨y, hy, he⟩ := hf R
    have hi : i ∈ ({i, j} : Finset _) := by simp
    exact hy.not_ge (hb y (label_near hi he) (((label_iff hi).mp he).1 j (by simp)))
  · rintro (hs | hs)
    · exact ray_far h ij hs
    · rw [Finset.pair_comm]
      exact ray_far h ij.symm hs

lemma vertex_pair (h : Regular P) (tr : Triple i j k) (hv : Vertex P i j k) :
    ∃ y, Label P {i, j} y := by
  let c := center (P i) (P j) (P k)
  let b := fun l => 2 * orient (P i) (P j) (P l)
  have ho := h.flat i j k tr
  have hj : gap c (P i) (P j) = 0 := center_left _ _ _
  have hk : gap c (P i) (P k) = 0 := center_right ho
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l, l ≠ i → l ≠ j →
      0 < gap (c + (t * -b k) • normal (P i) (P j)) (P i) (P l) := by
    refine eventually_all.mpr fun l => ?_
    by_cases hl : l = i ∨ l = j
    · exact Eventually.of_forall fun _ li lj => (hl.elim li lj).elim
    by_cases lk : l = k
    · subst l
      filter_upwards [self_mem_nhdsWithin] with t ht _ _
      change 0 < t at ht
      rw [shift_gap, hk, mul_assoc]
      have hn : b k ≠ 0 := mul_ne_zero two_ne_zero ho
      change 0 < 0 - t * (-b k * b k)
      rw [neg_mul, ← sq, mul_neg, sub_neg_eq_add, zero_add]
      exact mul_pos ht (sq_pos_of_ne_zero hn)
    · have hp := h.clean i j k tr c hv hj hk l (not_or.mp hl).1 (not_or.mp hl).2 lk
      have hc : ContinuousAt (fun t : ℝ => gap c (P i) (P l) - (t * -b k) * b l) 0 := by
        fun_prop
      filter_upwards [((continuousAt_const (y := (0 : ℝ))).eventually_lt hc
        (by simpa using hp)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))] with t ht _ _
      rw [shift_gap]
      exact ht
  obtain ⟨t, ht⟩ := ev.exists
  refine ⟨c + (t * -b k) • normal (P i) (P j), (label_iff (i := i) (by simp)).mpr ⟨?_, ?_⟩⟩
  · intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact gap_zero.mpr rfl
    · rw [shift_gap, hj]
      simp [orient, mul_comm]
  · intro l hl
    simp at hl
    exact ht l hl.1 hl.2

lemma face_pair (h : Regular P) (ij : i ≠ j) :
    (∃ y, Label P {i, j} y) ↔ Hull P i j ∨ ∃ k, Triple i j k ∧ Vertex P i j k := by
  constructor
  · rintro ⟨y, hy⟩
    by_cases hs : Hull P i j
    · exact .inl hs
    obtain ⟨l, hl⟩ := not_side h ij fun e => hs (.inl e)
    have hi : i ∈ ({i, j} : Finset _) := by simp
    have ej := ((label_iff hi).mp hy).1 j (by simp)
    obtain ⟨t, _, k, tr, hn, ek⟩ :=
      reach (label_near hi hy) j 1 ⟨l, by simpa using hl⟩
    have ej' : gap (y + (t * 1) • normal (P i) (P j)) (P i) (P j) = 0 := by
      rw [shift_gap, ej]
      simp [orient, mul_comm]
    rw [center_unique (h.inj.ne ij) (h.flat i j k tr) ej' ek] at hn
    exact .inr ⟨k, tr, hn⟩
  · rintro (hs | ⟨k, tr, hv⟩)
    · obtain ⟨y, _, hy⟩ := (far_pair h ij).mpr hs 0
      exact ⟨y, hy⟩
    · exact vertex_pair h tr hv

lemma face_single (h : Regular P) (i : Fin n) : ∃ y, Label P {i} y := by
  refine ⟨P i, 0, by simp, ?_⟩
  intro k hk
  exact dist_pos.mpr (h.inj.ne (Ne.symm (by simpa using hk)))

lemma interior (h : Regular P) (hx : Near P i x) {R : ℝ} (hr : R < ‖x‖) :
    ∃ y, R < ‖y‖ ∧ Label P {i} y := by
  let f := fun t : ℝ => x + t • (P i - x)
  have hc : ContinuousAt (fun t => ‖f t‖) 0 := by unfold f; fun_prop
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), R < ‖f t‖ :=
    continuousAt_const.eventually_lt hc (by simpa [f] using hr)
  obtain ⟨t, ht, ht', hn⟩ :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 ∧ R < ‖f t‖ from
      (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
        (((gt_mem_nhds zero_lt_one).and ev).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨f t, hn, (label_iff (i := i) (by simp)).mpr ⟨by simp [gap], ?_⟩⟩
  intro k hk
  have hp : 0 < gap (P i) (P i) (P k) := by
    rw [gap_pos, dist_self]
    exact dist_pos.mpr (h.inj.ne (Ne.symm (by simpa using hk)))
  have e : gap (f t) (P i) (P k) =
      (1 - t) * gap x (P i) (P k) + t * gap (P i) (P i) (P k) := by
    simp only [gap, d2, f, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [e]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht'.le) (hx k)) (mul_pos ht hp)

lemma boundary (h : Regular P) (ij : i ≠ j) (hs : ¬ Hull P i j) (hx : Near P i x) :
    ∃ k, i ≠ k ∧ ∃ y, ‖x‖ ≤ ‖y‖ ∧ Near P i y ∧ gap y (P i) (P k) = 0 := by
  have aux : ∃ s : ℝ, 0 ≤ s * inner ℝ x (normal (P i) (P j)) ∧
      ∃ k, 0 < s * (2 * orient (P i) (P j) (P k)) := by
    rcases le_total 0 (inner ℝ x (normal (P i) (P j))) with e | e
    · obtain ⟨k, hk⟩ := not_side h ij fun f => hs (.inl f)
      exact ⟨1, by simpa using e, k, by simpa using hk⟩
    · obtain ⟨k, hk⟩ := not_side h ij.symm fun f => hs (.inr f)
      rw [swap] at hk
      exact ⟨-1, by linarith, k, by linarith⟩
  obtain ⟨s, he, hd⟩ := aux
  obtain ⟨t, ht, k, tr, hy, ey⟩ := reach hx j s hd
  refine ⟨k, tr.2.1, _, ?_, hy, ey⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real,
    real_inner_smul_right, mul_assoc t s]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg zero_le_two (mul_nonneg ht he)))
    (le_add_of_nonneg_right (sq_nonneg _))

lemma far_single (h : Regular P) (ij : i ≠ j) :
    Far P {i} ↔ ∃ k, i ≠ k ∧ Hull P i k := by
  constructor
  · intro hf
    by_contra hs
    push Not at hs
    have hb (k) : ∃ R : ℝ, ∀ y, i ≠ k → Near P i y → gap y (P i) (P k) = 0 → ‖y‖ ≤ R := by
      by_cases ik : i = k
      · exact ⟨0, fun _ he => (he ik).elim⟩
      obtain ⟨R, hh⟩ := pair_bound h ik (hs k ik)
      exact ⟨R, fun y _ => hh y⟩
    choose B hB using hb
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ B ⟨i, Finset.mem_univ _⟩
    obtain ⟨x, hr, hx⟩ := hf (B m)
    obtain ⟨k, ik, y, hy, hn, he⟩ := boundary h ij (hs j ij)
      (label_near (i := i) (by simp) hx)
    exact hr.not_ge (hy.trans ((hB k y ik hn he).trans (hm k (Finset.mem_univ _))))
  · rintro ⟨k, ik, hk⟩ R
    obtain ⟨x, hr, hx⟩ := (far_pair h ik).mpr hk R
    exact interior h (label_near (i := i) (by simp) hx) hr

lemma many (h : Regular P) (tr : Triple i j k) (hi : i ∈ s) (hj : j ∈ s)
    (hk : k ∈ s) (hx : Label P s x) :
    x = center (P i) (P j) (P k) ∧ s = {i, j, k} := by
  have he := ((label_iff hi).mp hx).1
  refine ⟨center_unique (h.inj.ne tr.1) (h.flat i j k tr) (he j hj) (he k hk), ?_⟩
  ext l
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hl
    by_contra e
    push Not at e
    exact (h.clean i j k tr x (label_near hi hx) (he j hj) (he k hk)
      l e.1 e.2.1 e.2.2).ne' (he l hl)
  · rintro (rfl | rfl | rfl) <;> assumption

lemma face_many (h : Regular P) (tr : Triple i j k) (hi : i ∈ s) (hj : j ∈ s)
    (hk : k ∈ s) :
    (∃ y, Label P s y) ↔ s = {i, j, k} ∧ Vertex P i j k := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨rfl, hs⟩ := many h tr hi hj hk hy
    exact ⟨hs, label_near hi hy⟩
  · rintro ⟨rfl, hv⟩
    have ej := center_left (P i) (P j) (P k)
    have ek := center_right (h.flat i j k tr)
    refine ⟨center (P i) (P j) (P k), (label_iff hi).mpr ⟨?_, ?_⟩⟩
    · simp [ej, ek, gap_zero.mpr (show dist (center (P i) (P j) (P k)) (P i) =
          dist (center (P i) (P j) (P k)) (P i) from rfl)]
    · intro l hl
      simp at hl
      exact h.clean i j k tr _ hv ej ek l hl.1 hl.2.1 hl.2.2

lemma bounded_many (h : Regular P) (tr : Triple i j k) (hi : i ∈ s) (hj : j ∈ s)
    (hk : k ∈ s) : ¬ Far P s := by
  intro hf
  obtain ⟨x, hx, he⟩ := hf ‖center (P i) (P j) (P k)‖
  exact hx.ne (congrArg norm (many h tr hi hj hk he).1.symm)

variable {Q : Fin n → Pt}

lemma transfer (h : Regular P) (g : Regular Q)
    (side : ∀ i j, i ≠ j → (Hull P i j ↔ Hull Q i j))
    (vert : ∀ i j k, Triple i j k → (Vertex P i j k ↔ Vertex Q i j k))
    (hs : s.Nonempty) :
    ((∃ y, Label P s y) ↔ ∃ y, Label Q s y) ∧ (Far P s ↔ Far Q s) := by
  obtain ⟨i, hi⟩ := hs
  by_cases ex : ∃ j ∈ s, i ≠ j
  · obtain ⟨j, hj, ij⟩ := ex
    by_cases ex : ∃ k ∈ s, i ≠ k ∧ j ≠ k
    · obtain ⟨k, hk, ik, jk⟩ := ex
      have tr : Triple i j k := ⟨ij, ik, jk⟩
      rw [face_many h tr hi hj hk, face_many g tr hi hj hk, vert i j k tr,
        iff_of_false (bounded_many h tr hi hj hk) (bounded_many g tr hi hj hk)]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have es : s = {i, j} := by
        ext k
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hk => by
          by_contra e
          exact ex ⟨k, hk, Ne.symm (not_or.mp e).1, Ne.symm (not_or.mp e).2⟩,
          by rintro (rfl | rfl) <;> assumption⟩
      rw [es, face_pair h ij, face_pair g ij, far_pair h ij, far_pair g ij, side i j ij]
      exact ⟨or_congr Iff.rfl (exists_congr fun k =>
        and_congr_right (vert i j k)), Iff.rfl⟩
  · have es : s = {i} := by
      ext k
      rw [Finset.mem_singleton]
      exact ⟨fun hk => Classical.byContradiction fun e => ex ⟨k, hk, Ne.symm e⟩,
        by rintro rfl; exact hi⟩
    rw [es]
    refine ⟨iff_of_true (face_single h i) (face_single g i), ?_⟩
    by_cases exj : ∃ j, i ≠ j
    · obtain ⟨j, ij⟩ := exj
      rw [far_single h ij, far_single g ij]
      exact exists_congr fun k => and_congr_right (side i k)
    · have all (A : Fin n → Pt) (x : Pt) : Label A {i} x := by
        refine ⟨dist x (A i), by simp, ?_⟩
        intro k hk
        exact (exj ⟨k, Ne.symm (by simpa using hk)⟩).elim
      simp only [Far, all]

def frame (M : Motion n) (t : ℝ) (i : Fin n) : Pt := M.pos i t

variable {M : Motion n} {t : ℝ}

lemma combType_eq_of_transfer {u₁ u₂ : ℝ}
    (h1 : Regular (frame M u₁)) (h2 : Regular (frame M u₂))
    (side : ∀ i j, i ≠ j → (Hull (frame M u₁) i j ↔ Hull (frame M u₂) i j))
    (vert : ∀ i j k, Triple i j k → (Vertex (frame M u₁) i j k ↔ Vertex (frame M u₂) i j k)) :
    combType M u₁ = combType M u₂ := by
  have aux := fun (s : Finset (Fin n)) (hs : s.Nonempty) =>
    transfer h1 h2 side vert hs
  apply Prod.ext
  · exact funext fun s => propext (and_congr_right fun hs => (aux s hs).1)
  · exact funext fun s => propext (and_congr_right fun hs => (aux s hs).2)

lemma frame_cont (M : Motion n) (i : Fin n) : Continuous (fun u => frame M u i) := by
  unfold frame Motion.pos
  fun_prop

lemma ori_cont (M : Motion n) (i j k : Fin n) :
    Continuous (fun u => orient (frame M u i) (frame M u j) (frame M u k)) := by
  unfold orient frame Motion.pos
  fun_prop

lemma incircle_cont (M : Motion n) (i j k l : Fin n) :
    Continuous (fun u => incircle (frame M u i) (frame M u j) (frame M u k) (frame M u l)) := by
  unfold incircle frame Motion.pos
  simp [Matrix.det_fin_three]
  fun_prop

lemma mid_gap_cont (M : Motion n) (i j k : Fin n) :
    Continuous (fun u => gap (mid (frame M u i) (frame M u j)) (frame M u i) (frame M u k)) := by
  have ha := frame_cont M i
  have hb := frame_cont M j
  have hc := frame_cont M k
  have hm : Continuous (fun u => mid (frame M u i) (frame M u j)) :=
    (continuous_const (y := (1 / 2 : ℝ))).smul (ha.add hb)
  exact ((hm.dist hc).pow 2).sub ((hm.dist ha).pow 2)

lemma center_cont (ho : orient (frame M t i) (frame M t j) (frame M t k) ≠ 0) :
    ContinuousAt (fun u => center (frame M u i) (frame M u j) (frame M u k)) t := by
  have hn : Continuous (fun u => normal (frame M u i) (frame M u j)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun u =>
      (normal (frame M u i) (frame M u j)).ofLp) ?_
    apply continuous_pi
    intro l
    fin_cases l <;> simp [normal, frame, Motion.pos] <;> fun_prop
  have ha := frame_cont M i
  have hb := frame_cont M j
  have hm : Continuous (fun u => mid (frame M u i) (frame M u j)) :=
    (continuous_const (y := (1 / 2 : ℝ))).smul (ha.add hb)
  have hg := mid_gap_cont M i j k
  exact hm.continuousAt.add ((hg.continuousAt.div
    (continuousAt_const.mul (ori_cont M i j k).continuousAt)
    (mul_ne_zero two_ne_zero ho)).smul hn.continuousAt)

def Preserved (P Q : Fin n → Pt) (i j k : Fin n) : Prop :=
  orient (Q i) (Q j) (Q k) ≠ 0 ∧
  (orient (P i) (P j) (P k) < 0 ↔ orient (Q i) (Q j) (Q k) < 0) ∧
  (Vertex P i j k ↔ Vertex Q i j k) ∧
  (Vertex Q i j k → ∀ l, l ≠ i → l ≠ j → l ≠ k →
    0 < gap (center (Q i) (Q j) (Q k)) (Q i) (Q l))

lemma persist_triple (ho : orient (frame M t i) (frame M t j) (frame M t k) ≠ 0)
    (hcl : Clean (frame M t)) (tr : Triple i j k) :
    ∀ᶠ u in 𝓝 t, Preserved (frame M t) (frame M u) i j k := by
  let o := fun u => orient (frame M u i) (frame M u j) (frame M u k)
  let c := fun u => center (frame M u i) (frame M u j) (frame M u k)
  let g := fun l u => gap (c u) (frame M u i) (frame M u l)
  have hc : ContinuousAt c t := center_cont ho
  have hg (l) : ContinuousAt (g l) t :=
    ((hc.dist (frame_cont M l).continuousAt).pow 2).sub
      ((hc.dist (frame_cont M i).continuousAt).pow 2)
  have co : ContinuousAt o t := (ori_cont M i j k).continuousAt
  have es : ∀ᶠ u in 𝓝 t, o u ≠ 0 ∧ (o t < 0 ↔ o u < 0) := by
    rcases ho.lt_or_gt with e | e
    · filter_upwards [co.eventually_lt continuousAt_const e] with u hu
      exact ⟨hu.ne, iff_of_true e hu⟩
    · filter_upwards [continuousAt_const.eventually_lt co e] with u hu
      exact ⟨hu.ne', iff_of_false e.not_gt hu.not_gt⟩
  by_cases hv : Vertex (frame M t) i j k
  · have ep : ∀ᶠ u in 𝓝 t, ∀ l, l ≠ i → l ≠ j → l ≠ k → 0 < g l u := by
      refine eventually_all.mpr fun l => ?_
      by_cases hl : l ≠ i ∧ l ≠ j ∧ l ≠ k
      · have hp : 0 < g l t := hcl i j k tr (c t) hv (center_left _ _ _)
          (center_right ho) l hl.1 hl.2.1 hl.2.2
        filter_upwards [continuousAt_const.eventually_lt (hg l) hp] with u hu _ _ _
        exact hu
      · exact Eventually.of_forall fun _ li lj lk => (hl ⟨li, lj, lk⟩).elim
    filter_upwards [es, ep] with u hu hp
    refine ⟨hu.1, hu.2, iff_of_true hv ?_, fun _ => hp⟩
    intro l
    by_cases li : l = i
    · subst l; exact (gap_zero.mpr rfl).ge
    by_cases lj : l = j
    · subst l; exact (center_left _ _ _).ge
    by_cases lk : l = k
    · subst l; exact (center_right hu.1).ge
    exact (hp l li lj lk).le
  · have en : ¬ ∀ l, 0 ≤ g l t := hv
    push Not at en
    obtain ⟨l, hl⟩ := en
    filter_upwards [es, (hg l).eventually_lt continuousAt_const hl] with u hu he
    have bad : ¬ Vertex (frame M u) i j k := fun v => he.not_ge (v l)
    exact ⟨hu.1, hu.2, iff_of_false hv bad, fun v => (bad v).elim⟩

lemma frame_inj (hm : Generic M) (t : ℝ) : Function.Injective (frame M t) :=
  fun i j he => Classical.byContradiction fun h => hm.1 t i j h he

lemma stable (hm : Generic M) (h : Regular (frame M t)) :
    ∀ᶠ u in 𝓝 t, combType M t = combType M u := by
  have ev : ∀ᶠ u in 𝓝 t, ∀ i j k, Triple i j k →
      Preserved (frame M t) (frame M u) i j k := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => ?_
    by_cases tr : Triple i j k
    · filter_upwards [persist_triple (h.flat i j k tr) h.clean tr] with u hu _
      exact hu
    exact Eventually.of_forall fun _ e => (tr e).elim
  filter_upwards [ev] with u hu
  have g : Regular (frame M u) := by
    refine ⟨frame_inj hm u, fun i j k tr => (hu i j k tr).1, ?_⟩
    intro i j k tr y hy ej ek
    have hh := hu i j k tr
    rw [center_unique ((frame_inj hm u).ne tr.1) hh.1 ej ek] at hy ⊢
    exact hh.2.2.2 hy
  have rs (i j) (ij : i ≠ j) : RaySide (frame M t) i j ↔ RaySide (frame M u) i j :=
    forall_congr' fun k => forall_congr' fun ki => forall_congr' fun kj =>
      (hu i j k ⟨ij, ki.symm, kj.symm⟩).2.1
  exact combType_eq_of_transfer h g
    (fun i j ij => or_congr (rs i j ij) (rs j i ij.symm))
    (fun i j k tr => (hu i j k tr).2.2.1)

lemma irregular (hm : Generic M) (hc : IsChange M t) : ¬ Regular (frame M t) := by
  intro h
  obtain ⟨ε, he, A, B, hn, ha, hb⟩ := hc
  obtain ⟨δ, hd, hs⟩ := Metric.eventually_nhds_iff.mp (stable hm h)
  let r := min ε δ / 2
  have hr : 0 < r := half_pos (lt_min he hd)
  have re : r < ε := (half_lt_self (lt_min he hd)).trans_le (min_le_left _ _)
  have rd : r < δ := (half_lt_self (lt_min he hd)).trans_le (min_le_right _ _)
  have l := hs (y := t - r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have u := hs (y := t + r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [ha (t - r) ⟨by linarith, by linarith⟩] at l
  rw [hb (t + r) ⟨by linarith, by linarith⟩] at u
  exact hn (l.symm.trans u)

lemma circle_det {a b c d z : Pt}
    (ha : dist z a = dist z d) (hb : dist z b = dist z d) (hc : dist z c = dist z d) :
    incircle a b c d = 0 := by
  have aux (p : Pt) (hp : dist z p = dist z d) :
      (p 0 - d 0) ^ 2 + (p 1 - d 1) ^ 2 =
        (p 0 - d 0) * (2 * (z 0 - d 0)) + (p 1 - d 1) * (2 * (z 1 - d 1)) := by
    have e := congrArg (fun r : ℝ => r ^ 2) hp
    simp only [d2] at e
    linear_combination e
  unfold incircle
  rw [aux a ha, aux b hb, aux c hc]
  simp [Matrix.det_fin_three]
  ring

/-! Helpers for active events: cocircular empty circles and interior collinearities. -/

lemma card_triple {i j k : Fin n} (tr : Triple i j k) :
    ({i, j, k} : Finset (Fin n)).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [tr.2.2]
  · simp [tr.1, tr.2.1]

lemma card_quad {i j k l : Fin n} (tr : Triple i j k)
    (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) :
    ({i, j, k, l} : Finset (Fin n)).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [lk.symm]
  · simp [tr.2.2, lj.symm]
  · simp [tr.1, tr.2.1, li.symm]

lemma not_clean_gives_face4 (hm : Generic M) (hcl : ¬ Clean (frame M t)) :
    ∃ s, Event M t s ∧ s.card = 4 ∧ Face M t s := by
  unfold Clean at hcl
  push Not at hcl
  obtain ⟨i, j, k, tr, x, hx, ej, ek, l, li, lj, lk, hle⟩ := hcl
  have el : gap x (frame M t i) (frame M t l) = 0 := le_antisymm hle (hx l)
  have dj : dist x (frame M t j) = dist x (frame M t i) := gap_zero.mp ej
  have dk : dist x (frame M t k) = dist x (frame M t i) := gap_zero.mp ek
  have dl : dist x (frame M t l) = dist x (frame M t i) := gap_zero.mp el
  let s : Finset (Fin n) := {i, j, k, l}
  have hs4 : s.card = 4 := card_quad tr li lj lk
  have hinc : incircle (frame M t i) (frame M t j) (frame M t k) (frame M t l) = 0 :=
    circle_det (z := x) dl.symm (dj.trans dl.symm) (dk.trans dl.symm)
  have hev : Event M t s := Or.inr ⟨hs4, i, j, k, l, rfl, hinc⟩
  refine ⟨s, hev, hs4, ⟨i, by simp [s]⟩, x, dist x (frame M t i), ?_, ?_⟩
  · intro m hm_mem
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm_mem
    rcases hm_mem with rfl | rfl | rfl | rfl
    · rfl
    · exact dj
    · exact dk
    · exact dl
  · intro m hm_not
    have hge : dist x (frame M t i) ≤ dist x (frame M t m) := gap_nonneg.mp (hx m)
    refine lt_of_le_of_ne hge ?_
    intro heq
    have hm_ne : m ≠ i ∧ m ≠ j ∧ m ≠ k ∧ m ≠ l := by
      simpa [s] using hm_not
    let s' : Finset (Fin n) := {i, j, k, m}
    have hs'4 : s'.card = 4 := card_quad tr hm_ne.1 hm_ne.2.1 hm_ne.2.2.1
    have hinc' : incircle (frame M t i) (frame M t j) (frame M t k) (frame M t m) = 0 :=
      circle_det (z := x) heq (dj.trans heq) (dk.trans heq)
    have hev' : Event M t s' := Or.inr ⟨hs'4, i, j, k, m, rfl, hinc'⟩
    have hss' : s = s' := hm.2.2.2 t s s' hev hev'
    have hm_in : m ∈ s := hss'.symm ▸ (by simp [s'] : m ∈ s')
    exact hm_not hm_in

lemma clean_of_incircle_ne_zero {P : Fin n → Pt}
    (h : ∀ i j k l : Fin n, Triple i j k → l ≠ i → l ≠ j → l ≠ k →
      incircle (P i) (P j) (P k) (P l) ≠ 0) : Clean P := by
  intro i j k tr x hx ej ek l li lj lk
  refine lt_of_le_of_ne (hx l) ?_
  intro el
  have dj : dist x (P j) = dist x (P i) := gap_zero.mp ej
  have dk : dist x (P k) = dist x (P i) := gap_zero.mp ek
  have dl : dist x (P l) = dist x (P i) := gap_zero.mp el.symm
  exact h i j k l tr li lj lk (circle_det (z := x) dl.symm (dj.trans dl.symm) (dk.trans dl.symm))

lemma orient_eq_zero_of_subset {P : Fin n → Pt} {i₀ j₀ k₀ i j k : Fin n}
    (h0 : orient (P i₀) (P j₀) (P k₀) = 0)
    (hi : i ∈ ({i₀, j₀, k₀} : Finset _))
    (hj : j ∈ ({i₀, j₀, k₀} : Finset _))
    (hk : k ∈ ({i₀, j₀, k₀} : Finset _)) :
    orient (P i) (P j) (P k) = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hk
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl <;> (unfold orient at h0 ⊢; linarith)

lemma collinear_gap_mid_ne_zero {a b c : Pt} (hca : c ≠ a) (hcb : c ≠ b)
    (ho : orient a b c = 0) : gap (mid a b) a c ≠ 0 := by
  intro hg
  have hid : gap (mid a b) a c ^ 2 + orient a b c ^ 2 = dist c a ^ 2 * dist c b ^ 2 := by
    simp only [gap, d2, mid, orient, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  rw [hg, ho] at hid
  have h1 : 0 < dist c a ^ 2 := sq_pos_of_pos (dist_pos.mpr hca)
  have h2 : 0 < dist c b ^ 2 := sq_pos_of_pos (dist_pos.mpr hcb)
  nlinarith

lemma collinear_both_sides {a b c d p q : Pt}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hc : orient a b c = 0) (hd : orient a b d = 0)
    (hp : 0 < orient a b p) (hq : orient a b q < 0) :
    (0 < orient c d p ∧ orient c d q < 0) ∨ (0 < orient c d q ∧ orient c d p < 0) := by
  let K : ℝ := (b 0 - a 0) * (d 0 - c 0) + (b 1 - a 1) * (d 1 - c 1)
  have hKsq : K ^ 2 + (orient a b d - orient a b c) ^ 2 = dist b a ^ 2 * dist d c ^ 2 := by
    simp only [K, orient, d2]
    ring
  have hscale (x : Pt) : dist b a ^ 2 * orient c d x = K * orient a b x := by
    have hid : dist b a ^ 2 * orient c d x - K * orient a b x =
        ((b 0 - a 0) * (x 0 - d 0) + (b 1 - a 1) * (x 1 - d 1)) * orient a b c -
        ((b 0 - a 0) * (x 0 - c 0) + (b 1 - a 1) * (x 1 - c 1)) * orient a b d := by
      simp only [K, orient, d2]
      ring
    rw [hc, hd] at hid
    linarith
  have hdba : 0 < dist b a ^ 2 := sq_pos_of_pos (dist_pos.mpr hab.symm)
  have hddc : 0 < dist d c ^ 2 := sq_pos_of_pos (dist_pos.mpr hcd.symm)
  rw [hc, hd] at hKsq
  have hKne : K ≠ 0 := by
    intro h0
    rw [h0] at hKsq
    nlinarith
  rcases hKne.lt_or_gt with hKlt | hKgt
  · right
    have h1 : 0 < dist b a ^ 2 * orient c d q := by rw [hscale]; nlinarith
    have h2 : dist b a ^ 2 * orient c d p < 0 := by rw [hscale]; nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  · left
    have h1 : 0 < dist b a ^ 2 * orient c d p := by rw [hscale]; nlinarith
    have h2 : dist b a ^ 2 * orient c d q < 0 := by rw [hscale]; nlinarith
    exact ⟨by nlinarith, by nlinarith⟩

lemma crosses_ne_zero_punctured {f : ℝ → ℝ} (hf : Crosses f) (ht : f t = 0) :
    ∀ᶠ u in 𝓝[≠] t, f u ≠ 0 := by
  obtain ⟨ε, hε, hcross⟩ := hf t ht
  have hmem : Ioo (t - ε) (t + ε) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with u hu hne
  intro hfu
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hcross u ⟨hu.1, hlt⟩ (t + ε / 2) ⟨by linarith, by linarith⟩
    rw [hfu, zero_mul] at h
    exact lt_irrefl 0 h
  · have h := hcross (t - ε / 2) ⟨by linarith, by linarith⟩ u ⟨hgt, hu.2⟩
    rw [hfu, mul_zero] at h
    exact lt_irrefl 0 h

lemma not_vertex_near_interior_collinear (hm : Generic M) (tr : Triple i j k)
    (ho : orient (frame M t i) (frame M t j) (frame M t k) = 0)
    {qp qn : Fin n}
    (hqp : 0 < orient (frame M t i) (frame M t j) (frame M t qp))
    (hqn : orient (frame M t i) (frame M t j) (frame M t qn) < 0) :
    ∀ᶠ u in 𝓝[≠] t, ¬ Vertex (frame M u) i j k := by
  let gk := fun u => gap (mid (frame M u i) (frame M u j)) (frame M u i) (frame M u k)
  let ok := fun u => 2 * orient (frame M u i) (frame M u j) (frame M u k)
  let gp := fun u => gap (mid (frame M u i) (frame M u j)) (frame M u i) (frame M u qp)
  let gn := fun u => gap (mid (frame M u i) (frame M u j)) (frame M u i) (frame M u qn)
  let op := fun u => 2 * orient (frame M u i) (frame M u j) (frame M u qp)
  let on_ := fun u => 2 * orient (frame M u i) (frame M u j) (frame M u qn)
  have hgk_ne : gk t ≠ 0 :=
    collinear_gap_mid_ne_zero ((frame_inj hm t).ne tr.2.1.symm) ((frame_inj hm t).ne tr.2.2.symm) ho
  have hok_zero : ok t = 0 := by simp [ok, ho]
  have hop_pos : 0 < op t := by dsimp [op]; linarith
  have hon_neg : on_ t < 0 := by dsimp [on_]; linarith
  let c : ℝ := |gk t| / 2
  let m : ℝ := min (op t) (-on_ t) / 2
  let B : ℝ := max |gp t| |gn t| + 1
  let δ : ℝ := c * m / B
  have hc_pos : 0 < c := half_pos (abs_pos.mpr hgk_ne)
  have hm_pos : 0 < m := half_pos (lt_min hop_pos (neg_pos.mpr hon_neg))
  have hB_pos : 0 < B := by
    have : 0 ≤ max |gp t| |gn t| := le_trans (abs_nonneg _) (le_max_left _ _)
    linarith
  have hδ_pos : 0 < δ := div_pos (mul_pos hc_pos hm_pos) hB_pos
  have hgk_cont : ContinuousAt (fun u => |gk u|) t := (mid_gap_cont M i j k).abs.continuousAt
  have hok_cont : ContinuousAt (fun u => |ok u|) t :=
    ((continuous_const.mul (ori_cont M i j k)).abs).continuousAt
  have hgp_cont : ContinuousAt gp t := (mid_gap_cont M i j qp).continuousAt
  have hgn_cont : ContinuousAt gn t := (mid_gap_cont M i j qn).continuousAt
  have hop_cont : ContinuousAt op t := (continuous_const.mul (ori_cont M i j qp)).continuousAt
  have hon_cont : ContinuousAt on_ t := (continuous_const.mul (ori_cont M i j qn)).continuousAt
  have ev_gk : ∀ᶠ u in 𝓝[≠] t, c < |gk u| :=
    nhdsWithin_le_nhds (continuousAt_const.eventually_lt hgk_cont (by dsimp [c]; linarith [abs_pos.mpr hgk_ne]))
  have ev_ok_lt : ∀ᶠ u in 𝓝[≠] t, |ok u| < δ :=
    nhdsWithin_le_nhds (hok_cont.eventually_lt continuousAt_const (by simpa [hok_zero] using hδ_pos))
  have ev_ok_ne : ∀ᶠ u in 𝓝[≠] t, ok u ≠ 0 := by
    filter_upwards [crosses_ne_zero_punctured (hm.2.1 i j k tr.1 tr.2.1 tr.2.2) ho] with u hu
    exact mul_ne_zero two_ne_zero hu
  have ev_gp : ∀ᶠ u in 𝓝[≠] t, gp u < B :=
    nhdsWithin_le_nhds (hgp_cont.eventually_lt continuousAt_const
      (by dsimp [B]; linarith [le_abs_self (gp t), le_max_left |gp t| |gn t|]))
  have ev_gn : ∀ᶠ u in 𝓝[≠] t, gn u < B :=
    nhdsWithin_le_nhds (hgn_cont.eventually_lt continuousAt_const
      (by dsimp [B]; linarith [le_abs_self (gn t), le_max_right |gp t| |gn t|]))
  have ev_op : ∀ᶠ u in 𝓝[≠] t, m < op u :=
    nhdsWithin_le_nhds (continuousAt_const.eventually_lt hop_cont
      (by dsimp [m]; linarith [min_le_left (op t) (-on_ t)]))
  have ev_on : ∀ᶠ u in 𝓝[≠] t, on_ u < -m :=
    nhdsWithin_le_nhds (hon_cont.eventually_lt continuousAt_const
      (by dsimp [m]; linarith [min_le_right (op t) (-on_ t)]))
  filter_upwards [ev_gk, ev_ok_lt, ev_ok_ne, ev_gp, ev_gn, ev_op, ev_on]
    with u hgk_u hok_u hok_ne hgp_u hgn_u hop_u hon_u hv
  have h1 : 0 ≤ gp u - (gk u / ok u) * op u := by
    have := hv qp
    rw [center, bis_gap] at this
    exact this
  have h2 : 0 ≤ gn u - (gk u / ok u) * on_ u := by
    have := hv qn
    rw [center, bis_gap] at this
    exact this
  have hok_abs_pos : 0 < |ok u| := abs_pos.mpr hok_ne
  have hB_lt : B < |gk u / ok u| * m := by
    rw [abs_div, div_mul_eq_mul_div, lt_div_iff₀ hok_abs_pos]
    have hmul : |ok u| * B < c * m := by
      have := (lt_div_iff₀ hB_pos).mp hok_u
      linarith
    have hcm : c * m < |gk u| * m := mul_lt_mul_of_pos_right hgk_u hm_pos
    linarith
  rcases le_or_gt 0 (gk u / ok u) with hlam | hlam
  · rw [abs_of_nonneg hlam] at hB_lt
    have hlam_pos : 0 < gk u / ok u := by nlinarith
    have hprod : (gk u / ok u) * m < (gk u / ok u) * op u :=
      mul_lt_mul_of_pos_left hop_u hlam_pos
    linarith
  · rw [abs_of_neg hlam] at hB_lt
    have hneg_pos : 0 < -(gk u / ok u) := neg_pos.mpr hlam
    have hprod : -(gk u / ok u) * m < -(gk u / ok u) * (-on_ u) :=
      mul_lt_mul_of_pos_left (by linarith) hneg_pos
    linarith

lemma interior_collinear_no_change (hm : Generic M)
    {i₀ j₀ k₀ p q : Fin n} (tr0 : Triple i₀ j₀ k₀)
    (ho0 : orient (frame M t i₀) (frame M t j₀) (frame M t k₀) = 0)
    (hp : 0 < orient (frame M t i₀) (frame M t j₀) (frame M t p))
    (hq : orient (frame M t i₀) (frame M t j₀) (frame M t q) < 0) :
    ¬ IsChange M t := by
  let s₀ : Finset (Fin n) := {i₀, j₀, k₀}
  have hs0_card : s₀.card = 3 := card_triple tr0
  have hev0 : Event M t s₀ := Or.inl ⟨hs0_card, i₀, j₀, k₀, rfl, ho0⟩
  have hp_not : p ∉ s₀ := fun h =>
    hp.ne' (orient_eq_zero_of_subset ho0 (by simp) (by simp) h)
  have hq_not : q ∉ s₀ := fun h =>
    hq.ne (orient_eq_zero_of_subset ho0 (by simp) (by simp) h)
  have hflat_other : ∀ i j k : Fin n, Triple i j k → ({i, j, k} : Finset (Fin n)) ≠ s₀ →
      orient (frame M t i) (frame M t j) (frame M t k) ≠ 0 := by
    intro i j k tr hne ho
    have hev : Event M t {i, j, k} := Or.inl ⟨card_triple tr, i, j, k, rfl, ho⟩
    exact hne (hm.2.2.2 t {i, j, k} s₀ hev hev0)
  have hinc_t : ∀ i j k l : Fin n, Triple i j k → l ≠ i → l ≠ j → l ≠ k →
      incircle (frame M t i) (frame M t j) (frame M t k) (frame M t l) ≠ 0 := by
    intro i j k l tr li lj lk hinc
    have hev : Event M t {i, j, k, l} := Or.inr ⟨card_quad tr li lj lk, i, j, k, l, rfl, hinc⟩
    have heq := hm.2.2.2 t {i, j, k, l} s₀ hev hev0
    have hcard := congrArg Finset.card heq
    rw [card_quad tr li lj lk, hs0_card] at hcard
    omega
  have hcl_t : Clean (frame M t) := clean_of_incircle_ne_zero hinc_t
  -- 1. Regular on a punctured neighborhood
  have ev_flat : ∀ᶠ u in 𝓝[≠] t, ∀ i j k : Fin n, Triple i j k →
      orient (frame M u i) (frame M u j) (frame M u k) ≠ 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases tr : Triple i j k
    · by_cases hs : ({i, j, k} : Finset (Fin n)) = s₀
      · have hi : i ∈ s₀ := hs ▸ by simp
        have hj : j ∈ s₀ := hs ▸ by simp
        have hk : k ∈ s₀ := hs ▸ by simp
        have ho : orient (frame M t i) (frame M t j) (frame M t k) = 0 :=
          orient_eq_zero_of_subset ho0 hi hj hk
        filter_upwards [crosses_ne_zero_punctured (hm.2.1 i j k tr.1 tr.2.1 tr.2.2) ho] with u hu _
        exact hu
      · have ho := hflat_other i j k tr hs
        have ev : ∀ᶠ u in 𝓝 t, orient (frame M u i) (frame M u j) (frame M u k) ≠ 0 :=
          ((ori_cont M i j k).continuousAt).eventually_ne ho
        filter_upwards [nhdsWithin_le_nhds ev] with u hu _
        exact hu
    · exact Eventually.of_forall fun _ h => (tr h).elim
  have ev_clean : ∀ᶠ u in 𝓝[≠] t, Clean (frame M u) := by
    have ev_inc : ∀ᶠ u in 𝓝[≠] t, ∀ i j k l : Fin n, Triple i j k → l ≠ i → l ≠ j → l ≠ k →
        incircle (frame M u i) (frame M u j) (frame M u k) (frame M u l) ≠ 0 := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
        eventually_all.mpr fun k => eventually_all.mpr fun l => ?_
      by_cases hcond : Triple i j k ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k
      · have hne := hinc_t i j k l hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2
        have ev : ∀ᶠ u in 𝓝 t,
            incircle (frame M u i) (frame M u j) (frame M u k) (frame M u l) ≠ 0 :=
          ((incircle_cont M i j k l).continuousAt).eventually_ne hne
        filter_upwards [nhdsWithin_le_nhds ev] with u hu _ _ _ _
        exact hu
      · exact Eventually.of_forall fun _ tr li lj lk => (hcond ⟨tr, li, lj, lk⟩).elim
    filter_upwards [ev_inc] with u hu
    exact clean_of_incircle_ne_zero hu
  -- 2. Hull is locally constant
  have ev_hull : ∀ᶠ u in 𝓝[≠] t, ∀ i j : Fin n, i ≠ j →
      (Hull (frame M u) i j ↔ Hull (frame M t) i j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i ≠ j
    · by_cases hmem : i ∈ s₀ ∧ j ∈ s₀
      · have hoi : orient (frame M t i₀) (frame M t j₀) (frame M t i) = 0 :=
          orient_eq_zero_of_subset ho0 (by simp) (by simp) hmem.1
        have hoj : orient (frame M t i₀) (frame M t j₀) (frame M t j) = 0 :=
          orient_eq_zero_of_subset ho0 (by simp) (by simp) hmem.2
        have hbs := collinear_both_sides ((frame_inj hm t).ne tr0.1) ((frame_inj hm t).ne hij)
          hoi hoj hp hq
        have hex : ∃ qp qn : Fin n, qp ≠ i ∧ qp ≠ j ∧ qn ≠ i ∧ qn ≠ j ∧
            0 < orient (frame M t i) (frame M t j) (frame M t qp) ∧
            orient (frame M t i) (frame M t j) (frame M t qn) < 0 := by
          rcases hbs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨p, q, fun e => hp_not (e ▸ hmem.1), fun e => hp_not (e ▸ hmem.2),
              fun e => hq_not (e ▸ hmem.1), fun e => hq_not (e ▸ hmem.2), h1, h2⟩
          · exact ⟨q, p, fun e => hq_not (e ▸ hmem.1), fun e => hq_not (e ▸ hmem.2),
              fun e => hp_not (e ▸ hmem.1), fun e => hp_not (e ▸ hmem.2), h1, h2⟩
        obtain ⟨qp, qn, hqpi, hqpj, hqni, hqnj, h1, h2⟩ := hex
        have ev1 : ∀ᶠ u in 𝓝 t, 0 < orient (frame M u i) (frame M u j) (frame M u qp) :=
          continuousAt_const.eventually_lt (ori_cont M i j qp).continuousAt h1
        have ev2 : ∀ᶠ u in 𝓝 t, orient (frame M u i) (frame M u j) (frame M u qn) < 0 :=
          (ori_cont M i j qn).continuousAt.eventually_lt continuousAt_const h2
        have hnot_t : ¬ Hull (frame M t) i j := by
          rintro (hr | hr)
          · exact (hr qp hqpi hqpj).not_gt h1
          · have := hr qn hqnj hqni
            rw [swap] at this
            linarith
        filter_upwards [nhdsWithin_le_nhds (ev1.and ev2)] with u ⟨hu1, hu2⟩ _
        have hnot_u : ¬ Hull (frame M u) i j := by
          rintro (hr | hr)
          · exact (hr qp hqpi hqpj).not_gt hu1
          · have := hr qn hqnj hqni
            rw [swap] at this
            linarith
        exact iff_of_false hnot_u hnot_t
      · have ev_rs (a b : Fin n) (hab : a ≠ b) (hnm : ¬ (a ∈ s₀ ∧ b ∈ s₀)) :
            ∀ᶠ u in 𝓝 t, RaySide (frame M u) a b ↔ RaySide (frame M t) a b := by
          have evk : ∀ᶠ u in 𝓝 t, ∀ k : Fin n, k ≠ a → k ≠ b →
              (orient (frame M u a) (frame M u b) (frame M u k) < 0 ↔
               orient (frame M t a) (frame M t b) (frame M t k) < 0) := by
            refine eventually_all.mpr fun k => ?_
            by_cases hk : k ≠ a ∧ k ≠ b
            · have hne_s0 : ({a, b, k} : Finset (Fin n)) ≠ s₀ := by
                intro heq
                exact hnm ⟨heq ▸ by simp, heq ▸ by simp⟩
              have ho := hflat_other a b k ⟨hab, hk.1.symm, hk.2.symm⟩ hne_s0
              rcases ho.lt_or_gt with hlt | hgt
              · filter_upwards [(ori_cont M a b k).continuousAt.eventually_lt
                  continuousAt_const hlt] with u hu _ _
                exact iff_of_true hu hlt
              · filter_upwards [continuousAt_const.eventually_lt
                  (ori_cont M a b k).continuousAt hgt] with u hu _ _
                exact iff_of_false hu.not_gt hgt.not_gt
            · exact Eventually.of_forall fun _ ha hb => (hk ⟨ha, hb⟩).elim
          filter_upwards [evk] with u hu
          exact forall_congr' fun k => forall_congr' fun ha => forall_congr' fun hb => hu k ha hb
        have hnm_sym : ¬ (j ∈ s₀ ∧ i ∈ s₀) := fun h => hmem ⟨h.2, h.1⟩
        filter_upwards [nhdsWithin_le_nhds ((ev_rs i j hij hmem).and
          (ev_rs j i hij.symm hnm_sym))] with u ⟨h1, h2⟩ _
        exact or_congr h1 h2
    · exact Eventually.of_forall fun _ h => (hij h).elim
  -- 3. Vertex is locally constant on punctured neighborhood
  have ev_vert : ∀ᶠ u in 𝓝[≠] t, ∀ i j k : Fin n, Triple i j k →
      (Vertex (frame M u) i j k ↔ ({i, j, k} : Finset (Fin n)) ≠ s₀ ∧ Vertex (frame M t) i j k) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases tr : Triple i j k
    · by_cases hs : ({i, j, k} : Finset (Fin n)) = s₀
      · have hi : i ∈ s₀ := hs ▸ by simp
        have hj : j ∈ s₀ := hs ▸ by simp
        have hk : k ∈ s₀ := hs ▸ by simp
        have hoi : orient (frame M t i₀) (frame M t j₀) (frame M t i) = 0 :=
          orient_eq_zero_of_subset ho0 (by simp) (by simp) hi
        have hoj : orient (frame M t i₀) (frame M t j₀) (frame M t j) = 0 :=
          orient_eq_zero_of_subset ho0 (by simp) (by simp) hj
        have hoijk : orient (frame M t i) (frame M t j) (frame M t k) = 0 :=
          orient_eq_zero_of_subset ho0 hi hj hk
        have hbs := collinear_both_sides ((frame_inj hm t).ne tr0.1) ((frame_inj hm t).ne tr.1)
          hoi hoj hp hq
        have ev_nv : ∀ᶠ u in 𝓝[≠] t, ¬ Vertex (frame M u) i j k := by
          rcases hbs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact not_vertex_near_interior_collinear hm tr hoijk h1 h2
          · exact not_vertex_near_interior_collinear hm tr hoijk h1 h2
        filter_upwards [ev_nv] with u hu _
        exact iff_of_false hu (fun h => h.1 hs)
      · have ho := hflat_other i j k tr hs
        filter_upwards [nhdsWithin_le_nhds (persist_triple ho hcl_t tr)] with u hu _
        exact hu.2.2.1.symm.trans (and_iff_right hs).symm
    · exact Eventually.of_forall fun _ h => (tr h).elim
  -- Combine and derive contradiction with IsChange M t
  intro hc
  obtain ⟨ε, he, A, B, hn, ha, hb⟩ := hc
  have ev_all := (ev_flat.and ev_clean).and (ev_hull.and ev_vert)
  obtain ⟨δ, hd, hall⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ev_all)
  let r := min ε δ / 2
  have hr : 0 < r := half_pos (lt_min he hd)
  have re : r < ε := (half_lt_self (lt_min he hd)).trans_le (min_le_left _ _)
  have rd : r < δ := (half_lt_self (lt_min he hd)).trans_le (min_le_right _ _)
  have h1 := hall (y := t - r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    (by simp; linarith)
  have h2 := hall (y := t + r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    (by simp; linarith)
  have hreg1 : Regular (frame M (t - r)) := ⟨frame_inj hm (t - r), h1.1.1, h1.1.2⟩
  have hreg2 : Regular (frame M (t + r)) := ⟨frame_inj hm (t + r), h2.1.1, h2.1.2⟩
  have heq : combType M (t - r) = combType M (t + r) :=
    combType_eq_of_transfer hreg1 hreg2
      (fun i j hij => (h1.2.1 i j hij).trans (h2.2.1 i j hij).symm)
      (fun i j k tr => (h1.2.2 i j k tr).trans (h2.2.2 i j k tr).symm)
  rw [ha (t - r) ⟨by linarith, by linarith⟩, hb (t + r) ⟨by linarith, by linarith⟩] at heq
  exact hn heq

lemma supporting_line_of_nonpos {P : Fin n → Pt} {i₀ j₀ k₀ : Fin n}
    (hinj : Function.Injective P) (tr : Triple i₀ j₀ k₀)
    (ho : orient (P i₀) (P j₀) (P k₀) = 0)
    (hle : ∀ i : Fin n, orient (P i₀) (P j₀) (P i) ≤ 0) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      (∀ i ∈ ({i₀, j₀, k₀} : Finset (Fin n)), a * P i 0 + b * P i 1 = c) ∧
      (∀ i : Fin n, a * P i 0 + b * P i 1 ≤ c) := by
  let a : ℝ := P i₀ 1 - P j₀ 1
  let b : ℝ := P j₀ 0 - P i₀ 0
  let c : ℝ := a * P i₀ 0 + b * P i₀ 1
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : P i₀ 1 = P j₀ 1 := sub_eq_zero.mp h.1
    have h0 : P i₀ 0 = P j₀ 0 := (sub_eq_zero.mp h.2).symm
    apply hinj.ne tr.1
    ext l
    fin_cases l <;> simp [h0, h1]
  have hid (x : Pt) : a * x 0 + b * x 1 - c = orient (P i₀) (P j₀) x := by
    simp only [a, b, c, orient]
    ring
  refine ⟨a, b, c, hab, ?_, ?_⟩
  · intro i hi
    have h0 : orient (P i₀) (P j₀) (P i) = 0 :=
      orient_eq_zero_of_subset ho (by simp) (by simp) hi
    linarith [hid (P i)]
  · intro i
    linarith [hid (P i), hle i]

lemma supporting_line_of_nonneg {P : Fin n → Pt} {i₀ j₀ k₀ : Fin n}
    (hinj : Function.Injective P) (tr : Triple i₀ j₀ k₀)
    (ho : orient (P i₀) (P j₀) (P k₀) = 0)
    (hge : ∀ i : Fin n, 0 ≤ orient (P i₀) (P j₀) (P i)) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      (∀ i ∈ ({i₀, j₀, k₀} : Finset (Fin n)), a * P i 0 + b * P i 1 = c) ∧
      (∀ i : Fin n, a * P i 0 + b * P i 1 ≤ c) := by
  have hle : ∀ i : Fin n, orient (P j₀) (P i₀) (P i) ≤ 0 := by
    intro i
    rw [swap]
    linarith [hge i]
  have ho' : orient (P j₀) (P i₀) (P k₀) = 0 := by
    rw [swap, ho, neg_zero]
  obtain ⟨a, b, c, hab, heq, hall⟩ :=
    supporting_line_of_nonpos hinj ⟨tr.1.symm, tr.2.2, tr.2.1⟩ ho' hle
  refine ⟨a, b, c, hab, ?_, hall⟩
  intro i hi
  apply heq i
  simpa [Finset.mem_insert, Finset.mem_singleton, or_left_comm, or_comm] using hi

end

end OMA.P_topp_2_quadratic_kinetic_voronoi_R1_H2_R1_H1

open OMA.S_topp_2_quadratic_kinetic_voronoi
open OMA.P_topp_2_quadratic_kinetic_voronoi_R1_H2_R1_H1

theorem OMA.solution : OMA.R_topp_2_quadratic_kinetic_voronoi_R1_H2_R1.H1 := by
  intro n M hm t hc
  by_cases hcl : Clean (frame M t)
  · by_cases hfl : ∀ i j k : Fin n, Triple i j k →
        orient (frame M t i) (frame M t j) (frame M t k) ≠ 0
    · exact (irregular hm hc ⟨frame_inj hm t, hfl, hcl⟩).elim
    · push Not at hfl
      obtain ⟨i₀, j₀, k₀, tr, ho0⟩ := hfl
      by_cases hpos : ∃ p : Fin n, 0 < orient (frame M t i₀) (frame M t j₀) (frame M t p)
      · by_cases hneg : ∃ q : Fin n, orient (frame M t i₀) (frame M t j₀) (frame M t q) < 0
        · obtain ⟨p, hp⟩ := hpos
          obtain ⟨q, hq⟩ := hneg
          exact (interior_collinear_no_change hm tr ho0 hp hq hc).elim
        · push Not at hneg
          exact ⟨{i₀, j₀, k₀}, Or.inl ⟨card_triple tr, i₀, j₀, k₀, rfl, ho0⟩,
            Or.inl ⟨card_triple tr, supporting_line_of_nonneg (frame_inj hm t) tr ho0 hneg⟩⟩
      · push Not at hpos
        exact ⟨{i₀, j₀, k₀}, Or.inl ⟨card_triple tr, i₀, j₀, k₀, rfl, ho0⟩,
          Or.inl ⟨card_triple tr, supporting_line_of_nonpos (frame_inj hm t) tr ho0 hpos⟩⟩
  · obtain ⟨s, hev, hs4, hface⟩ := not_clean_gives_face4 hm hcl
    exact ⟨s, hev, Or.inr ⟨hs4, hface⟩⟩
