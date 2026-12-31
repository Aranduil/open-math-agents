import OMAReductions.R_e_topp16_polygonizations_R1
import Mathlib

-- Credit: @Qwert-ly

noncomputable section
open OMA.S_e_topp16_polygonizations Function

namespace ChordParity

def turn (u v : Point) : ℝ :=
  if (u.2 ≤ 0 ∧ 0 < v.2 ∧ u.1 * v.2 > u.2 * v.1) ∨
     (v.2 ≤ 0 ∧ 0 < u.2 ∧ u.1 * v.2 < u.2 * v.1) then -1 else 1

lemma turn_sq (u v : Point) : turn u v * turn u v = 1 := by
  unfold turn
  split <;> simp

-- In a common open half-plane the crossing sign is a product of endpoint signs.
def Lit (a b : ℝ) (u : Point) : Prop := 0 < a * u.1 + b * u.2

def compatible (u v : Point) : Prop := ∃ a b, Lit a b u ∧ Lit a b v

def phase (a : ℝ) (u : Point) : ℝ :=
  if 0 < a ∧ 0 < u.2 then -1 else 1

variable {a b : ℝ} {u v : Point}

lemma chart (hu : Lit a b u) (hv : Lit a b v) : turn u v = phase a u * phase a v := by
  unfold Lit at hu hv
  unfold turn phase
  rcases le_or_gt u.2 0 with x | x <;> rcases le_or_gt v.2 0 with y | y <;>
    simp [x, y, x.not_gt, y.not_gt]
  · refine if_congr (sub_pos.symm.trans (pos_iff_pos_of_mul_pos (a := a) ?_).symm) rfl rfl
    nlinarith [mul_pos y hu, mul_nonpos_of_nonpos_of_nonneg x hv.le]
  · refine if_congr (sub_pos.symm.trans (pos_iff_pos_of_mul_pos (a := a) ?_).symm) rfl rfl
    nlinarith [mul_pos x hv, mul_nonpos_of_nonpos_of_nonneg y hu.le]
  · split_ifs <;> simp_all [x.not_ge, y.not_ge]

lemma throughChart {w : Point} (hu : Lit a b u) (hv : Lit a b v) (hw : Lit a b w) :
    turn u v * turn v w = turn u w := by
  rw [chart hu hv, chart hv hw, chart hu hw]
  unfold phase
  split_ifs <;> ring

lemma split_turn (h : compatible u v) :
    turn u (u + v) * turn (u + v) v = turn u v := by
  obtain ⟨a, b, hu, hv⟩ := h
  exact throughChart hu (by simp only [Lit, Prod.fst_add, Prod.snd_add] at *; linarith) hv

-- This second convention distinguishes the two horizontal half-rays.
def side (u : Point) : ℝ :=
  if 0 < u.2 ∨ (u.2 = 0 ∧ u.1 < 0) then -1 else 1

lemma side_sq (u : Point) : side u * side u = 1 := by
  unfold side
  split <;> simp

lemma side_neg (h : u ≠ 0) : side (-u) = -side u := by
  unfold side
  rcases lt_trichotomy u.2 0 with y | y | y
  · simp [y, y.not_gt, y.ne]
  · have hx : u.1 ≠ 0 := fun e => h (Prod.ext e y)
    rcases hx.lt_or_gt with x | x <;> simp [y, x, x.not_gt]
  · simp [y, y.not_gt, y.ne']

lemma Lit.neg (hu : Lit a b u) : Lit (-a) (-b) (-u) := by
  simpa [Lit] using hu

lemma antipode (h : compatible u v) : turn (-u) (-v) = turn u v * (side u * side v) := by
  obtain ⟨a, b, hu, hv⟩ := h
  have key w (hw : Lit a b w) :
      phase (-a) (-w) = phase a w * side w * (if a < 0 ∨ a = 0 ∧ 0 < b then -1 else 1) := by
    unfold Lit at hw
    rcases lt_trichotomy a 0 with h | rfl | h <;> rcases lt_trichotomy w.2 0 with y | y | y <;>
      simp_all [phase, side, mul_pos_iff, not_lt_of_gt, ne_of_lt, ne_of_gt]
  rw [chart hu.neg hv.neg, chart hu hv, key u hu, key v hv]
  split_ifs <;> ring

-- Strict separation gives the required charts without a general-position assumption.
lemma compactSeg (x y : Point) : IsCompact (segment ℝ x y) := by
  rw [← convexHull_pair]
  exact (Set.toFinite _).isCompact_convexHull _

lemma coords (L : Point →L[ℝ] ℝ) (x : Point) :
    L x = L (1, 0) * x.1 + L (0, 1) * x.2 := by
  conv_lhs => rw [show x = x.1 • ((1, 0) : Point) + x.2 • ((0, 1) : Point) by ext <;> simp]
  simp only [map_add, map_smul, smul_eq_mul, mul_comm]

lemma compat_of_miss (h : (0 : Point) ∉ segment ℝ u v) : compatible u v := by
  obtain ⟨L, t, h0, hs⟩ := geometric_hahn_banach_point_closed
    (convex_segment u v) (compactSeg u v).isClosed h
  rw [map_zero] at h0
  refine ⟨L (1, 0), L (0, 1), ?_, ?_⟩ <;> unfold Lit <;> rw [← coords] <;> apply h0.trans (hs _ ?_)
  exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

lemma corner {x y z : Point} (hxy : x ≠ y) (hyz : y ≠ z)
    (h : Disjoint (openSegment ℝ x y) (segment ℝ y z)) :
    compatible (y - x) (z - y) := by
  refine compat_of_miss fun ⟨s, t, hs, ht, hst, e⟩ => ?_
  obtain rfl : t = 1 - s := by linarith
  have sp : s ≠ 0 := by
    rintro rfl
    simp [sub_eq_zero, hyz.symm] at e
  have tp : 1 - s ≠ 0 := fun c => by
    rw [c, show s = 1 by linarith] at e
    simp [sub_eq_zero, hxy.symm] at e
  exact Set.disjoint_left.mp h ⟨s, 1 - s, hs.lt_of_ne' sp, ht.lt_of_ne' tp, hst, rfl⟩
    ⟨s, 1 - s, hs, ht, hst, by linear_combination (norm := module) e⟩

lemma square {x y z w : Point} (h : Disjoint (segment ℝ x y) (segment ℝ z w)) :
    turn (z - x) (z - y) * turn (z - y) (w - y) =
    turn (z - x) (w - x) * turn (w - x) (w - y) := by
  obtain ⟨L, s, t, hl, hst, hr⟩ := geometric_hahn_banach_compact_closed
    (convex_segment x y) (compactSeg x y) (convex_segment z w) (compactSeg z w).isClosed h
  have light r (hr' : r ∈ segment ℝ x y) q (hq : q ∈ segment ℝ z w) :
      Lit (L (1, 0)) (L (0, 1)) (q - r) := by
    unfold Lit
    rw [← coords, map_sub, sub_pos]
    exact (hl r hr').trans (hst.trans (hr q hq))
  have lx := light x (left_mem_segment ℝ _ _)
  have ly := light y (right_mem_segment ℝ _ _)
  have hz := left_mem_segment ℝ z w
  have hw := right_mem_segment ℝ z w
  rw [throughChart (lx z hz) (ly z hz) (ly w hw), throughChart (lx z hz) (lx w hw) (ly w hw)]

-- Chords are indexed by the two endpoints along the unrolled cycle.
def d (q : ℕ → Point) (i j : ℕ) := q j - q i
def edge (q : ℕ → Point) (i : ℕ) := d q i (i + 1)
def turns (q : ℕ → Point) (i : ℕ) := ∏ r ∈ Finset.range i, turn (edge q r) (edge q (r + 1))

-- First follow the diagonal of consecutive edges, then move the second endpoint.
def track (q : ℕ → Point) (i j : ℕ) : ℝ :=
  turns q i * ∏ r ∈ Finset.Ico (i + 1) j, turn (d q i r) (d q i (r + 1))

variable {q : ℕ → Point} {k : ℕ}

lemma diagonal (q : ℕ → Point) (i : ℕ) : track q i (i + 1) = turns q i := by
  simp [track]

lemma advance (q : ℕ → Point) (i j : ℕ) (h : i + 1 ≤ j) :
    track q i (j + 1) = track q i j * turn (d q i j) (d q i (j + 1)) := by
  unfold track
  rw [Finset.prod_Ico_succ_top h, mul_assoc]

def Clear (q : ℕ → Point) (k : ℕ) : Prop :=
  ∀ i j : ℕ, i + 2 ≤ j → j ≤ k → (0 < i ∨ j < k) →
    Disjoint (segment ℝ (q i) (q (i + 1))) (segment ℝ (q j) (q (j + 1)))

-- Moving the first endpoint gives the same transport, by induction across squares.
lemma shift (hc : Clear q k) (ht : ∀ i, compatible (edge q i) (edge q (i + 1)))
    (i j : ℕ) (hij : i + 2 ≤ j) (hj : j ≤ k + 1) (hex : 0 < i ∨ j ≤ k) :
    track q (i + 1) j = track q i j * turn (d q i j) (d q (i + 1) j) := by
  induction j, hij using Nat.le_induction with
  | base =>
    have hsum : d q i (i + 2) = edge q i + edge q (i + 1) := by
      unfold edge d
      abel
    rw [diagonal q (i + 1), advance q i (i + 1) le_rfl, diagonal, hsum, mul_assoc]
    exact (Finset.prod_range_succ _ i).trans (congrArg (turns q i * ·) (split_turn (ht i)).symm)
  | succ j hij ih =>
    rw [advance q (i + 1) j hij, advance q i j (by omega), ih (by omega) (by omega),
      mul_assoc, mul_assoc]
    exact congrArg (track q i j * ·) (square (hc i j hij (by omega) (by omega)))

lemma translated {x y z : Point} (h : x ∉ segment ℝ y z) :
    compatible (y - x) (z - x) :=
  compat_of_miss fun e => h (by simpa using (mem_segment_translate ℝ x).mpr e)

variable {n : ℕ} {p : Fin n → Point} {G : SimpleGraph (Fin n)} {f : Fin n → Fin n}

lemma orbit_prod (cov : ∀ i j, G.Adj i j ↔ f i = j ∨ f j = i) (hf : Bijective f)
    (x : Fin n) (w : Fin n → ℝ) {_ : DecidablePred (G.Reachable x)} :
    (∏ i : Fin n, if G.Reachable x i then w i else 1) =
    ∏ j ∈ Finset.range (minimalPeriod f x), w (f^[j] x) := by
  rw [← Finset.prod_filter]
  refine .trans (Finset.prod_congr ?_ fun _ _ => rfl)
    (Finset.prod_image (by simpa using iterate_injOn_Iio_minimalPeriod))
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · intro h
    have : Equiv.Perm.SameCycle (Equiv.ofBijective f hf) x y := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at h
      induction h with
      | refl => rfl
      | tail _ adj ih =>
        rcases (cov _ _).mp adj with rfl | rfl
        · exact Equiv.Perm.sameCycle_apply_right.mpr ih
        · exact Equiv.Perm.sameCycle_apply_right.mp ih
    obtain ⟨i, rfl⟩ := this.exists_nat_pow_eq
    exact ⟨_, Nat.mod_lt i (minimalPeriod_pos_of_mem_periodicPts (hf.1.mem_periodicPts x)),
      iterate_mod_minimalPeriod_eq⟩
  · rintro ⟨i, -, rfl⟩
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply']
      exact ih.trans ((cov _ _).mpr (.inl rfl)).reachable

end ChordParity
open ChordParity

theorem OMA.solution : OMA.R_e_topp16_polygonizations_R1.H2 := by
  classical
  intro n p hp G _ reg pl f bij cov x
  dsimp only
  have pos := minimalPeriod_pos_of_mem_periodicPts (bij.1.mem_periodicPts x)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  refine (orbit_prod cov bij x _).trans ?_
  rw [hk]
  simp only [← iterate_succ_apply' f]
  let r := fun i => f^[i] x
  let q := fun i => p (r i)
  have hs i : r (i + 1) = f (r i) := iterate_succ_apply' f i x
  have adj i : G.Adj (r i) (r (i + 1)) := (cov _ _).mpr (.inl (hs i).symm)
  have hc : r (k + 1) = r 0 := by
    show f^[k.succ] x = x
    rw [← hk, iterate_minimalPeriod]
  have back i : r i ≠ r (i + 2) := fun h => by
    have only j (hj : G.Adj (r i) j) : r (i + 1) = j :=
      ((cov _ j).mp hj).elim (hs i).trans fun e => bij.1 (e.trans (h.trans (hs (i + 1)))).symm
    have : (G.neighborFinset (r i)).card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv =>
      (only u (by simpa using hu)).symm.trans (only v (by simpa using hv))
    have : (G.neighborFinset (r i)).card = 2 := reg _
    omega
  have large : 2 ≤ k := by
    by_contra h
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    exacts [(adj 0).ne hc.symm, back 0 hc.symm]
  have distinct i j (hij : i < j) (hj : j ≤ k) : r i ≠ r j := fun h =>
    hij.ne ((iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega) (by omega)).mp h)
  have avoid {x y z t} (hxt : G.Adj x t) (hyz : G.Adj y z) (hxy : x ≠ y) (hxz : x ≠ z) :
      p x ∉ segment ℝ (p y) (p z) := fun h =>
    Set.disjoint_left.mp (pl y z x t hyz hxt (by simp [hxy.symm, hxz.symm]))
      (mem_openSegment_of_ne_left_right (hp.ne hxy.symm) (hp.ne hxz.symm) h)
      (left_mem_segment ℝ _ _)
  have hclear : Clear q k := by
    intro i j hij hj hex
    have ne t (ht : t < j) (ht' : 0 < t ∨ j < k) : r t ≠ r (j + 1) := by
      rcases hj.eq_or_lt with e | e
      · rw [e, hc]
        exact (distinct 0 t (by omega) (by omega)).symm
      · exact distinct _ _ (by omega) e
    have n₁ := distinct i j (by omega) hj
    have n₂ := ne i (by omega) hex
    have n₃ := distinct (i + 1) j (by omega) hj
    have n₄ := ne (i + 1) (by omega) (by omega)
    refine Set.disjoint_left.mpr fun z h₁ h₂ => Set.disjoint_left.mp
      (pl _ _ _ _ (adj i) (adj j) (by simp [n₁, n₂]))
      (mem_openSegment_of_ne_left_right (fun e => avoid (adj i) (adj j) n₁ n₂ (e ▸ h₂))
        (fun e => avoid (adj i).symm (adj j) n₃ n₄ (e ▸ h₂)) h₁) h₂
  have good i : compatible (edge q i) (edge q (i + 1)) :=
    corner (hp.ne (adj i).ne) (hp.ne (adj (i + 1)).ne)
      (pl _ _ _ _ (adj i) (adj (i + 1)) (by simp [(adj i).ne, back i]))
  have hq : q (k + 1) = q 0 := congrArg p hc
  have he : edge q (k + 1) = edge q 0 :=
    congrArg₂ (fun x y => p y - p x) hc ((hs _).trans ((congrArg f hc).trans (hs 0).symm))
  obtain ⟨a, b, hu, hv⟩ : compatible (edge q k) (edge q 0) := he ▸ good k
  have rev i : d q i (k + 1) = -d q 0 i := by
    unfold d
    rw [hq, neg_sub]
  have e₁ : d q 0 k = -edge q k := by rw [edge, rev, neg_neg]
  have e₂ : d q 1 k = -edge q k + -edge q 0 := by
    rw [← e₁, ← sub_eq_add_neg]
    exact (sub_sub_sub_cancel_right _ _ _).symm
  have hr i (hi : 1 ≤ i) (hik : i < k) : compatible (d q 0 i) (d q 0 (i + 1)) :=
    translated (avoid (adj 0) (adj i) (distinct 0 i hi hik.le) (distinct 0 (i + 1) (by omega) hik))
  have key i (hi : 1 ≤ i) : i ≤ k → track q i (k + 1) =
      track q 0 i * side (d q 0 i) * (track q 0 k * turn (edge q k) (edge q 0) * side (edge q k)) := by
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      rw [advance q 1 k large, shift hclear good 0 k large (by omega) (.inr le_rfl), e₂, e₁, rev 1,
        mul_assoc, show d q 0 1 = edge q 0 from rfl, split_turn ⟨-a, -b, hu.neg, hv.neg⟩,
        antipode ⟨a, b, hu, hv⟩, show track q 0 1 = 1 by simp [track, turns]]
      ring
    | succ i hi ih =>
      intro hik
      rw [shift hclear good i (k + 1) (by omega) le_rfl (.inl hi), ih (by omega), advance q 0 i hi,
        rev, rev, antipode (hr i hi hik)]
      ring_nf
      simp [sq, side_sq]
  have h := key k (by omega) le_rfl
  have hn : edge q k ≠ 0 := fun e => by simp [Lit, e] at hu
  rw [diagonal, e₁, side_neg hn] at h
  show turns q (k + 1) = -1
  rw [show turns q (k + 1) = turns q k * turn (edge q k) (edge q (k + 1)) from
    Finset.prod_range_succ _ _, h, he]
  ring_nf
  simp [sq, side_sq, turn_sq,
    show track q 0 k * track q 0 k = 1 by simp [track, turns, ← Finset.prod_mul_distrib, turn_sq]]

end
