import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H2_R1_H1_R1

/- A regular hexagon and its centre admit squared distances 1, 3 and 4.
If at most one vertex sees a new distance, two opposite pairs still use
only those three values. Their projections determine the squared radius.
The only noncentral possibilities coincide with a vertex of the third pair. -/


namespace IrisHex

open Complex
open scoped ComplexConjugate

def Old (x : ℝ) : Prop := x = 1 ∨ x = 3 ∨ x = 4

def Axis (z : ℂ) : Prop := z ^ 6 = 1

def PairOK (y z : ℂ) : Prop := Old (dist y z ^ 2) ∧ Old (dist y (-z) ^ 2)

def proj (y z : ℂ) : ℝ := 2 * (y * conj z).re

lemma unit {z : ℂ} (hz : Axis z) : ‖z‖ = 1 := norm_eq_one_of_pow_eq_one hz (by norm_num)

lemma old_root {u : ℂ} (h6 : Axis u) (h1 : u ≠ 1) : Old (‖u - 1‖ ^ 2) := by
  have hn := unit h6
  unfold Old
  rcases sq_eq_one_iff.mp ((pow_mul u 3 2).symm.trans h6) with h | h
  · have : (u - 1) * (u ^ 2 + u + 1) = 0 := by linear_combination h
    have q := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h1)
    right; left
    simpa [hn] using congrArg norm (show (u - 1) ^ 2 = -3 * u by linear_combination q)
  · have : (u + 1) * (u ^ 2 - u + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with q | q
    · rw [eq_neg_of_add_eq_zero_left q]; norm_num
    · rw [show u - 1 = u ^ 2 by linear_combination -q, norm_pow, hn]; norm_num

lemma old_sq {z w : ℂ} (hz : z = 0 ∨ Axis z) (hw : w = 0 ∨ Axis w)
    (hne : z ≠ w) : Old (dist z w ^ 2) := by
  rcases hz with rfl | hz
  · rcases hw with rfl | hw
    · exact (hne rfl).elim
    · simp [Old, unit hw]
  rcases hw with rfl | hw
  · simp [Old, unit hz]
  have w0 : w ≠ 0 := by rintro rfl; norm_num [Axis] at hw
  have := old_root (u := z / w) (by unfold Axis at *; rw [div_pow, hz, hw, div_one])
    (mt (div_eq_one_iff_eq w0).mp hne)
  rwa [div_sub_one w0, norm_div, unit hw, div_one, ← dist_eq_norm] at this

lemma opposite {z : ℂ} (h : Axis z) : Axis (-z) := (Even.neg_pow (by decide) z).trans h

lemma alternative (y z w : ℂ) (hz : Axis z) (hw : Axis w) (h : z ^ 2 ≠ w ^ 2)
    (e : ∀ s t, Axis s → Axis t → ¬Old (dist y s ^ 2) → ¬Old (dist y t ^ 2) → s = t) :
    PairOK y z ∨ PairOK y w := by
  have bad : ∀ a, Axis a → ¬PairOK y a → ∃ b, Axis b ∧ ¬Old (dist y b ^ 2) ∧ b ^ 2 = a ^ 2 :=
    fun a ha H => (not_and_or.mp H).elim (⟨a, ha, ·, rfl⟩) (⟨-a, opposite ha, ·, neg_sq a⟩)
  by_contra! H
  obtain ⟨s, hs, ns, es⟩ := bad z hz H.1
  obtain ⟨t, ht, nt, et⟩ := bad w hw H.2
  exact h (by rw [← es, ← et, e s t hs ht ns nt])

lemma proj_neg (y z : ℂ) : proj y (-z) = -proj y z := by simp [proj]; ring

lemma proj_sub (y z w : ℂ) : proj y (w - z) = proj y w - proj y z := by simp [proj, mul_sub]

lemma distance (y z : ℂ) (hz : Axis z) : dist y z ^ 2 = normSq y + 1 - proj y z := by
  rw [dist_eq_norm, Complex.sq_norm, normSq_sub, normSq_eq_norm_sq z, unit hz, one_pow]
  rfl

lemma forbid (y z w : ℂ) (hz : Axis z) (hw : Axis w) (hd : Axis (w - z))
    (hr : 0 < normSq y) (hy : ∀ x, Axis x → 0 < dist y x ^ 2)
    (h : 3 * normSq y = proj y z ^ 2 + proj y w ^ 2 - proj y z * proj y w)
    (ha : PairOK y z) (hb : PairOK y w) : False := by
  have hc := hy _ hd
  have he := hy _ (opposite hd)
  simp only [PairOK, distance, opposite, hz, hw, hd, proj_neg, proj_sub, sub_neg_eq_add]
    at ha hb hc he
  rcases ha with ⟨h1 | h1 | h1, h2 | h2 | h2⟩ <;>
    rcases hb with ⟨h3 | h3 | h3, h4 | h4 | h4⟩ <;> nlinarith

lemma no_extension (y : ℂ) (hr : 0 < normSq y) (hy : ∀ x, Axis x → 0 < dist y x ^ 2)
    (e : ∀ s t, Axis s → Axis t → ¬Old (dist y s ^ 2) → ¬Old (dist y t ^ 2) → s = t) :
    False := by
  let s := Real.sqrt 3
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let u : ℂ := ⟨1/2,s/2⟩
  have hu2 : u ^ 2 = u - 1 := by
    apply Complex.ext <;> simp [u, sq] <;> nlinarith
  have ax {x : ℂ} (h : x ^ 3 = 1 ∨ x ^ 3 = -1) : Axis x :=
    (pow_mul x 3 2).trans (sq_eq_one_iff.mpr h)
  have h1 : Axis 1 := one_pow 6
  have hu : Axis u := ax (.inr (by linear_combination (u + 1) * hu2))
  have hv : Axis (u - 1) := ax (.inl (by linear_combination (u - 2) * hu2))
  have hu4 : (u - 1) ^ 2 = -u := by linear_combination hu2
  have him : u.im ≠ 0 := by simp [u, s]
  have hbase : 3 * normSq y = proj y 1 ^ 2 + proj y u ^ 2 - proj y 1 * proj y u := by
    simp [proj, u, normSq_apply]
    linear_combination -y.im ^ 2 * hs
  have hvp := proj_sub y 1 u
  have left : PairOK y 1 → PairOK y u → False := forbid y 1 u h1 hu hv hr hy hbase
  have right : PairOK y u → PairOK y (u - 1) → False := by
    apply forbid y u (u - 1) hu hv _ hr hy
    · rw [hvp]; linear_combination hbase
    · convert opposite h1 using 1; ring
  have outer : PairOK y 1 → PairOK y (u - 1) → False := by
    intro g k
    refine forbid y 1 (-(u - 1)) h1 (opposite hv) ?_ hr hy ?_ g ⟨k.2, by rw [neg_neg]; exact k.1⟩
    · convert opposite hu using 1; ring
    · rw [proj_neg, hvp]; linear_combination hbase
  rcases alternative y 1 u h1 hu (by simp [hu2, Complex.ext_iff, him.symm]) e with g | g
  · exact (alternative y u (u - 1) hu hv (by simp [hu2, hu4, Complex.ext_iff, CharZero.eq_neg_self_iff, him]) e).elim
      (left g) (outer g)
  · exact (alternative y 1 (u - 1) h1 hv (by simp [hu4, Complex.ext_iff, him]) e).elim
      (fun k => left k g) (right g)

end IrisHex

open IrisHex in
theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H2_R1_H1_R1.H3 := by
  classical
  intro T hT y hyt
  have hy : ∀ z ∈ T, 0 < dist y z ^ 2 := fun z hz =>
    pow_pos (dist_pos.mpr (ne_of_mem_of_not_mem hz hyt).symm) 2
  have mem : ∀ z, Axis z → z ∈ T := fun z hz => (hT z).mpr (.inr hz)
  let D := T.offDiag.image (fun p => dist p.1 p.2)
  have bad : ∀ z, Axis z → ¬ Old (dist y z ^ 2) → z ∈ T.filter (fun x => dist y x ∉ D) := by
    refine fun z hz hbad => Finset.mem_filter.mpr ⟨mem z hz, fun hd => hbad ?_⟩
    obtain ⟨⟨u,v⟩, huv, he⟩ := Finset.mem_image.mp hd
    obtain ⟨hu,hv,hne⟩ := Finset.mem_offDiag.mp huv
    rw [← he]
    exact old_sq ((hT _).mp hu) ((hT _).mp hv) hne
  by_contra h
  apply no_extension y
    (Complex.normSq_pos.mpr (ne_of_mem_of_not_mem ((hT 0).mpr (.inl rfl)) hyt).symm)
    (fun z hz => hy z (mem z hz))
  intro s t hs ht hns hnt
  exact Finset.card_le_one_iff.mp (Nat.le_of_lt_succ (lt_of_not_ge h)) (bad s hs hns) (bad t ht hnt)
