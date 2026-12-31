import OMAStatements.S_e_freezetag_ratio
import Mathlib

-- Credit: @Qwert-ly

noncomputable section

namespace OMA.S_e_freezetag_ratio.Disk

open scoped Real

def embed (x : Vec) : ℂ := ⟨x.1, x.2⟩

def rad (x : Vec) : ℝ := ‖embed x‖

def pt (r a : ℝ) : Vec := (r * Real.cos a, r * Real.sin a)

def Dir (d : ℝ) : Prop := d = 1 ∨ d = -1

theorem dir_neg {d : ℝ} (h : Dir d) : Dir (-d) := by
  rcases h with h | h
  · exact Or.inr (by rw [h])
  · exact Or.inl (by rw [h, neg_neg])

theorem dir_abs {d : ℝ} (h : Dir d) (x : ℝ) : |d * x| = |x| := by
  rcases h with rfl | rfl <;> simp

theorem travel_eq (x y : Vec) : travel x y = ‖embed x - embed y‖ := by
  simp only [travel, Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    embed, sq]

theorem travel_nn (x y : Vec) : 0 ≤ travel x y :=
  Real.sqrt_nonneg _

theorem tri_dist (x y z : Vec) : travel x z ≤ travel x y + travel y z := by
  rw [travel_eq, travel_eq, travel_eq]
  calc
    _ = ‖(embed x - embed y) + (embed y - embed z)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _

theorem rad_nn (x : Vec) : 0 ≤ rad x := norm_nonneg _

theorem rad_le {x : Vec} (h : sqV x ≤ 1) : rad x ≤ 1 := by
  rw [rad, Complex.norm_def, Real.sqrt_le_iff, one_pow]
  exact ⟨zero_le_one, by simpa only [embed, Complex.normSq_apply, sqV, sq] using h⟩

theorem pt_sq (r s a b : ℝ) :
    travel (pt r a) (pt s b) ^ 2 =
      (r - s) ^ 2 + r * s * (2 - 2 * Real.cos (a-b)) := by
  rw [travel, Real.sq_sqrt (by positivity), Real.cos_sub]
  simp only [pt]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq a + s ^ 2 * Real.sin_sq_add_cos_sq b

theorem on_ray (r s a : ℝ) : travel (pt r a) (pt s a) = |r-s| := by
  apply (sq_eq_sq₀ (travel_nn _ _) (abs_nonneg _)).mp
  rw [pt_sq, sub_self, Real.cos_zero, sq_abs]
  ring

theorem at_zero {r : ℝ} (hr : 0 ≤ r) (a : ℝ) : travel (0,0) (pt r a) = r := by
  have h := on_ray 0 r a
  simpa only [pt, zero_mul, zero_sub, abs_neg, abs_of_nonneg hr] using h

theorem along_arc {r d u : ℝ} (hr : 0 ≤ r) (hd : Dir d) (hu : 0 ≤ u) (a : ℝ) :
    travel (pt r a) (pt r (a+d*u)) ≤ r*u := by
  apply le_of_sq_le_sq _ (mul_nonneg hr hu)
  rw [pt_sq, show a - (a+d*u) = -(d*u) by ring, Real.cos_neg]
  have hcos : 2 - 2*Real.cos (d*u) ≤ u^2 := by
    have h := Real.one_sub_sq_div_two_le_cos (x := d*u)
    rcases hd with rfl | rfl <;> linarith only [h]
  linarith only [mul_le_mul_of_nonneg_left hcos (mul_nonneg hr hr)]

theorem turn (r a : ℝ) {d : ℝ} (hd : Dir d) :
    pt r (a - d*(2*π)) = pt r a := by
  rcases hd with rfl | rfl <;>
    simp [pt, Real.cos_sub_two_pi, Real.sin_sub_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem angle_window (x : Vec) (l : ℝ) :
    ∃ b, l ≤ b ∧ b ≤ l + 2*π ∧ x = pt (rad x) b := by
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico
    (show (0 : ℝ) < 2*π by positivity) (Complex.arg (embed x)) l
  rw [zsmul_eq_mul] at hn
  refine ⟨_, hn.1, hn.2.le, ?_⟩
  rw [pt, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi, rad,
    Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  rfl

theorem lift_angle (x : Vec) (a l : ℝ) {d : ℝ} (hd : Dir d) :
    ∃ u, l ≤ u ∧ u ≤ l + 2*π ∧ x = pt (rad x) (a+d*u) := by
  rcases hd with rfl | rfl
  · obtain ⟨b,hb,hb',e⟩ := angle_window x (a+l)
    refine ⟨b-a, by linarith, by linarith, ?_⟩
    rw [show a + 1*(b-a) = b by ring]
    exact e
  · obtain ⟨b,hb,hb',e⟩ := angle_window x (a-l-2*π)
    refine ⟨a-b, by linarith, by linarith, ?_⟩
    rw [show a + -1*(a-b) = b by ring]
    exact e

-- The time bound is preserved when a virtual waypoint is removed.
variable {n : ℕ} {p : Fin n → Vec} {S : Finset (Fin n)}

theorem move {x y : Vec} {t T : ℝ} (h : Wake p y S t) (hc : travel x y + t ≤ T) :
    Wake p x S T := by
  have hxy := travel_nn x y
  have triangle (j : Fin n) := tri_dist x y (p j)
  cases h with
  | done ht => exact .done (by linarith)
  | visit i hi A B b hd hu ht ha hb =>
    exact .visit i hi A B b hd hu (by linarith [triangle i]) ha hb

def Two (p : Fin n → Vec) (x : Vec) (S : Finset (Fin n)) (t : ℝ) : Prop :=
  ∃ A B, Disjoint A B ∧ A ∪ B = S ∧ Wake p x A t ∧ Wake p x B t

theorem recruit {x y : Vec} {i : Fin n} {t T : ℝ} (hi : i ∈ S)
    (h : Two p y (S.erase i) t)
    (hc : travel x (p i) + travel (p i) y + t ≤ T) : Wake p x S T := by
  obtain ⟨A,B,hd,hu,ha,hb⟩ := h
  exact .visit i hi A B (travel (p i) y + t) hd hu (by linarith)
    (move ha le_rfl) (move hb le_rfl)

theorem split_work {x : Vec} {t : ℝ} (f g : Fin n → Prop)
    (cover : ∀ i ∈ S, f i ∨ g i)
    (left : ∀ A ⊆ S, (∀ i ∈ A, f i) → Wake p x A t)
    (right : ∀ A ⊆ S, (∀ i ∈ A, g i) → Wake p x A t) : Two p x S t := by
  classical
  let A := S.filter f
  let B := S.filter (fun i => ¬f i)
  refine ⟨A,B,Finset.disjoint_left.mpr ?_,?_,left A (Finset.filter_subset _ _) ?_,
    right B (Finset.filter_subset _ _) ?_⟩
  · intro i hi hj
    exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
  · ext i
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    tauto
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i hi
    obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hi
    exact (cover i hs).resolve_left hn

-- A law gives the two-robot costs, in units of radial width,
-- at the inner edge (i) and at the outer edge (o).
structure Law (t i o : ℝ) : Prop where
  ang : 0 ≤ t
  one : 1 ≤ i
  pos : 0 ≤ o
  ord : o ≤ i
  gap : i ≤ 1 + o
  top : i ≤ 81/50
  slope : 81/50 ≤ o + t/2
  inner : o^2 ≤ (i-1)*(1+2*o+t)
  outer : (1+i)^2 ≤ o*(1+2*i+t)

def frac (i o : ℝ) : ℝ := (1+o-i)/2
def fee (i o : ℝ) : ℝ := i + frac i o

variable {t i o : ℝ}

theorem frac_lo (h : Law t i o) : 0 ≤ frac i o := by
  unfold frac
  linarith only [h.gap]

theorem frac_hi (h : Law t i o) : frac i o ≤ 1/2 := by
  unfold frac
  linarith only [h.ord]

theorem mix_square {a b c u v w f g : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hx : a^2 ≤ b*c) (hy : u^2 ≤ v*w) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    (f*a+g*u)^2 ≤ (f*b+g*v)*(f*c+g*w) := by
  have cross : 2*a*u ≤ b*w + v*c := by
    apply le_of_sq_le_sq _ (by positivity)
    have hz := mul_le_mul hx hy (sq_nonneg u) (mul_nonneg hb hc)
    linarith only [hz, sq_nonneg (b*w-v*c)]
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg f),
    mul_le_mul_of_nonneg_left hy (sq_nonneg g),
    mul_le_mul_of_nonneg_left cross (mul_nonneg hf hg)]

theorem shorter {u : ℝ} (h : Law t i o) (hu : 0 ≤ u) (hut : u ≤ t) :
    ∃ j q, Law (t-u) j q ∧ j ≤ i + u/2 ∧ q ≤ o + u/2 := by
  by_cases ht : t = 0
  · have he : u = 0 := by linarith
    rw [he, sub_zero]
    exact ⟨i, o, h, by linarith, by linarith⟩
  have hp : 0 < t := lt_of_le_of_ne h.ang (Ne.symm ht)
  let b := u/t
  let a := 1-b
  have hb : 0 ≤ b := div_nonneg hu h.ang
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have hab : a+b = 1 := by unfold a; ring
  have hbt : b*t = u := div_mul_cancel₀ _ ht
  have hat : a*t = t-u := by unfold a; linarith only [hbt]
  have h1 := mul_le_mul_of_nonneg_left h.one ha
  have h2 := mul_le_mul_of_nonneg_left h.pos ha
  have h3 := mul_le_mul_of_nonneg_left h.ord ha
  have h4 := mul_le_mul_of_nonneg_left h.gap ha
  have h5 := mul_le_mul_of_nonneg_left h.top ha
  have h6 := mul_le_mul_of_nonneg_left h.slope ha
  have h7 := mul_le_mul_of_nonneg_left h.slope hb
  have h8 := mul_le_mul_of_nonneg_left h.ord hb
  refine ⟨a*i+b*(81/50), a*o+b*(81/50), ?_, ?_, ?_⟩
  · refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, ?_, ?_⟩
    · have hm := mix_square (sub_nonneg.mpr h.one)
        (show 0 ≤ 1+2*o+t by linarith [h.pos,h.ang])
        (show (0 : ℝ) ≤ 81/50-1 by norm_num)
        (show (0 : ℝ) ≤ 1+2*(81/50) by norm_num) h.inner
        (show (81/50 : ℝ)^2 ≤ (81/50-1)*(1+2*(81/50)) by norm_num) ha hb
      rw [show a*(i-1)+b*(81/50-1) = a*i+b*(81/50)-1 by linarith only [hab],
        show a*(1+2*o+t)+b*(1+2*(81/50)) =
          1+2*(a*o+b*(81/50))+(t-u) by linarith only [hab,hat]] at hm
      exact hm
    · have hm := mix_square h.pos
        (show 0 ≤ 1+2*i+t by linarith [h.one,h.ang])
        (show (0 : ℝ) ≤ 81/50 by norm_num)
        (show (0 : ℝ) ≤ 1+2*(81/50) by norm_num) h.outer
        (show (1+(81/50 : ℝ))^2 ≤ (81/50)*(1+2*(81/50)) by norm_num) ha hb
      rw [show a*(1+i)+b*(1+81/50) = 1+(a*i+b*(81/50)) by linarith only [hab],
        show a*(1+2*i+t)+b*(1+2*(81/50)) =
          1+2*(a*i+b*(81/50))+(t-u) by linarith only [hab,hat]] at hm
      exact hm
  · have hmi : a*i+b*i = i := by rw [← add_mul,hab,one_mul]
    linarith only [h7,h8,hbt,hmi]
  · have hmo : a*o+b*o = o := by rw [← add_mul,hab,one_mul]
    linarith only [h7,hbt,hmo]

-- For an inner start, l is the fraction of the width in the inner part.
theorem inner_cut (h : Law t i o) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ (1+o+t)*l-t ≤ i ∧ 1+o-o*l ≤ i := by
  have hpos : 0 < 1+2*o+t := by linarith [h.pos,h.ang]
  let l := (1+o+t)/(1+2*o+t)
  have eq : l*(1+2*o+t) = 1+o+t := div_mul_cancel₀ _ hpos.ne'
  have last : 1+o-o*l ≤ i := by
    apply (mul_le_mul_iff_left₀ hpos).mp
    have he : o*(l*(1+2*o+t)) = o*(1+o+t) := by rw [eq]
    linarith only [h.inner,he]
  exact ⟨l, div_nonneg (by linarith [h.pos,h.ang]) hpos.le,
    (div_le_iff₀ hpos).mpr (by linarith [h.pos]), by linarith only [last,eq], last⟩

-- For an outer start, l is the fraction in the outer part.
theorem outer_cut (h : Law t i o) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ (1+i)*l ≤ o ∧ 1+i-(t+i)*l ≤ o := by
  have hpos : 0 < 1+2*i+t := by linarith [h.one,h.ang]
  let l := (1+i)/(1+2*i+t)
  have eq : l*(1+2*i+t) = 1+i := div_mul_cancel₀ _ hpos.ne'
  have first : (1+i)*l ≤ o := by
    apply (mul_le_mul_iff_left₀ hpos).mp
    have he : (1+i)*(l*(1+2*i+t)) = (1+i)*(1+i) := by rw [eq]
    linarith only [h.outer,he]
  exact ⟨l, div_nonneg (by linarith [h.one]) hpos.le,
    (div_le_iff₀ hpos).mpr (by linarith [h.one,h.ang]), first, by linarith only [first,eq]⟩

def entry (r R i o : ℝ) : ℝ := r + frac i o * (R-r)

def Arc (a d t : ℝ) (x : Vec) : Prop :=
  ∃ u, 0 ≤ u ∧ u ≤ t ∧ x = pt (rad x) (a+d*u)

def Band (p : Fin n → Vec) (S : Finset (Fin n)) (r R a d t : ℝ) : Prop :=
  ∀ j ∈ S, r ≤ rad (p j) ∧ rad (p j) ≤ R ∧ Arc a d t (p j)

def Crown (p : Fin n → Vec) (S : Finset (Fin n)) : Prop :=
  ∀ {r R a d t i o : ℝ}, 0 ≤ r → r ≤ R → Dir d → Law t i o →
    Band p S r R a d t →
    Wake p (pt (entry r R i o) a) S (R*t + fee i o*(R-r))

variable {r R a d : ℝ}

theorem entry_mem (hr : r ≤ R) (h : Law t i o) :
    r ≤ entry r R i o ∧ entry r R i o ≤ R := by
  unfold entry
  have hw := sub_nonneg.mpr hr
  constructor
  · linarith only [mul_nonneg (frac_lo h) hw]
  · linarith only [mul_le_mul_of_nonneg_right (frac_hi h) hw,hr]

-- If the two robots are x units from the inner circle and y from the outer
-- circle, interpolate the two corner cuts. Both travel costs are convex.
theorem radial_cut {x y : ℝ} (h : Law t i o) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ x+y ∧
      |x-frac i o*q| + fee i o*q - (x+y-q)*t ≤ i*y+o*x ∧
      |x-(q+frac i o*(x+y-q))| + fee i o*(x+y-q) ≤ i*y+o*x := by
  obtain ⟨a,ha,ha',h1,h2⟩ := inner_cut h
  obtain ⟨b,hb,hb',h3,h4⟩ := outer_cut h
  let q := a*y+(1-b)*x
  have hk := frac_lo h
  have hk' : frac i o ≤ 1 := by linarith only [frac_hi h]
  have hq : 0 ≤ q := add_nonneg (mul_nonneg ha hy) (mul_nonneg (sub_nonneg.mpr hb') hx)
  have hq' : q ≤ x+y := by
    unfold q
    linarith only [mul_le_mul_of_nonneg_right ha' hy,mul_nonneg hb hx]
  refine ⟨q,hq,hq',?_,?_⟩
  · have hn : 0 ≤ 1-frac i o*(1-b) := by
      linarith only [hk',mul_nonneg hk hb]
    have bound : |x-frac i o*q| ≤ frac i o*a*y + (1-frac i o*(1-b))*x := by
      unfold q
      exact abs_le.mpr ⟨by linarith only [mul_nonneg hn hx],
        by linarith only [mul_nonneg (mul_nonneg hk ha) hy]⟩
    have cost : frac i o*a*y + (1-frac i o*(1-b))*x + fee i o*q - (x+y-q)*t =
        ((1+o+t)*a-t)*y + (1+i-(t+i)*b)*x := by
      unfold q fee frac
      ring
    linarith only [cost,bound,mul_le_mul_of_nonneg_right h1 hy,
      mul_le_mul_of_nonneg_right h4 hx]
  · have hn : 0 ≤ a+frac i o*(1-a) :=
      add_nonneg ha (mul_nonneg hk (sub_nonneg.mpr ha'))
    have bound : |x-(q+frac i o*(x+y-q))| ≤
        (a+frac i o*(1-a))*y+(1-frac i o)*b*x := by
      unfold q
      exact abs_le.mpr ⟨by linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hk') hb) hx],
        by linarith only [mul_nonneg hn hy]⟩
    have cost : (a+frac i o*(1-a))*y+(1-frac i o)*b*x + fee i o*(x+y-q) =
        (1+o-o*a)*y + (1+i)*b*x := by
      unfold q fee frac
      ring
    linarith only [cost,bound,mul_le_mul_of_nonneg_right h2 hy,
      mul_le_mul_of_nonneg_right h3 hx]

theorem two_radial {s : ℝ} (ih : ∀ A ⊆ S, Crown p A)
    (h0 : 0 ≤ r) (hl : r ≤ s) (hh : s ≤ R) (hd : Dir d) (h : Law t i o)
    (hs : Band p S r R a d t) :
    Two p (pt s a) S (R*t+i*(R-s)+o*(s-r)) := by
  obtain ⟨q,hq,hq',hi,ho⟩ := radial_cut h (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)
  rw [show s-r+(R-s) = R-r by ring] at hq' hi ho
  have hm : r ≤ r+q := le_add_of_nonneg_right hq
  have hm' : r+q ≤ R := by linarith only [hq']
  apply split_work (fun j => rad (p j) ≤ r+q) (fun j => r+q ≤ rad (p j))
  · exact fun _ _ => le_total _ _
  · intro A hA hsub
    have sub : Band p A r (r+q) a d t := fun j hj =>
      ⟨(hs j (hA hj)).1,hsub j hj,(hs j (hA hj)).2.2⟩
    apply move (ih A hA h0 hm hd h sub)
    rw [on_ray,show s-entry r (r+q) i o = s-r-frac i o*q by unfold entry; ring]
    linarith only [hi]
  · intro A hA hsub
    have sub : Band p A (r+q) R a d t := fun j hj =>
      ⟨hsub j hj,(hs j (hA hj)).2⟩
    apply move (ih A hA (h0.trans hm) hm' hd h sub)
    rw [on_ray,show s-entry (r+q) R i o = s-r-(q+frac i o*(R-r-q)) by unfold entry; ring]
    linarith only [ho]

theorem first_angle (hs : Band p S r R a d t) (hne : S.Nonempty) :
    ∃ j ∈ S, ∃ u, 0 ≤ u ∧ u ≤ t ∧ p j = pt (rad (p j)) (a+d*u) ∧
      Band p (S.erase j) r R (a+d*u) d (t-u) := by
  classical
  have hrep : ∀ j, ∃ u, j ∈ S → 0 ≤ u ∧ u ≤ t ∧ p j = pt (rad (p j)) (a+d*u) := by
    intro j
    by_cases hj : j ∈ S
    · obtain ⟨u,hu⟩ := (hs j hj).2.2
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose f hf using hrep
  obtain ⟨j,hj,hm⟩ := S.exists_min_image f hne
  obtain ⟨hu,hut,hx⟩ := hf j hj
  refine ⟨j,hj,f j,hu,hut,hx,?_⟩
  intro k hk
  have hks := Finset.mem_of_mem_erase hk
  obtain ⟨hl,hh,_⟩ := hs k hks
  obtain ⟨_,hkt,hkx⟩ := hf k hks
  refine ⟨hl,hh,f k - f j,sub_nonneg.mpr (hm k hks),by linarith only [hkt],?_⟩
  rw [show a+d*f j + d*(f k-f j) = a+d*f k by ring]
  exact hkx

-- A distance between points on fixed rays is convex under affine changes
-- in their two radii. This is why just two endpoints suffice per radial cell.
theorem affine_point (r s a f g : ℝ) :
    embed (pt (f*r+g*s) a) = f • embed (pt r a) + g • embed (pt s a) := by
  apply Complex.ext <;> simp [embed, pt, Complex.real_smul] <;> ring

theorem affine_travel {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (r s u v a b : ℝ) :
    travel (pt (f*r+g*s) a) (pt (f*u+g*v) b) ≤
      f*travel (pt r a) (pt u b) + g*travel (pt s a) (pt v b) := by
  rw [travel_eq, travel_eq, travel_eq, affine_point, affine_point]
  rw [show f • embed (pt r a) + g • embed (pt s a) -
        (f • embed (pt u b) + g • embed (pt v b)) =
        f • (embed (pt r a) - embed (pt u b)) +
        g • (embed (pt s a) - embed (pt v b)) by
        rw [smul_sub,smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hf,abs_of_nonneg hg]

theorem between {l z h : ℝ} (hl : l ≤ z) (hh : z ≤ h) :
    ∃ f g : ℝ, 0 ≤ f ∧ 0 ≤ g ∧ f+g = 1 ∧ f*l+g*h = z := by
  rcases (hl.trans hh).eq_or_lt with hlh | hlh
  · exact ⟨1,0,by norm_num,by norm_num,by norm_num,by linarith⟩
  · have hp := sub_pos.mpr hlh
    let g := (z-l)/(h-l)
    have hg : 0 ≤ g := div_nonneg (sub_nonneg.mpr hl) hp.le
    have hg' : g ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    have he : g*(h-l) = z-l := div_mul_cancel₀ _ hp.ne'
    exact ⟨1-g,g,by linarith,hg,by ring,by linarith only [he]⟩

theorem visit_here {x : Vec} {j : Fin n} {T : ℝ} (hj : j ∈ S)
    (h : Two p (p j) (S.erase j) (T - travel x (p j))) : Wake p x S T := by
  obtain ⟨A,B,hd,hu,hA,hB⟩ := h
  exact .visit j hj A B (T - travel x (p j)) hd hu (by linarith) hA hB

-- At a fixed first angle, the travel distance is convex in the radius
-- of the first visit. The remaining two-robot bound is affine in it.
theorem radial_price {v b s T : ℝ} (hl : r ≤ s) (hh : s ≤ R)
    (low : travel (pt v a) (pt r b) + R*t + i*(R-r) ≤ T)
    (high : travel (pt v a) (pt R b) + R*t + o*(R-r) ≤ T) :
    travel (pt v a) (pt s b) + R*t + i*(R-s) + o*(s-r) ≤ T := by
  obtain ⟨f,g,hf,hg,hs,he⟩ := between hl hh
  have hdist := affine_travel hf hg v v r R a b
  rw [← add_mul,hs,one_mul,he] at hdist
  have hi : f*(R-r) = R-s := by
    have hR : f*R+g*R = R := by rw [← add_mul,hs,one_mul]
    linarith only [he,hR]
  have ho : g*(R-r) = s-r := by
    have hr : f*r+g*r = r := by rw [← add_mul,hs,one_mul]
    linarith only [he,hr]
  have h1 : i*(f*(R-r)) = i*(R-s) := by rw [hi]
  have h2 : o*(g*(R-r)) = o*(s-r) := by rw [ho]
  have h3 : f*(R*t)+g*(R*t) = R*t := by rw [← add_mul,hs,one_mul]
  have h4 : f*T+g*T = T := by rw [← add_mul,hs,one_mul]
  linarith only [h1,h2,h3,h4,hdist,mul_le_mul_of_nonneg_left low hf,
    mul_le_mul_of_nonneg_left high hg]

theorem travel_self (x : Vec) : travel x x = 0 := by simp [travel]

theorem turn_source {v u s b : ℝ} (hv : 0 ≤ v) (hd : Dir d) (hu : 0 ≤ u) (a : ℝ) :
    travel (pt v a) (pt s (b+d*u)) ≤ v*u + travel (pt v a) (pt s b) := by
  have same : travel (pt v (a+d*u)) (pt s (b+d*u)) = travel (pt v a) (pt s b) := by
    apply (sq_eq_sq₀ (travel_nn _ _) (travel_nn _ _)).mp
    rw [pt_sq,pt_sq,show a+d*u-(b+d*u) = a-b by ring]
  exact (tri_dist _ (pt v (a+d*u)) _).trans (add_le_add (along_arc hv hd hu a) same.le)

-- The source radius v can be anywhere in the inner half of the crown.
-- Move that source along its circle through the first occupied angle.
theorem enter_crown {v b T : ℝ} (ih : ∀ A ⊂ S, Crown p A)
    (h0 : 0 ≤ r) (hr : r ≤ R) (hd : Dir d) (h : Law t i o) (hs : Band p S r R b d t)
    (hv : 0 ≤ v) (hv' : v+(R-r)/2 ≤ R)
    (low : travel (pt v a) (pt r b) + R*t + i*(R-r) ≤ T)
    (high : travel (pt v a) (pt R b) + R*t + o*(R-r) ≤ T) :
    Wake p (pt v a) S T := by
  rcases S.eq_empty_or_nonempty with he | hne
  · subst S
    have hi : 0 ≤ i := zero_le_one.trans h.one
    refine .done ?_
    linarith only [low, travel_nn (pt v a) (pt r b),
      mul_nonneg (h0.trans hr) h.ang, mul_nonneg hi (sub_nonneg.mpr hr)]
  obtain ⟨j,hj,u,hu,hut,hx,rest⟩ := first_angle hs hne
  have hl := (hs j hj).1
  have hh := (hs j hj).2.1
  have cost := radial_price hl hh low high
  obtain ⟨i',o',h',hi',ho'⟩ := shorter h hu hut
  have sub : ∀ A ⊆ S.erase j, Crown p A := fun A hA =>
    ih A (Finset.ssubset_of_subset_of_ssubset hA (Finset.erase_ssubset hj))
  have trip := turn_source (s := rad (p j)) (b := b) hv hd hu a
  rw [← hx] at trip
  apply recruit hj (two_radial sub h0 hl hh hd h' rest)
  rw [← hx,travel_self]
  linarith only [trip,cost,mul_le_mul_of_nonneg_right hv' hu,
    mul_le_mul_of_nonneg_right hi' (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_right ho' (sub_nonneg.mpr hl)]

theorem crown_all (p : Fin n → Vec) (S : Finset (Fin n)) : Crown p S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro r R a d t i o h0 hr hd h hs
    have hm := entry_mem hr h
    have hhalf : entry r R i o+(R-r)/2 ≤ R := by
      unfold entry
      linarith only [mul_le_mul_of_nonneg_right (frac_hi h) (sub_nonneg.mpr hr)]
    apply enter_crown ih h0 hr hd h hs (h0.trans hm.1) hhalf
    · rw [on_ray,abs_of_nonneg (sub_nonneg.mpr hm.1)]
      unfold entry fee
      linarith
    · rw [on_ray,abs_of_nonpos (sub_nonpos.mpr hm.2)]
      unfold entry fee frac
      linarith

-- A direct approach checks both extreme radii for the first visit.
-- A relay recruits a sleeper who can start two opposite sweeps.
def target : ℝ := 41/10

def Direct (r e u t : ℝ) : Prop :=
  ∃ i o, Law t i o ∧ ∀ a b : ℝ, |a-b| ≤ u →
    r+e+travel (pt r a) (pt r b)+t+i*(1-r) ≤ target ∧
    r+e+travel (pt r a) (pt 1 b)+t+o*(1-r) ≤ target

def Relay (r s u t : ℝ) : Prop :=
  ∃ i o, Law t i o ∧ ∀ a b : ℝ, |a-b| ≤ u →
    r+travel (pt r a) (pt s b)+|s-entry r 1 i o|+t+fee i o*(1-r) ≤ target

def RingBand (p : Fin n → Vec) (S : Finset (Fin n)) (r : ℝ) : Prop :=
  ∀ j ∈ S, r ≤ rad (p j) ∧ rad (p j) ≤ 1

def Fan (a d t : ℝ) (x : Vec) : Prop := Arc a d t x ∨ Arc a (-d) t x

theorem direct_job {b e u : ℝ} {x : Vec}
    (plan : Direct r e u t) (h0 : 0 ≤ r) (hr : r ≤ 1)
    (hd : Dir d) (hab : |a-b| ≤ u) (hs : RingBand p S r)
    (cover : ∀ j ∈ S, Arc b d t (p j)) (hsource : x = pt r a) :
    Wake p x S (target-r-e) := by
  obtain ⟨i,o,h,hpay⟩ := plan
  have band : Band p S r 1 b d t := fun j hj =>
    ⟨(hs j hj).1,(hs j hj).2,cover j hj⟩
  rw [hsource]
  apply enter_crown (fun A _ => crown_all p A) h0 hr hd h band h0 (by linarith only [hr])
  · linarith only [(hpay a b hab).1]
  · linarith only [(hpay a b hab).2]

theorem relay_job {s u b : ℝ}
    (plan : Relay r s u t) (h0 : 0 ≤ r) (hr : r ≤ 1)
    (hd : Dir d) (hab : |a-b| ≤ u) (hs : RingBand p S r)
    (cover : ∀ j ∈ S, Fan b d t (p j)) :
    Two p (pt s b) S (target-r-travel (pt r a) (pt s b)) := by
  obtain ⟨i,o,h,hpay⟩ := plan
  have job (v : ℝ) (hv : Dir v) (A : Finset (Fin n)) (sub : A ⊆ S)
      (ha : ∀ j ∈ A, Arc b v t (p j)) :
      Wake p (pt s b) A (target-r-travel (pt r a) (pt s b)) := by
    have band : Band p A r 1 b v t := fun j hj =>
      ⟨(hs j (sub hj)).1,(hs j (sub hj)).2,ha j hj⟩
    apply move (crown_all p A h0 hr hv h band)
    rw [on_ray]
    linarith only [hpay a b hab]
  exact split_work (fun j => Arc b d t (p j)) (fun j => Arc b (-d) t (p j))
    cover (job d hd) (job (-d) (dir_neg hd))

theorem direct_fan {b e u : ℝ}
    (plan : Direct r e u t) (h0 : 0 ≤ r) (hr : r ≤ 1)
    (hd : Dir d) (hab : |a-b| ≤ u) (hs : RingBand p S r)
    (cover : ∀ j ∈ S, Fan b d t (p j)) :
    Two p (pt r a) S (target-r-e) := by
  apply split_work (fun j => Arc b d t (p j)) (fun j => Arc b (-d) t (p j)) cover
  · intro A hA hcov
    exact direct_job plan h0 hr hd hab (fun j hj => hs j (hA hj)) hcov rfl
  · intro A hA hcov
    exact direct_job plan h0 hr (dir_neg hd) hab (fun j hj => hs j (hA hj)) hcov rfl

-- Each inequality in a plan allows overlap. split_work assigns a sleeper
-- on a shared boundary to just one of the two incident regions.
def Three (r s u : ℝ) : Prop :=
  ∃ x y, 0 ≤ x ∧ 2*π ≤ 2*x+y ∧ Relay r s u x ∧ Direct r 0 |u-x| y

def Four (r s t v : ℝ) : Prop :=
  ∃ x y, 0 ≤ x ∧ π ≤ x+y ∧ Relay r s |v| x ∧
    ∀ a b : ℝ, |a-b| ≤ t →
      Direct r (travel (pt r a) (pt r b)) |π+v-t| y

def Gap (r f g : ℝ) : Prop :=
  ∃ x y, 2*π ≤ f+g+x+y ∧ Direct r 0 f x ∧ Direct r 0 g y

def Plans (r t : ℝ) : Prop :=
  Three r r t ∨
  ∃ f g, 0 ≤ f ∧ 0 ≤ g ∧ g ≤ π ∧ Gap r f g ∧
    ∀ v s : ℝ, -g ≤ v → v ≤ f → r ≤ s → s ≤ 1 →
      Three r s |v| ∨ (v < t ∧ Four r s t v)

theorem fan_mem {b u x : ℝ} {z : Vec}
    (hl : -x ≤ u) (hh : u ≤ x) (he : z = pt (rad z) (b+d*u)) : Fan b d x z := by
  rcases le_total 0 u with hu | hu
  · exact Or.inl ⟨u,hu,hh,he⟩
  · refine Or.inr ⟨-u,by linarith,by linarith,?_⟩
    rw [neg_mul_neg]
    exact he

theorem cover_three {b x y : ℝ} (hd : Dir d)
    (hw : 2*π ≤ 2*x+y) (z : Vec) :
    Fan b d x z ∨ Arc (b+d*x) d y z := by
  obtain ⟨u,hl,hh,e⟩ := lift_angle z b (-x) hd
  rcases le_total u x with h | h
  · exact Or.inl (fan_mem hl h e)
  · refine Or.inr ⟨u-x,sub_nonneg.mpr h,by linarith,?_⟩
    rw [show b+d*x+d*(u-x) = b+d*u by ring]
    exact e

theorem cover_four {b x y : ℝ} (hd : Dir d) (hw : π ≤ x+y) (z : Vec) :
    Fan b d x z ∨ Fan (b+d*π) d y z := by
  obtain ⟨u,hl,hh,e⟩ := lift_angle z b (-x) hd
  rcases le_total u x with h | h
  · exact Or.inl (fan_mem hl h e)
  · refine Or.inr (fan_mem (u := u-π) (by linarith) (by linarith) ?_)
    rw [show b+d*π+d*(u-π) = b+d*u by ring]
    exact e

theorem cover_gap {f g x y : ℝ} {z : Vec} (hd : Dir d)
    (hw : 2*π ≤ f+g+x+y)
    (he : ∃ u, f ≤ u ∧ u ≤ -g+2*π ∧ z = pt (rad z) (a+d*u)) :
    Arc (a+d*f) d x z ∨ Arc (a-d*g) (-d) y z := by
  obtain ⟨u,huf,hh,e⟩ := he
  rcases le_total u (f+x) with hu | hu
  · refine Or.inl ⟨u-f,sub_nonneg.mpr huf,by linarith,?_⟩
    rw [show a+d*f+d*(u-f) = a+d*u by ring]
    exact e
  · refine Or.inr ⟨2*π-g-u,by linarith,by linarith,?_⟩
    rw [show a-d*g + -d*(2*π-g-u) = a+d*u-d*(2*π) by ring, turn _ _ hd]
    exact e

theorem shift_abs {d : ℝ} (hd : Dir d) (a u : ℝ) : |a-(a+d*u)| = |u| := by
  rw [show a-(a+d*u) = -(d*u) by ring, abs_neg, dir_abs hd]

theorem split_leaders {x : Vec} {T : ℝ} (lf lg f g : Fin n → Prop)
    (separate : ∀ j ∈ S, lf j → lg j → False)
    (cover : ∀ j ∈ S, f j ∨ g j)
    (left : ∀ A ⊆ S, (∀ j ∈ S, lf j → j ∈ A) → (∀ j ∈ A, lf j ∨ f j) → Wake p x A T)
    (right : ∀ A ⊆ S, (∀ j ∈ S, lg j → j ∈ A) → (∀ j ∈ A, lg j ∨ g j) → Wake p x A T) :
    Two p x S T := by
  classical
  let sel := fun j => (lf j ∨ f j) ∧ ¬lg j
  let A := S.filter sel
  let B := S.filter (fun j => ¬sel j)
  refine ⟨A,B,Finset.disjoint_left.mpr ?_,?_,
    left A (Finset.filter_subset _ _) ?_ ?_,right B (Finset.filter_subset _ _) ?_ ?_⟩
  · intro j hj hk
    exact (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hj).2
  · ext j
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    tauto
  · intro j hj lead
    exact Finset.mem_filter.mpr ⟨hj,Or.inl lead,separate j hj lead⟩
  · intro j hj
    exact (Finset.mem_filter.mp hj).2.1
  · intro j hj lead
    exact Finset.mem_filter.mpr ⟨hj,fun h => h.2 lead⟩
  · intro j hj
    obtain ⟨hjS,hn⟩ := Finset.mem_filter.mp hj
    by_cases hl : lg j
    · exact Or.inl hl
    · exact Or.inr ((cover j hjS).resolve_left fun h => hn ⟨Or.inr h,hl⟩)

theorem use_three {s u : ℝ} {j : Fin n}
    (h0 : 0 ≤ r) (hr : r ≤ 1) (hd : Dir d) (hu : 0 ≤ u)
    (hs : RingBand p S r) (hj : j ∈ S) (e : p j = pt s (a+d*u))
    (plan : Three r s u) :
    Two p (pt r a) S (target-r) := by
  obtain ⟨x,y,_,hw,rel,go⟩ := plan
  let b := a+d*u
  have ab : |a-b| ≤ u := ((shift_abs hd a u).trans (abs_of_nonneg hu)).le
  have ac : |a-(b + -d*x)| ≤ |u-x| := by
    apply le_of_eq
    rw [show b + -d*x = a+d*(u-x) by unfold b; ring,shift_abs hd]
  apply split_leaders (fun k => k = j) (fun _ => False)
    (fun k => Fan b (-d) x (p k)) (fun k => Arc (b + -d*x) (-d) y (p k))
  · exact fun _ _ _ hf => hf
  · exact fun k _ => cover_three (b := b) (dir_neg hd) hw (p k)
  · intro A hA hlead hcov
    have hjA : j ∈ A := hlead j hj rfl
    apply visit_here hjA
    rw [e]
    exact relay_job (p := p) (S := A.erase j) rel h0 hr (dir_neg hd) ab
      (fun k hk => hs k (hA (Finset.mem_of_mem_erase hk)))
      (fun k hk => (hcov k (Finset.mem_of_mem_erase hk)).resolve_left
        (Finset.ne_of_mem_erase hk))
  · intro A hA _ hcov
    have hh := direct_job (p := p) (S := A) go h0 hr (dir_neg hd) ac
      (fun k hk => hs k (hA hk)) (fun k hk => (hcov k hk).resolve_left id) (rfl : pt r a = pt r a)
    simpa only [sub_zero] using hh

theorem use_four {s v : ℝ} {j k : Fin n}
    (h0 : 0 ≤ r) (hr : r ≤ 1) (hd : Dir d) (ht : 0 ≤ t)
    (hs : RingBand p S r) (hj : j ∈ S) (hk : k ∈ S) (hne : j ≠ k)
    (ej : p j = pt s (a+d*v)) (ek : p k = pt r (a+d*t))
    (plan : Four r s t v) :
    Two p (pt r a) S (target-r) := by
  obtain ⟨x,y,_,hw,rel,go⟩ := plan
  let b := a+d*v
  have ab : |a-b| ≤ |v| := (shift_abs hd a v).le
  have ak : |a-(a+d*t)| ≤ t := ((shift_abs hd a t).trans (abs_of_nonneg ht)).le
  have ac : |a+d*t-(b+d*π)| ≤ |π+v-t| := by
    apply le_of_eq
    rw [show a+d*t-(b+d*π) = -(d*(π+v-t)) by unfold b; ring,abs_neg,dir_abs hd]
  apply split_leaders (fun l => l = j) (fun l => l = k)
    (fun l => Fan b d x (p l)) (fun l => Fan (b+d*π) d y (p l))
  · intro l _ h1 h2
    exact hne (h1.symm.trans h2)
  · exact fun l _ => cover_four (b := b) hd hw (p l)
  · intro A hA lead cov
    apply visit_here (lead j hj rfl)
    rw [ej]
    exact relay_job (p := p) (S := A.erase j) rel h0 hr hd ab
      (fun l hl => hs l (hA (Finset.mem_of_mem_erase hl)))
      (fun l hl => (cov l (Finset.mem_of_mem_erase hl)).resolve_left
        (Finset.ne_of_mem_erase hl))
  · intro A hA lead cov
    apply visit_here (lead k hk rfl)
    rw [ek]
    exact direct_fan (p := p) (S := A.erase k) (go a (a+d*t) ak) h0 hr hd ac
      (fun l hl => hs l (hA (Finset.mem_of_mem_erase hl)))
      (fun l hl => (cov l (Finset.mem_of_mem_erase hl)).resolve_left
        (Finset.ne_of_mem_erase hl))

theorem use_gap {f g : ℝ} {k : Fin n} (h0 : 0 ≤ r) (hr : r ≤ 1) (hd : Dir d)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hg' : g ≤ π) (ht : 0 ≤ t) (ht' : t ≤ π)
    (hs : RingBand p S r) (ek : p k = pt (rad (p k)) (a+d*t))
    (hn : ¬∃ j ∈ S, ∃ v, -g ≤ v ∧ v ≤ f ∧ p j = pt (rad (p j)) (a+d*v) ∧ (j = k → v = t))
    (plan : Gap r f g) :
    Two p (pt r a) S (target-r) := by
  obtain ⟨x,y,hw,left,right⟩ := plan
  apply split_work (fun j => Arc (a+d*f) d x (p j)) (fun j => Arc (a-d*g) (-d) y (p j))
  · intro j hj
    apply cover_gap hd hw
    by_cases same : j = k
    · subst j
      refine ⟨t,?_,by linarith,ek⟩
      by_contra! small
      exact hn ⟨k,hj,t,by linarith,small.le,ek,fun _ => rfl⟩
    · obtain ⟨u,hl,hh,e⟩ := lift_angle (p j) a (-g) hd
      refine ⟨u,?_,hh,e⟩
      by_contra! small
      exact hn ⟨j,hj,u,hl,small.le,e,fun he => (same he).elim⟩
  · intro A hA hcov
    have h := direct_job (p := p) (S := A) left h0 hr hd
      ((shift_abs hd a f).trans (abs_of_nonneg hf)).le
      (fun k hk => hs k (hA hk)) hcov (rfl : pt r a = pt r a)
    simpa only [sub_zero] using h
  · intro A hA hcov
    have hu : |a-(a-d*g)| ≤ g := by
      apply le_of_eq
      rw [sub_sub_cancel,dir_abs hd,abs_of_nonneg hg]
    have h := direct_job (p := p) (S := A) right h0 hr (dir_neg hd) hu
      (fun k hk => hs k (hA hk)) hcov (rfl : pt r a = pt r a)
    simpa only [sub_zero] using h

theorem orient {v : ℝ} (hd : Dir d) :
    ∃ e : ℝ, Dir e ∧ d*v = e*|v| := by
  rcases le_total 0 v with hv | hv
  · exact ⟨d,hd,by rw [abs_of_nonneg hv]⟩
  · exact ⟨-d,dir_neg hd,by rw [abs_of_nonpos hv,neg_mul_neg]⟩

theorem apply_plans {k : Fin n} (h0 : 0 ≤ r) (hr : r ≤ 1) (hd : Dir d)
    (ht : 0 ≤ t) (ht' : t ≤ π) (hs : RingBand p S r) (hk : k ∈ S)
    (rk : rad (p k) = r)
    (ek : p k = pt r (a+d*t)) (plan : Plans r t) :
    Two p (pt r a) S (target-r) := by
  rcases plan with plan | ⟨f,g,hf,hg,hg',gap,nextPlan⟩
  · exact use_three h0 hr hd ht hs hk ek plan
  by_cases found : ∃ j ∈ S, ∃ v, -g ≤ v ∧ v ≤ f ∧ p j = pt (rad (p j)) (a+d*v) ∧ (j = k → v = t)
  · obtain ⟨j,hj,v,hl,hh,ev,hrep⟩ := found
    obtain ⟨hs0,hs1⟩ := hs j hj
    rcases nextPlan v (rad (p j)) hl hh hs0 hs1 with h | ⟨hlt,h⟩
    · obtain ⟨e,he,hve⟩ := orient (v := v) hd
      rw [hve] at ev
      exact use_three h0 hr he (abs_nonneg v) hs hj ev h
    · have hne : j ≠ k := by
        intro hsame
        exact hlt.ne (hrep hsame)
      exact use_four h0 hr hd ht hs hj hk hne ev ek h
  · exact use_gap (k := k) (t := t) h0 hr hd hf hg hg' ht ht' hs
      (by rw [rk]; exact ek) found gap

theorem solve_of_plans (schedules : ∀ r t : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ t → t ≤ π → Plans r t)
    (n : ℕ) (p : Fin n → Vec) (disk : ∀ j, sqV (p j) ≤ 1) :
    Wake p (0,0) Finset.univ target := by
  classical
  let all : Finset (Fin n) := Finset.univ
  change Wake p (0,0) all target
  rcases all.eq_empty_or_nonempty with empty | ne
  · rw [empty]
    exact .done (by norm_num [target])
  obtain ⟨j,hj,min1⟩ := all.exists_min_image (fun k => rad (p k)) ne
  obtain ⟨a,_,_,ej⟩ := angle_window (p j) 0
  rcases (all.erase j).eq_empty_or_nonempty with empty | ne'
  · apply Wake.visit j hj ∅ ∅ 0 (by simp) (by simp [empty])
    · rw [ej, at_zero (rad_nn _)]
      linarith [rad_le (disk j), show target = 41/10 from rfl]
    · exact .done le_rfl
    · exact .done le_rfl
  obtain ⟨k,hk,min2⟩ := (all.erase j).exists_min_image (fun l => rad (p l)) ne'
  let r := rad (p k)
  have h0 : 0 ≤ r := rad_nn _
  have hr : r ≤ 1 := rad_le (disk k)
  have hrj : rad (p j) ≤ r := min1 k (Finset.mem_of_mem_erase hk)
  have hs : RingBand p (all.erase j) r := fun l hl => ⟨min2 l hl,rad_le (disk l)⟩
  obtain ⟨v,hl,hh,ek⟩ := lift_angle (p k) a (-π) (d := 1) (Or.inl rfl)
  obtain ⟨d,hd,eq⟩ := orient (v := v) (d := 1) (Or.inl rfl)
  rw [eq] at ek
  have hv : |v| ≤ π := abs_le.mpr ⟨hl,by linarith⟩
  have work := apply_plans h0 hr hd (abs_nonneg v) hv hs hk rfl ek
    (schedules r |v| h0 hr (abs_nonneg v) hv)
  apply recruit hj work
  rw [ej, at_zero (rad_nn _),on_ray,abs_of_nonpos (sub_nonpos.mpr hrj)]
  linarith

-- A rational bound on the square of a unit chord. The only approximation
-- needed here is the elementary sine estimate at one quarter of the angle.
def poly (u : ℝ) : ℝ := u/4 - (u/4)^3/6 + (u/4)^5/100

theorem chord_poly {x u g : ℝ} (hx : |x| ≤ u) (hu : u ≤ π)
    (hp : 2*poly u ^ 2 ≤ 1) (hg : 16*poly u ^ 2*(1-poly u ^ 2) ≤ g) :
    2 - 2*Real.cos x ≤ g := by
  have hu0 := (abs_nonneg x).trans hx
  have hv : 0 ≤ u/4 := by linarith
  have hv' : u/4 ≤ 1 := by linarith [Real.pi_lt_four]
  have hs := Real.sin_bound (x := u/4) (by rwa [abs_of_nonneg hv])
  rw [abs_of_nonneg hv] at hs
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi hv (by linarith)
  have hs1 : Real.sin (u/4) ≤ poly u := by
    unfold poly
    linarith only [(abs_le.mp hs).2]
  have hs2 := pow_le_pow_left₀ hs0 hs1 2
  have hprod := mul_nonneg (sub_nonneg.mpr hs2)
    (show 0 ≤ 1 - poly u ^ 2 - Real.sin (u/4)^2 by linarith)
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hu hx
  rw [Real.cos_abs] at hcos
  have heq : 2 - 2*Real.cos u =
      16 * Real.sin (u/4)^2 * (1 - Real.sin (u/4)^2) := by
    conv_lhs => rw [show u = 2*(2*(u/4)) by ring,Real.cos_two_mul,Real.cos_two_mul_eq_one_sub]
    ring
  linarith only [heq,hprod,hcos,hg]

def Price (z e k c t u : ℝ) : Prop :=
  ∀ a b : ℝ, |a-b| ≤ u →
    (1+e)*z + travel (pt z a) (pt (z+k*(1-z)) b) + t + c*(1-z) ≤ target

theorem price_range {l z h e k c t u : ℝ} (hl : l ≤ z) (hh : z ≤ h)
    (low : Price l e k c t u) (high : Price h e k c t u) :
    Price z e k c t u := by
  intro a b hab
  obtain ⟨f,g,hf,hg,hs,he⟩ := between hl hh
  have htk : f*k + g*k = k := by rw [← add_mul,hs,one_mul]
  have m : f*(l+k*(1-l))+g*(h+k*(1-h)) = z+k*(1-z) := by
    rw [← he]
    linarith only [htk]
  have hdist := affine_travel hf hg l h (l+k*(1-l)) (h+k*(1-h)) a b
  rw [he,m] at hdist
  have ht : f*t+g*t = t := by rw [← add_mul,hs,one_mul]
  have hc : f*c+g*c = c := by rw [← add_mul,hs,one_mul]
  have hB : f*target+g*target = target := by rw [← add_mul,hs,one_mul]
  have he' : (1+e-c)*(f*l+g*h) = (1+e-c)*z := by rw [he]
  linarith only [hdist,ht,hc,hB,he',mul_le_mul_of_nonneg_left (low a b hab) hf,
    mul_le_mul_of_nonneg_left (high a b hab) hg]

theorem price_sq {z e k c t u G : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hk : 0 ≤ k)
    (hch : ∀ x : ℝ, |x| ≤ u → 2-2*Real.cos x ≤ G)
    (ht : 0 ≤ target-(1+e)*z-t-c*(1-z))
    (hq : (k*(1-z))^2+z*(z+k*(1-z))*G ≤ (target-(1+e)*z-t-c*(1-z))^2) :
    Price z e k c t u := by
  intro a b hab
  have hmul := mul_le_mul_of_nonneg_left (hch (a-b) hab)
    (mul_nonneg hz (add_nonneg hz (mul_nonneg hk (sub_nonneg.mpr hz1))))
  have hdist : travel (pt z a) (pt (z+k*(1-z)) b) ≤ target-(1+e)*z-t-c*(1-z) := by
    apply le_of_sq_le_sq _ ht
    rw [pt_sq]
    linarith only [hmul,hq]
  linarith only [hdist]

theorem direct_price {e u v : ℝ} (h : Law t i o)
    (hp : Price r e 0 i t u) (hp' : Price r e 1 o t u) (hv : v ≤ e*r) :
    Direct r v u t := by
  refine ⟨i,o,h,?_⟩
  intro a b hab
  have h1 := hp a b hab
  have h2 := hp' a b hab
  simp only [zero_mul,add_zero] at h1
  rw [show r+1*(1-r) = 1 by ring] at h2
  exact ⟨by linarith only [h1,hv],by linarith only [h2,hv]⟩

theorem fixed_price {u : ℝ} (h : Law t i o) (hr : r ≤ 1)
    (hp : Price r 0 0 (fee i o+frac i o) t u) : Relay r r u t := by
  refine ⟨i,o,h,?_⟩
  intro a b hab
  rw [abs_of_nonpos (sub_nonpos.mpr (entry_mem hr h).1)]
  have he := hp a b hab
  simp only [zero_mul,add_zero] at he
  unfold entry
  linarith only [he]

theorem relay_price {u s : ℝ} (h : Law t i o) (hlo : r ≤ s) (hhi : s ≤ 1)
    (hp : Price r 0 0 (fee i o+frac i o) t u)
    (hp' : Price r 0 1 (fee i o+1-frac i o) t u) : Relay r s u t := by
  refine ⟨i,o,h,?_⟩
  intro a b hab
  rcases le_total s (entry r 1 i o) with hl | hh
  · have he := hp a b hab
    simp only [zero_mul,add_zero] at he
    have hv := tri_dist (pt r a) (pt r b) (pt s b)
    rw [on_ray,abs_of_nonpos (sub_nonpos.mpr hlo)] at hv
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    unfold entry
    linarith only [he,hv]
  · have he := hp' a b hab
    rw [show r + 1*(1-r) = 1 by ring] at he
    have hv := tri_dist (pt r a) (pt 1 b) (pt s b)
    rw [on_ray,abs_of_nonneg (sub_nonneg.mpr hhi)] at hv
    rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    unfold entry
    linarith only [he,hv]

-- Integer certificates. Time, angles, radii, and squared unit chords are
-- written in units of 1/10000. The checks contain no real arithmetic.
def val (z : ℤ) : ℝ := (z : ℝ) / 10000

theorem cast_le_real {x y : ℤ} (h : x ≤ y) : (x : ℝ) ≤ (y : ℝ) :=
  Int.cast_mono h

theorem val_mono {x y : ℤ} (h : x ≤ y) : val x ≤ val y :=
  div_le_div_of_nonneg_right (cast_le_real h) (by norm_num)

theorem val_lt {x y : ℤ} (h : x < y) : val x < val y :=
  div_lt_div_of_pos_right (Int.cast_strictMono h) (by norm_num)

theorem val_add (x y : ℤ) : val (x+y) = val x + val y := by
  unfold val
  push_cast
  ring

theorem val_sub (x y : ℤ) : val (x-y) = val x - val y := by
  unfold val
  push_cast
  ring

theorem val_zero : val 0 = 0 := by norm_num [val]

theorem val_one : val 10000 = 1 := by norm_num [val]

theorem val_nn {x : ℤ} (h : 0 ≤ x) : 0 ≤ val x :=
  val_zero.symm.le.trans (val_mono h)

theorem low_pi : val 31415 ≤ π := by
  norm_num [val]
  linarith [Real.pi_gt_d4]

theorem high_pi : π ≤ val 31416 := by
  norm_num [val]
  linarith [Real.pi_lt_d4]

def lawOK (t i o : ℤ) : Bool :=
  decide (0 ≤ t ∧ 10000 ≤ i ∧ 0 ≤ o ∧ o ≤ i ∧ i ≤ 10000+o ∧ i ≤ 16200 ∧
    32400 ≤ 2*o+t ∧ o^2 ≤ (i-10000)*(10000+2*o+t) ∧
    (10000+i)^2 ≤ o*(10000+2*i+t))

theorem lawOK_sound {t i o : ℤ} (h : lawOK t i o = true) :
    Law (val t) (val i) (val o) := by
  simp only [lawOK,decide_eq_true_eq] at h
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hj⟩ := h
  have e := cast_le_real he
  have f := cast_le_real hf
  have g := cast_le_real hg
  have h1 := cast_le_real hh
  have h2 := cast_le_real hj
  push_cast at e f g h1 h2
  exact ⟨val_nn ha,val_one.symm.le.trans (val_mono hb),val_nn hc,val_mono hd,
    by unfold val; linarith only [e],
    by unfold val; linarith only [f],
    by unfold val; linarith only [g],
    by unfold val; linarith only [h1],
    by unfold val; linarith only [h2]⟩

def numerator (u : ℤ) : ℤ :=
   300*u*40000^4 - 50*u^3*40000^2 + 3*u^5

def denominator : ℤ := 300*40000^5

def chordOK (u g : ℤ) : Bool :=
  decide (40000 ≤ g ∨ (u ≤ 31415 ∧ 2*numerator u ^ 2 ≤ denominator ^ 2 ∧
    160000*numerator u ^ 2*(denominator^2 - numerator u ^ 2) ≤ g*denominator^4))

theorem numerator_eq (u : ℤ) :
    (numerator u : ℝ) = (denominator : ℝ) * poly (val u) := by
  unfold numerator denominator poly val
  push_cast
  ring

theorem chordOK_sound {u g : ℤ} (h : chordOK u g = true)
    (x : ℝ) (hx : |x| ≤ val u) : 2-2*Real.cos x ≤ val g := by
  simp only [chordOK,decide_eq_true_eq] at h
  rcases h with h | ⟨hu,hs,hq⟩
  · have hg := cast_le_real h
    push_cast at hg
    unfold val
    linarith only [hg,Real.neg_one_le_cos x]
  · apply chord_poly hx ((val_mono hu).trans low_pi)
    · have he := cast_le_real hs
      push_cast at he
      rw [numerator_eq] at he
      norm_num [denominator] at he
      linarith only [he]
    · have he := cast_le_real hq
      push_cast at he
      rw [numerator_eq] at he
      norm_num [denominator] at he
      change _ ≤ (g : ℝ)/10000
      linarith only [he]

def budget (z e k c t g : ℤ) : Bool :=
  let b := 41000*10000-(10000+e)*z-t*10000-c*(10000-z)
  let v := k*(10000-z)
  decide (0 ≤ z ∧ z ≤ 10000 ∧ 0 ≤ k ∧ 0 ≤ b ∧ v^2 + z*(10000*z+v)*g ≤ b^2)

theorem budget_sound {z e k c t u g : ℤ}
    (hq : chordOK u g = true) (h : budget z e k c t g = true) :
    Price (val z) (val e) (val k) (val c) (val t) (val u) := by
  simp only [budget,decide_eq_true_eq] at h
  obtain ⟨hz,hz1,hk,hb,hs⟩ := h
  apply price_sq (val_nn hz) ((val_mono hz1).trans val_one.le) (val_nn hk) (chordOK_sound hq)
  · have h' := cast_le_real hb
    push_cast at h'
    unfold target val
    linarith only [h']
  · have h' := cast_le_real hs
    push_cast at h'
    unfold target val
    linarith only [h']

def pairOK (l h e k c t u g : ℤ) : Bool :=
  decide (chordOK u g = true ∧ budget l e k c t g = true ∧ budget h e k c t g = true)

theorem pairOK_sound {l h e k c t u g : ℤ}
    (hl : val l ≤ r) (hh : r ≤ val h) (hp : pairOK l h e k c t u g = true) :
    Price r (val e) (val k) (val c) (val t) (val u) := by
  simp only [pairOK,decide_eq_true_eq] at hp
  exact price_range hl hh (budget_sound hp.1 hp.2.1) (budget_sound hp.1 hp.2.2)

-- A ticket records the angular width, entry fraction, radial coefficient,
-- upper bound on the initial angular displacement, and squared chord cap.
structure Ticket where
  width : ℤ
  k : ℤ
  c : ℤ
  angle : ℤ
  cap : ℤ

def Ticket.allowed (q : Ticket) : Bool :=
  lawOK q.width (q.c-q.k) (q.c+q.k-10000)

def Ticket.go (q : Ticket) (l h e : ℤ) : Bool :=
  decide (q.allowed = true ∧
    pairOK l h e 0 (q.c-q.k) q.width q.angle q.cap = true ∧
    pairOK l h e 10000 (q.c+q.k-10000) q.width q.angle q.cap = true)

def Ticket.fixed (q : Ticket) (l h : ℤ) : Bool :=
  decide (q.allowed = true ∧
    pairOK l h 0 0 (q.c+q.k) q.width q.angle q.cap = true)

def Ticket.anywhere (q : Ticket) (l h : ℤ) : Bool :=
  decide (q.fixed l h = true ∧
    pairOK l h 0 10000 (q.c+10000-q.k) q.width q.angle q.cap = true)

variable {l h e : ℤ} {q : Ticket}

theorem ticket_law (hq : q.allowed = true) :
    ∃ i o, Law (val q.width) i o ∧ frac i o = val q.k ∧ fee i o = val q.c := by
  refine ⟨_,_,lawOK_sound (t := q.width) (i := q.c-q.k) (o := q.c+q.k-10000) hq,?_,?_⟩
  · unfold frac val
    push_cast
    ring
  · unfold fee frac val
    push_cast
    ring

theorem ticket_go {v u : ℝ}
    (hl : val l ≤ r) (hh : r ≤ val h) (hq : q.go l h e = true)
    (he : v ≤ val e*r) (hu : u ≤ val q.angle) :
    Direct r v u (val q.width) := by
  simp only [Ticket.go,decide_eq_true_eq] at hq
  have law := lawOK_sound (t := q.width) (i := q.c-q.k) (o := q.c+q.k-10000) hq.1
  have hp := pairOK_sound hl hh hq.2.1
  have hp' := pairOK_sound hl hh hq.2.2
  rw [val_zero] at hp
  rw [val_one] at hp'
  obtain ⟨i',o',law',aux⟩ := direct_price law hp hp' he
  exact ⟨i',o',law',fun a b hab => aux a b (hab.trans hu)⟩

theorem ticket_free {u : ℝ}
    (hl : val l ≤ r) (hh : r ≤ val h) (hq : q.go l h 0 = true)
    (hu : u ≤ val q.angle) :
    Direct r 0 u (val q.width) :=
  ticket_go hl hh hq (by simp [val_zero]) hu

theorem ticket_fixed {u : ℝ}
    (hl : val l ≤ r) (hh : r ≤ val h) (hr : r ≤ 1) (hq : q.fixed l h = true)
    (hu : u ≤ val q.angle) :
    Relay r r u (val q.width) := by
  simp only [Ticket.fixed,decide_eq_true_eq] at hq
  obtain ⟨i,o,law,hk,hc⟩ := ticket_law hq.1
  have hp := pairOK_sound hl hh hq.2
  rw [val_zero,val_add,← hk,← hc] at hp
  obtain ⟨i',o',law',aux⟩ := fixed_price law hr hp
  exact ⟨i',o',law',fun a b hab => aux a b (hab.trans hu)⟩

theorem ticket_anywhere {s u : ℝ}
    (hl : val l ≤ r) (hh : r ≤ val h) (hs : r ≤ s) (hs' : s ≤ 1)
    (hq : q.anywhere l h = true) (hu : u ≤ val q.angle) :
    Relay r s u (val q.width) := by
  simp only [Ticket.anywhere,decide_eq_true_eq] at hq
  have fixed := hq.1
  simp only [Ticket.fixed,decide_eq_true_eq] at fixed
  obtain ⟨i,o,law,hk,hc⟩ := ticket_law fixed.1
  have hp := pairOK_sound hl hh fixed.2
  have hp' := pairOK_sound hl hh hq.2
  rw [val_zero,val_add,← hk,← hc] at hp
  rw [val_zero,val_sub,val_add,val_one,← hk,← hc] at hp'
  obtain ⟨i',o',law',aux⟩ := relay_price law hs hs' hp hp'
  exact ⟨i',o',law',fun a b hab => aux a b (hab.trans hu)⟩

def chargeOK (b g e : ℤ) : Bool :=
  decide (0 ≤ e ∧ chordOK b g = true ∧ 10000*g ≤ e^2)

theorem charge_sound {b g : ℤ} (hc : chargeOK b g e = true) (hr : 0 ≤ r)
    (x y : ℝ) (hxy : |x-y| ≤ val b) :
    travel (pt r x) (pt r y) ≤ val e*r := by
  simp only [chargeOK,decide_eq_true_eq] at hc
  have hq := cast_le_real hc.2.2
  push_cast at hq
  have he : val g ≤ (val e)^2 := by unfold val; linarith only [hq]
  have hch := (chordOK_sound hc.2.1 (x-y) hxy).trans he
  apply le_of_sq_le_sq _ (mul_nonneg (val_nn hc.1) hr)
  rw [pt_sq]
  linarith only [mul_le_mul_of_nonneg_right hch (sq_nonneg r)]


theorem val_neg (z : ℤ) : val (-z) = -val z := by
  unfold val
  push_cast
  ring

theorem two_pi : 2*π ≤ val 62832 := by
  have he : val 62832 = 2*val 31416 := by norm_num [val]
  linarith only [high_pi,he]

def Block (l h a b : ℤ) : Prop :=
  ∀ r : ℝ, val l ≤ r → r ≤ val h → 0 ≤ r → r ≤ 1 →
    ∀ t : ℝ, val a ≤ t → t ≤ val b → Plans r t

def Near (l h a b : ℤ) : Prop :=
  ∀ r : ℝ, val l ≤ r → r ≤ val h → 0 ≤ r → r ≤ 1 →
    ∀ u : ℝ, val a ≤ u → u ≤ val b → ∀ s : ℝ, r ≤ s → s ≤ 1 → Three r s u

theorem joinAngle {l h a m b : ℤ} (left : Block l h a m) (right : Block l h m b) :
    Block l h a b := by
  intro r hl hh h0 hr t ha hb
  rcases le_total t (val m) with he | he
  · exact left r hl hh h0 hr t ha he
  · exact right r hl hh h0 hr t he hb

theorem joinRadius {l m h a b : ℤ} (low : Block l m a b) (high : Block m h a b) :
    Block l h a b := by
  intro r hl hh h0 hr
  rcases le_total r (val m) with he | he
  · exact low r hl he h0 hr
  · exact high r he hh h0 hr

theorem joinNear {l h a m b : ℤ} (left : Near l h a m) (right : Near l h m b) :
    Near l h a b := by
  intro r hl hh h0 hr u ha hb
  rcases le_total u (val m) with he | he
  · exact left r hl hh h0 hr u ha he
  · exact right r hl hh h0 hr u he hb

def tripleOK (l h a b : ℤ) (x y : Ticket) : Bool :=
  decide (0 ≤ x.width ∧ 62832 ≤ x.width+x.width+y.width ∧ b ≤ x.angle ∧
    x.width-a ≤ y.angle ∧ b-x.width ≤ y.angle ∧ y.go l h 0 = true)

theorem three_fit {a b : ℤ} {x y : Ticket} {s u : ℝ}
    (hl : val l ≤ r) (hh : r ≤ val h) (ha : val a ≤ u) (hb : u ≤ val b)
    (ht : tripleOK l h a b x y = true)
    (hx : u ≤ val x.angle → Relay r s u (val x.width)) : Three r s u := by
  simp only [tripleOK,decide_eq_true_eq] at ht
  obtain ⟨hp,hw,hu,hv,hw',hy⟩ := ht
  have h1 := two_pi.trans (val_mono hw)
  rw [val_add,val_add] at h1
  have h2 := val_mono hv
  have h3 := val_mono hw'
  rw [val_sub] at h2 h3
  refine ⟨val x.width,val y.width,val_nn hp,by linarith only [h1],
    hx (hb.trans (val_mono hu)),ticket_free hl hh hy ?_⟩
  exact abs_le.mpr ⟨by linarith only [ha,h2],by linarith only [hb,h3]⟩

theorem unitBlock (l h a b : ℤ) (x y : Ticket)
    (test : tripleOK l h a b x y = true ∧ x.fixed l h = true) :
    Block l h a b := by
  intro r hl hh _ hr t ha hb
  exact Or.inl (three_fit hl hh ha hb test.1 (ticket_fixed hl hh hr test.2))

theorem nearBlock (l h a b : ℤ) (x y : Ticket)
    (test : tripleOK l h a b x y = true ∧ x.anywhere l h = true) :
    Near l h a b := by
  intro r hl hh _ _ u ha hb s hs hs'
  exact three_fit hl hh ha hb test.1 (ticket_anywhere hl hh hs hs' test.2)

def gapOK (l h f g : ℤ) (x y : Ticket) : Bool :=
  decide (0 ≤ f ∧ 0 ≤ g ∧ g ≤ 31415 ∧ 62832 ≤ f+g+x.width+y.width ∧
    f ≤ x.angle ∧ g ≤ y.angle ∧ x.go l h 0 = true ∧ y.go l h 0 = true)

theorem gap_sound {f g : ℤ} {x y : Ticket}
    (hl : val l ≤ r) (hh : r ≤ val h) (ht : gapOK l h f g x y = true) :
    0 ≤ val f ∧ 0 ≤ val g ∧ val g ≤ π ∧ Gap r (val f) (val g) := by
  simp only [gapOK,decide_eq_true_eq] at ht
  obtain ⟨hf,hg,hpi,hw,hx,hy,hx',hy'⟩ := ht
  have h1 := two_pi.trans (val_mono hw)
  rw [val_add,val_add,val_add] at h1
  exact ⟨val_nn hf,val_nn hg,(val_mono hpi).trans low_pi,val x.width,val y.width,h1,
    ticket_free hl hh hx' (val_mono hx),ticket_free hl hh hy' (val_mono hy)⟩

theorem finishNear (l h g : ℤ) (x : Ticket) (test : gapOK l h g g x x = true)
    (near : Near l h 0 g) : Block l h 0 31416 := by
  intro r hl hh h0 hr _ _ _
  obtain ⟨hf,hg,hpi,hgap⟩ := gap_sound hl hh test
  refine Or.inr ⟨val g,val g,hf,hg,hpi,hgap,?_⟩
  intro v s hv hv' hs hs'
  exact Or.inl (near r hl hh h0 hr |v| (val_zero.le.trans (abs_nonneg v))
    (abs_le.mpr ⟨hv,hv'⟩) s hs hs')

def quadOK (l h a b lo hi e : ℤ) (x y : Ticket) : Bool :=
  decide (0 ≤ x.width ∧ 31416 ≤ x.width+y.width ∧ -lo ≤ x.angle ∧ hi ≤ x.angle ∧
    31416+hi-a ≤ y.angle ∧ b-lo-31415 ≤ y.angle ∧
    x.anywhere l h = true ∧ y.go l h e = true)

theorem four_fit {a b lo hi g : ℤ} {x y : Ticket} {s v : ℝ}
    (hl : val l ≤ r) (hh : r ≤ val h) (h0 : 0 ≤ r)
    (ha : val a ≤ t) (hb : t ≤ val b) (hs : r ≤ s) (hs' : s ≤ 1)
    (hc : chargeOK b g e = true) (ht : quadOK l h a b lo hi e x y = true)
    (hlo : val lo ≤ v) (hhi : v ≤ val hi) : Four r s t v := by
  simp only [quadOK,decide_eq_true_eq] at ht
  obtain ⟨hp,hw,hu,hv,hu',hv',hx,hy⟩ := ht
  have h1 := high_pi.trans (val_mono hw)
  rw [val_add] at h1
  have h2 := val_mono hu
  rw [val_neg] at h2
  have h3 := val_mono hu'
  have h4 := val_mono hv'
  rw [val_sub,val_add] at h3
  rw [val_sub,val_sub] at h4
  have h5 : |v| ≤ val x.angle := abs_le.mpr
    ⟨by linarith only [hlo,h2],hhi.trans (val_mono hv)⟩
  have h6 : |π+v-t| ≤ val y.angle := abs_le.mpr
    ⟨by linarith only [h4,hlo,hb,low_pi],by linarith only [h3,hhi,ha,high_pi]⟩
  refine ⟨val x.width,val y.width,val_nn hp,h1,ticket_anywhere hl hh hs hs' hx h5,?_⟩
  intro c d hcd
  exact ticket_go hl hh hy (charge_sound hc h0 c d (hcd.trans hb)) h6

theorem boxBlock (l h a b f g w z e : ℤ) (u v x₁ y₁ x₂ y₂ x₃ y₃ : Ticket)
    (test : f < a ∧ chargeOK b z e = true ∧ gapOK l h f g u v = true ∧
      quadOK l h a b (-f) f e x₁ y₁ = true ∧ quadOK l h a b (-w) (-f) e x₂ y₂ = true ∧
      quadOK l h a b (-g) (-w) e x₃ y₃ = true) : Block l h a b := by
  intro r hl hh h0 _ t ha hb
  obtain ⟨hfa,hc,hj,h1,h2,h3⟩ := test
  obtain ⟨hf,hg,hpi,hgap⟩ := gap_sound hl hh hj
  refine Or.inr ⟨val f,val g,hf,hg,hpi,hgap,?_⟩
  intro q s hq hq' hs hs'
  refine Or.inr ⟨lt_of_le_of_lt hq' (lt_of_lt_of_le (val_lt hfa) ha),?_⟩
  rcases le_total (val (-f)) q with hq1 | hq1
  · exact four_fit hl hh h0 ha hb hs hs' hc h1 hq1 hq'
  rcases le_total (val (-w)) q with hq2 | hq2
  · exact four_fit hl hh h0 ha hb hs hs' hc h2 hq2 hq1
  · exact four_fit hl hh h0 ha hb hs hs' hc h3 (by rw [val_neg]; exact hq) hq2


-- Reconstruct the costs from the width by alternating the two quadratic
-- bounds in Law. Round upwards, then match parity so the entry fraction
-- lies on the grid. The checks below verify the resulting inequalities,
-- so no convergence assumption is needed.
def limits (t : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | n+1 =>
    let o := (limits t n).2
    let i := 10000 - (-(o^2) / (10000+2*o+t))
    (i, -(-((10000+i)^2) / (10000+2*i+t)))

def cap (u : ℤ) : ℤ :=
  let p := numerator u ^ 2
  let d := denominator ^ 2
  if u ≤ 31415 ∧ 2*p ≤ d then -(-(160000*p*(d-p)) / (d*d)) else 40000

def ticket (t u : ℤ) : Ticket :=
  let (i,o) := limits t 7
  let j := i + (i+o)%2
  let d : ℤ := if (10000+j)^2 ≤ o*(10000+2*j+t) then 0 else 1
  let k := (10000+o-j)/2
  ⟨t,k,j+d+k,u,cap u⟩

-- A list of cuts covers a single interval. The end of each piece supplies
-- the start of the next one, including the last equality at the right end.
def chain {α : Type} (stop : α → ℤ) (ok : ℤ → α → Bool) (z : ℤ) :
    ℤ → List α → Bool
  | _, [] => false
  | a, x::xs => ok a x && (if xs.isEmpty then decide (stop x = z)
    else chain stop ok z (stop x) xs)

theorem chain_sound {α : Type} {stop : α → ℤ} {ok : ℤ → α → Bool}
    {P : ℤ → ℤ → Prop} (step : ∀ a x, ok a x = true → P a (stop x))
    (glue : ∀ {a b c}, P a b → P b c → P a c)
    {a z : ℤ} {xs : List α} (h : chain stop ok z a xs = true) : P a z := by
  induction xs generalizing a with
  | nil => simp [chain] at h
  | cons x xs ih =>
    rw [chain,Bool.and_eq_true] at h
    obtain ⟨hx,rest⟩ := h
    split at rest
    · rw [← of_decide_eq_true rest]
      exact step _ _ hx
    exact glue (step _ _ hx) (ih rest)

def partner (a b t : ℤ) := ticket (62832-2*t) (max (t-a) (b-t))

def nearTest (l h a : ℤ) (p : ℤ × ℤ) : Bool :=
  let x := ticket p.2 p.1
  tripleOK l h a p.1 x (partner a p.1 p.2) && x.anywhere l h

theorem nearBand (l h g : ℤ) (xs : List (ℤ × ℤ))
    (test : let x := ticket (31416-g) g
            (gapOK l h g g x x && chain Prod.fst (nearTest l h) g 0 xs) = true) :
    Block l h 0 31416 := by
  have htest := Bool.and_eq_true_iff.mp test
  apply finishNear l h g _ htest.1
  refine chain_sound (P := Near l h) ?_ joinNear htest.2
  exact fun a p hp => nearBlock l h a p.1 (ticket p.2 p.1)
    (partner a p.1 p.2) (Bool.and_eq_true_iff.mp hp)

inductive Tile
  | three (b x : ℤ)
  | four (b f g w e u x y z : ℤ)

def Tile.stop : Tile → ℤ
  | .three b _ | .four b .. => b

def back (a b lo hi x : ℤ) : Ticket :=
  ticket (31416-x) (max (31416+hi-a) (b-lo-31415))

def testTile (l h a : ℤ) : Tile → Bool
  | .three b x =>
    tripleOK l h a b (ticket x b) (partner a b x) && (ticket x b).fixed l h
  | .four b f g w e u x y z =>
    decide (f < a) && (chargeOK b (cap b) e &&
      (gapOK l h f g (ticket u f) (ticket (62832-f-g-u) g) &&
       (quadOK l h a b (-f) f e (ticket x f) (back a b (-f) f x) &&
        (quadOK l h a b (-w) (-f) e (ticket y w) (back a b (-w) (-f) y) &&
         quadOK l h a b (-g) (-w) e (ticket z g) (back a b (-g) (-w) z)))))

theorem band (l h : ℤ) (xs : List Tile)
    (ok : chain Tile.stop (testTile l h) 31416 0 xs = true) :
    Block l h 0 31416 := by
  refine chain_sound (P := Block l h) ?_ joinAngle ok
  intro a tile test
  cases tile with
  | three b x =>
    exact unitBlock l h a b (ticket x b) (partner a b x) (Bool.and_eq_true_iff.mp test)
  | four b f g w e u x y z =>
    simp only [testTile,Bool.and_eq_true,decide_eq_true_eq] at test
    exact boxBlock l h a b f g w (cap b) e (ticket u f) (ticket (62832-f-g-u) g)
      (ticket x f) (back a b (-f) f x) (ticket y w) (back a b (-w) (-f) y)
      (ticket z g) (back a b (-g) (-w) z) test


theorem band00 : Block 0 1950 0 31416 :=
  band 0 1950 [
    .three 19158 20887,
    .three 31416 20033] (by decide +kernel)

theorem band01 : Block 1950 2050 0 31416 :=
  band 1950 2050 [
    .three 18177 20937,
    .three 31416 19881] (by decide +kernel)

theorem band02 : Block 2050 2070 0 31416 :=
  band 2050 2070 [
    .three 17997 20948,
    .three 31416 19871] (by decide +kernel)

theorem band03 : Block 2070 2085 0 31416 :=
  band 2070 2085 [
    .three 17868 20955,
    .three 31252 19853,
    .four 31416 7398 7484 7484 20000 23983 12395 12379 12379] (by decide +kernel)

theorem band04 : Block 2085 2095 0 31416 :=
  band 2085 2095 [
    .three 17783 20960,
    .three 31133 19840,
    .four 31416 7371 7516 7516 20000 23986 12432 12404 12404] (by decide +kernel)

theorem band05 : Block 2095 2105 0 31416 :=
  band 2095 2105 [
    .three 17699 20965,
    .three 31004 19826,
    .four 31416 7317 7528 7528 20000 24014 12465 12424 12424] (by decide +kernel)

theorem band06 : Block 2105 2120 0 31416 :=
  band 2105 2120 [
    .three 17568 20973,
    .three 30828 19807,
    .four 31215 7209 7614 7614 20000 24043 12508 12428 12428,
    .four 31416 7405 7514 7514 20000 23967 12468 12449 12449] (by decide +kernel)

theorem band07 : Block 2120 2145 0 31416 :=
  band 2120 2145 [
    .three 17374 20986,
    .three 30545 19776,
    .four 30827 7025 7782 7782 19993 24086 12573 12426 12426,
    .four 31120 7175 7629 7629 19999 24058 12546 12457 12457,
    .four 31416 7327 7477 7477 20000 24029 12517 12488 12488] (by decide +kernel)

theorem band08 : Block 2145 2170 0 31416 :=
  band 2145 2170 [
    .three 17174 20999,
    .three 30273 19746,
    .four 30709 6908 7871 7871 19989 24121 12652 12464 12464,
    .four 31149 7134 7643 7643 19999 24077 12609 12510 12510,
    .four 31416 7366 7504 7504 20000 23995 12564 12538 12538] (by decide +kernel)

theorem band09 : Block 2170 2205 0 31416 :=
  band 2170 2205 [
    .three 16913 21017,
    .three 29911 19706,
    .four 30293 6691 8065 8065 19970 24174 12746 12475 12475,
    .four 30686 6893 7858 7858 19988 24136 12710 12519 12519,
    .four 31093 7099 7647 7647 19998 24097 12671 12562 12562,
    .four 31416 7308 7483 7483 20000 24038 12628 12596 12596] (by decide +kernel)

theorem band10 : Block 2205 2245 0 31416 :=
  band 2205 2245 [
    .three 16630 21037,
    .three 29529 19662,
    .four 30015 6501 8219 8219 19953 24229 12861 12515 12515,
    .four 30503 6754 7957 7957 19981 24182 12814 12570 12570,
    .four 31003 7006 7699 7699 19997 24133 12764 12626 12626,
    .four 31416 7272 7486 7486 20000 24058 12713 12670 12670] (by decide +kernel)

theorem band11 : Block 2245 2290 0 31416 :=
  band 2245 2290 [
    .three 16316 21061,
    .three 29105 19613,
    .four 29699 6286 8396 8396 19929 24291 12991 12558 12558,
    .four 30305 6594 8074 8074 19971 24233 12934 12629 12629,
    .four 30935 6912 7748 7748 19995 24172 12872 12701 12701,
    .four 31416 7244 7495 7495 20000 24073 12806 12753 12753] (by decide +kernel)

theorem band12 : Block 2290 2330 0 31416 :=
  band 2290 2330 [
    .three 16055 21082,
    .three 28779 19573,
    .four 29646 6155 8478 8478 19924 24342 13115 12631 12631,
    .four 30538 6605 8008 8008 19982 24256 13029 12739 12739,
    .four 31416 7090 7548 7548 20000 24145 12935 12838 12838] (by decide +kernel)

theorem band13 : Block 2330 2370 0 31416 :=
  band 2330 2370 [
    .three 15812 21102,
    .three 28453 19533,
    .four 29481 6000 8595 8595 19909 24394 13233 12686 12686,
    .four 30551 6538 8028 8028 19983 24291 13130 12817 12817,
    .four 31416 7116 7576 7576 20000 24119 13014 12917 12917] (by decide +kernel)

theorem band14 : Block 2370 2430 0 31416 :=
  band 2370 2430 [
    .three 15454 21135,
    .three 27976 19476,
    .four 28892 5700 8867 8867 19844 24474 13380 12701 12701,
    .four 29820 6175 8359 8359 19939 24385 13292 12821 12821,
    .four 30786 6664 7848 7848 19991 24288 13194 12939 12939,
    .four 31416 7185 7515 7515 20000 24101 13085 13013 13013] (by decide +kernel)

theorem band15 : Block 2430 2500 0 31416 :=
  band 2430 2500 [
    .three 15069 21172,
    .three 27474 19413,
    .four 28476 5424 9097 9097 19787 24562 13565 12761 12761,
    .four 29512 5947 8528 8528 19912 24464 13470 12902 12902,
    .four 30586 6494 7952 7952 19984 24354 13361 13040 13040,
    .four 31416 7076 7517 7517 20000 24169 13238 13141 13141] (by decide +kernel)

theorem band16 : Block 2500 2600 0 31416 :=
  band 2500 2600 [
    .three 14567 21225,
    .three 26809 19330,
    .four 27701 5012 9470 9470 19659 24680 13800 12798 12798,
    .four 28593 5465 8965 8965 19804 24599 13718 12929 12929,
    .four 29505 5928 8463 8463 19911 24509 13630 13056 13056,
    .four 30451 6411 7953 7953 19978 24410 13531 13183 13183,
    .four 31416 6925 7445 7445 20000 24290 13421 13304 13304] (by decide +kernel)

theorem band17 : Block 2600 2690 0 31416 :=
  band 2600 2690 [
    .three 14152 21274,
    .three 26294 19256,
    .four 27616 4789 9604 9604 19643 24786 14069 12948 12948,
    .four 28982 5469 8839 8839 19855 24661 13943 13156 13156,
    .four 30431 6201 8050 8050 19977 24509 13795 13361 13361,
    .four 31416 7001 7526 7526 20000 24215 13617 13490 13490] (by decide +kernel)

theorem band18 : Block 2690 2815 0 31416 :=
  band 2690 2815 [
    .three 13622 21342,
    .three 25604 19164,
    .four 26794 4345 10011 10011 19472 24925 14352 12995 12995,
    .four 28017 4953 9306 9306 19715 24817 14245 13197 13197,
    .four 29282 5589 8597 8597 19889 24691 14119 13394 13394,
    .four 30628 6273 7865 7865 19986 24542 13974 13589 13589,
    .four 31416 7022 7440 7440 20000 24237 13800 13696 13696] (by decide +kernel)

theorem band19 : Block 2815 2940 0 31416 :=
  band 2815 2940 [
    .three 13141 21411,
    .three 25020 19074,
    .four 26533 4051 10215 10215 19410 25064 14692 13152 13152,
    .four 28114 4826 9298 9298 19731 24924 14553 13428 13428,
    .four 29798 5666 8359 8359 19937 24748 14379 13700 13700,
    .four 31416 6606 7485 7485 20000 24484 14162 13938 13938] (by decide +kernel)

theorem band20 : Block 2940 3115 0 31416 :=
  band 2940 3115 [
    .three 12546 21508,
    .three 23125 19117,
    .three 24244 18962,
    .four 25571 3537 10699 10699 19155 25240 15065 13210 13210,
    .four 26938 4204 9879 9879 19504 25126 14954 13472 13472,
    .four 28369 4910 9050 9050 19771 24987 14817 13731 13731,
    .four 29905 5678 8189 8189 19945 24818 14649 13990 13990,
    .four 31416 6537 7369 7369 20000 24575 14441 14222 14222] (by decide +kernel)

theorem band21 : Block 3115 3315 0 31416 :=
  band 3115 3315 [
    .three 11939 21622,
    .three 21527 19171,
    .three 23504 18840,
    .four 24948 3101 11077 10929 18967 25440 15540 13415 13365,
    .four 26465 3815 10146 10146 19394 25321 15423 13683 13683,
    .four 28083 4599 9195 9195 19726 25166 15271 14001 14001,
    .four 29834 5472 8200 8200 19940 24966 15076 14317 14317,
    .four 31416 6464 7337 7337 20000 24641 14823 14577 14577] (by decide +kernel)

theorem band22 : Block 3315 3540 0 31416 :=
  band 3315 3540 [
    .three 11348 21750,
    .three 20112 19240,
    .three 22784 18711,
    .four 24343 2679 11448 10207 18765 25657 16069 13993 13538,
    .four 26027 3435 10394 10394 19282 25535 15949 13923 13923,
    .four 27856 4302 9304 9304 19687 25362 15780 14314 14314,
    .four 29885 5293 8146 8146 19944 25125 15548 14709 14709,
    .four 31416 6459 7304 7304 20000 24664 15234 14978 14978] (by decide +kernel)

theorem band23 : Block 3540 3840 0 31416 :=
  band 3540 3840 [
    .three 10664 21925,
    .three 18562 19355,
    .three 21931 18561,
    .four 23221 2118 12069 9024 18347 25911 16668 14801 13624,
    .four 24604 2718 11165 10263 18854 25824 16584 14330 13981,
    .four 26142 3387 10197 10197 19312 25707 16468 14357 14357,
    .four 27835 4182 9172 9172 19683 25537 16304 14744 14744,
    .four 29725 5101 8079 8079 19931 25304 16077 15143 15143,
    .four 31416 6191 7141 7141 20000 24905 15766 15464 15464] (by decide +kernel)

theorem band24 : Block 3840 4190 0 31416 :=
  band 3840 4190 [
    .three 9992 22131,
    .three 17137 19500,
    .three 21135 18392,
    .four 22408 1638 12575 7733 18008 26210 17423 15808 13817,
    .four 23788 2211 11638 9165 18566 26135 17352 15247 14216,
    .four 25339 2856 10627 10451 19087 26027 17245 14716 14642,
    .four 27142 3628 9508 9508 19548 25865 17089 15107 15107,
    .four 29208 4596 8285 8285 19881 25617 16848 15596 15596,
    .four 31416 5787 7044 7044 20000 25221 16493 16063 16063] (by decide +kernel)

theorem band25 : Block 4190 4465 0 31416 :=
  band 4190 4465 [
    .three 9534 22295,
    .three 16133 19648,
    .three 20717 18238,
    .four 22761 1485 12471 7105 18159 26508 18250 16679 14305,
    .four 25123 2414 10903 9438 19021 26369 18115 15685 15022,
    .four 28036 3594 9112 9112 19718 26106 17858 15829 15829,
    .four 31416 5267 7199 7199 20000 25554 17361 16642 16642] (by decide +kernel)

theorem band26 : Block 4465 4815 0 31416 :=
  band 4465 4815 [
    .three 9023 22506,
    .three 15008 19862,
    .three 19672 18223,
    .three 20108 18093,
    .four 21136 1372 12485 6705 17418 26740 18892 17336 14632,
    .four 22975 1526 12197 7155 18248 26721 18873 17144 14771,
    .four 25158 2348 10736 9240 19032 26585 18740 16194 15477,
    .four 27956 3424 8996 8996 19705 26330 18493 16308 16308,
    .four 31416 5029 7020 7020 20000 25797 17990 17202 17202] (by decide +kernel)

theorem band27 : Block 4815 5190 0 31416 :=
  band 4815 5190 [
    .three 8548 22733,
    .three 13962 20114,
    .three 18525 18295,
    .three 19599 17931,
    .four 20109 1346 12243 6449 16890 27019 19687 18066 15161,
    .four 21038 1358 12221 6507 17369 27017 19684 18040 15174,
    .four 22927 1404 12132 6656 18228 27011 19679 17972 15220,
    .four 25279 2220 10579 8818 19069 26867 19540 16924 16020,
    .four 28454 3378 8611 8611 19784 26565 19247 17028 17028,
    .four 31416 5241 6927 6927 20000 25712 18586 17847 17847] (by decide +kernel)

theorem band28 : Block 5190 5540 0 31416 :=
  band 5190 5540 [
    .three 8139 22945,
    .three 13085 20373,
    .three 17495 18423,
    .three 19232 17771,
    .four 19644 1355 11867 6241 16636 27306 20524 18814 15790,
    .four 20367 1355 11864 6267 17027 27307 20524 18802 15792,
    .four 21747 1367 11837 6333 17710 27306 20522 18769 15807,
    .four 24209 1645 11264 7145 18719 27259 20475 18359 16122,
    .four 27571 2778 9109 9109 19635 26985 20209 17309 17309,
    .four 31416 4705 6899 6899 20000 26146 19517 18485 18485] (by decide +kernel)

theorem band29 : Block 5540 5815 0 31416 :=
  band 5540 5815 [
    .three 7860 23112,
    .three 12474 20581,
    .three 16714 18564,
    .three 19019 17633,
    .four 19685 1375 11419 6056 16659 27568 21292 19499 16436,
    .four 20881 1370 11430 6089 17291 27569 21293 19482 16431,
    .four 23412 1386 11395 6191 18422 27566 21290 19428 16450,
    .four 27267 2401 9320 8888 19574 27325 21055 17915 17663,
    .four 31416 4597 6936 6936 20000 26265 20220 19025 19025] (by decide +kernel)

theorem band30 : Block 5815 6065 0 31416 :=
  band 5815 6065 [
    .three 7626 23263,
    .three 11961 20776,
    .three 15981 18740,
    .three 18739 17551,
    .three 18810 17522,
    .four 19429 1391 11088 5918 16516 27768 21888 20028 16938,
    .four 20509 1380 11111 5937 17101 27771 21890 20017 16924,
    .four 22685 1379 11114 5997 18127 27771 21891 19984 16922,
    .four 26548 2020 9722 7791 19414 27618 21741 18943 17770,
    .four 31416 4150 6895 6895 20000 26648 20937 19472 19472] (by decide +kernel)

theorem band31 : Block 6065 6290 0 31416 :=
  band 6065 6290 [
    .three 7433 23399,
    .three 11534 20954,
    .three 15320 18932,
    .three 18317 17558,
    .three 18642 17423,
    .four 19240 1408 10770 5793 16408 27946 22425 20504 17409,
    .four 20257 1393 10803 5804 16969 27949 22428 20497 17389,
    .four 22240 1382 10828 5843 17934 27952 22430 20474 17373,
    .four 26193 1788 9903 7031 19325 27853 22333 19763 17956,
    .four 31416 3921 6853 6853 20000 26872 21510 19872 19872] (by decide +kernel)

theorem band32 : Block 6290 6490 0 31416 :=
  band 6290 6490 [
    .three 7275 23519,
    .three 11180 21112,
    .three 14735 19128,
    .three 17860 17616,
    .three 18502 17336,
    .four 19095 1422 10468 5677 16325 28104 22903 20931 17848,
    .four 20085 1406 10509 5686 16877 28107 22906 20925 17820,
    .four 21971 1388 10553 5713 17813 28111 22910 20908 17792,
    .four 26060 1644 9946 6502 19290 28046 22847 20421 18186,
    .four 31416 3828 6812 6812 20000 26993 21970 20224 20224] (by decide +kernel)

theorem band33 : Block 6490 6715 0 31416 :=
  band 6490 6715 [
    .three 7099 23654,
    .three 10797 21297,
    .three 14093 19369,
    .three 17218 17762,
    .three 18324 17254,
    .four 18649 1442 10242 5593 16063 28238 23322 21295 18212,
    .four 19161 1431 10270 5595 16363 28241 23325 21294 18193,
    .four 20016 1415 10308 5600 16840 28245 23329 21291 18168,
    .four 21608 1397 10355 5618 17645 28250 23334 21279 18136,
    .four 25419 1431 10267 5803 19111 28241 23325 21162 18195,
    .four 31416 3350 6708 6708 20000 27417 22579 20578 20578] (by decide +kernel)

theorem band34 : Block 6715 6915 0 31416 :=
  band 6715 6915 [
    .three 6960 23773,
    .three 10486 21457,
    .three 13561 19586,
    .three 16626 17928,
    .three 18203 17169,
    .four 18535 1460 9930 5481 15995 28385 23790 21712 18665,
    .four 19050 1446 9959 5480 16299 28390 23793 21713 18644,
    .four 19898 1429 10001 5481 16776 28396 23799 21712 18616,
    .four 21450 1407 10060 5495 17570 28401 23805 21702 18575,
    .four 25201 1392 10102 5553 19045 28405 23808 21664 18546,
    .four 31416 3205 6659 6659 20000 27589 23069 20924 20924] (by decide +kernel)

theorem band35 : Block 6915 7140 0 31416 :=
  nearBand 6915 7140 4443 [
    (2254,23906), (3328,23365), (3893,23037), (4204,22846), (4382,22735), (4443,22680)] (by decide +kernel)

theorem band36 : Block 7140 7715 0 31416 :=
  nearBand 7140 7715 4317 [
    (2463,24241), (3529,23642), (4062,23305), (4317,23127)] (by decide +kernel)

theorem band37 : Block 7715 8765 0 31416 :=
  nearBand 7715 8765 4240 [
    (3183,24831), (4240,24048)] (by decide +kernel)

theorem band38 : Block 8765 9290 0 31416 :=
  nearBand 8765 9290 6010 [
    (4663,25114), (6010,23853)] (by decide +kernel)

theorem band39 : Block 9290 9615 0 31416 :=
  nearBand 9290 9615 7916 [
    (5105,25284), (6709,23810), (7532,23067), (7916,22668)] (by decide +kernel)

theorem band40 : Block 9615 9765 0 31416 :=
  nearBand 9615 9765 8790 [
    (5357,25362), (7040,23790), (7925,22981), (8475,22485), (8790,22175)] (by decide +kernel)

theorem band41 : Block 9765 9915 0 31416 :=
  nearBand 9765 9915 9613 [
    (5419,25439), (7110,23849), (8000,23031), (8554,22528), (8934,22188), (9209,21943), (9417,21759), (9578,21617), (9613,21543)] (by decide +kernel)

theorem band42 : Block 9915 10000 0 31416 :=
  nearBand 9915 10000 10055 [
    (5512,25482), (7231,23857), (8141,23016), (8715,22494), (9115,22135), (9409,21872), (9635,21672), (9815,21514), (9962,21385), (10055,21290)] (by decide +kernel)
theorem all_blocks : Block 0 10000 0 31416 :=
  (joinRadius (joinRadius (joinRadius (joinRadius (joinRadius band00 band01) (joinRadius band02 (joinRadius band03 band04))) (joinRadius (joinRadius band05 band06) (joinRadius band07 (joinRadius band08 band09)))) (joinRadius (joinRadius (joinRadius band10 band11) (joinRadius band12 (joinRadius band13 band14))) (joinRadius (joinRadius band15 (joinRadius band16 band17)) (joinRadius band18 (joinRadius band19 band20))))) (joinRadius (joinRadius (joinRadius (joinRadius band21 band22) (joinRadius band23 (joinRadius band24 band25))) (joinRadius (joinRadius band26 (joinRadius band27 band28)) (joinRadius band29 (joinRadius band30 band31)))) (joinRadius (joinRadius (joinRadius band32 band33) (joinRadius band34 (joinRadius band35 band36))) (joinRadius (joinRadius band37 (joinRadius band38 band39)) (joinRadius band40 (joinRadius band41 band42))))))
-- END CERTIFICATE

theorem all_plans (r t : ℝ) (h0 : 0 ≤ r) (hr : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ π) :
    Plans r t :=
  all_blocks r (val_zero.le.trans h0) (hr.trans val_one.symm.le) h0 hr t
    (val_zero.le.trans ht) (ht'.trans high_pi)

theorem result (n : ℕ) (p : Fin n → Vec) (h : ∀ j, sqV (p j) ≤ 1) :
    Wake p (0,0) Finset.univ (41/10) :=
  solve_of_plans all_plans n p h

end OMA.S_e_freezetag_ratio.Disk

end

theorem OMA.solution : type_of% @OMA.S_e_freezetag_ratio.main := by
  exact OMA.S_e_freezetag_ratio.Disk.result
