import OMAReductions.R_fixed_angle_chain_flat_state_connected_R2
import Mathlib
/-!
# Fixed-angle chains with at most five edges are flat-state connected

The statement proved is H1 of the imported split. Fix the lengths and the joint angles in
(0, π] of an open chain with at most five edges. Any two flat simple states of the chain
can be joined by a continuous motion that keeps all lengths and angles and never lets the
chain meet itself.

Scope. Chains with six or more edges are H2 of the split and stay open, as does the
question of Aloupis et al. (2002), whose article proves the property for several classes of
chains of any length. No priority is claimed for the small sizes.

Outline. Put a flat state in the horizontal plane, starting at the origin, with the first
edge along a fixed axis, by moving it through reflections in planes that vary continuously;
this is possible because the flat state is unchanged by the reflection in its own plane.
Then let the edge directions rise at heights proportional to a time t. For t > 0 every
edge goes up, so the chain cannot meet itself. For at most five edges the heights can be
chosen so that at time 1 every joint but one has no freedom left, and a reflection takes
care of the last joint. So all flat states reach the same final state.
-/

noncomputable section
namespace ChainFive

open OMA.S_fixed_angle_chain_flat_state_connected

def turn (m : ℕ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i + 1 < m then -Real.cos (a i) else 1

def gap (c x y : ℝ) : ℝ := (1 - x^2) * (1 - y^2) - (c - x*y)^2

structure Profile (c : ℕ → ℝ) where
  h : ℕ → ℝ
  k : ℕ
  bounds : ∀ i, 0 < h i ∧ h i < 1
  safe : ∀ i, 0 ≤ gap (c i) (h i) (h (i+1))
  tight : ∀ i, i ≠ k → gap (c i) (h i) (h (i+1)) = 0

def xyz (x y z : ℝ) : E3 := !₂[x, y, z]

def bend (c u v : ℝ) (s : Bool) (p : E3) : E3 :=
  let A := c - u*v
  let B := if s then Real.sqrt (gap c u v) else -Real.sqrt (gap c u v)
  xyz ((A*p 0 - B*p 1)/(1-u^2)) ((B*p 0 + A*p 1)/(1-u^2)) v

def dir (c h : ℕ → ℝ) (s : ℕ → Bool) (t : ℝ) : ℕ → E3
  | 0 => xyz (Real.sqrt (1-(t*h 0)^2)) 0 (t*h 0)
  | i+1 => bend (c i) (t*h i) (t*h (i+1)) (s i) (dir c h s t i)

def walk {m : ℕ} (l : Fin m → ℝ) (d : ℕ → E3) (i : Fin (m+1)) : E3 :=
  ∑ j ∈ Finset.range i.val, if hj : j < m then l ⟨j,hj⟩ • d j else 0

def ray {m : ℕ} (l : Fin m → ℝ) (v : Fin (m+1) → E3) (e : Fin m) : E3 :=
  (l e)⁻¹ • (v e.succ - v e.castSucc)

def mirror (u : E3) : E3 ≃ₗᵢ[ℝ] E3 :=
  (Submodule.span ℝ ({u} : Set E3))ᗮ.reflection

def axis (i : Fin 3) : E3 := EuclideanSpace.single i 1

section Heights

-- A common positive height on edges 1 and 3 leaves only one undecided turn.
variable {m : ℕ} {a : ℕ → ℝ}

theorem turn_range (ha : ∀ i, i+1 < m → 0 < a i ∧ a i ≤ Real.pi) (i : ℕ) :
    -1 < turn m a i ∧ turn m a i ≤ 1 := by
  unfold turn
  split
  · rename_i hi
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (ha i hi).2 (ha i hi).1
    rw [Real.cos_zero] at h
    constructor <;> linarith [Real.neg_one_le_cos (a i)]
  · norm_num

private theorem room {c : ℝ} (hc : -1 < c ∧ c ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ u, 0 < u → u < r → u < 1 ∧ u ≠ c ∧ 0 ≤ gap c u u := by
  let b := if 0 < c then c else 1
  have hb : 0 < b := by unfold b; split <;> linarith
  refine ⟨min (min 1 b) ((1+c)/2), lt_min (lt_min zero_lt_one hb) (by linarith [hc.1]), ?_⟩
  intro u hu h
  simp only [lt_min_iff] at h
  refine ⟨h.1.1, ?_, ?_⟩
  · rintro rfl
    simp [b, hu] at h
  · unfold gap
    have h' : 0 ≤ 1 + c - 2*u^2 := by nlinarith [h.1.1, h.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc.2) h']

private theorem reach {c u : ℝ} (hc : c ≤ 1) (hu : 0 < u)
    (h : u < 1 ∧ u ≠ c ∧ 0 ≤ gap c u u) :
    ∃ r, u ≤ r ∧ r < 1 ∧ gap c u r = 0 ∧ ∀ v, u ≤ v → v ≤ r → 0 ≤ gap c u v := by
  have hn : gap c u 1 < 0 := by
    simpa [gap] using neg_neg_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h.2.1.symm))
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' h.1.le
    (show ContinuousOn (gap c u) (Set.Icc u 1) by unfold gap; fun_prop)
    (show 0 ∈ Set.Icc (gap c u 1) (gap c u u) from ⟨hn.le,h.2.2⟩)
  refine ⟨r, hr.1, hr.2.lt_of_ne ?_, he, ?_⟩
  · rintro rfl
    linarith
  intro v huv hvr
  have hp : 0 ≤ r + v - 2*c*u := by nlinarith
  unfold gap at *
  nlinarith only [he, mul_nonneg (sub_nonneg.mpr hvr) hp]

private theorem swap_gap (c u v : ℝ) : gap c v u = gap c u v := by unfold gap; ring

theorem five_profile (hm : m ≤ 5) (ha : ∀ i, i+1 < m → 0 < a i ∧ a i ≤ Real.pi) :
    Nonempty (Profile (turn m a)) := by
  have C := turn_range ha
  obtain ⟨r, hr, R⟩ := room (C 0)
  obtain ⟨s, hs, S⟩ := room (C 1)
  obtain ⟨p, hp, P⟩ := room (C 2)
  obtain ⟨q, hq, Q⟩ := room (C 3)
  obtain ⟨u, hu, U⟩ := exists_between (show (0:ℝ) < min (min r s) (min p q) by positivity)
  simp only [lt_min_iff] at U
  obtain ⟨x, ux, x1, X, _⟩ := reach (C 0).2 hu (R u hu U.1.1)
  obtain ⟨y, uy, y1, Y, Y'⟩ := reach (C 1).2 hu (S u hu U.1.2)
  obtain ⟨z, uz, z1, Z, Z'⟩ := reach (C 2).2 hu (P u hu U.2.1)
  obtain ⟨w, uw, w1, W, _⟩ := reach (C 3).2 hu (Q u hu U.2.2)
  have u1 := ux.trans_lt x1
  have um := le_min uy uz
  let H : ℕ → ℝ := fun i => match i with
    | 0 => x
    | 1 => u
    | 2 => min y z
    | 3 => u
    | _ => w
  have tail (i : ℕ) : gap (turn m a (i+4)) w w = 0 := by
    rw [turn, if_neg (by omega)]
    unfold gap
    ring
  refine ⟨⟨H, if y ≤ z then 2 else 1, ?_, ?_, ?_⟩⟩
  · rintro (_ | _ | _ | _ | i)
    exact ⟨hu.trans_le ux,x1⟩
    exact ⟨hu,u1⟩
    exact ⟨hu.trans_le um,(min_le_left y z).trans_lt y1⟩
    exact ⟨hu,u1⟩
    exact ⟨hu.trans_le uw,w1⟩
  · rintro (_ | _ | _ | _ | i)
    · exact ((swap_gap _ _ _).trans X).ge
    · exact Y' _ um (min_le_left _ _)
    · exact (Z' _ um (min_le_right _ _)).trans (swap_gap (turn m a 2) u (min y z)).ge
    · exact W.ge
    · exact (tail i).ge
  · rintro (_ | _ | _ | _ | i) h
    · exact (swap_gap _ _ _).trans X
    · have hy : y ≤ z := by by_contra hn; simp [hn] at h
      change gap _ u (min y z) = 0
      rwa [min_eq_left hy]
    · have hz : ¬ y ≤ z := by intro hy; simp [hy] at h
      change gap _ (min y z) u = 0
      rw [min_eq_right (le_of_not_ge hz), swap_gap, Z]
    · exact W
    · exact tail i

end Heights

section Directions

-- The signed square root in bend is the horizontal determinant.
theorem inner3 (p q : E3) :
    inner ℝ p q = p 0*q 0 + p 1*q 1 + p 2*q 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_succ]
  ring

theorem norm3 (p : E3) : ‖p‖^2 = p 0^2 + p 1^2 + p 2^2 := by
  rw [← real_inner_self_eq_norm_sq, inner3]
  ring

@[simp] theorem xyz0 (x y z : ℝ) : xyz x y z 0 = x := rfl
@[simp] theorem xyz1 (x y z : ℝ) : xyz x y z 1 = y := rfl
@[simp] theorem xyz2 (x y z : ℝ) : xyz x y z 2 = z := rfl

private theorem bend_spec {c u v : ℝ} {p : E3} (s : Bool)
    (hu : 0 < 1-u^2) (hd : 0 ≤ gap c u v) (hp : ‖p‖ = 1) (hz : p 2 = u) :
    ‖bend c u v s p‖ = 1 ∧ inner ℝ p (bend c u v s p) = c := by
  let A := c-u*v
  let B := if s then Real.sqrt (gap c u v) else -Real.sqrt (gap c u v)
  have hb : A^2+B^2 = (1-u^2)*(1-v^2) := by
    have hh : B^2 = gap c u v := by
      unfold B
      split <;> simp [Real.sq_sqrt hd]
    rw [hh]
    unfold A gap
    ring
  have hxy : p 0^2+p 1^2 = 1-u^2 := by
    have e := norm3 p
    rw [hp,hz] at e
    linarith
  let q := xyz ((A*p 0-B*p 1)/(1-u^2)) ((B*p 0+A*p 1)/(1-u^2)) v
  have hq : ‖q‖^2 = 1 := by
    rw [norm3]
    simp only [q, xyz0, xyz1, xyz2]
    field_simp
    linear_combination (p 0^2+p 1^2)*hb + (1-u^2)*(1-v^2)*hxy
  refine ⟨show ‖q‖ = 1 by nlinarith [norm_nonneg q], ?_⟩
  change inner ℝ p q = c
  rw [inner3, hz]
  simp only [q, xyz0, xyz1, xyz2]
  field_simp
  unfold A
  linear_combination (c-u*v)*hxy

variable {c : ℕ → ℝ} (P : Profile c) (s : ℕ → Bool)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)

include ht in
private theorem denom (i : ℕ) : 0 < 1-(t*P.h i)^2 := by
  have z := mul_nonneg ht.1 (P.bounds i).1.le
  have o := (mul_le_of_le_one_left (P.bounds i).1.le ht.2).trans_lt (P.bounds i).2
  nlinarith

include ht in
private theorem scaled {x y d : ℝ} (hd : -1 < d ∧ d ≤ 1) (hg : 0 ≤ gap d x y) :
    0 ≤ gap d (t*x) (t*y) := by
  have h1 : 0 ≤ 1 - t^2 := by nlinarith [ht.1, ht.2]
  have h2 : 0 ≤ 1 - d^2 := by nlinarith [hd.1, hd.2]
  unfold gap at *
  nlinarith only [mul_nonneg h1 h2, mul_nonneg (sq_nonneg t) hg]

theorem dir_z (t : ℝ) (i : ℕ) : dir c P.h s t i 2 = t*P.h i := by cases i <;> rfl

include ht in
theorem dir_spec (hc : ∀ i, -1 < c i ∧ c i ≤ 1) (i : ℕ) :
    ‖dir c P.h s t i‖ = 1 ∧ inner ℝ (dir c P.h s t i) (dir c P.h s t (i+1)) = c i := by
  have step (j : ℕ) (hj : ‖dir c P.h s t j‖ = 1) :
      ‖dir c P.h s t (j+1)‖ = 1 ∧
      inner ℝ (dir c P.h s t j) (dir c P.h s t (j+1)) = c j := by
    rw [dir]
    exact bend_spec _ (denom P ht j) (scaled ht (hc j) (P.safe j)) hj (dir_z P s t j)
  have H (j : ℕ) : ‖dir c P.h s t j‖ = 1 := by
    induction j with
    | zero =>
      have h := norm3 (dir c P.h s t 0)
      simp only [dir, xyz0, xyz1, xyz2, Real.sq_sqrt (denom P ht 0).le] at h
      rw [dir]
      nlinarith [norm_nonneg (xyz (Real.sqrt (1-(t*P.h 0)^2)) 0 (t*P.h 0))]
    | succ j ih => exact (step j ih).1
  exact ⟨H i, (step i (H i)).2⟩

theorem dir_top (hs : s P.k = true) : dir c P.h s 1 = dir c P.h (fun _ => true) 1 := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [dir, dir, ih]
    by_cases h : i = P.k
    · rw [h, hs]
    · simp [bend, P.tight i h]

private theorem cont_xyz {f g h : ℝ → ℝ} {S : Set ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (hh : ContinuousOn h S) :
    ContinuousOn (fun t => xyz (f t) (g t) (h t)) S := by
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  exact hf
  exact hg
  exact hh

theorem cont_dir (i : ℕ) : ContinuousOn (fun t => dir c P.h s t i) (Set.Icc 0 1) := by
  induction i with
  | zero => simp only [dir]; apply cont_xyz <;> fun_prop
  | succ i ih =>
    have h0 := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp_continuousOn ih
    have h1 := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp_continuousOn ih
    simp only [Function.comp_def] at h0 h1
    have hn : ∀ t ∈ Set.Icc (0:ℝ) 1, 1-(t*P.h i)^2 ≠ 0 := fun t ht => (denom P ht i).ne'
    have hb : ContinuousOn (fun t => if s i then Real.sqrt (gap (c i) (t*P.h i) (t*P.h (i+1)))
        else -Real.sqrt (gap (c i) (t*P.h i) (t*P.h (i+1)))) (Set.Icc 0 1) := by
      by_cases hh : s i = true <;> simp [hh, gap] <;> fun_prop
    simp only [dir, bend]
    apply cont_xyz
    · exact ContinuousOn.div ((ContinuousOn.mul (by fun_prop) h0).sub (hb.mul h1)) (by fun_prop) hn
    · exact ContinuousOn.div ((hb.mul h0).add (ContinuousOn.mul (by fun_prop) h1)) (by fun_prop) hn
    · fun_prop

end Directions

section Walk

-- Recover the chain from unit rays and rule out contacts by strict increase in height.
variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v : Fin (m+1) → E3}
  (hl : ∀ e, 0 < l e) (hv : IsConfiguration l a v)

theorem walk_diff (l : Fin m → ℝ) (d : ℕ → E3) (e : Fin m) :
    walk l d e.succ - walk l d e.castSucc = l e • d e.val := by
  simp [walk, Finset.sum_range_succ, e.isLt]

include hl in
theorem ray_diff (v : Fin (m+1) → E3) (e : Fin m) :
    v e.succ - v e.castSucc = l e • ray l v e := by
  rw [ray, smul_inv_smul₀ (hl e).ne']

include hl hv in
theorem ray_unit (e : Fin m) : ‖ray l v e‖ = 1 := by
  rw [ray, norm_smul, ← dist_eq_norm, dist_comm, hv.1, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (hl e)), inv_mul_cancel₀ (hl e).ne']

private theorem angle_step {d : ℕ → E3} (e f : Fin m) (h : f.val = e.val+1)
    (he : 0 < l e) (hf : 0 < l f)
    (x : v e.succ - v e.castSucc = l e • d e.val)
    (y : v f.succ - v f.castSucc = l f • d f.val) :
    EuclideanGeometry.angle (v e.castSucc) (v e.succ) (v f.succ) =
      InnerProductGeometry.angle (-(d e.val)) (d f.val) := by
  have H : e.succ = f.castSucc := Fin.ext h.symm
  change InnerProductGeometry.angle (v e.castSucc - v e.succ) (v f.succ - v e.succ) = _
  rw [← neg_sub, x, H, y, ← smul_neg, InnerProductGeometry.angle_smul_left_of_pos _ _ he,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hf]

include hl hv in
theorem ray_inner (e f : Fin m) (h : f.val = e.val+1) :
    inner ℝ (ray l v e) (ray l v f) = turn m a e.val := by
  let d := fun i => if hi : i < m then ray l v ⟨i,hi⟩ else 0
  have hd (j : Fin m) : d j.val = ray l v j := by simp [d]
  have E := angle_step (v := v) (d := d) e f h (hl e) (hl f)
    (by rw [hd, ← ray_diff hl]) (by rw [hd, ← ray_diff hl])
  rw [hv.2.1 e f h, hd, hd] at E
  rw [turn, if_pos (show e.val+1 < m by omega), E, InnerProductGeometry.cos_angle,
    inner_neg_left, norm_neg, ray_unit hl hv, ray_unit hl hv, one_mul, div_one, neg_neg]

private theorem limits {p q x : E3} (h : p 2 < q 2) (hx : x ∈ segment ℝ p q) :
    p 2 ≤ x 2 ∧ (x 2 < q 2 ∨ x = q) := by
  obtain ⟨b, d, hb, hd, he, rfl⟩ := hx
  have z : d = 1 - b := by linarith
  subst d
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · nlinarith
  rcases hb.eq_or_lt with rfl | hpos
  · right; simp
  · left; nlinarith

private theorem simple_of_rising (hvz : StrictMono (fun i => v i 2)) :
    (∀ e f : Fin m, f.val = e.val+1 → edge v e ∩ edge v f ⊆ {v e.succ}) ∧
    ∀ e f : Fin m, e.val+1 < f.val → Disjoint (edge v e) (edge v f) := by
  have L (e : Fin m) {x : E3} (h : x ∈ edge v e) :=
    limits (p := v e.castSucc) (q := v e.succ) (hvz (show e.castSucc < e.succ from Fin.castSucc_lt_succ)) h
  constructor
  · intro e f h x hx
    have H : e.succ = f.castSucc := Fin.ext h.symm
    have he := (L e hx.1).2
    exact he.resolve_left (not_lt.mpr (H.symm ▸ (L f hx.2).1))
  intro e f h
  apply Set.disjoint_left.mpr
  intro x xe xf
  have hh : v e.succ 2 < x 2 := (hvz (show e.succ < f.castSucc from h)).trans_le (L f xf).1
  have he := (L e xe).2.resolve_left hh.not_gt
  exact hh.ne (congrArg (fun p : E3 => p 2) he.symm)

include hl in
theorem walk_config (ha : ∀ i, i+1 < m → 0 < a i ∧ a i ≤ Real.pi)
    (d : ℕ → E3) (hd : ∀ i, ‖d i‖ = 1 ∧ inner ℝ (d i) (d (i+1)) = turn m a i)
    (hz : ∀ i, 0 < d i 2) : IsConfiguration l a (walk l d) := by
  refine ⟨?_, ?_, simple_of_rising ?_⟩
  · intro e
    rw [dist_comm, dist_eq_norm, walk_diff, norm_smul, (hd _).1, mul_one,
      Real.norm_eq_abs, abs_of_pos (hl e)]
  · intro e f h
    have hm : e.val+1 < m := by omega
    rw [angle_step e f h (hl e) (hl f) (walk_diff l d e) (walk_diff l d f),
      InnerProductGeometry.angle, inner_neg_left, norm_neg, (hd _).1, (hd _).1, one_mul,
      div_one, h, (hd _).2, turn, if_pos hm, neg_neg]
    exact Real.arccos_cos (ha _ hm).1.le (ha _ hm).2
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro e
    apply sub_pos.mp
    change 0 < (walk l d e.succ - walk l d e.castSucc) 2
    rw [walk_diff]
    exact mul_pos (hl e) (hz e.val)

include hl in
theorem walk_eq {d : ℕ → E3} (h0 : v 0 = 0) (hd : ∀ e : Fin m, d e.val = ray l v e) :
    walk l d = v := by
  funext i
  induction i using Fin.induction with
  | zero => simp [walk, h0]
  | succ i ih =>
    have h := walk_diff l d i
    rw [ih, hd, ← ray_diff hl] at h
    exact sub_left_injective h

theorem cont_walk (l : Fin m → ℝ) {d : ℝ → ℕ → E3}
    (hd : ∀ i, ContinuousOn (fun t => d t i) (Set.Icc 0 1)) :
    ContinuousOn (fun t => walk l (d t)) (Set.Icc 0 1) := by
  apply continuousOn_pi.mpr
  intro i
  unfold walk
  apply continuousOn_finsetSum
  intro j _
  by_cases h : j < m
  · simp only [dif_pos h]
    exact (continuousOn_const (c := l ⟨j,h⟩)).smul (hd j)
  · simp only [dif_neg h]
    exact continuousOn_const

end Walk

section Align

-- Start a path of reflections at a plane that fixes the entire centered input.
variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v : Fin (m+1) → E3}

private theorem rigid (hv : IsConfiguration l a v) (F : E3 →ᵃⁱ[ℝ] E3) :
    IsConfiguration l a (fun i => F (v i)) := by
  have E (e : Fin m) : edge (fun i => F (v i)) e = F '' edge v e :=
    (image_segment ℝ F.toAffineMap _ _).symm
  refine ⟨fun e => (F.dist_map _ _).trans (hv.1 e),
    fun e f h => (F.angle_map _ _ _).trans (hv.2.1 e f h), ?_, ?_⟩
  · intro e f h
    rw [E, E]
    rintro _ ⟨⟨x,hx,rfl⟩,y,hy,eq⟩
    obtain rfl := F.injective eq
    exact congrArg F (show y = v e.succ from hv.2.2.1 e f h ⟨hx,hy⟩)
  intro e f h
  rw [E, E]
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  exact Set.disjoint_left.mp (hv.2.2.2 e f h) hx (F.injective eq ▸ hy)

private theorem center (hv : IsConfiguration l a v) :
    JoinedIn (configurations l a) v (fun i => v i - v 0) := by
  refine JoinedIn.ofLine (f := fun t i => v i - t • v 0) (by fun_prop)
    (by simp) (by simp) ?_
  rintro _ ⟨t, _, rfl⟩
  exact rigid hv (AffineIsometryEquiv.vaddConst ℝ (t • v 0)).symm.toAffineIsometry

theorem reflect_path (hv : IsConfiguration l a v) {n : E3} (hn : n ≠ 0)
    (hp : ∀ i, inner ℝ (v i) n = 0) (u : E3) :
    JoinedIn (configurations l a) v (fun i => mirror u (v i)) := by
  have fix (b : E3) (h : ∀ i, inner ℝ (v i) b = 0) : (fun i => mirror b (v i)) = v :=
    funext fun i => Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h i))
  by_cases hu : u = 0
  · rw [hu, fix 0 (by simp)]
    exact JoinedIn.refl hv
  have hc : ContinuousOn (fun b i => mirror b (v i)) ({0}ᶜ : Set E3) := by
    apply continuousOn_pi.mpr
    intro i
    simp only [mirror, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      RCLike.ofReal_real_eq_id, id_eq, two_smul]
    have hd : ∀ b ∈ ({0}ᶜ : Set E3), ‖b‖^2 ≠ 0 :=
      fun b hb => pow_ne_zero _ (norm_ne_zero_iff.mpr hb)
    fun_prop (disch := exact hd)
  have hd : 1 < Module.rank ℝ E3 :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; decide)
  have J := ((isPathConnected_compl_singleton_of_one_lt_rank hd 0).joinedIn n hn u hu).map_continuousOn hc
  rw [fix n hp] at J
  apply J.mono
  rintro _ ⟨b, _, rfl⟩
  exact rigid hv (mirror b).toLinearIsometry.toAffineIsometry

@[simp] theorem axis_inner (p : E3) (j : Fin 3) : inner ℝ p (axis j) = p j := by
  simp [axis, EuclideanSpace.inner_single_right]

@[simp] theorem axis_norm (j : Fin 3) : ‖axis j‖ = 1 := by simp [axis]

theorem axis_ne (j : Fin 3) : axis j ≠ 0 := norm_ne_zero_iff.mp (by simp)

private theorem normal (hf : IsFlat v) :
    ∃ n : E3, ‖n‖ = 1 ∧ ∀ i, inner ℝ (v i - v 0) n = 0 := by
  let V := vectorSpan ℝ (Set.range v)
  have hne : Vᗮ ≠ ⊥ := by
    intro h
    have H := V.finrank_add_finrank_orthogonal
    rw [h, finrank_bot, finrank_euclideanSpace_fin] at H
    change Module.finrank ℝ V ≤ 2 at hf
    omega
  obtain ⟨b, hb, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let n := ‖b‖⁻¹ • b
  have hn : ‖n‖ = 1 := by
    unfold n
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h0)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  refine ⟨n, hn, ?_⟩
  intro i
  have hi : v i - v 0 ∈ V :=
    vsub_mem_vectorSpan ℝ (s := Set.range v) (Set.mem_range_self i) (Set.mem_range_self 0)
  exact Submodule.inner_right_of_mem_orthogonal hi (Vᗮ.smul_mem ‖b‖⁻¹ hb)

theorem horizontal (hv : IsConfiguration l a v) (hf : IsFlat v) :
    ∃ w, JoinedIn (configurations l a) v w ∧ w 0 = 0 ∧ ∀ i, w i 2 = 0 := by
  obtain ⟨n, hn, hp⟩ := normal hf
  let F := mirror (n - axis 2)
  have hF : F n = axis 2 := Submodule.reflection_sub (hn.trans (axis_norm 2).symm)
  have J := center hv
  have hw : IsConfiguration l a (fun i => v i - v 0) := J.target_mem
  have J' := reflect_path hw (n := n) (norm_ne_zero_iff.mp (by rw [hn]; norm_num)) hp (n - axis 2)
  refine ⟨fun i => F (v i - v 0), J.trans J', by simp, ?_⟩
  intro i
  change F (v i - v 0) 2 = 0
  rw [← axis_inner, ← hF, F.inner_map_map, hp]

end Align

section Decode

-- Choose the determinant signs that reproduce the horizontal configuration at time zero.
private theorem recover {p q : E3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (zp : p 2 = 0) (zq : q 2 = 0) :
    ∃ s, bend (inner ℝ p q) 0 0 s p = q := by
  have unit (x : E3) (hx : ‖x‖ = 1) (hz : x 2 = 0) : x 0^2 + x 1^2 = 1 := by
    have h := norm3 x
    rw [hx, hz] at h
    linarith
  have P := unit p hp zp
  have Q := unit q hq zq
  let B := p 0*q 1 - p 1*q 0
  have hb : gap (inner ℝ p q) 0 0 = B^2 := by
    rw [gap, inner3, zp]
    unfold B
    linear_combination -(q 0^2 + q 1^2)*P - Q
  have e : ∃ s : Bool, (if s then Real.sqrt (gap (inner ℝ p q) 0 0)
      else -Real.sqrt (gap (inner ℝ p q) 0 0)) = B := by
    rw [hb, Real.sqrt_sq_eq_abs]
    rcases le_total 0 B with h | h
    · exact ⟨true, abs_of_nonneg h⟩
    · exact ⟨false, by simp [abs_of_nonpos h]⟩
  obtain ⟨s,h⟩ := e
  refine ⟨s, ?_⟩
  simp only [bend, h]
  simp only [B, inner3, zp]
  ext i
  fin_cases i
  · norm_num
    linear_combination q 0 * P
  · norm_num
    linear_combination q 1 * P
  · exact zq.symm

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v : Fin (m+1) → E3}

theorem ray_horizontal (l : Fin m → ℝ) (hz : ∀ i, v i 2 = 0) (e : Fin m) :
    ray l v e 2 = 0 := by simp [ray, hz]

theorem decode (hl : ∀ e, 0 < l e) (hv : IsConfiguration l a v)
    (hz : ∀ i, v i 2 = 0) (he : ∀ e : Fin m, e.val = 0 → ray l v e = axis 0) (h : ℕ → ℝ) :
    ∃ s, ∀ e : Fin m, dir (turn m a) h s 0 e.val = ray l v e := by
  have step (i : ℕ) : ∃ b, ∀ e f : Fin m, e.val = i → f.val = i+1 →
      bend (turn m a i) 0 0 b (ray l v e) = ray l v f := by
    by_cases hi : i+1 < m
    · let j : Fin m := ⟨i, by omega⟩
      let k : Fin m := ⟨i+1, hi⟩
      obtain ⟨b,hb⟩ := recover (ray_unit hl hv j) (ray_unit hl hv k)
        (ray_horizontal l hz j) (ray_horizontal l hz k)
      rw [ray_inner hl hv j k rfl] at hb
      refine ⟨b, ?_⟩
      intro e f he' hf'
      rw [show e = j from Fin.ext he', show f = k from Fin.ext hf']
      exact hb
    exact ⟨true, fun _ _ _ hf => by omega⟩
  choose s hs using step
  refine ⟨s, ?_⟩
  rintro ⟨i, hi⟩
  induction i with
  | zero =>
    rw [he _ rfl]
    change dir _ _ _ 0 0 = _
    simp only [dir, zero_mul]
    ext i
    fin_cases i <;> simp [axis]
  | succ i ih =>
    change dir _ _ _ 0 (i+1) = _
    rw [dir, zero_mul, zero_mul]
    have eq : dir (turn m a) h s 0 i = ray l v ⟨i,by omega⟩ := ih (by omega)
    rw [eq]
    exact hs i _ _ rfl rfl

end Decode

variable {m : ℕ} {l : Fin m → ℝ} {a : ℕ → ℝ} {v : Fin (m+1) → E3}

private theorem ray_map (l : Fin m → ℝ) (F : E3 ≃ₗᵢ[ℝ] E3) (e : Fin m) :
    ray l (fun i => F (v i)) e = F (ray l v e) := by simp [ray]

private theorem east (hl : ∀ e, 0 < l e) (hv : IsConfiguration l a v)
    (h0 : v 0 = 0) (hz : ∀ i, v i 2 = 0) :
    ∃ w, JoinedIn (configurations l a) v w ∧ w 0 = 0 ∧ (∀ i, w i 2 = 0) ∧
      ∀ e : Fin m, e.val = 0 → ray l w e = axis 0 := by
  by_cases hm : 0 < m
  · let j : Fin m := ⟨0, hm⟩
    let b := ray l v j - axis 0
    let F := mirror b
    have J := reflect_path hv (axis_ne 2) (by simp [hz]) b
    have hF : F (axis 2) = axis 2 := by
      apply Submodule.reflection_mem_subspace_eq_self
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      rw [axis_inner]
      simp [b, ray_horizontal l hz, axis]
    refine ⟨fun i => F (v i), J, by simp [h0], ?_, ?_⟩
    · intro i
      rw [← axis_inner, ← hF, F.inner_map_map, axis_inner, hz]
    intro e he
    rw [ray_map, show e = j from Fin.ext he]
    exact Submodule.reflection_sub ((ray_unit hl hv j).trans (axis_norm 0).symm)
  exact ⟨v, JoinedIn.refl hv, h0, hz, fun e _ => by omega⟩

private theorem flip_xyz (x y z : ℝ) : mirror (axis 1) (xyz x y z) = xyz x (-y) z := by
  rw [mirror, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    real_inner_comm, axis_inner, xyz1, axis_norm]
  ext j
  fin_cases j <;> simp [axis, two_smul]

private theorem flip_dir (c h : ℕ → ℝ) (s : ℕ → Bool) (i : ℕ) :
    dir c h (fun j => !(s j)) 0 i = mirror (axis 1) (dir c h s 0 i) := by
  induction i with
  | zero => simp [dir, flip_xyz]
  | succ i ih =>
    rw [dir, dir, ih]
    generalize dir c h s 0 i = p
    have hp : mirror (axis 1) p = xyz (p 0) (-(p 1)) (p 2) := by
      rw [← flip_xyz]
      congr 1
      ext j
      fin_cases j <;> rfl
    cases hs : s i <;> simp [bend, flip_xyz, hp] <;> congr 1 <;> ring

private theorem start_lift (hl : ∀ e, 0 < l e) (hv : IsConfiguration l a v)
    (hf : IsFlat v) (P : Profile (turn m a)) :
    ∃ s, s P.k = true ∧ JoinedIn (configurations l a) v (walk l (dir (turn m a) P.h s 0)) := by
  obtain ⟨u,Ju,u0,uz⟩ := horizontal hv hf
  have hu : IsConfiguration l a u := Ju.target_mem
  obtain ⟨w,Jw,w0,wz,we⟩ := east hl hu u0 uz
  have hw : IsConfiguration l a w := Jw.target_mem
  obtain ⟨s,hs⟩ := decode hl hw wz we P.h
  by_cases h : s P.k = true
  · exact ⟨s, h, by rw [walk_eq hl w0 hs]; exact Ju.trans Jw⟩
  have J := reflect_path hw (axis_ne 2) (by simp [wz]) (axis 1)
  refine ⟨fun j => !(s j), by simp [h], ?_⟩
  have h0 : mirror (axis 1) (w 0) = 0 := by simp [w0]
  have hd (e : Fin m) : dir (turn m a) P.h (fun j => !(s j)) 0 e.val =
      ray l (fun i => mirror (axis 1) (w i)) e := by rw [flip_dir, hs, ray_map]
  rw [walk_eq hl (v := fun i => mirror (axis 1) (w i)) h0 hd]
  exact Ju.trans (Jw.trans J)

theorem to_common (hl : ∀ e, 0 < l e) (ha : ∀ i, i+1 < m → 0 < a i ∧ a i ≤ Real.pi)
    (P : Profile (turn m a)) (hv : IsConfiguration l a v) (hf : IsFlat v) :
    JoinedIn (configurations l a) v (walk l (dir (turn m a) P.h (fun _ => true) 1)) := by
  obtain ⟨s,h,J⟩ := start_lift hl hv hf P
  apply J.trans
  refine JoinedIn.ofLine (f := fun t => walk l (dir (turn m a) P.h s t))
    (cont_walk l (d := dir (turn m a) P.h s) (cont_dir P s)) rfl (by rw [dir_top P s h]) ?_
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.1.eq_or_lt with h0 | hp
  · rw [← h0]; exact J.target_mem
  refine walk_config hl ha _ (dir_spec P s ht (turn_range ha)) ?_
  intro i
  rw [dir_z]
  exact mul_pos hp (P.bounds i).1

end ChainFive
end

theorem OMA.solution : OMA.R_fixed_angle_chain_flat_state_connected_R2.H1 := by
  intro m l a hm hl ha v w hv hw fv fw
  obtain ⟨P⟩ := ChainFive.five_profile hm ha
  exact (ChainFive.to_common hl ha P hv fv).trans (ChainFive.to_common hl ha P hw fw).symm
