import OMAReductions.R_mo_265431_R1_H4_R2_H1_R2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination

-- Credit: @qtyan0721. AI assistance: OpenAI Codex (GPT-6).
-- https://lefttosolve.com/p/mo-265431, Cameron-Lyons, #2952672.
-- Builds on #383937. See also #380061 for a different finite LP.

namespace OMA.R_mo_265431_R1_H4_R2_H1_R2_H1_R1
open OMA.S_mo_265431 MeasureTheory Set
open OMA.R_mo_265431_R1_H4_R2_H1_R2 (tailIntegrable familyIntegral tailFamily)
open scoped Real ENNReal

/-- Each finite probability distribution of centered profiles may choose
its own *one* tail, on either side and at any positive real mass. The
integer N is a common quantitative margin, not a list of ranks. -/
def H1 : Prop :=
  let T := fun (p : ℝ) (f : ℝ → ℝ) =>
    sInf (Set.range fun s : ℝ => p*s + ∫ x, max (f x - s) 0 ∂angleLaw)
  let B := fun (b : Bool) p (f : ℝ → ℝ) => if b then T p f else -T p (-f)
  let u := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
  let X := {f : ℝ → ℝ // Continuous f ∧ Function.Periodic f (2 * Real.pi) ∧
    (∫ x, f x • u x ∂angleLaw) = 0}
  let g := fun (f : X) (θ x : ℝ) => max (f.val x) (f.val (x - θ))
  let a := fun (f : X) (θ : ℝ) => (2 : ℝ) • (∫ x, g f θ x • u x ∂angleLaw)
  let H := fun (f : X) (θ x : ℝ) => g f θ x - (a f θ * star (u x)).re
  let D := fun f : X => ∫ θ, ∫ x, g f θ x - f.val x ∂angleLaw ∂angleLaw
  let Q := fun f : X => ∫ θ, ‖a f θ‖ ∂angleLaw
  ∃ N : ℕ, 0 < N ∧ ∀ (I : Type) [Fintype I] (weight : I → ℝ) (F : I → X),
    (∀ i, 0 ≤ weight i) → ∑ i, weight i = 1 →
    ∃ (p : ℝ) (b : Bool), 0 < p ∧ p ≤ 1 ∧
      0 ≤ ∑ i, weight i * ((N:ℝ) *
        ((∫ θ, B b p (H (F i) θ) ∂angleLaw) - B b p (F i).val - p * Q (F i))
          - 4 * D (F i) - 2 * Q (F i))

/-- Quantile band comparison with an arbitrary additive offset.
The upper quantile band between ranks p and q costs at most (q-p)r
plus the integrated excess. At p = 0 it also supplies continuity. -/
def H2 : Prop :=
  let T := fun (p : ℝ) (f : ℝ → ℝ) =>
    if p = 0 then 0 else
    sInf (Set.range fun s : ℝ => p*s + ∫ x, max (f x - s) 0 ∂angleLaw)
  ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 →
    ∀ f g : ℝ → ℝ, Integrable f angleLaw → Integrable g angleLaw → ∀ r : ℝ,
      T q f - T p f ≤ T q g - T p g + (q-p)*r +
        ∫ x, max (f x - g x - r) 0 ∂angleLaw

/-- An alternative for a game with arbitrarily many rows and finitely
many columns. Mixing rows first never makes all the coordinates negative.
Separate their convex hull from the open negative orthant. -/
lemma rowGame {X J : Type} [Fintype J] (r : X → J → ℝ)
    (zero : ∃ x, r x = 0)
    (win : ∀ (I : Type) [Fintype I] (u : I → ℝ) (x : I → X),
      (∀ i, 0 ≤ u i) → ∑ i, u i = 1 → ∃ j, 0 ≤ ∑ i, u i * r (x i) j) :
    ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      ∀ x, 0 ≤ ∑ j, w j * r x j := by
  classical
  let U : Set (J → ℝ) := {y | ∀ j, y j < 0}
  have hu : Convex ℝ U := by
    intro x hx y hy a b ha hb hab j
    change a*x j+b*y j < 0
    rcases ha.eq_or_lt with h|h
    · have h' : b = 1 := by linarith
      simpa [← h, h'] using hy j
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h (hx j))
        (mul_nonpos_of_nonneg_of_nonpos hb (hy j).le)
  have ho : IsOpen U := by
    have e : U = ⋂ j, {y : J → ℝ | y j < 0} := by ext; simp [U]
    rw [e]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j) continuous_const
  have dis : Disjoint U (convexHull ℝ (range r)) := by
    rw [disjoint_left]
    intro y hy h
    obtain ⟨I, fi, u, z, hp, hs, hz, eq⟩ := mem_convexHull_iff_exists_fintype.mp h
    choose x hx using hz
    obtain ⟨j, hj⟩ := win I u x hp hs
    have h' : (∑ i, u i • z i) j < 0 := eq.symm ▸ hy j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h'
    simp_rw [hx] at hj
    exact (not_lt.mpr hj) h'
  obtain ⟨φ, b, low, hi⟩ :=
    geometric_hahn_banach_open hu ho (convex_convexHull ℝ _) dis
  have hr (x : X) := hi (r x) (subset_convexHull ℝ _ (mem_range_self x))
  obtain ⟨x₀,h₀⟩ := zero
  have hb : b ≤ 0 := by simpa [h₀] using hr x₀
  let v : J → ℝ := fun _ => -1
  have hv : φ v < 0 := (low v (fun _ => by norm_num [v] : v ∈ U)).trans_le hb
  have b0 : 0 ≤ b := by
    by_contra! hn
    have t := div_pos_of_neg_of_neg hn hv
    have hv' : (b / φ v) • v ∈ U := fun j =>
      mul_neg_of_pos_of_neg t (show v j < 0 by norm_num [v])
    have h := low _ hv'
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv.ne] at h
    exact lt_irrefl _ h
  let e := fun j k : J => if j = k then (1:ℝ) else 0
  have he (j : J) : 0 ≤ φ (e j) := by
    by_contra! hn
    have hmem : (-φ (e j)) • v + φ v • e j ∈ U := by
      intro k
      change (-φ (e j)) * (-1) + φ v * e j k < 0
      have hnn : 0 ≤ e j k := by unfold e; split <;> norm_num
      linarith [mul_nonpos_of_nonpos_of_nonneg hv.le hnn]
    have h := (low _ hmem).trans_le hb
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
    linarith
  have rep (y : J → ℝ) : ∑ j, φ (e j) * y j = φ y := by
    have idy : ∑ j, y j • e j = y := by
      ext k
      simp [Finset.sum_apply, e, mul_ite]
    have h := congrArg φ idy
    rw [map_sum] at h
    simpa only [map_smul, smul_eq_mul, mul_comm] using h
  let s := ∑ j, φ (e j)
  have hs : 0 < s := by
    have h := rep v
    simp only [v, mul_neg, mul_one, Finset.sum_neg_distrib] at h
    unfold s
    linarith
  refine ⟨fun j => φ (e j)/s, fun j => div_nonneg (he j) hs.le, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hs.ne'
  intro x
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, rep]
  exact div_nonneg (b0.trans (hr x)) hs.le

/-- The parameter grid does not depend on the input or the ensemble. -/
lemma mesh {n : ℕ} (hn : 0 < n) :
    ∃ P : Fin n → ℝ, (∀ i, 0 < P i ∧ P i ≤ 1) ∧
      ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ i, p ≤ P i ∧ (n:ℝ)*(P i-p) ≤ 1 := by
  have hr : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨fun i => ((i.val:ℝ)+1)/n, fun i => ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_iff₀ hr, one_mul]
    exact_mod_cast i.isLt
  intro p hp hq
  have hc : ⌈p*n⌉₊ ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hc' : 0 < ⌈p*n⌉₊ := Nat.ceil_pos.mpr (mul_pos hp hr)
  let i : Fin n := ⟨⌈p*n⌉₊ - 1, by omega⟩
  have hi : (i.val:ℝ)+1 = ⌈p*n⌉₊ := by
    exact_mod_cast (show i.val + 1 = ⌈p*n⌉₊ by dsimp [i]; omega)
  refine ⟨i, ?_, ?_⟩
  · change p ≤ ((i.val : ℝ)+1)/n
    rw [hi, le_div_iff₀ hr]
    exact Nat.le_ceil _
  · change (n:ℝ) * (((i.val : ℝ)+1)/n-p) ≤ 1
    rw [hi, mul_sub, mul_div_cancel₀ _ hr.ne']
    linarith [Nat.ceil_lt_add_one (mul_pos hp hr).le]
/-- Upper and lower tails have the same one-sided discretization
bound, even when the correction changes their entire ordering. -/
lemma roundTail (B : Bool → ℝ → (ℝ → ℝ) → ℝ)
    (hB : ∀ b p (f : ℝ → ℝ), B b p f =
      if b then sInf (Set.range fun s : ℝ => p*s + ∫ x, max (f x - s) 0 ∂angleLaw)
      else -sInf (Set.range fun s : ℝ => p*s + ∫ x, max ((-f) x - s) 0 ∂angleLaw))
    (hb : H2) (b : Bool) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1)
    {f : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {c : ℝ → ℝ}
    (hf : Continuous f) (hh : Continuous (Function.uncurry H))
    (hc : Continuous c) (hle : ∀ t x, f x ≤ H t x + c t) :
    (∫ t, B b p (H t) ∂angleLaw) - B b p f ≤
    (∫ t, B b q (H t) ∂angleLaw) - B b q f + (q-p) * ∫ t, c t ∂angleLaw := by
  have hq' := hp.trans_le hpq
  let T := fun (r : ℝ) (f : ℝ → ℝ) =>
    sInf (Set.range fun s : ℝ => r*s + ∫ x, max (f x - s) 0 ∂angleLaw)
  have bt (r : ℝ) (f : ℝ → ℝ) : B b r f = if b then T r f else -T r (-f) :=
    hB b r f
  have stab (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) (u v : ℝ → ℝ)
      (hu : Integrable u angleLaw) (hv : Integrable v angleLaw) (s : ℝ) :
      T r u ≤ T r v + r*s + ∫ x, max (u x - v x - s) 0 ∂angleLaw := by
    simpa only [hr.ne', if_false, if_true, sub_zero, T] using
      hb 0 r le_rfl hr.le hr' u v hu hv s
  have hi (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
      Integrable (fun t => B b r (H t)) angleLaw := by
    apply tailIntegrable
    simp_rw [bt]
    cases b
    · exact (tailFamily r (T r) (stab r hr hr') (F := fun t => -H t) hh.neg).neg
    · exact tailFamily r (T r) (stab r hr hr') hh
  have band (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) (t : ℝ)
      (h : ∀ x, u x ≤ v x + c t) :
      T q u - T p u ≤ T q v - T p v + (q-p)*c t := by
    have h0 : (fun x => max (u x - v x - c t) 0) = fun _ => 0 := by
      ext x
      exact max_eq_right (by linarith [h x])
    simpa only [hp.ne',hq'.ne',if_false,h0,integral_zero,add_zero,T] using
      hb p q hp.le hpq hq u v (tailIntegrable hu) (tailIntegrable hv) (c t)
  have h1 := hi p hp (hpq.trans hq)
  have h2 := hi q hq' hq
  have h3 := (tailIntegrable hc).const_mul (q-p)
  have h : (∫ t, B b p (H t) - B b p f ∂angleLaw) ≤
      ∫ t, B b q (H t) - B b q f + (q-p)*c t ∂angleLaw := by
    apply integral_mono (h1.sub (integrable_const _)) ((h2.sub (integrable_const _)).add h3)
    intro t
    have ht : Continuous (H t) := hh.comp (continuous_const.prodMk continuous_id)
    change B b p (H t) - B b p f ≤ B b q (H t) - B b q f + (q-p)*c t
    simp_rw [bt]
    cases b
    · have he := band (-H t) (-f) ht.neg hf.neg t
        (fun x => by simp only [Pi.neg_apply]; linarith [hle t x])
      simp only [Bool.false_eq_true, if_false]
      linarith
    · simp only [if_true]
      linarith [band f (H t) hf ht t (hle t)]
  have hh2 : Integrable (fun t => B b q (H t) - B b q f) angleLaw :=
    h2.sub (integrable_const _)
  rw [integral_add hh2 h3, integral_sub h1 (integrable_const _),
    integral_sub h2 (integrable_const _), integral_const_mul] at h
  simpa only [integral_const,probReal_univ,one_smul] using h

set_option maxHeartbeats 900000 in
/-- Combine the gains read from the finite game in unnormalized
units. The two columns at each mesh point may be weighted separately. -/
lemma gather {n : ℕ} (p w v : Fin n → ℝ) (T : ℝ → (ℝ → ℝ) → ℝ)
    (f : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (d c : ℝ → ℝ)
    (hd : Continuous d) (hc : Continuous c)
    (ht : ∀ i, Continuous (fun t => T (p i) (H t)))
    (hs : ∀ i, Continuous (fun t => T (p i) (-H t)))
    (h :
      0 ≤ ∑ i, (w i * ((∫ t, T (p i) (H t) ∂angleLaw) - T (p i) f -
        p i * ∫ t, c t ∂angleLaw) +
        v i * ((∫ t, -T (p i) (-H t) ∂angleLaw) - -T (p i) (-f) -
        p i * ∫ t, c t ∂angleLaw)) - 4 * ∫ t, d t ∂angleLaw) :
    let K := ∑ i, (w i + v i) * p i
    let L := fun z : ℝ → ℝ => ∑ i, (w i * T (p i) z - v i * T (p i) (-z))
    (∫ t, K * c t + 4 * d t - L (H t) ∂angleLaw) ≤ -L f := by
  intro K L
  have hh (i : Fin n) : Integrable
      (fun t => w i * T (p i) (H t) - v i * T (p i) (-H t)) angleLaw :=
    ((tailIntegrable (ht i)).const_mul _).sub ((tailIntegrable (hs i)).const_mul _)
  have hl : Integrable (fun t => L (H t)) angleLaw :=
    integrable_finsetSum _ (fun i _ => hh i)
  have h1 : Integrable (fun t => K * c t) angleLaw := (tailIntegrable hc).const_mul K
  have h2 : Integrable (fun t => 4 * d t) angleLaw := (tailIntegrable hd).const_mul (4:ℝ)
  have hadd : Integrable (fun t => K * c t + 4 * d t) angleLaw := h1.add h2
  rw [integral_sub hadd hl, integral_add h1 h2, integral_const_mul,
    integral_const_mul]
  have eq : (∫ t, L (H t) ∂angleLaw) - L f - K * (∫ t, c t ∂angleLaw) =
      ∑ i, (w i * ((∫ t, T (p i) (H t) ∂angleLaw) - T (p i) f -
          p i * ∫ t, c t ∂angleLaw) +
        v i * ((∫ t, -T (p i) (-H t) ∂angleLaw) - -T (p i) (-f) -
          p i * ∫ t, c t ∂angleLaw)) := by
    unfold L K
    rw [integral_finsetSum _ (fun i _ => hh i), Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_sub ((tailIntegrable (ht i)).const_mul _)
      ((tailIntegrable (hs i)).const_mul _), integral_const_mul, integral_const_mul,
      integral_neg]
    ring
  linarith only [eq, h]

/-- Scale a probability distribution on pairs of ranks and sides. -/
lemma rescale {n : ℕ} (β : Fin n × Bool → ℝ) (hβ : ∑ j, β j = 1)
    (A : Fin n × Bool → ℝ) (d : ℝ)
    (h : 0 ≤ ∑ j, β j * ((n:ℝ) * A j - 4*d)) :
    0 ≤ (∑ i, (β (i,true) * n * A (i,true) + β (i,false) * n * A (i,false))) - 4*d := by
  have eq : (∑ j, β j * ((n:ℝ) * A j - 4*d)) =
      (∑ j, β j * n * A j) - 4*d := by
    simp_rw [mul_sub, ← mul_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hβ]
    ring
  rw [eq,Fintype.sum_prod_type] at h
  simpa only [Fintype.sum_bool,add_comm] using h

set_option maxHeartbeats 2600000 in
theorem main : H1 → H2 → OMA.R_mo_265431_R1_H4_R2_H1_R2.H1 := by
  intro h hb
  let T := fun (p : ℝ) (f : ℝ → ℝ) =>
    sInf (Set.range fun s : ℝ => p*s + ∫ x, max (f x - s) 0 ∂angleLaw)
  let B := fun (b : Bool) p (f : ℝ → ℝ) => if b then T p f else -T p (-f)
  let u := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
  let X := {f : ℝ → ℝ // Continuous f ∧ Function.Periodic f (2 * Real.pi) ∧
    (∫ x, f x • u x ∂angleLaw) = 0}
  let g := fun (f : X) (θ x : ℝ) => max (f.val x) (f.val (x - θ))
  let a := fun (f : X) (θ : ℝ) => (2 : ℝ) • (∫ x, g f θ x • u x ∂angleLaw)
  let H := fun (f : X) (θ x : ℝ) => g f θ x - (a f θ * star (u x)).re
  let d := fun (f : X) θ => ∫ x, g f θ x - f.val x ∂angleLaw
  let D := fun f : X => ∫ θ, d f θ ∂angleLaw
  let Q := fun f : X => ∫ θ, ‖a f θ‖ ∂angleLaw
  have hu : Continuous u := by unfold u; fun_prop
  have ha (f : X) : Continuous (a f) := by
    have hf := f.property.1
    refine Continuous.smul (f := fun _ => (2:ℝ))
      (g := fun t : ℝ => ∫ x, g f t x • u x ∂angleLaw) continuous_const ?_
    apply familyIntegral
    unfold Function.uncurry g
    fun_prop
  have hh (f : X) : Continuous (Function.uncurry (H f)) := by
    have hf := f.property.1
    unfold Function.uncurry H g
    refine Continuous.sub (by fun_prop) ?_
    exact Complex.continuous_re.comp (((ha f).comp continuous_fst).mul
      (hu.comp continuous_snd).star)
  have hle (f : X) (t x : ℝ) : f.val x ≤ H f t x + ‖a f t‖ := by
    have hz := Complex.abs_re_le_norm (a f t * star (u x))
    rw [norm_mul,norm_star,show ‖u x‖=1 from Complex.norm_exp_ofReal_mul_I x,mul_one] at hz
    unfold H
    have hg : f.val x ≤ g f t x := le_max_left _ _
    linarith [(abs_le.mp hz).2]
  unfold H1 at h
  obtain ⟨n,hn,win⟩ := h
  obtain ⟨p,hp,hp'⟩ := mesh hn
  let R := fun (f : X) (r : ℝ) (b : Bool) =>
    (∫ t, B b r (H f t) ∂angleLaw) - B b r f.val - r * Q f
  let rows := fun (f : X) (j : Fin n × Bool) =>
    (n:ℝ) * R f (p j.1) j.2 - 4 * D f
  have zero : ∃ f, rows f = 0 := by
    let z : X := ⟨fun _ => 0, continuous_const, fun _ => rfl, by simp⟩
    refine ⟨z, ?_⟩
    have gz : g z = fun _ _ => 0 := by ext; simp [g,z]
    have az : a z = fun _ => 0 := by simp [a,gz]
    have Hz : H z = fun _ _ => 0 := by simp [H,az,gz]
    have Dz : D z = 0 := by simp [D,d,g,z]
    have Qz : Q z = 0 := by simp [Q,az]
    ext j
    simp only [rows,R,Hz,Dz,Qz,integral_const,probReal_univ,one_smul,Pi.zero_apply]
    change (n:ℝ) * (B j.2 (p j.1) (fun _ => 0) - B j.2 (p j.1) (fun _ => 0) - p j.1 * 0) - 4*0 = 0
    ring
  have cover : ∀ (I : Type) [Fintype I] (w : I → ℝ) (F : I → X),
      (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → ∃ j, 0 ≤ ∑ i, w i * rows (F i) j := by
    intro I fi w F wn ws
    obtain ⟨r,b,hr,hr',hgood⟩ := win I w F wn ws
    obtain ⟨i,hi,hmesh⟩ := hp' r hr hr'
    refine ⟨(i,b), hgood.trans ?_⟩
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left _ (wn k)
    let f := F k
    have step := roundTail B (fun _ _ _ => rfl) hb b hr hi (hp i).2 f.property.1
      (hh f) (ha f).norm (hle f)
    have hq : 0 ≤ Q f := integral_nonneg fun _ => norm_nonneg _
    have hstep : R f r b ≤ R f (p i) b + 2*(p i-r)*Q f := by
      unfold R Q
      linarith only [step]
    change (n:ℝ) * R f r b - 4*D f - 2*Q f ≤ (n:ℝ) * R f (p i) b - 4*D f
    linarith only [mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      mul_le_mul_of_nonneg_right hmesh hq]
  obtain ⟨β, hnβ, hβ, good⟩ := rowGame rows zero cover
  let w := fun i => β (i,true) * (n:ℝ)
  let v := fun i => β (i,false) * (n:ℝ)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have pos (i) : 0 ≤ w i ∧ 0 ≤ v i :=
    ⟨mul_nonneg (hnβ _) hn'.le,mul_nonneg (hnβ _) hn'.le⟩
  refine ⟨n,p,w,v,fun i => ⟨(hp i).1.le,(hp i).2,pos i⟩,?_,?_⟩
  · have total : ∑ i, (w i + v i) = (n:ℝ) := by
      unfold w v
      simp_rw [← add_mul]
      rw [← Finset.sum_mul]
      rw [Fintype.sum_prod_type] at hβ
      simp only [Fintype.sum_bool] at hβ
      have ht : ∑ i, (β (i,true) + β (i,false)) = 1 := by
        simpa only [add_comm] using hβ
      rw [ht,one_mul]
    have hw : ∃ i, 0 < w i + v i := by
      by_contra! h0
      have hsum := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h0 i)
      linarith
    obtain ⟨i,hi⟩ := hw
    exact Finset.sum_pos' (fun j _ =>
      mul_nonneg (add_nonneg (pos j).1 (pos j).2) (hp j).1.le)
      ⟨i,Finset.mem_univ _,mul_pos hi (hp i).1⟩
  intro y hy hy' hy'' u' g' d' a' H'
  let f : X := ⟨y,hy,hy',hy''⟩
  have hd : Continuous (d f) := by
    unfold d
    apply familyIntegral
    change Continuous (fun z : ℝ × ℝ => max (y z.2) (y (z.2-z.1)) - y z.2)
    fun_prop
  have stab (i : Fin n) (l k : ℝ → ℝ)
      (hl : Integrable l angleLaw) (hk : Integrable k angleLaw) (s : ℝ) :
      T (p i) l ≤ T (p i) k + p i*s + ∫ x, max (l x - k x - s) 0 ∂angleLaw := by
    simpa only [(hp i).1.ne', if_false, if_true, sub_zero, T] using
      hb 0 (p i) le_rfl (hp i).1.le (hp i).2 l k hl hk s
  have result := rescale β hβ (fun j => R f (p j.1) j.2) (D f) (good f)
  exact gather p w v T y (H f) (d f) (fun t => ‖a f t‖) hd (ha f).norm
    (fun i => tailFamily _ _ (stab i) (hh f))
    (fun i => tailFamily _ _ (stab i) (F := fun t => -H f t) (hh f).neg) result

end OMA.R_mo_265431_R1_H4_R2_H1_R2_H1_R1
