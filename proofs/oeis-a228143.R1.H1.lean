import OMAReductions.R_oeis_a228143_R1

-- Credit: @yxchen-leo. A common separation proof of the two moment problems.
-- The third-order differential operator also occurs in G. A. Edgar,
-- "The Apery Numbers as a Stieltjes Moment Sequence" (arXiv:2005.10733).
-- Related Lean work: @fallen-blossom, PR #259154, with two separate substeps.
-- This proof uses real differential inequalities on test functions, then
-- Hahn-Banach and Riesz representation. Rational test functions rule out atoms.
-- It needs no formula for either density.
-- Source for the second-order telescoper: the H4 proof (via LTS Wiki)
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a228143.R1.H4.lean
-- We shift and clear its coefficients and use a common binomial calculation.

open Set Filter Topology
noncomputable section
namespace AperyFlow

/- A test function and its first three derivatives. -/
structure Test where
  f : ℝ → ℝ
  d : ℝ → ℝ
  e : ℝ → ℝ
  j : ℝ → ℝ
  hd : ∀ x, HasDerivAt f (d x) x
  he : ∀ x, HasDerivAt d (e x) x
  hj : ∀ x, HasDerivAt e (j x) x
  cj : Continuous j

lemma Test.cf (u : Test) : Continuous u.f :=
  continuous_iff_continuousAt.mpr fun x => (u.hd x).continuousAt

lemma Test.cd (u : Test) : Continuous u.d :=
  continuous_iff_continuousAt.mpr fun x => (u.he x).continuousAt

lemma Test.ce (u : Test) : Continuous u.e :=
  continuous_iff_continuousAt.mpr fun x => (u.hj x).continuousAt

lemma left_slope {u : ℝ → ℝ} {a b v : ℝ} (h : a < b)
    (hd : HasDerivAt u v b) (hm : ∀ x ∈ Ioo a b, u x ≤ u b) : 0 ≤ v := by
  have ht := hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE b)
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT h] with x hx
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm x hx)) (sub_nonpos.mpr hx.2.le)

lemma inc {u v : ℝ → ℝ} {a b : ℝ} (h : a < b)
    (hd : ∀ x, HasDerivAt u (v x) x) (hp : ∀ x ∈ Ioo a b, 0 < v x) : u a < u b := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hs : StrictMonoOn u (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn ?_
    rw [interior_Icc]
    intro x hx
    rw [(hd x).deriv]
    exact hp x hx
  exact hs (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

/- Earliest entrance into a closed set, including the endpoint case. -/
lemma entrance {S : Set ℝ} {a b : ℝ} (hs : IsClosed S) (ne : (Icc a b ∩ S).Nonempty) :
    ∃ t ∈ Icc a b, t ∈ S ∧ ∀ x ∈ Ico a t, x ∉ S := by
  obtain ⟨t, ⟨ht, hS⟩, hleast⟩ := (isCompact_Icc.inter_right hs).exists_isLeast ne
  exact ⟨t, ht, hS, fun x hx h => hx.2.not_ge (hleast ⟨⟨hx.1, hx.2.le.trans ht.2⟩, h⟩)⟩

lemma reach {f : ℝ → ℝ} {a b : ℝ} (cf : Continuous f) (hab : a ≤ b) (fb : 0 ≤ f b) :
    ∃ t ∈ Icc a b, 0 ≤ f t ∧ (∀ x ∈ Ico a t, f x < 0) ∧ (a < t → f t = 0) := by
  obtain ⟨t, ht, hft, hb⟩ := entrance (isClosed_le continuous_const cf)
    (show (Icc a b ∩ {x | 0 ≤ f x}).Nonempty from ⟨b, ⟨hab, le_rfl⟩, fb⟩)
  have neg : ∀ x ∈ Ico a t, f x < 0 := fun x hx => lt_of_not_ge (hb x hx)
  refine ⟨t, ht, hft, neg, fun h => le_antisymm ?_ hft⟩
  apply le_of_tendsto ((cf.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t)))
  filter_upwards [Ioo_mem_nhdsLT h] with x hx
  exact (neg x ⟨hx.1.le, hx.2⟩).le

lemma first_zero {f : ℝ → ℝ} {a b : ℝ} (cf : Continuous f) (hab : a ≤ b)
    (fa : f a < 0) (fb : 0 ≤ f b) :
    ∃ t ∈ Ioc a b, f t = 0 ∧ ∀ x ∈ Ico a t, f x < 0 := by
  obtain ⟨t, ht, hft, h, he⟩ := reach cf hab fb
  have ha : a < t := ht.1.lt_of_ne (by rintro rfl; exact fa.not_ge hft)
  exact ⟨t, ⟨ha, ht.2⟩, he ha, h⟩

lemma rise_deriv {f v : ℝ → ℝ} {a b : ℝ} (h : a < b)
    (hd : ∀ x, HasDerivAt f (v x) x)
    (hm : ∀ x ∈ Ioo a b, f x < f b) (hv : v b = 0) {w : ℝ} (he : HasDerivAt v w b) :
    w ≤ 0 := by
  by_contra! hw
  have ht := he.tendsto_slope.mono_left (nhdsLT_le_nhdsNE b)
  have ev := ht.eventually (lt_mem_nhds hw)
  obtain ⟨z, hz', hs⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (((eventually_mem_set.mpr (Ioo_mem_nhdsLT h)).and ev) :
      {x | x ∈ Ioo a b ∧ 0 < slope v b x} ∈ 𝓝[<] b)
  have hz : z ∈ Ioo a b := (hs ⟨le_rfl, hz'⟩).1
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope f v hz.2
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
    (fun x _ => hd x)
  have hpos : 0 < v x := eq.symm ▸
    (div_pos (sub_pos.mpr (hm z hz)) (sub_pos.mpr hz.2))
  have hx' : 0 < slope v b x := (hs ⟨hx.1.le, hx.2⟩).2
  rw [slope_def_field, hv, sub_zero] at hx'
  exact hx'.not_ge (div_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hx.2.le))

lemma barrier {f v y z : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x, HasDerivAt f (v x) x) (hy : ∀ x, HasDerivAt y (z x) x)
    (fa : f a < 0) (ya : y a < 0)
    (test : ∀ x ∈ Icc a b, f x = 0 → 0 ≤ v x → 0 ≤ y x) :
    ∃ t ∈ Ioc a b, (∀ x ∈ Ico a t, f x < 0) ∧ f t ≤ 0 ∧
      ((t = b ∧ y t ≤ 0) ∨ (y t = 0 ∧ 0 ≤ z t)) := by
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun x => (hy x).continuousAt
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨t, ht, neg, edge⟩ : ∃ t ∈ Ioc a b, (∀ x ∈ Ico a t, y x < 0) ∧
      ((t = b ∧ y t ≤ 0) ∨ (y t = 0 ∧ 0 ≤ z t)) := by
    by_cases he : ∃ u ∈ Icc a b, 0 ≤ y u
    · obtain ⟨u, hu, hyp⟩ := he
      obtain ⟨t, ht, eq, hlt⟩ := first_zero cy hu.1 ya hyp
      exact ⟨t, ⟨ht.1, ht.2.trans hu.2⟩, hlt, Or.inr ⟨eq, left_slope ht.1 (hy t)
        (fun x hx => (hlt x ⟨hx.1.le, hx.2⟩).le.trans eq.ge)⟩⟩
    · have hn : ∀ u ∈ Icc a b, y u < 0 :=
        fun u hu => lt_of_not_ge fun h => he ⟨u, hu, h⟩
      exact ⟨b, ⟨hab, le_rfl⟩, fun x hx => hn x ⟨hx.1, hx.2.le⟩,
        Or.inl ⟨rfl, (hn b ⟨hab.le, le_rfl⟩).le⟩⟩
  have fn : ∀ x ∈ Ico a t, f x < 0 := by
    intro x hx
    by_contra! bad
    obtain ⟨u, hu, eq, hlt⟩ := first_zero cf hx.1 fa bad
    have hut := hu.2.trans_lt hx.2
    have hv := left_slope hu.1 (hd u)
      (fun w hw => (hlt w ⟨hw.1.le, hw.2⟩).le.trans eq.ge)
    exact (neg u ⟨hu.1.le, hut⟩).not_ge (test u ⟨hu.1.le, hut.le.trans ht.2⟩ eq hv)
  refine ⟨t, ht, fn, ?_, edge⟩
  apply le_of_tendsto ((cf.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t)))
  filter_upwards [Ioo_mem_nhdsLT ht.1] with x hx
  exact (fn x ⟨hx.1.le, hx.2⟩).le

end AperyFlow
end

open Set Filter Topology
noncomputable section
namespace AperyFlow

abbrev Box := Icc (-1 : ℝ) 34

def pb (x : ℝ) := x * (x^2 - 11*x - 1)

def qb (x : ℝ) := 3*x^2 - 22*x - 1

def opB (u : Test) (x : ℝ) := pb x * u.e x + qb x * u.d x + (x-3) * u.f x

lemma negB (u : Test) (hp : ∀ x ∈ Box, 0 < opB u x) : u.f 0 < 0 := by
  by_contra! bad
  have hd : u.d 0 < 0 := by
    have h := hp 0 (by constructor <;> norm_num)
    unfold opB pb qb at h
    linarith
  obtain ⟨a, ha, eq⟩ := intermediate_value_Ioo' (show (-1:ℝ) ≤ 0 by norm_num)
    (f := fun x : ℝ => x^2 - 11*x - 1) (by fun_prop)
    (show (0:ℝ) ∈ Ioo _ _ by constructor <;> norm_num)
  change a^2 - 11*a - 1 = 0 at eq
  have pa : pb a = 0 := by unfold pb; rw [eq, mul_zero]
  have qa : 0 < qb a := by unfold qb; nlinarith [ha.2]
  have pbpos (t : ℝ) (ht : t ∈ Ioo a 0) : 0 < pb t := by
    apply mul_pos_of_neg_of_neg ht.2
    linarith [ht.1, mul_neg_of_neg_of_pos (show t+a < 0 by linarith [ht.2,ha.2]) (sub_pos.mpr ht.1)]
  have step (t : ℝ) (ht : t ∈ Ico a 0) (h : ∀ x ∈ Ioc t 0, u.d x < 0) :
      0 < pb t * u.e t + qb t * u.d t := by
    have hf : u.f 0 < u.f t := by
      have g (x : ℝ) : HasDerivAt (-u.f) ((-u.d) x) x := (u.hd x).neg
      have e := inc ht.2 g (fun x hx => neg_pos.mpr (h x ⟨hx.1,hx.2.le⟩))
      simpa using e
    have hv := hp t ⟨ha.1.le.trans ht.1, by linarith [ht.2]⟩
    unfold opB at hv
    linarith [mul_nonpos_of_nonpos_of_nonneg (show t-3 ≤ 0 by linarith [ht.2]) (bad.trans hf.le)]
  have base : ∃ x ∈ Icc a 0, 0 ≤ u.d x := by
    by_contra! hn
    have hs := step a ⟨le_rfl, ha.2⟩ (fun x hx => hn x ⟨hx.1.le,hx.2⟩)
    rw [pa,zero_mul,zero_add] at hs
    exact hs.not_ge (mul_nonpos_of_nonneg_of_nonpos qa.le (hn a ⟨le_rfl,ha.2.le⟩).le)
  obtain ⟨t, ⟨ht, hdt⟩, last⟩ := (isCompact_Icc.inter_right (isClosed_le continuous_const u.cd)).exists_isGreatest
    (show (Icc a 0 ∩ {x | 0 ≤ u.d x}).Nonempty from base)
  change 0 ≤ u.d t at hdt
  have ht0 := ht.2.lt_of_ne (by rintro rfl; exact hd.not_ge hdt)
  have hneg : ∀ x ∈ Ioc t 0, u.d x < 0 := by
    intro x hx
    exact lt_of_not_ge fun h => hx.1.not_ge (last ⟨⟨ht.1.trans hx.1.le,hx.2⟩,h⟩)
  have ht' : u.d t ≤ 0 := by
    apply le_of_tendsto ((u.cd.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t)))
    filter_upwards [Ioo_mem_nhdsGT ht0] with x hx
    exact (hneg x ⟨hx.1,hx.2.le⟩).le
  have he : u.e t ≤ 0 := by
    apply le_of_tendsto ((u.he t).tendsto_slope.mono_left (nhdsGT_le_nhdsNE t))
    filter_upwards [Ioo_mem_nhdsGT ht0] with x hx
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((hneg x ⟨hx.1,hx.2.le⟩).le.trans hdt)) (sub_nonneg.mpr hx.1.le)
  have hs := step t ⟨ht.1,ht0⟩ hneg
  rw [ht'.antisymm hdt, mul_zero, add_zero] at hs
  have pt : 0 ≤ pb t := by
    rcases ht.1.eq_or_lt with e|l
    · rw [← e,pa]
    · exact (pbpos t ⟨l,ht0⟩).le
  exact hs.not_ge (mul_nonpos_of_nonneg_of_nonpos pt he)

/- The multiplier is proportional to the derivative of f(x) sqrt(10x+1). -/
lemma noPosB (u : Test) (hp : ∀ x ∈ Box, 0 < opB u x) : False := by
  obtain ⟨b, hb, eq⟩ := intermediate_value_Ioo (show (11:ℝ) ≤ 12 by norm_num)
    (f := fun x : ℝ => x^2 - 11*x - 1) (by fun_prop)
    (show (0:ℝ) ∈ Ioo _ _ by constructor <;> norm_num)
  change b^2 - 11*b - 1 = 0 at eq
  have hb0 : 0 < b := by linarith [hb.1]
  let y (x : ℝ) := (10*x+1) * u.d x + 5*u.f x
  let z (x : ℝ) := (10*x+1) * u.e x + 15*u.d x
  have hy (x : ℝ) : HasDerivAt y (z x) x := by
    refine (((((hasDerivAt_id' x).const_mul 10).add_const 1).fun_mul (u.he x)).fun_add
      ((u.hd x).const_mul 5)).congr_deriv ?_
    dsimp [z]
    ring
  have h0 := negB u hp
  have y0 : y 0 < 0 := by
    have h := hp 0 (by constructor <;> norm_num)
    unfold opB pb qb at h
    dsimp [y]
    linarith
  obtain ⟨t, ht, _, hf, edge⟩ := barrier hb0 u.hd hy h0 y0 (by
    intro x hx hx0 hd
    dsimp [y]
    rw [hx0, mul_zero, add_zero]
    exact mul_nonneg (by linarith [hx.1]) hd)
  have tx := ht.1
  have h1 : 0 < 10*t+1 := by linarith
  have pt : pb t ≤ 0 := by
    unfold pb
    apply mul_nonpos_of_nonneg_of_nonpos tx.le
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2)
      (show 0 ≤ b+t-11 by linarith [hb.1])]
  have h2 : pb t * (10*t+1) * z t + ((10*t+1)*qb t - 15*pb t) * y t ≤ 0 := by
    rcases edge with ⟨rfl,hn⟩|⟨e,hn⟩
    · have e : pb t = 0 := by unfold pb; rw [eq, mul_zero]
      rw [e, zero_mul, zero_mul, zero_add, mul_zero, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1.le
        (by unfold qb; nlinarith [hb.1])) hn
    · rw [e,mul_zero,add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg pt h1.le) hn
  have h3 := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ t*((5*t-2)^2+22)+2 by positivity) hf
  have h4 := mul_pos (sq_pos_of_pos h1) (hp t ⟨by linarith,by linarith [ht.2,hb.2]⟩)
  unfold opB at h4
  dsimp [y,z] at h2
  unfold pb qb at h2 h4
  linarith only [h2,h3,h4]

end AperyFlow
end

open Set Filter Topology
noncomputable section
namespace AperyFlow

def p (x : ℝ) := x^2 * (x^2 - 34*x + 1)
def q (x : ℝ) := 2*x^3 - 51*x^2 + x
def r (x : ℝ) := x * (x-10)
def opA (u : Test) (x : ℝ) :=
  p x * u.j x + 3*q x * u.e x + (7*x^2 - 112*x + 1) * u.d x + (x-5)*u.f x

def g (u : Test) (x : ℝ) := p x * u.e x + q x * u.d x
def h (u : Test) (x : ℝ) := g u x + r x * u.f x
def energy (u : Test) (x : ℝ) :=
  2*u.f x * g u x - p x * (u.d x)^2 + r x * (u.f x)^2

lemma dp (x : ℝ) : HasDerivAt p (2*q x) x := by
  have hi := hasDerivAt_id' x
  refine ((hi.fun_pow 2).fun_mul (((hi.fun_pow 2).fun_sub
    (hi.const_mul 34)).add_const 1)).congr_deriv ?_
  dsimp [q]
  norm_num
  ring

lemma dq (x : ℝ) : HasDerivAt q (6*x^2 - 102*x + 1) x := by
  have hi := hasDerivAt_id' x
  refine ((((hi.fun_pow 3).const_mul 2).fun_sub ((hi.fun_pow 2).const_mul 51)).fun_add
    hi).congr_deriv ?_
  norm_num
  ring

lemma dr (x : ℝ) : HasDerivAt r (2*(x-5)) x := by
  have hi := hasDerivAt_id' x
  refine (hi.fun_mul (hi.sub_const 10)).congr_deriv ?_
  ring

lemma dg (u : Test) (x : ℝ) :
    HasDerivAt (g u) (opA u x - r x * u.d x - (x-5)*u.f x) x := by
  refine (((dp x).fun_mul (u.hj x)).fun_add ((dq x).fun_mul (u.he x))).congr_deriv ?_
  unfold opA r
  ring

lemma dh (u : Test) (x : ℝ) :
    HasDerivAt (h u) (opA u x + (x-5)*u.f x) x := by
  refine ((dg u x).fun_add ((dr x).fun_mul (u.hd x))).congr_deriv ?_
  ring

lemma denergy (u : Test) (x : ℝ) :
    HasDerivAt (energy u) (2*u.f x * opA u x) x := by
  refine (((((u.hd x).const_mul 2).fun_mul (dg u x)).fun_sub
    ((dp x).fun_mul ((u.he x).fun_pow 2))).fun_add
    ((dr x).fun_mul ((u.hd x).fun_pow 2))).congr_deriv ?_
  unfold g
  norm_num
  ring

lemma sg (a x : ℝ) (ha : a ∈ Ioo (0 : ℝ) (1/20))
    (eq : a^2 - 34*a + 1 = 0) (hx : x ∈ Icc 0 a) :
    0 ≤ p x ∧ r x ≤ 0 ∧ x-5 ≤ 0 := by
  have le : x+a < 34 := by linarith [ha.2,hx.2]
  have h1 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.2) (sub_nonpos.mpr le.le)
  exact ⟨mul_nonneg (sq_nonneg x) (by linarith),
    mul_nonpos_of_nonneg_of_nonpos hx.1 (by linarith [hx.2,ha.2]), by linarith [ha.2,hx.2]⟩

lemma qneg {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1/20)) (eq : a^2 - 34*a + 1 = 0) :
    q a < 0 := by
  have e : q a = a*(17*a-1) := by
    unfold q
    linear_combination 2*a*eq
  rw [e]
  exact mul_neg_of_pos_of_neg ha.1 (by linarith [ha.2])

lemma negA (u : Test) (hp : ∀ x ∈ Box, 0 < opA u x)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1/20)) (eq : a^2 - 34*a + 1 = 0) :
    ∀ x ∈ Icc 0 a, u.f x < 0 := by
  have hb : ∀ x ∈ Icc 0 a, 0 < opA u x :=
    fun x hx => hp x ⟨by linarith [hx.1],by linarith [ha.2,hx.2]⟩
  have pa : p a = 0 := by unfold p; rw [eq, mul_zero]
  have qa := qneg ha eq
  intro z hz
  by_contra! bad
  obtain ⟨c, hc, fc, hlt, cz⟩ := reach u.cf hz.1 bad
  have ca := hc.2.trans hz.2
  have hit : 0 < c → 0 < g u c := by
    intro h0
    have hinc : h u 0 < h u c := by
      refine inc h0 (dh u) ?_
      intro x hx
      have px : x ∈ Icc 0 a := ⟨hx.1.le,hx.2.le.trans ca⟩
      exact add_pos_of_pos_of_nonneg (hb x px)
        (mul_nonneg_of_nonpos_of_nonpos (sg _ _ ha eq px).2.2 (hlt x ⟨hx.1.le,hx.2⟩).le)
    rw [h, h, cz h0] at hinc
    simpa [g, p, q, r] using hinc
  have dc : 0 < u.d c := by
    rcases hc.1.eq_or_lt with h0|h0
    · rw [← h0] at fc ⊢
      have hval := hb 0 ⟨le_rfl, ha.1.le⟩
      unfold opA p q at hval
      linarith
    have hm : ∀ x ∈ Ioo 0 c, u.f x < u.f c := fun x hx =>
      (hlt x ⟨hx.1.le,hx.2⟩).trans_le fc
    have hdc := left_slope h0 (u.hd c) (fun x hx => (hm x hx).le)
    refine hdc.lt_of_ne fun e => ?_
    have he := rise_deriv h0 u.hd hm e.symm (u.he c)
    have hg := hit h0
    rw [g, ← e, mul_zero, add_zero] at hg
    exact hg.not_ge (mul_nonpos_of_nonneg_of_nonpos (sg _ _ ha eq ⟨hc.1,ca⟩).1 he)
  have gc : 0 ≤ g u c := by
    rcases hc.1.eq_or_lt with h0|h0
    · rw [← h0]
      simp [g,p,q]
    exact (hit h0).le
  have gt (t : ℝ) (ht : t ∈ Ioc c a) (hd : ∀ x ∈ Ico c t, 0 < u.d x) : 0 < g u t := by
    apply lt_of_le_of_lt gc
    refine inc ht.1 (dg u) ?_
    intro x hx
    have hxa : x ∈ Icc 0 a := ⟨hc.1.trans hx.1.le,hx.2.le.trans ht.2⟩
    have hfx := fc.trans_lt (inc hx.1 u.hd
      (fun y hy => hd y ⟨hy.1.le, hy.2.trans hx.2⟩))
    obtain ⟨_,hr,hm⟩ := sg _ _ ha eq hxa
    exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hm hfx.le).trans_lt
      (sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hr
        (hd x ⟨hx.1.le,hx.2⟩).le).trans_lt (hb x hxa))))
  have positive : ∀ t ∈ Icc c a, 0 < u.d t := by
    intro y hy
    by_contra! hn
    obtain ⟨t,ht,et,htd⟩ := first_zero u.cd.neg hy.1 (neg_neg_of_pos dc)
      (show 0 ≤ -u.d y from neg_nonneg.mpr hn)
    have posd : ∀ x ∈ Ico c t, 0 < u.d x :=
      fun x hx => neg_neg_iff_pos.mp (htd x hx)
    have tg := gt t ⟨ht.1,ht.2.trans hy.2⟩ posd
    have tv : u.d t = 0 := neg_eq_zero.mp et
    have te : -u.e t ≥ 0 := left_slope ht.1 (u.he t).neg (fun x hx =>
      (htd x ⟨hx.1.le,hx.2⟩).le.trans et.ge)
    rw [g, tv, mul_zero, add_zero] at tg
    exact tg.not_ge (mul_nonpos_of_nonneg_of_nonpos
      (sg _ _ ha eq ⟨hc.1.trans ht.1.le,ht.2.trans hy.2⟩).1 (neg_nonneg.mp te))
  have ga : 0 ≤ g u a := by
    rcases ca.eq_or_lt with e|l
    · rwa [← e]
    exact (gt a ⟨l,le_rfl⟩ (fun x hx => positive x ⟨hx.1,hx.2.le⟩)).le
  rw [g,pa,zero_mul,zero_add] at ga
  exact ga.not_gt (mul_neg_of_neg_of_pos qa (positive a ⟨ca,le_rfl⟩))

end AperyFlow
end

open Set Filter Topology
noncomputable section
namespace AperyFlow

/- The quadratic form along the direction d f' + e f = 0 is positive. -/
def scale (x : ℝ) := 20*x*(x+1)
def shift (x : ℝ) := 11*x+9
def y (u : Test) (x : ℝ) := scale x * u.d x + shift x * u.f x
def z (u : Test) (x : ℝ) :=
  scale x * u.e x + (40*x+20+shift x)*u.d x + 11*u.f x
def weight (x : ℝ) :=
  r x * (scale x)^2 - 2 * scale x * q x * shift x +
    p x * (2 * shift x * (40*x+20) + (shift x)^2 - 22 * scale x)

lemma dy (u : Test) (x : ℝ) : HasDerivAt (y u) (z u x) x := by
  have hi := hasDerivAt_id' x
  have ds : HasDerivAt scale (40*x+20) x := by
    refine ((hi.const_mul 20).fun_mul (hi.add_const 1)).congr_deriv ?_
    ring
  have dt : HasDerivAt shift 11 x := by
    exact ((hi.const_mul 11).add_const 9).congr_deriv (mul_one _)
  refine ((ds.fun_mul (u.he x)).fun_add (dt.fun_mul (u.hd x))).congr_deriv ?_
  unfold z
  ring

lemma scale_pos {x : ℝ} (hp : 0 < x) : 0 < scale x := by unfold scale; positivity

lemma weight_pos {x : ℝ} (hp : 0 < x) : 0 < weight x := by
  have id : 9 * weight x =
      x^2 * ((27*(x^2+1)-86*x)^2 + 7616*x^2) := by
    unfold weight r scale shift p q
    ring
  have pos : 0 < 9 * weight x := by rw [id]; positivity
  linarith

lemma energy_end (u : Test) (x : ℝ) (pe : p x = 0) :
    energy u x * (scale x)^2 =
      2 * scale x * u.f x * q x * y u x + weight x * (u.f x)^2 := by
  unfold energy g weight y
  rw [pe]
  ring

lemma energy_inside (u : Test) (x : ℝ) (hy : y u x = 0) :
    energy u x * (scale x)^2 =
      2 * scale x * u.f x * p x * z u x + weight x * (u.f x)^2 := by
  unfold energy g weight z
  unfold y at hy
  linear_combination (2 * scale x * u.f x * q x - 2 * u.f x * p x * (40*x+20+shift x)
    - p x * (scale x * u.d x - shift x * u.f x)) * hy

lemma energy_neg (u : Test) {a : ℝ} (ha : 0 < a)
    (hp : ∀ x ∈ Box, 0 < opA u x) (ha' : a ≤ 34)
    (hf : ∀ x ∈ Ioo 0 a, u.f x < 0) : energy u a < 0 := by
  have hneg (x : ℝ) : HasDerivAt (fun t => -energy u t) (-(2*u.f x*opA u x)) x :=
    (denergy u x).neg
  have hlt := inc ha hneg (fun x hx => neg_pos.mpr (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) (hf x hx)) (hp x ⟨by linarith [hx.1],hx.2.le.trans ha'⟩)))
  have e : energy u 0 = 0 := by simp [energy,g,p,q,r]
  linarith

lemma noPosA (u : Test) (hp : ∀ x ∈ Box, 0 < opA u x) : False := by
  obtain ⟨a, ha, eq⟩ := intermediate_value_Ioo' (show (0:ℝ) ≤ 1/20 by norm_num)
    (f := fun x : ℝ => x^2 - 34*x + 1) (by fun_prop)
    (show (0:ℝ) ∈ Ioo _ _ by constructor <;> norm_num)
  change a^2 - 34*a + 1 = 0 at eq
  let b := 34 - a
  have hab : a < b := by dsimp [b]; linarith [ha.2]
  have hb : b < 34 := by dsimp [b]; linarith [ha.1]
  have root (x : ℝ) : p x = x^2 * ((x-a)*(x-b)) := by
    unfold p
    dsimp [b]
    linear_combination x^2 * eq
  have left := negA u hp ha eq
  have fa := left a ⟨ha.1.le,le_rfl⟩
  have ya : y u a < 0 := by
    by_contra! he
    have hE := mul_neg_of_neg_of_pos (energy_neg u ha.1 hp (hab.trans hb).le
      (fun x hx => left x ⟨hx.1.le,hx.2.le⟩)) (sq_pos_of_pos (scale_pos ha.1))
    rw [energy_end u a (by rw [root]; simp)] at hE
    exact hE.not_ge (add_nonneg (mul_nonneg
      (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (scale_pos ha.1).le) fa.le)
        (qneg ha eq).le) he) (mul_nonneg (weight_pos ha.1).le (sq_nonneg _)))
  obtain ⟨t, ht, neg, ft, edge⟩ := barrier hab u.hd (dy u) fa ya (by
    intro x hx hx0 hd
    rw [y,hx0,mul_zero,add_zero]
    exact mul_nonneg (scale_pos (ha.1.trans_le hx.1)).le hd)
  have ht0 := ha.1.trans ht.1
  have hE := mul_neg_of_neg_of_pos (energy_neg u ht0 hp (ht.2.trans hb.le) (by
    intro x hx
    rcases le_total x a with e|e
    · exact left x ⟨hx.1.le,e⟩
    · exact neg x ⟨e,hx.2⟩)) (sq_pos_of_pos (scale_pos ht0))
  have hW := mul_nonneg (weight_pos ht0).le (sq_nonneg (u.f t))
  have dF := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (scale_pos ht0).le) ft
  rcases edge with ⟨htb, hn⟩|⟨e,hn⟩
  · have qs : 0 ≤ q t := by
      have hbig : 33 < t := by rw [htb]; dsimp [b]; linarith [ha.2]
      have k : q t = t*(t*(2*t-51)+1) := by unfold q; ring
      rw [k]
      exact mul_nonneg ht0.le (by nlinarith)
    rw [energy_end u t (by rw [root, htb]; simp)] at hE
    exact hE.not_ge (add_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg dF qs) hn) hW)
  · have pt : p t ≤ 0 := by
      rw [root]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1.le) (sub_nonpos.mpr ht.2))
    rw [energy_inside u t e] at hE
    exact hE.not_ge (add_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos dF pt) hn) hW)

end AperyFlow
end

open Set Filter Topology
noncomputable section
namespace AperyFlow

def Test.times (u : Test) (a : ℝ) : Test where
  f x := (x-a)*u.f x
  d x := (x-a)*u.d x + u.f x
  e x := (x-a)*u.e x + 2*u.d x
  j x := (x-a)*u.j x + 3*u.e x
  hd x := by
    refine (((hasDerivAt_id' x).sub_const a).fun_mul (u.hd x)).congr_deriv ?_
    ring
  he x := by
    refine ((((hasDerivAt_id' x).sub_const a).fun_mul (u.he x)).fun_add (u.hd x)).congr_deriv ?_
    ring
  hj x := by
    refine ((((hasDerivAt_id' x).sub_const a).fun_mul (u.hj x)).fun_add
      ((u.he x).const_mul 2)).congr_deriv ?_
    ring
  cj := have := u.cj; have := u.ce; by fun_prop

def bump (a : ℝ) (n : ℕ) (x : ℝ) := (1 + (n : ℝ)*(x-a)^2)⁻¹
def b1 (a : ℝ) (n : ℕ) (x : ℝ) := (-2*(n:ℝ))*(x-a)*bump a n x ^ 2
def b2 (a : ℝ) (n : ℕ) (x : ℝ) :=
  (-2*(n:ℝ))*bump a n x ^ 2 + (8*(n:ℝ)^2)*(x-a)^2*bump a n x ^ 3
def b3 (a : ℝ) (n : ℕ) (x : ℝ) :=
  (24*(n:ℝ)^2)*(x-a)*bump a n x ^ 3 - (48*(n:ℝ)^3)*(x-a)^3*bump a n x ^ 4

lemma dbump (a : ℝ) (n : ℕ) (x : ℝ) : HasDerivAt (bump a n) (b1 a n x) x := by
  have h := (((((hasDerivAt_id' x).sub_const a).fun_pow 2).const_mul
    (n:ℝ)).const_add 1).fun_inv (by dsimp; positivity)
  refine h.congr_deriv ?_
  unfold b1 bump
  rw [div_eq_mul_inv, ← inv_pow]
  push_cast
  ring

lemma db1 (a : ℝ) (n : ℕ) (x : ℝ) : HasDerivAt (b1 a n) (b2 a n x) x := by
  refine ((((hasDerivAt_id' x).sub_const a).const_mul (-2*(n:ℝ))).fun_mul
    ((dbump a n x).fun_pow 2)).congr_deriv ?_
  unfold b1 b2
  norm_num
  ring

def spike (a : ℝ) (n : ℕ) : Test where
  f := bump a n
  d := b1 a n
  e := b2 a n
  j := b3 a n
  hd := dbump a n
  he := db1 a n
  hj x := by
    have hd := dbump a n x
    have hi := (hasDerivAt_id' x).sub_const a
    refine (((hd.fun_pow 2).const_mul (-2*(n:ℝ))).fun_add
      (((hi.fun_pow 2).const_mul (8*(n:ℝ)^2)).fun_mul (hd.fun_pow 3))).congr_deriv ?_
    unfold b1 b3
    norm_num
    ring
  cj := by
    have hc : Continuous (bump a n) :=
      continuous_iff_continuousAt.mpr fun x => (dbump a n x).continuousAt
    unfold b3
    fun_prop

def U (y : ℝ) := y - 2*(1-y)*y
def V (y : ℝ) := -6*(1-y)*y + 8*(1-y)^2*y
def W (y : ℝ) := -6*(1-y)*y + 48*(1-y)^2*y - 48*(1-y)^3*y
def v1 (a : ℝ) (n : ℕ) := (spike a n).times a
def v2 (a : ℝ) (n : ℕ) := (v1 a n).times a
def v3 (a : ℝ) (n : ℕ) := (v2 a n).times a

lemma scaled_bump (a : ℝ) (n : ℕ) (x : ℝ) :
    (n:ℝ)*(x-a)^2*bump a n x = 1-bump a n x := by
  have h : (1 + (n:ℝ)*(x-a)^2)*bump a n x = 1 := mul_inv_cancel₀ (by positivity)
  linarith

lemma v1_jet (a : ℝ) (n : ℕ) (x : ℝ) :
    (v1 a n).f x = (x-a)*bump a n x ∧ (v1 a n).d x = U (bump a n x) ∧
    (x-a)*(v1 a n).e x = V (bump a n x) ∧
    (x-a)^2*(v1 a n).j x = W (bump a n x) := by
  refine ⟨rfl,?_,?_,?_⟩ <;>
    dsimp only [v1, Test.times, spike, b1, b2, b3, U, V, W] <;>
    rw [← scaled_bump a n x] <;> ring

lemma v2_jet (a : ℝ) (n : ℕ) (x : ℝ) :
    let b := bump a n x
    (v2 a n).f x = (x-a)^2*b ∧ (v2 a n).d x = (x-a)*(b+U b) ∧
    (v2 a n).e x = 2*U b + V b ∧ (x-a)*(v2 a n).j x = 3*V b + W b := by
  obtain ⟨hf,hd,he,hj⟩ := v1_jet a n x
  dsimp only [v2, Test.times]
  rw [← hd, ← he, ← hj, hf]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

lemma v3_jet (a : ℝ) (n : ℕ) (x : ℝ) :
    let b := bump a n x
    (v3 a n).f x = (x-a)^3*b ∧ (v3 a n).d x = (x-a)^2*(2*b+U b) ∧
    (v3 a n).e x = (x-a)*(2*b+4*U b+V b) ∧ (v3 a n).j x = 6*U b+6*V b+W b := by
  obtain ⟨hf,hd,he,hj⟩ := v2_jet a n x
  dsimp only [v3, Test.times]
  rw [hf, hd, he, hj]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

def Test.lin (a : ℝ) (u : Test) (b : ℝ) (v : Test) : Test where
  f x := a*u.f x + b*v.f x
  d x := a*u.d x + b*v.d x
  e x := a*u.e x + b*v.e x
  j x := a*u.j x + b*v.j x
  hd x := ((u.hd x).const_mul a).fun_add ((v.hd x).const_mul b)
  he x := ((u.he x).const_mul a).fun_add ((v.he x).const_mul b)
  hj x := ((u.hj x).const_mul a).fun_add ((v.hj x).const_mul b)
  cj := (continuous_const.mul u.cj).add (continuous_const.mul v.cj)

def Test.one : Test where
  f _ := 1
  d _ := 0
  e _ := 0
  j _ := 0
  hd x := hasDerivAt_const x 1
  he x := hasDerivAt_const x 0
  hj x := hasDerivAt_const x 0
  cj := continuous_const

def op (P Q R S : ℝ → ℝ) (u : Test) (x : ℝ) :=
  P x * u.j x + Q x * u.e x + R x * u.d x + S x * u.f x

lemma op_lin (P Q R S : ℝ → ℝ) (a b : ℝ) (u v : Test) (x : ℝ) :
    op P Q R S (Test.lin a u b v) x = a * op P Q R S u x + b * op P Q R S v x := by
  dsimp [op,Test.lin]
  ring

lemma op_cont {P Q R S : ℝ → ℝ} (cp : Continuous P) (cq : Continuous Q)
    (cr : Continuous R) (cs : Continuous S) (u : Test) : Continuous (op P Q R S u) :=
  (((cp.mul u.cj).add (cq.mul u.ce)).add (cr.mul u.cd)).add (cs.mul u.cf)

def mon : ℕ → Test
  | 0 => Test.one
  | n + 1 => (mon n).times 0

lemma mon_f (n : ℕ) (x : ℝ) : (mon n).f x = x^n := by
  induction n with
  | zero => simp [mon, Test.one]
  | succ n ih => simp [mon, Test.times, ih, pow_succ']

lemma mon_d (n : ℕ) (x : ℝ) : (mon (n+1)).d x = ((n:ℝ)+1)*x^n := by
  have h := (mon (n+1)).hd x
  rw [show (mon (n+1)).f = fun y => y^(n+1) from funext (mon_f _)] at h
  simpa using h.unique ((hasDerivAt_id' x).fun_pow (n+1))

lemma mon_e (n : ℕ) (x : ℝ) : x * (mon (n+1)).e x = (n:ℝ)*((n:ℝ)+1)*x^n := by
  induction n with
  | zero => simp [mon,Test.one,Test.times]
  | succ n ih =>
    rw [mon, show ∀ v : Test, (v.times 0).e x = x*v.e x + 2*v.d x from
      fun v => by simp [Test.times], ih, mon_d]
    push_cast
    ring

lemma mon_j (n : ℕ) (x : ℝ) :
    x^2 * (mon (n+1)).j x = ((n:ℝ)-1)*n*((n:ℝ)+1)*x^n := by
  induction n with
  | zero => simp [mon,Test.one,Test.times]
  | succ n ih =>
    rw [mon, show ∀ v : Test, (v.times 0).j x = x*v.j x + 3*v.e x from
      fun v => by simp [Test.times]]
    push_cast
    linear_combination x * ih + 3*x * mon_e n x

end AperyFlow
end

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal CompactlySupported
noncomputable section
namespace AperyFlow

/- A subspace avoiding the strictly positive cone has an annihilating probability. -/
theorem annihilator {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (T : Set C(X,ℝ)) (ht : Convex ℝ T)
    (hz : 0 ∈ T) (hs : ∀ (g : C(X,ℝ)), g ∈ T → ∀ c : ℝ, c • g ∈ T)
    (avoid : ∀ (g : C(X,ℝ)), g ∈ T → (∀ x, 0 < g x) → False) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ g ∈ T, ∫ x, g x ∂μ = 0 := by
  let U := {g : C(X,ℝ) | ∀ x, g x < 0}
  have ho : IsOpen U := by
    simpa [U, Set.MapsTo] using
      (ContinuousMap.isOpen_setOfPred_mapsTo (X := X) isCompact_univ (isOpen_Iio (a := (0:ℝ))))
  have hc : Convex ℝ U := by
    intro f hf g hg a b ha hb hab x
    change a * f x + b * g x < 0
    have h1 := hf x
    have h2 := hg x
    rcases ha.eq_or_lt with e|e
    · rw [← e, zero_add] at hab
      simpa [← e,hab] using h2
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg e h1)
      (mul_nonpos_of_nonneg_of_nonpos hb h2.le)
  have disj : Disjoint U T := by
    apply Set.disjoint_left.mpr
    intro g hg h
    apply avoid _ (hs _ h (-1))
    intro x
    change 0 < -1 * g x
    simpa using hg x
  obtain ⟨f, a, hneg, hnon⟩ := geometric_hahn_banach_open hc ho ht disj
  have a0 : a ≤ 0 := by simpa using hnon 0 hz
  have vanish (g : C(X,ℝ)) (hg : g ∈ T) : f g = 0 := by
    by_contra h
    have he := hnon _ (hs _ hg ((a-1)/f g))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h] at he
    linarith
  have f1 : 0 < f 1 := by
    have h := (hneg (-1) (fun x => by simp)).trans_le a0
    rwa [map_neg, neg_lt_zero] at h
  have mono : Monotone f := by
    intro g h hle
    by_contra! hgt
    let b := (f g - f h) / f 1
    have hb : 0 < b := div_pos (sub_pos.mpr hgt) f1
    have he := (hneg (g - h - b • 1) (by
      intro x
      change g x - h x - b * 1 < 0
      linarith [show g x ≤ h x from hle x])).trans_le a0
    rw [map_sub, map_sub, map_smul, smul_eq_mul, show b*f 1 = f g-f h from
      div_mul_cancel₀ _ f1.ne'] at he
    linarith
  let Λ : C_c(X,ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g => f g.toContinuousMap / f 1
      map_add' := by
        intro g h
        change f (g.toContinuousMap + h.toContinuousMap) / _ = _ + _
        rw [map_add, add_div]
      map_smul' := by
        intro b g
        change f (b • g.toContinuousMap) / _ = b * _
        rw [map_smul, smul_eq_mul, mul_div_assoc]
      monotone' := fun _ _ h => div_le_div_of_nonneg_right (mono h) f1.le }
  let μ := RealRMK.rieszMeasure Λ
  have repr (g : C(X,ℝ)) : ∫ x, g x ∂μ = f g / f 1 := by
    let k : C_c(X,ℝ) := ⟨g, HasCompactSupport.of_compactSpace _⟩
    exact RealRMK.integral_rieszMeasure Λ k
  refine ⟨μ, ⟨?_⟩, fun g hg => by rw [repr, vanish _ hg, zero_div]⟩
  have he := repr 1
  rw [div_self f1.ne'] at he
  change ∫ _ : X, (1:ℝ) ∂μ = 1 at he
  simpa [integral_const,measureReal_def,ENNReal.toReal_eq_one_iff] using he

theorem probability {P Q R S : ℝ → ℝ} {K : Set ℝ} (hk : IsCompact K)
    (cp : Continuous P) (cq : Continuous Q) (cr : Continuous R) (cs : Continuous S)
    (avoid : ∀ u : Test, (∀ x ∈ K, 0 < op P Q R S u x) → False) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ K) ∧
      ∀ u : Test, ∫ x, op P Q R S u x ∂μ = 0 := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let L (u : Test) : C(K,ℝ) :=
    ⟨fun x => op P Q R S u x, (op_cont cp cq cr cs u).comp continuous_subtype_val⟩
  have comb (a b : ℝ) (u v : Test) : a • L u + b • L v = L (Test.lin a u b v) := by
    ext x
    exact (op_lin P Q R S a b u v x).symm
  have cv : Convex ℝ (range L) := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ a b _ _ _
    exact ⟨_, (comb a b u v).symm⟩
  have hz : 0 ∈ range L := by
    refine ⟨Test.lin 0 Test.one 0 Test.one, ?_⟩
    simp [← comb]
  have hs : ∀ g ∈ range L, ∀ c : ℝ, c • g ∈ range L := by
    rintro _ ⟨u,rfl⟩ c
    refine ⟨Test.lin c u 0 u, ?_⟩
    simp [← comb]
  obtain ⟨μ,hμ,hL⟩ := annihilator (range L) cv hz hs (by
    rintro _ ⟨u,rfl⟩ he
    exact avoid u (fun x hx => he ⟨x,hx⟩))
  have hm : AEMeasurable (Subtype.val : K → ℝ) μ := measurable_subtype_coe.aemeasurable
  refine ⟨μ.map Subtype.val, Measure.isProbabilityMeasure_map hm, ?_, ?_⟩
  · exact (ae_map_iff hm hk.measurableSet).mpr (Eventually.of_forall fun x => x.property)
  · intro u
    rw [integral_map hm (op_cont cp cq cr cs u).aestronglyMeasurable]
    exact hL (L u) ⟨u,rfl⟩

lemma on_compact {μ : Measure ℝ} [IsFiniteMeasure μ] {K : Set ℝ} (hk : IsCompact K)
    (hm : ∀ᵐ x ∂μ, x ∈ K) {g : ℝ → ℝ} (hg : Continuous g) : Integrable g μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hm]
  exact hg.continuousOn.integrableOn_compact hk

lemma no_point_mass {μ : Measure ℝ} [IsFiniteMeasure μ] {K : Set ℝ} (hk : IsCompact K)
    (hm : ∀ᵐ x ∂μ, x ∈ K) (a : ℝ) (F : ℝ → ℝ → ℝ)
    (hc : Continuous (fun z : ℝ × ℝ => F z.1 z.2))
    (h0 : ∀ x, F x 0 = 0) (h1 : F a 1 ≠ 0)
    (hint : ∀ n, ∫ x, F x (bump a n x) ∂μ = 0) : μ {a} = 0 := by
  let L (x : ℝ) := ({a} : Set ℝ).indicator (fun _ => F a 1) x
  let G (n : ℕ) (x : ℝ) := F x (bump a n x)
  have lim (x : ℝ) : Tendsto (fun n => G n x) atTop (𝓝 (L x)) := by
    by_cases e : x = a
    · subst x
      simp [G,bump,L]
    have ht : Tendsto (fun n => bump a n x) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1
        (Tendsto.atTop_mul_const (sq_pos_of_ne_zero (sub_ne_zero.mpr e))
          (tendsto_natCast_atTop_atTop (R := ℝ))))
    have hy : Tendsto (fun n => (x, bump a n x)) atTop (𝓝 (x, (0:ℝ))) :=
      tendsto_const_nhds.prodMk_nhds ht
    have hh : Tendsto (fun n => G n x) atTop (𝓝 (F x 0)) := (hc.tendsto _).comp hy
    simpa [h0, L,e] using hh
  have cont (n : ℕ) : Continuous (G n) :=
    hc.comp (continuous_id.prodMk (show Continuous (bump a n) from
      continuous_iff_continuousAt.mpr fun x => (dbump a n x).continuousAt))
  obtain ⟨C, hC⟩ := (hk.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).bddAbove_image
    hc.norm.continuousOn
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖G n x‖ ≤ C := by
    filter_upwards [hm] with x hx
    have hb : bump a n x ∈ Icc (0:ℝ) 1 := by
      unfold bump
      exact ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩
    exact hC ⟨(x,bump a n x),⟨hx,hb⟩,rfl⟩
  have hi := tendsto_integral_of_dominated_convergence (fun _ => C)
    (F := G) (f := L) (fun n => (cont n).aestronglyMeasurable)
    (integrable_const C) hdom (Eventually.of_forall lim)
  have zero : ∫ x, L x ∂μ = 0 := by
    refine tendsto_nhds_unique hi ?_
    simp [G,hint]
  unfold L at zero
  rw [integral_indicator_const _ (measurableSet_singleton a),smul_eq_mul] at zero
  exact (measureReal_eq_zero_iff).mp ((mul_eq_zero.mp zero).resolve_right h1)

end AperyFlow
end

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal CompactlySupported
noncomputable section
namespace AperyFlow

def Nondegenerate (P Q R : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, P a ≠ 0 ∨
    (Q a ≠ 0 ∧ ∃ A : ℝ → ℝ, Continuous A ∧ ∀ x, P x = (x-a)*A x) ∨
    (R a ≠ 0 ∧ ∃ A B : ℝ → ℝ, Continuous A ∧ Continuous B ∧
      ∀ x, P x = (x-a)^2*A x ∧ Q x = (x-a)*B x)

theorem atomless {P Q R S : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {K : Set ℝ} (hk : IsCompact K) (hm : ∀ᵐ x ∂μ, x ∈ K)
    (cp : Continuous P) (cq : Continuous Q) (cr : Continuous R) (cs : Continuous S)
    (reg : Nondegenerate P Q R) (ann : ∀ u, ∫ x, op P Q R S u x ∂μ = 0) :
    NullSingletonClass μ := by
  constructor
  intro a
  rcases reg a with hp | ⟨hq,A,ca,ea⟩ | ⟨hr,A,B,ca,cb,eab⟩
  · refine no_point_mass hk hm a (fun x b =>
      P x * (6*U b+6*V b+W b) + Q x * ((x-a)*(2*b+4*U b+V b)) +
      R x * ((x-a)^2*(2*b+U b)) + S x * ((x-a)^3*b)) ?_ ?_ ?_ ?_
    · unfold U V W
      fun_prop
    · intro x; simp [U,V,W]
    · norm_num [U,V,W,hp]
    · intro n
      rw [← ann (v3 a n)]
      apply integral_congr_ae
      filter_upwards with x
      obtain ⟨hf,hd,he,hj⟩ := v3_jet a n x
      rw [op,hf,hd,he,hj]
  · refine no_point_mass hk hm a (fun x b =>
      A x * (3*V b+W b) + Q x * (2*U b+V b) +
      R x * ((x-a)*(b+U b)) + S x * ((x-a)^2*b)) ?_ ?_ ?_ ?_
    · unfold U V W
      fun_prop
    · intro x; simp [U,V,W]
    · norm_num [U,V,W,hq]
    · intro n
      rw [← ann (v2 a n)]
      apply integral_congr_ae
      filter_upwards with x
      obtain ⟨hf,hd,he,hj⟩ := v2_jet a n x
      rw [op,hf,hd,he,ea,← hj]
      ring
  · refine no_point_mass hk hm a (fun x b =>
      A x * W b + B x * V b + R x * U b + S x * ((x-a)*b)) ?_ ?_ ?_ ?_
    · unfold U V W
      fun_prop
    · intro x; simp [U,V,W]
    · norm_num [U,V,W,hr]
    · intro n
      rw [← ann (v1 a n)]
      apply integral_congr_ae
      filter_upwards with x
      obtain ⟨hf,hd,he,hj⟩ := v1_jet a n x
      rw [op,hf,hd,(eab x).1,(eab x).2,← he,← hj]
      ring

theorem represent {P Q R S : ℝ → ℝ} {K : Set ℝ} (hk : IsCompact K)
    (cp : Continuous P) (cq : Continuous Q) (cr : Continuous R) (cs : Continuous S)
    (reg : Nondegenerate P Q R)
    (avoid : ∀ u : Test, (∀ x ∈ K, 0 < op P Q R S u x) → False)
    (f A B C : ℕ → ℝ)
    (hzero : f 0 = 1) (hone : ∀ x, op P Q R S Test.one x = x - f 1)
    (hA : ∀ n, A n ≠ 0)
    (rec : ∀ n, A n * f (n+2) = B n * f (n+1) + C n * f n)
    (hmn : ∀ n x, op P Q R S (mon (n+1)) x =
        A n * x^(n+2) - B n * x^(n+1) - C n * x^n) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
      (∀ᵐ x ∂μ, x ∈ K) ∧ (∀ k : ℕ, Integrable (fun x : ℝ => x^k) μ) ∧
      ∀ k : ℕ, ∫ x : ℝ, x^k ∂μ = f k := by
  obtain ⟨μ,hμ,hm,ann⟩ := probability hk cp cq cr cs avoid
  have integr (k : ℕ) : Integrable (fun x : ℝ => x^k) μ := on_compact hk hm (by fun_prop)
  refine ⟨μ,hμ,atomless hk hm cp cq cr cs reg ann,hm,integr,?_⟩
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp [hzero]
  | one =>
    have he := ann Test.one
    simp_rw [hone] at he
    rw [integral_sub (on_compact hk hm continuous_id') (integrable_const _)] at he
    simpa using sub_eq_zero.mp he
  | more n h₁ h₂ =>
    have he := ann (mon (n+1))
    simp_rw [hmn] at he
    have i₂ := (integr (n+2)).const_mul (A n)
    have i₁ := (integr (n+1)).const_mul (B n)
    have i₀ := (integr n).const_mul (C n)
    have i : Integrable (fun x : ℝ => A n * x^(n+2) - B n * x^(n+1)) μ := i₂.sub i₁
    rw [integral_sub i i₀, integral_sub i₂ i₁, integral_const_mul,
      integral_const_mul, integral_const_mul, h₁, h₂] at he
    apply mul_left_cancel₀ (hA n)
    linarith [rec n]

end AperyFlow
end

open Finset
noncomputable section
namespace AperyFlow

/- Adjacent and diagonal shifts for two related binomial sums. -/
def bin (n k : ℕ) : ℝ := n.choose k
def coeff (n k : ℕ) : ℝ := bin n k * bin (n+k) k
def ta (n k : ℕ) := coeff n k ^ 2
def tb (n k : ℕ) := coeff n k * bin n k

lemma bin_zero {n k : ℕ} (h : n < k) : bin n k = 0 := by
  simp [bin, Nat.choose_eq_zero_of_lt h]

lemma bin_up (n k : ℕ) : ((n:ℝ)+1) * bin n k = ((n:ℝ)+1-k) * bin (n+1) k := by
  rcases le_or_gt k (n+1) with hk|hk
  · have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_mul_succ_eq n k)
    push_cast [Nat.cast_sub hk] at h
    unfold bin
    linear_combination h
  · rw [bin_zero (show n < k by omega),bin_zero hk,mul_zero,mul_zero]

lemma bin_diag (n k : ℕ) :
    ((n:ℝ)+1) * bin n k = ((k:ℝ)+1)*bin (n+1) (k+1) := by
  have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.add_one_mul_choose_eq n k)
  push_cast at h
  unfold bin
  linear_combination h

lemma coeff_up (n k : ℕ) :
    ((n:ℝ)+k+1) * coeff n k = ((n:ℝ)+1-k)*coeff (n+1) k := by
  have h := bin_up (n+k) k
  rw [Nat.add_right_comm n k 1] at h
  push_cast at h
  unfold coeff
  apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
  linear_combination ((n:ℝ)+k+1)*bin (n+k) k * bin_up n k +
    ((n:ℝ)+1-k)*bin (n+1) k * h

lemma coeff_diag (n k : ℕ) :
    ((n:ℝ)+k+1)*((n:ℝ)+k+2)*coeff n k = ((k:ℝ)+1)^2 * coeff (n+1) (k+1) := by
  have h := bin_up (n+k+1) (k+1)
  have e := bin_diag (n+k) k
  rw [show n+k+1+1 = n+1+(k+1) by omega] at h
  push_cast at h e
  unfold coeff
  apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
  linear_combination
    ((n:ℝ)+k+1)*((n:ℝ)+k+2)*bin (n+k) k * bin_diag n k +
    ((k:ℝ)+1)*((n:ℝ)+k+2)*bin (n+1) (k+1) * e +
    ((k:ℝ)+1)^2*bin (n+1) (k+1) * h

/- The second polynomial is the shifted telescoper of the earlier H4 proof. -/
def ha (n k : ℝ) := 4*(2*n+1)*(k*(2*k+1)-(2*n+1)^2)
def hb (n k : ℝ) := k^2+(6*n+3)*k-(11*n^2+9*n+2)
def ba (n : ℝ) := (2*n+1)*(17*n*(n+1)+5)
def bb (n : ℝ) := 11*n^2+11*n+3

set_option maxHeartbeats 800000 in
lemma algA {n k u x d y : ℝ} (hn : 0 < n) (hk : 0 ≤ k)
    (hx : (n+k+1)^2*x = (n+1-k)^2*u)
    (hd : (n+k)^2*d = (n-k)^2*x)
    (hy : (n+k)^2*(n+k+1)^2*y = k^4*u) :
    (n+1)^3*u - ba n*x - (-n^3)*d = ha n k*x - ha n (k-1)*y := by
  apply mul_left_cancel₀ (show (n+k)^2*(n+k+1)^2 ≠ 0 by positivity)
  unfold ba ha
  linear_combination
    (-((2*n+1)*(17*n*(n+1)+5)+4*(2*n+1)*(k*(2*k+1)-(2*n+1)^2))*(n+k)^2 +
      n^3*(n-k)^2)*hx +
    n^3*(n+k+1)^2*hd + 4*(2*n+1)*((k-1)*(2*(k-1)+1)-(2*n+1)^2)*hy

set_option maxHeartbeats 800000 in
lemma algB {n k u x d y : ℝ} (hn : 0 < n) (hk : 0 ≤ k)
    (hx : (n+1)*(n+k+1)*x = (n+1-k)^2*u)
    (hd : n*(n+k)*d = (n-k)^2*x)
    (hy : (n+1)*(n+k)*(n+k+1)*y = k^3*u) :
    (n+1)^2*u - bb n*x - n^2*d = hb n k*x - hb n (k-1)*y := by
  apply mul_left_cancel₀ (show (n+1)*(n+k+1)*n*(n+k) ≠ 0 by positivity)
  unfold bb hb
  linear_combination
    (-((11*n^2+11*n+3)+(k^2+(6*n+3)*k-(11*n^2+9*n+2)))*n*(n+k) -
      n^2*(n-k)^2)*hx -
    n^2*(n+1)*(n+k+1)*hd + n*((k-1)^2+(6*n+3)*(k-1)-(11*n^2+9*n+2))*hy

lemma stepA (n k : ℕ) :
    (((n:ℝ)+1)+1)^3*ta (n+2) (k+1) - ba (n+1)*ta (n+1) (k+1) -
    (-((n:ℝ)+1)^3)*ta n (k+1) =
    ha (n+1) (k+1)*ta (n+1) (k+1) - ha (n+1) k*ta (n+1) k := by
  have hu := coeff_up (n+1) (k+1)
  have hd := coeff_up n (k+1)
  have he := coeff_diag (n+1) k
  push_cast at hu hd he
  have lem := @algA ((n:ℝ)+1) ((k:ℝ)+1) (ta (n+2) (k+1)) (ta (n+1) (k+1))
    (ta n (k+1)) (ta (n+1) k) (by positivity) (by positivity)
  have ux := congrArg (fun r : ℝ => r^2) hu
  have dx := congrArg (fun r : ℝ => r^2) hd
  have yx := congrArg (fun r : ℝ => r^2) he
  simp only [add_sub_cancel_right] at lem
  apply lem <;> unfold ta
  · linear_combination ux
  · linear_combination dx
  · linear_combination yx

lemma stepB (n k : ℕ) :
    (((n:ℝ)+1)+1)^2*tb (n+2) (k+1) - bb (n+1)*tb (n+1) (k+1) -
    ((n:ℝ)+1)^2*tb n (k+1) =
    hb (n+1) (k+1)*tb (n+1) (k+1) - hb (n+1) k*tb (n+1) k := by
  have hu := coeff_up (n+1) (k+1)
  have hd := coeff_up n (k+1)
  have he := coeff_diag (n+1) k
  have bu := bin_up (n+1) (k+1)
  have bd := bin_up n (k+1)
  have be := bin_diag (n+1) k
  push_cast at hu hd he bu bd be
  have lem := @algB ((n:ℝ)+1) ((k:ℝ)+1) (tb (n+2) (k+1)) (tb (n+1) (k+1))
    (tb n (k+1)) (tb (n+1) k) (by positivity) (by positivity)
  have ux := congrArg₂ (fun a b : ℝ => a*b) hu bu
  have dx := congrArg₂ (fun a b : ℝ => a*b) hd bd
  have yx := congrArg₂ (fun a b : ℝ => a*b) he be
  simp only [add_sub_cancel_right] at lem
  apply lem <;> unfold tb
  · linear_combination ux
  · linear_combination dx
  · linear_combination yx

lemma telescoping (T : ℕ → ℕ → ℝ) (A B C : ℝ) (H : ℝ → ℝ) (n : ℕ)
    (head : A*T (n+2) 0 - B*T (n+1) 0 - C*T n 0 = H 0*T (n+1) 0)
    (ends : ∀ m k, m < k → T m k = 0)
    (step : ∀ k : ℕ, A*T (n+2) (k+1) - B*T (n+1) (k+1) - C*T n (k+1) =
      H ((k:ℝ)+1)*T (n+1) (k+1) - H k*T (n+1) k) :
    A*(∑ k ∈ range (n+2+1), T (n+2) k) =
      B*(∑ k ∈ range (n+1+1), T (n+1) k) + C*(∑ k ∈ range (n+1), T n k) := by
  have tel (m : ℕ) :
      A*(∑ k ∈ range (m+1), T (n+2) k) - B*(∑ k ∈ range (m+1), T (n+1) k) -
        C*(∑ k ∈ range (m+1), T n k) = H m*T (n+1) m := by
    induction m with
    | zero => simpa using head
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ (T (n+1)), sum_range_succ (T n)]
      push_cast
      linear_combination ih + step m
  have h := tel (n+2)
  rw [sum_range_succ (T (n+1)) (n+2), sum_range_succ (T n) (n+2),
    sum_range_succ (T n) (n+1), ends (n+1) (n+2) (by omega), ends n (n+2) (by omega),
    ends n (n+1) (by omega)] at h
  linear_combination h

lemma sumA (n : ℕ) :
    ((n:ℝ)+2)^3 * (∑ k ∈ range (n+2+1), ta (n+2) k) =
      ba (n+1)*(∑ k ∈ range (n+1+1), ta (n+1) k) +
        (-((n:ℝ)+1)^3)*(∑ k ∈ range (n+1), ta n k) := by
  rw [show (n:ℝ)+2 = n+1+1 by ring1]
  refine telescoping ta _ _ _ (ha (n+1)) n ?_ ?_ (stepA n)
  · simp [ta,coeff,bin,ba,ha]
    ring1
  · intro m k hk
    simp [ta,coeff,bin_zero hk]

lemma sumB (n : ℕ) :
    ((n:ℝ)+2)^2 * (∑ k ∈ range (n+2+1), tb (n+2) k) =
      bb (n+1)*(∑ k ∈ range (n+1+1), tb (n+1) k) +
        ((n:ℝ)+1)^2*(∑ k ∈ range (n+1), tb n k) := by
  rw [show (n:ℝ)+2 = n+1+1 by ring1]
  refine telescoping tb _ _ _ (hb (n+1)) n ?_ ?_ (stepB n)
  · simp [tb,coeff,bin,bb,hb]
    ring1
  · intro m k hk
    simp [tb,bin_zero hk]

end AperyFlow
end

open Finset
noncomputable section
namespace AperyFlow

open OMA.S_oeis_a228143

lemma sumCastA (n : ℕ) : (apery n : ℝ) = ∑ k ∈ range (n+1), ta n k := by
  unfold apery
  push_cast
  simp [ta,coeff,bin,mul_pow]

lemma sumCastB (n : ℕ) : (apery' n : ℝ) = ∑ k ∈ range (n+1), tb n k := by
  unfold apery'
  push_cast
  simp [tb,coeff,bin,sq,mul_right_comm]

lemma recurrenceA (n : ℕ) :
    ((n:ℝ)+2)^3 * (apery (n+2) : ℝ) =
      ((2*((n:ℝ)+1)+1)*(17*((n:ℝ)+1)*((n:ℝ)+2)+5))*(apery (n+1) : ℝ) +
        (-((n:ℝ)+1)^3)*(apery n : ℝ) := by
  rw [sumCastA,sumCastA,sumCastA,sumA]
  unfold ba
  ring1

lemma recurrenceB (n : ℕ) :
    ((n:ℝ)+2)^2 * (apery' (n+2) : ℝ) =
      (11*((n:ℝ)+1)^2+11*((n:ℝ)+1)+3)*(apery' (n+1) : ℝ) +
        ((n:ℝ)+1)^2*(apery' n : ℝ) := by
  rw [sumCastB,sumCastB,sumCastB,sumB]
  rfl

end AperyFlow
end

open Set Filter Topology
noncomputable section
namespace AperyFlow

def CA (u : Test) :=
  op p (fun x => 3*q x) (fun x => 7*x^2-112*x+1) (fun x => x-5) u

def CB (u : Test) := op (fun _ => 0) pb qb (fun x => x-3) u

lemma applyCA (u : Test) (x : ℝ) : CA u x = opA u x := rfl

lemma applyCB (u : Test) (x : ℝ) : CB u x = opB u x := by simp [CB,op,opB]

lemma monA (n : ℕ) (x : ℝ) :
    CA (mon (n+1)) x = ((n:ℝ)+2)^3 * x^(n+2)
      - ((2*((n:ℝ)+1)+1)*(17*((n:ℝ)+1)*((n:ℝ)+2)+5)) * x^(n+1)
      - (-((n:ℝ)+1)^3)*x^n := by
  rw [applyCA]
  unfold opA p q
  rw [mon_d, mon_f]
  linear_combination (x^2 - 34*x + 1)*mon_j n x + 3*(2*x^2-51*x+1)*mon_e n x

lemma monB (n : ℕ) (x : ℝ) :
    CB (mon (n+1)) x = ((n:ℝ)+2)^2 * x^(n+2)
      - (11*((n:ℝ)+1)^2+11*((n:ℝ)+1)+3) * x^(n+1)
      - ((n:ℝ)+1)^2*x^n := by
  rw [applyCB]
  unfold opB pb qb
  rw [mon_d, mon_f]
  linear_combination (x^2-11*x-1)*mon_e n x

end AperyFlow
end

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal CompactlySupported
noncomputable section
namespace AperyFlow

lemma regularA :
    Nondegenerate p (fun x => 3*q x) (fun x => 7*x^2 - 112*x + 1) := by
  intro a
  by_cases h : p a ≠ 0
  · exact Or.inl h
  push Not at h
  by_cases h0 : a = 0
  · subst a
    refine Or.inr (Or.inr ⟨by norm_num, fun x => x^2-34*x+1,
      fun x => 3*(2*x^2-51*x+1), by fun_prop, by fun_prop, ?_⟩)
    intro x
    unfold p q
    constructor <;> ring
  have h2 := (mul_eq_zero.mp (show a^2*(a^2-34*a+1) = 0 from h)).resolve_left (pow_ne_zero 2 h0)
  have qne : q a ≠ 0 := by
    have he : q a = a*(17*a-1) := by unfold q; linear_combination 2*a*h2
    rw [he]
    refine mul_ne_zero h0 fun hs => ?_
    have hv : a = 1/17 := by linarith
    rw [hv] at h2
    norm_num at h2
  refine Or.inr (Or.inl ⟨mul_ne_zero (by norm_num) qne, fun x => x^2*(x+a-34),
    by fun_prop, ?_⟩)
  intro x
  unfold p
  linear_combination x^2*h2

lemma regularB : Nondegenerate (fun _ => 0) pb qb := by
  intro a
  by_cases h : pb a ≠ 0
  · exact Or.inr (Or.inl ⟨h, fun _ => 0, continuous_const, fun _ => by simp⟩)
  push Not at h
  by_cases h0 : a = 0
  · subst a
    refine Or.inr (Or.inr ⟨by norm_num [qb], fun _ => 0,
      fun x => x^2-11*x-1, continuous_const, by fun_prop, ?_⟩)
    intro x
    simp [pb]
  have h2 := (mul_eq_zero.mp (show a*(a^2-11*a-1) = 0 from h)).resolve_left h0
  have qne : qb a ≠ 0 := by
    intro hs
    unfold qb at hs
    have hv : a = -2/11 := by linarith
    rw [hv] at h2
    norm_num at h2
  refine Or.inr (Or.inr ⟨qne, fun _ => 0, fun x => x*(x+a-11),
    continuous_const, by fun_prop, ?_⟩)
  intro x
  unfold pb
  constructor
  · simp
  · linear_combination x*h2

end AperyFlow
end

open MeasureTheory OMA.S_oeis_a228143
noncomputable section
namespace AperyFlow

theorem apery_measure :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
      (∀ᵐ x ∂μ, x ∈ Box) ∧ (∀ k : ℕ, Integrable (fun x : ℝ => x^k) μ) ∧
      ∀ k : ℕ, ∫ x : ℝ, x^k ∂μ = (apery k : ℝ) := by
  refine represent (P := p) (Q := fun x => 3*q x) (R := fun x => 7*x^2-112*x+1)
    (S := fun x => x-5) isCompact_Icc (by unfold p; fun_prop) (by unfold q; fun_prop)
    (by fun_prop) (by fun_prop) regularA noPosA (fun n => (apery n : ℝ))
    (fun n => ((n:ℝ)+2)^3) (fun n => (2*((n:ℝ)+1)+1)*(17*((n:ℝ)+1)*((n:ℝ)+2)+5))
    (fun n => -((n:ℝ)+1)^3) ?_ ?_ (fun n => by dsimp; positivity) recurrenceA monA
  · norm_num [apery]
  · intro x
    norm_num [op,Test.one,apery,Finset.sum_range_succ]

theorem companion_measure :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
      (∀ᵐ x ∂μ, x ∈ Box) ∧ (∀ k : ℕ, Integrable (fun x : ℝ => x^k) μ) ∧
      ∀ k : ℕ, ∫ x : ℝ, x^k ∂μ = (apery' k : ℝ) := by
  have avoid (u : Test) (hp : ∀ x ∈ Box, 0 < CB u x) : False :=
    noPosB u (fun x hx => (applyCB u x) ▸ hp x hx)
  refine represent (P := fun _ => 0) (Q := pb) (R := qb) (S := fun x => x-3)
    isCompact_Icc continuous_const (by unfold pb; fun_prop) (by unfold qb; fun_prop)
    (by fun_prop) regularB avoid (fun n => (apery' n : ℝ))
    (fun n => ((n:ℝ)+2)^2) (fun n => 11*((n:ℝ)+1)^2+11*((n:ℝ)+1)+3)
    (fun n => ((n:ℝ)+1)^2) ?_ ?_ (fun n => by dsimp; positivity) recurrenceB monB
  · norm_num [apery']
  · intro x
    norm_num [op,Test.one,apery',Finset.sum_range_succ]

end AperyFlow
end

theorem OMA.solution : OMA.R_oeis_a228143_R1.H1 := by
  intro f hf
  rcases hf with rfl|rfl
  · obtain ⟨μ, hμ, hna, _, hi, hm⟩ := AperyFlow.apery_measure
    exact ⟨μ, hμ, hna, hi, hm⟩
  · obtain ⟨μ, hμ, hna, _, hi, hm⟩ := AperyFlow.companion_measure
    exact ⟨μ, hμ, hna, hi, hm⟩
