import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Step mo-299508.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3: hypothesis H3 of reduction mo-299508.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R1
-- Credit: @Aranduil
-- H3 := ∀ k : ℕ, 6 ≤ k →   Tendsto (fun m : ℕ => ((nearUpperBound k m).ncard : ℝ) / scale k m) atTop (𝓝 0)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/417668
/-!
We extend our upper range proof to the adjacent, lower range
(m+h)h/w < p⁴ ≤ (m+h)h. Here the coefficients may be as large
as d*w, so both the phase error and the domain for finite differences
are enlarged. These losses are of logarithmic order.

For this short-prime-gap estimate we use the *integral*
midpoint coefficient, and take a tangent approximation to a fourth root.
The first-order error from the shift cancels. We can then count the
surviving coefficients by iterating finite differences.
-/
namespace UpperGaps
open Filter Real Finset
open scoped Topology

/-- All estimates can be taken along a putative counterexample filter. -/
structure Scale where
  l : Filter ℕ
  R : ℕ → ℝ
  top : Tendsto R l atTop
  proper : l.NeBot

/-- The order on the logarithmic scale, absorbing subpower factors. -/
structure Rate (s : Scale) (f : ℕ → ℝ) (a : ℝ) : Prop where
  pos : ∀ᶠ i in s.l, 0 < f i
  lim : Tendsto (fun i => log (f i) / log (s.R i)) s.l (𝓝 a)

variable {s : Scale} {f g h : ℕ → ℝ} {a b : ℝ}

lemma chooseEventually {α : Type} [Nonempty α] {p : ℕ → α → Prop}
    (h : ∀ᶠ i in s.l, ∃ x, p i x) : ∃ f : ℕ → α, ∀ᶠ i in s.l, p i (f i) := by
  classical
  let f (i : ℕ) := if hx : ∃ x, p i x then hx.choose else Classical.arbitrary α
  refine ⟨f, ?_⟩
  filter_upwards [h] with i hi
  simpa only [f, dif_pos hi] using hi.choose_spec

lemma Scale.big (s : Scale) : ∀ᶠ i in s.l, 1 < s.R i :=
  s.top.eventually (eventually_gt_atTop 1)

lemma Scale.self (s : Scale) : Rate s s.R 1 := by
  refine ⟨s.big.mono fun _ h => zero_lt_one.trans h, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [s.big] with i hi
  exact (div_self (log_pos hi).ne').symm

lemma Scale.const (s : Scale) {c : ℝ} (hc : 0 < c) : Rate s (fun _ => c) 0 :=
  ⟨Eventually.of_forall fun _ => hc, tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp s.top)⟩

namespace Rate

lemma eq (hf : Rate s f a) (e : a = b) : Rate s f b := e ▸ hf

lemma congr (hf : Rate s f a) (e : f =ᶠ[s.l] g) : Rate s g a := by
  constructor
  · filter_upwards [e,hf.pos] with i he hi
    rwa [← he]
  · apply hf.lim.congr'
    filter_upwards [e] with i he
    rw [he]

lemma mul (hf : Rate s f a) (hg : Rate s g b) :
    Rate s (fun i => f i * g i) (a+b) := by
  constructor
  · filter_upwards [hf.pos,hg.pos] with i hi hj using mul_pos hi hj
  · apply (hf.lim.add hg.lim).congr'
    filter_upwards [hf.pos,hg.pos] with i hi hj
    rw [log_mul hi.ne' hj.ne',add_div]

lemma div (hf : Rate s f a) (hg : Rate s g b) :
    Rate s (fun i => f i / g i) (a-b) := by
  constructor
  · filter_upwards [hf.pos,hg.pos] with i hi hj using div_pos hi hj
  · apply (hf.lim.sub hg.lim).congr'
    filter_upwards [hf.pos,hg.pos] with i hi hj
    rw [log_div hi.ne' hj.ne',sub_div]

lemma rpow (hf : Rate s f a) (p : ℝ) : Rate s (fun i => (f i)^p) (p*a) := by
  constructor
  · filter_upwards [hf.pos] with i hi using Real.rpow_pos_of_pos hi p
  · apply (hf.lim.const_mul p).congr'
    filter_upwards [hf.pos] with i hi
    rw [log_rpow hi,mul_div_assoc]

lemma pow (hf : Rate s f a) (p : ℕ) : Rate s (fun i => (f i)^p) (p*a) := by
  simpa only [Real.rpow_natCast] using hf.rpow (p : ℝ)

lemma times (hf : Rate s f a) {c : ℝ} (hc : 0 < c) : Rate s (fun i => c*f i) a :=
  ((s.const hc).mul hf).eq (zero_add a)

lemma lt (hf : Rate s f a) (hg : Rate s g b) (h : a < b) : ∀ᶠ i in s.l, f i < g i := by
  filter_upwards [hf.lim.eventually_lt hg.lim h, hf.pos,hg.pos,s.big] with i hi hj hk hl
  exact (log_lt_log_iff hj hk).mp ((div_lt_div_iff_of_pos_right (log_pos hl)).mp hi)

lemma big (hf : Rate s f a) (ha : 0 < a) {c : ℝ} (hc : 0 < c) : ∀ᶠ i in s.l, c < f i :=
  (s.const hc).lt hf ha

lemma squeeze (hf : Rate s f a) (hg : Rate s g a)
    (bounds : ∀ᶠ i in s.l, f i ≤ h i ∧ h i ≤ g i) : Rate s h a := by
  have pos : ∀ᶠ i in s.l, 0 < h i := by
    filter_upwards [bounds,hf.pos] with i hi hj using hj.trans_le hi.1
  refine ⟨pos, tendsto_of_tendsto_of_tendsto_of_le_of_le' hf.lim hg.lim ?_ ?_⟩
  · filter_upwards [bounds,hf.pos,s.big] with i hi hj hk
    exact div_le_div_of_nonneg_right (log_le_log hj hi.1) (log_pos hk).le
  · filter_upwards [bounds,pos,s.big] with i hi hj hk
    exact div_le_div_of_nonneg_right (log_le_log hj hi.2) (log_pos hk).le

lemma floor (hf : Rate s f a) (ha : 0 < a) : Rate s (fun i => (⌊f i⌋₊ : ℝ)) a := by
  refine (hf.times (by norm_num : (0:ℝ) < 1 / 2)).squeeze hf ?_
  filter_upwards [hf.big ha (by norm_num : (0:ℝ) < 2),hf.pos] with i hi hj
  exact ⟨by linarith [Nat.lt_floor_add_one (f i)],Nat.floor_le hj.le⟩

lemma logarithm (hf : Rate s f a) (ha : 0 < a) : Rate s (fun i => log (f i)) 0 := by
  have t : Tendsto f s.l atTop := by
    refine tendsto_atTop.2 fun c => ?_
    filter_upwards [hf.big ha (lt_max_of_lt_right (show (0:ℝ) < 1 by norm_num) : 0 < max c 1)]
      with i hi using (le_max_left c 1).trans hi.le
  have z := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_log_atTop.comp t)).mul hf.lim
  rw [zero_mul] at z
  have p := hf.big ha zero_lt_one
  refine ⟨p.mono fun _ h => log_pos h,z.congr' ?_⟩
  filter_upwards [p] with i hi
  change log (log (f i)) / log (f i) * (log (f i) / log (s.R i)) = _
  rw [← mul_div_assoc,div_mul_cancel₀ _ (log_pos hi).ne']

end Rate
end UpperGaps

namespace UpperGaps
open Filter Real Finset
open scoped Topology

/-- Some multiple of a prescribed step preserves many pairs. Remove every
left endpoint of such a pair, and the translates of what remains are disjoint. -/
lemma manyPairs {D U H : ℕ} (A : Finset ℕ) (sub : A ⊆ Icc 1 D) (u : 0 < U)
    (size : 4 * D < A.card * U) (small : U * H ≤ D) :
    ∃ j : ℕ, j ∈ Icc 1 U ∧
      A.card ≤ (2 * U) * (A.filter fun t => t + j * H ∈ A).card := by
  let P (j : ℕ) := A.filter fun t => t + j*H ∈ A
  let bad := (Icc 1 U).biUnion P
  let good := A \ bad
  have subA : bad ⊆ A := by
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hj).1
  have add := card_sdiff_add_card_eq_card subA
  have g : good.card * U ≤ 2 * D := by
    let B := good ×ˢ range U
    let F (z : ℕ × ℕ) := z.1 + z.2*H
    have right (x y : ℕ × ℕ) (hx : x ∈ B) (hy : y ∈ B) (eq : F x = F y) :
        x.2 ≤ y.2 := by
      by_contra! h
      have gx := mem_sdiff.mp (mem_product.mp hx).1
      have gy := mem_sdiff.mp (mem_product.mp hy).1
      have xlt := mem_range.mp (mem_product.mp hx).2
      apply gx.2
      apply mem_biUnion.mpr
      refine ⟨x.2 - y.2,mem_Icc.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨gx.1,?_⟩⟩
      have e : x.1 + (x.2-y.2)*H = y.1 := by
        dsimp only [F] at eq
        rw [Nat.sub_mul]
        have := Nat.mul_le_mul_right H h.le
        omega
      exact e.symm ▸ gy.1
    have bound : B.card ≤ (Icc 1 (2 * D)).card := by
      apply card_le_card_of_injOn F
      · intro z hz
        have h := mem_product.mp (mem_coe.mp hz)
        have hz1 := mem_Icc.mp (sub (mem_sdiff.mp h.1).1)
        have hz2 := (Nat.mul_le_mul_right H (mem_range.mp h.2).le).trans small
        apply mem_coe.mpr
        apply mem_Icc.mpr
        dsimp only [F]
        omega
      · intro x hx y hy e
        have he := le_antisymm (right x y hx hy e) (right y x hy hx e.symm)
        dsimp only [F] at e
        rw [he] at e
        exact Prod.ext (Nat.add_right_cancel e) he
    simpa [B,Nat.card_Icc] using bound
  obtain ⟨j,hj,hmax⟩ := (Icc 1 U).exists_max_image (fun j => (P j).card)
    ⟨U,mem_Icc.mpr ⟨u,le_rfl⟩⟩
  have hbad : bad.card ≤ U * (P j).card := by
    refine card_biUnion_le.trans ?_
    simpa only [smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] using
      sum_le_card_nsmul (Icc 1 U) (fun j => (P j).card) (P j).card hmax
  refine ⟨j,hj,?_⟩
  change A.card ≤ (2*U)*(P j).card
  change good.card + bad.card = A.card at add
  have h : A.card ≤ 2 * bad.card := by
    apply Nat.le_of_mul_le_mul_right _ u
    nlinarith [congrArg (· * U) add]
  exact h.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hbad)

variable {s : Scale}
lemma natRate {u : ℕ → ℕ} {a : ℝ} (h : Rate s (fun i => (u i : ℝ)) a) :
    ∀ᶠ i in s.l, 0 < u i := by
  filter_upwards [h.pos] with i hi
  exact_mod_cast hi

/-- A set of full logarithmic order contains pairs at any intermediate
power scale, with a common shift, still of full logarithmic order. -/
lemma denseShift {D : ℕ → ℕ} {A : ℕ → Finset ℕ}
    (d : Rate s (fun i => (D i : ℝ)) 1)
    (a : Rate s (fun i => ((A i).card : ℝ)) 1)
    (sub : ∀ᶠ i in s.l, A i ⊆ Icc 1 (D i))
    {β : ℝ} (hb : 0 < β) (hb' : β < 1) :
    ∃ (B : ℕ → Finset ℕ) (v : ℕ → ℕ),
      Rate s (fun i => ((B i).card : ℝ)) 1 ∧ Rate s (fun i => (v i : ℝ)) β ∧
        ∀ᶠ i in s.l, ∀ t ∈ B i, t ∈ A i ∧ t+v i ∈ A i := by
  let U (i : ℕ) := 4 * D i / (A i).card + 1
  let H (i : ℕ) := ⌊(s.R i)^β⌋₊
  have u : Rate s (fun i => (U i : ℝ)) 0 := by
    apply (s.const zero_lt_one).squeeze
      (((d.times (by norm_num : (0:ℝ) < 5)).div a).eq (by norm_num))
    filter_upwards [sub,a.pos] with i hi hp
    have hcard : (A i).card ≤ D i := by simpa [Nat.card_Icc] using card_le_card hi
    have hcast : ((A i).card : ℝ) ≤ D i := by exact_mod_cast hcard
    refine ⟨by simp [U], ?_⟩
    rw [le_div_iff₀ hp]
    have aux : U i * (A i).card ≤ 5 * D i := by
      unfold U
      rw [Nat.add_mul,one_mul]
      have := Nat.div_mul_le_self (4 * D i) (A i).card
      omega
    exact_mod_cast aux
  have step : Rate s (fun i => (H i : ℝ)) β :=
    ((s.self.rpow β).eq (mul_one β)).floor hb
  have hmax := (u.mul step).eq (zero_add β)
  have ex : ∀ᶠ i in s.l, ∃ j : ℕ, j ∈ Icc 1 (U i) ∧ (A i).card ≤
      (2 * U i) * ((A i).filter fun t => t + j * H i ∈ A i).card := by
    filter_upwards [sub,natRate u,natRate a,hmax.lt d hb'] with i hi hu ha hm
    exact manyPairs (A i) hi hu (Nat.lt_mul_div_succ (4 * D i) ha)
      (by exact_mod_cast hm.le)
  obtain ⟨j,hj⟩ := chooseEventually ex
  let v (i : ℕ) := j i * H i
  let B (i : ℕ) := (A i).filter fun t => t + v i ∈ A i
  refine ⟨B,v,?_,?_,Eventually.of_forall fun _ _ ht => mem_filter.mp ht⟩
  · apply ((a.div (u.times (by norm_num : (0:ℝ) < 2))).eq (by norm_num)).squeeze a
    filter_upwards [hj,u.pos] with i hi hu
    refine ⟨(div_le_iff₀' (by positivity)).mpr ?_,?_⟩
    · exact_mod_cast hi.2
    · exact_mod_cast card_filter_le (A i) (fun t => t + v i ∈ A i)
  · apply step.squeeze hmax
    filter_upwards [hj] with i hi
    have hl := Nat.mul_le_mul_right (H i) (mem_Icc.mp hi.1).1
    have hr := Nat.mul_le_mul_right (H i) (mem_Icc.mp hi.1).2
    rw [one_mul] at hl
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hr⟩

end UpperGaps

namespace UpperGaps
open Filter Real Finset
open scoped Topology

/-- A chain of differentiations on the positive half-line. -/
inductive Jet : ℕ → (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | start (f : ℝ → ℝ) : Jet 0 f f
  | next {n : ℕ} {f g h : ℝ → ℝ} (chain : Jet n f g)
      (step : ∀ x : ℝ, 0 < x → HasDerivAt g (h x) x) : Jet (n+1) f h

variable {n : ℕ} {f g : ℝ → ℝ}

noncomputable def delta (v : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (x+v) - f x

lemma Jet.delta {v : ℝ} (chain : Jet n f g) (hv : 0 < v) :
    Jet n (UpperGaps.delta v f) (UpperGaps.delta v g) := by
  induction chain with
  | start => exact .start _
  | @next n f g h _ hg ih =>
    apply Jet.next ih
    intro x hx
    have d := (hg (x+v) (add_pos hx hv)).comp x ((hasDerivAt_id' x).add_const v)
    change HasDerivAt (fun y => g (y+v) - g y) (h (x+v) - h x) x
    simpa only [Function.comp_def, Pi.sub_def, mul_one] using d.sub (hg x hx)

lemma powerJet (n : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ A : ℝ, Jet n (fun x => A * x ^ (3/4 : ℝ))
      (fun x => (A*c) * x ^ ((3/4:ℝ) - (n:ℝ))) := by
  induction n with
  | zero =>
    refine ⟨1,one_ne_zero,fun A => ?_⟩
    simp only [Nat.cast_zero,sub_zero,mul_one]
    exact .start _
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih
    have nz : (3/4:ℝ) - n ≠ 0 := by
      by_cases hn : n = 0
      · norm_num [hn]
      · have : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        linarith
    refine ⟨c * ((3/4:ℝ)-n),mul_ne_zero hc nz,fun A => Jet.next (h A) ?_⟩
    intro x hx
    have d := (Real.hasDerivAt_rpow_const (p := (3/4:ℝ)-n) (.inl hx.ne')).const_mul (A*c)
    rw [Nat.cast_succ,← sub_sub]
    simpa only [mul_assoc] using d

def Band (n : ℕ) (f : ℝ → ℝ) (l u b B : ℝ) : Prop :=
  ∃ g, Jet n f g ∧ ∀ x, l ≤ x → x ≤ u → b ≤ |g x| ∧ |g x| ≤ B

/-- One step of differencing, by the mean value theorem. -/
lemma Band.step {v l u b B : ℝ} (h : Band (n+1) f l u b B) (hl : 0 < l) (hv : 0 < v) :
    Band n (delta v f) l (u-v) (v*b) (v*B) := by
  obtain ⟨g,chain,bd⟩ := h
  cases chain with
  | @next n f h g ch dh =>
    refine ⟨delta v h,ch.delta hv,?_⟩
    intro x hx hy
    have pos := hl.trans_le hx
    obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope h g (show x < x+v by linarith)
      (fun y hy => (dh y (pos.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => dh y (pos.trans hy.1))
    have low := hz.1
    have high := hz.2
    have bds := bd z (hx.trans low.le) (by linarith)
    rw [add_sub_cancel_left] at eq
    have e : delta v h x = v * g z := by rw [mul_comm]; exact ((eq_div_iff hv.ne').mp eq).symm
    rw [e,abs_mul,abs_of_pos hv]
    exact ⟨mul_le_mul_of_nonneg_left bds.1 hv.le,mul_le_mul_of_nonneg_left bds.2 hv.le⟩

def Near (y η : ℝ) : Prop := ∃ z : ℤ, |y - z| ≤ η

lemma Near.sub {x y η : ℝ} (hx : Near x η) (hy : Near y η) : Near (x-y) (2*η) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a-b,?_⟩
  rw [Int.cast_sub,show x - y - ((a:ℝ)-b) = (x-a) - (y-b) by ring]
  exact (abs_sub _ _).trans (by linarith)

lemma Near.impossible {x η : ℝ} (h : Near x η) (hl : η < |x|) (hu : |x| < 1 / 2) :
    False := by
  obtain ⟨z,hz⟩ := h
  have sm : |(z : ℝ)| < 1 := by
    have := abs_sub (x:ℝ) (x-z)
    rw [sub_sub_cancel] at this
    linarith
  have : |z| < 1 := by exact_mod_cast sm
  have z0 : z = 0 := by
    rw [abs_lt] at this
    omega
  rw [z0,Int.cast_zero,sub_zero] at hz
  exact hl.not_ge hz

end UpperGaps

namespace UpperGaps
open Filter Real Finset
open scoped Topology

variable {s : Scale} {D : ℕ → ℕ} {β : ℝ}

/-- Iteratively difference a large set of near-integer values. The last
difference lies strictly between the approximation tolerance and 1/2. -/
lemma sparseAux (d : Rate s (fun i => (D i : ℝ)) 1) (hb : 0 < β) (hb' : β < 1)
    (n : ℕ) {A : ℕ → Finset ℕ} {f : ℕ → ℝ → ℝ} {l u b B η : ℕ → ℝ} {a : ℝ}
    (balance : a + n * β = -1 / 8)
    (card : Rate s (fun i => ((A i).card : ℝ)) 1)
    (small : Rate s b a) (large : Rate s B a) (err : Rate s η (-1 / 4))
    (valid : ∀ᶠ i in s.l, 0 < l i ∧ Band n (f i) (l i) (u i) (b i) (B i) ∧
      A i ⊆ Icc 1 (D i) ∧ ∀ t ∈ A i,
        l i ≤ t ∧ (t:ℝ) ≤ u i ∧ Near (f i t) (η i)) : False := by
  induction n generalizing A f u b B η a with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at balance
    have : s.l.NeBot := s.proper
    have h : ∀ᶠ _ in s.l, False := by
      filter_upwards [valid,natRate card,err.lt small (by linarith),
        large.lt (s.const (by norm_num : (0:ℝ) < 1/2)) (by linarith)] with i hi hp hs hl
      obtain ⟨_,⟨g,ch,bound⟩,_,vals⟩ := hi
      obtain ⟨t,ht⟩ := card_pos.mp hp
      obtain ⟨low,high,near⟩ := vals t ht
      cases ch
      have bb := bound t low high
      exact near.impossible (hs.trans_le bb.1) (bb.2.trans_lt hl)
    exact h.exists.elim fun _ e => e
  | succ n ih =>
    have sub := valid.mono fun _ h => h.2.2.1
    obtain ⟨C,v,cc,vv,pairs⟩ := denseShift d card sub hb hb'
    refine ih (f := fun i => delta (v i : ℝ) (f i))
      (u := fun i => u i - v i) ?_ cc (vv.mul small) (vv.mul large)
      (err.times (by norm_num : (0:ℝ) < 2)) ?_
    · push_cast at balance
      linarith
    filter_upwards [valid,vv.pos,pairs] with i hi hp h
    obtain ⟨hl,band,hs,values⟩ := hi
    refine ⟨hl,band.step hl hp,fun _ ht => hs (h _ ht).1,?_⟩
    intro t ht
    obtain ⟨h0,h1⟩ := h t ht
    obtain ⟨hlo,_,n0⟩ := values t h0
    obtain ⟨_,hhi,n1⟩ := values (t+v i) h1
    rw [Nat.cast_add] at hhi n1
    exact ⟨hlo,le_sub_iff_add_le.mpr hhi,n1.sub n0⟩

/-- A dense set of coefficients cannot make this fourth-root phase uniformly
within a negative power of an integer. The number of differences may depend
on the fixed growth exponent of the prefactor. -/
lemma sparse {k : ℕ} {A : ℕ → Finset ℕ} {c lo : ℕ → ℝ}
    (d : Rate s (fun i => (D i : ℝ)) 1)
    (low : Rate s lo 1)
    (card : Rate s (fun i => ((A i).card : ℝ)) 1)
    (factor : Rate s c (((k:ℝ)*2 + 3) / 4))
    (sub : ∀ᶠ i in s.l, A i ⊆ Icc 1 (D i))
    (near : ∀ᶠ i in s.l, ∀ t ∈ A i,
      lo i ≤ t ∧ Near (c i * (t:ℝ) ^ (3/4:ℝ)) (s.R i ^ (-1/4:ℝ))) : False := by
  let n := k+3
  let β := ((k:ℝ) / 2 + 11/8) / (n:ℝ)
  let a := ((k:ℝ)*2 + 3) / 4 + ((3/4:ℝ) - n)
  have hn : (n:ℝ) = k+3 := by simp [n]
  have hnpos : 0 < (n:ℝ) := by rw [hn]; positivity
  have hb : 0 < β := by unfold β; positivity
  have hb' : β < 1 := by
    apply (div_lt_iff₀ hnpos).mpr
    rw [hn]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have bal : a + n * β = -1/8 := by
    unfold β a
    rw [mul_div_cancel₀ _ hnpos.ne',hn]
    ring
  obtain ⟨q,hq,power⟩ := powerJet n
  let p := (3/4:ℝ) - n
  have hp : p ≤ 0 := by unfold p; rw [hn]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have prod := factor.mul (s.const (abs_pos.mpr hq))
  have small := (prod.mul (d.rpow p)).eq (show _ = a by unfold a p; ring)
  have large := (prod.mul (low.rpow p)).eq (show _ = a by unfold a p; ring)
  refine sparseAux d hb hb' n (f := fun i x => c i * x ^ (3/4:ℝ)) (l := lo)
    (u := fun i => (D i:ℝ)) bal card small large
    ((s.self.rpow (-1/4:ℝ)).eq (mul_one _)) ?_
  filter_upwards [sub,near,low.pos,factor.pos] with i hi hy hl hc
  refine ⟨hl,⟨_,power (c i),?_⟩,hi,?_⟩
  · intro x hx hu
    change c i * |q| * (D i : ℝ)^p ≤ |c i * q * x^p| ∧ |c i * q * x^p| ≤ _
    have x0 := hl.trans_le hx
    rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (Real.rpow_pos_of_pos x0 p)]
    exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos x0 hu hp) (by positivity),
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hl hx hp) (by positivity)⟩
  · intro t ht
    exact ⟨(hy t ht).1,by exact_mod_cast (mem_Icc.mp (hi ht)).2,(hy t ht).2⟩

end UpperGaps

namespace UpperGaps
open Finset

/-- Only the following information from the witness in the reduction is used.
Here d is the gap between primes, e the drop of the cofactor, x the shift
of the multiple, and t the integer midpoint coefficient. -/
structure Cert (m h w p d t a e x : ℕ) : Prop where
  hp : h < p
  hd : d^2 ≤ h
  gap : h < d^2 * w^4
  hi : p^4 ≤ (m+h)*h
  low : (m+h)*h < p^4*w
  start : m ≤ a*(p+d)^2
  quo : a = (m+h)/(p+d)^2
  he : 0 < e
  ht : 0 < t
  small : t ≤ d*w
  hx : x ≤ h
  one : (2*p-d)*e+t = 4*d*a
  two : t*p^2 = a*d^3+(2*p-d)*x

def Good (m h w p d t : ℕ) := ∃ a e x, Cert m h w p d t a e x

variable {m h w p d t a e x P A E X : ℕ}

namespace Cert

lemma lt (u : Cert m h w p d t a e x) : d < p :=
  lt_of_le_of_lt (by nlinarith [u.hd]) u.hp

lemma dpos (u : Cert m h w p d t a e x) : 0 < d :=
  Nat.pos_of_mul_pos_right (u.ht.trans_le u.small)

lemma identity (u : Cert m h w p d t a e x) : d^2*e + 4*x = t*(2*p+d) := by
  let z := 2*p-d
  have hz : z+d = 2*p := Nat.sub_add_cancel (by have := u.lt; omega)
  have hh : z * (2*p+d) + d^2 = 4*p^2 := by
    nlinarith only [congrArg (fun r => r*(2*p+d)) hz,congrArg (fun r => r*d) hz]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < z by have := u.lt; unfold z; omega)
  have h₁ : z*e+t = 4*d*a := u.one
  have h₂ : t*p^2 = a*d^3+z*x := u.two
  nlinarith only [congrArg (fun r => r*d^2) h₁,congrArg (fun r => r*t) hh,h₂]

lemma mono (u : Cert m h w p d t a e x) (v : Cert m h w P d t A E X)
    (hp : p ≤ P) : A ≤ a := by
  rw [u.quo,v.quo]
  have := u.lt
  exact Nat.div_le_div_left (Nat.pow_le_pow_left (by omega) 2) (by have hp : 0 < p := (Nat.zero_le h).trans_lt u.hp; positivity)

lemma unique (u : Cert m h w p d t a e x) (v : Cert m h w P d t A e X) : p ≤ P := by
  by_contra! h
  have c := v.mono u h.le
  have step := Nat.mul_lt_mul_of_pos_right (show 2*P-d < 2*p-d by have := v.lt; omega) u.he
  have cmp := Nat.mul_le_mul_left (4*d) c
  have := u.one
  have := v.one
  omega

/-- On a fixed fiber of (d,t), even a widely varying prime p can change
the product t*p by at most twice the interval length. -/
lemma move (u : Cert m h w p d t a e x) (v : Cert m h w P d t A E X) :
    t*P ≤ t*p + 2*h := by
  by_cases hp : p ≤ P
  · have le := Nat.mul_le_mul_right (d^3) (u.mono v hp)
    have le' := Nat.mul_le_mul (Nat.sub_le (2*P) d) v.hx
    have e₁ : t * P^2 ≤ t * p^2 + 2*P*h := by
      rw [u.two,v.two]
      omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < P by have := v.hp; omega)
    nlinarith only [e₁,Nat.mul_le_mul_left (t*p) hp]
  · exact (Nat.mul_le_mul_left t (le_of_not_ge hp)).trans (Nat.le_add_right _ _)

/-- The midpoint identity turns this into a polylogarithmic bound for the
number of possible integer e, each of which determines p uniquely. -/
lemma close (u : Cert m h w p d t a e x) (v : Cert m h w P d t A E X) :
    E ≤ e + 8*w^4 := by
  have hd := u.dpos
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d^2 by positivity)
  nlinarith only [u.identity, v.identity, u.move v, u.hx, Nat.zero_le X, u.gap]

end Cert

lemma fiber_card (S : Finset ℕ) (u : ∀ p ∈ S, Good m h w p d t) :
    S.card ≤ 8*w^4 + 1 := by
  by_cases ne : S.Nonempty
  · unfold Good at u
    choose! a e x good using u
    obtain ⟨p,hp,mi⟩ := S.exists_min_image e ne
    have c : S.card ≤ (Icc (e p) (e p + 8*w^4)).card := by
      apply card_le_card_of_injOn e
      · intro P hP
        exact mem_Icc.mpr ⟨mi P hP,(good p hp).close (good P hP)⟩
      · intro i hi j hj eq
        have gi := good i hi
        have gj := good j hj
        rw [eq] at gi
        exact le_antisymm (gi.unique gj) (gj.unique gi)
    rw [Nat.card_Icc] at c
    omega
  · simp [not_nonempty_iff_eq_empty.mp ne]

/-- Passing to the most frequent gap loses at most sqrt(h) in the count.
Keeping just one witness per remaining t costs only a subpower factor. -/
lemma many_coefficients {D : ℕ} (hD : D = Nat.sqrt h) (S : Finset ℕ)
    (ne : S.Nonempty) (wit : ∀ p ∈ S, ∃ d t, Good m h w p d t) :
    ∃ (d : ℕ) (T : Finset ℕ), T ⊆ Icc 1 (D*w) ∧ S.card ≤ D * ((8*w^4+1) * T.card) ∧
      ∀ t ∈ T, ∃ p, Good m h w p d t := by
  choose! d t c using wit
  have bd (p) (hp : p ∈ S) : t p ∈ Icc 1 (D*w) ∧ d p ∈ Icc 1 D := by
    obtain ⟨_,_,_,w⟩ := c p hp
    have hd : d p ≤ D := by
      rw [hD,Nat.le_sqrt]
      simpa only [sq] using w.hd
    exact ⟨mem_Icc.mpr ⟨w.ht,w.small.trans (Nat.mul_le_mul_right _ hd)⟩,mem_Icc.mpr ⟨w.dpos,hd⟩⟩
  let F (z : ℕ) := S.filter fun p => d p = z
  obtain ⟨p₀,hp₀⟩ := ne
  obtain ⟨z,_,hz⟩ := (Icc 1 D).exists_max_image (fun z => (F z).card)
    ⟨_,(bd p₀ hp₀).2⟩
  have first : S.card ≤ (F z).card * D := by
    have j := card_le_mul_card_image_of_maps_to (f := d) (s := S) (t := Icc 1 D)
      (fun p hp => (bd p hp).2) (F z).card hz
    simpa [Nat.card_Icc] using j
  let T := (F z).image t
  have second : (F z).card ≤ (8*w^4+1) * T.card := by
    apply card_le_mul_card_image_of_maps_to (f := t) (fun p hp => mem_image_of_mem t hp)
    intro v _
    apply fiber_card (m := m) (h := h) (d := z) (t := v)
    intro p hp
    obtain ⟨hp',rfl⟩ := mem_filter.mp hp
    obtain ⟨hS,rfl⟩ := mem_filter.mp hp'
    exact c p hS
  refine ⟨z,T,?_,first.trans (by rw [mul_comm];exact Nat.mul_le_mul_left _ second),?_⟩
  · intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact (bd p (mem_filter.mp hp).1).1
  · intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    obtain ⟨hS,rfl⟩ := mem_filter.mp hp
    exact ⟨p,c p hS⟩

end UpperGaps

namespace UpperGaps
open Real

/-- At the midpoint, the shift contributes an integer to first order.
Expanding the fourth power makes the cancellation exact without a Taylor
remainder theorem. -/
lemma cancellation {t p d x m a : ℝ} (eq : t*p^2 = a*d^3+(2*p-d)*x) :
    (t*(2*p+d)-x)^4 - 16*m*d^3*t^3 =
      t^2 * (t*d)^2 * (8*p^2+8*p*d+d^2)
      - t^2 * t * x * d^2 * (24*p+20*d)
      + 16 * t^2 * (a*(p+d)^2-m) * (t*d) * d^2
      + 6 * t^2 * (2*p+d)^2 * x^2
      - 4 * (2*p+d) * x * x^2 * t + x^4 := by
  linear_combination 16*t^3*(p+d)^2 * eq

lemma cancellationBound {t p d x m a h w : ℝ}
    (ht : 1 ≤ t) (hd0 : 0 < d) (hw : 1 ≤ w) (hd : t ≤ d*w) (hdp : d ≤ p) (h2 : d^2 ≤ h)
    (hx : 0 ≤ x) (hxh : x ≤ h) (hh : h ≤ p)
    (hm : m ≤ a*(p+d)^2) (ha : a*(p+d)^2 ≤ m+h)
    (eq : t*p^2 = a*d^3+(2*p-d)*x) :
    |(t*(2*p+d)-x)^4 - 16*m*d^3*t^3| ≤ 144*t^2*p^2*(h*w)^2 := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hp0 := hd0.trans_le hdp
  have hh0 := hx.trans hxh
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hw1 : h ≤ h*w := by nlinarith
  have hw2 := hxh.trans hw1
  have hw3 := h2.trans hw1
  have td : t*d ≤ h*w := by
    calc
      _ ≤ d*w*d := by gcongr
      _ = d^2*w := by ring
      _ ≤ _ := by gcongr
  have xp := hxh.trans hh
  have tp := hd.trans (mul_le_mul_of_nonneg_right hdp hw0.le)
  have dpp : d^2 ≤ p^2 := by gcongr
  have v₁ : t^2 * (t*d)^2 * (8*p^2+8*p*d+d^2) ≤ 17*t^2*p^2*(h*w)^2 := by
    calc
      _ ≤ t^2 * (h*w)^2 * (8*p^2+8*p*p+p^2) := by gcongr
      _ = _ := by ring
  have v₂ : t^2 * t * x * d^2 * (24*p+20*d) ≤ 44*t^2*p^2*(h*w)^2 := by
    calc
      _ ≤ t^2 * (p*w) * h * (h*w) * (24*p+20*p) := by gcongr
      _ = _ := by ring
  have v₃ : 16 * t^2 * (a*(p+d)^2-m) * (t*d) * d^2 ≤ 16*t^2*p^2*(h*w)^2 := by
    have hu := sub_nonneg.mpr hm
    have hv : a*(p+d)^2-m ≤ h*w := by linarith
    calc
      _ ≤ 16 * t^2 * (h*w) * (h*w) * p^2 := by gcongr
      _ = _ := by ring
  have v₄ : 6 * t^2 * (2*p+d)^2 * x^2 ≤ 54*t^2*p^2*(h*w)^2 := by
    calc
      _ ≤ 6 * t^2 * (2*p+p)^2 * (h*w)^2 := by gcongr
      _ = _ := by ring
  have v₅ : 4 * (2*p+d) * x * x^2 * t ≤ 12*t^2*p^2*(h*w)^2 := by
    have ht2 : t ≤ t^2 := by nlinarith
    calc
      _ ≤ 4 * (2*p+p) * p * (h*w)^2 * t^2 := by gcongr
      _ = _ := by ring
  have v₆ : x^4 ≤ t^2*p^2*(h*w)^2 := by
    calc
      _ = 1^2 * x^2 * x^2 := by ring
      _ ≤ _ := by gcongr
  rw [cancellation eq,abs_le]
  have hu := sub_nonneg.mpr hm
  constructor
  · have s₁ : 0 ≤ t^2 * (t*d)^2 * (8*p^2+8*p*d+d^2) := by positivity
    have s₃ : 0 ≤ 16 * t^2 * (a*(p+d)^2-m) * (t*d) * d^2 := by positivity
    have s₄ : 0 ≤ 6 * t^2 * (2*p+d)^2 * x^2 := by positivity
    linarith only [v₂,v₅,s₁,s₃,s₄,show 0 ≤ x^4 by positivity,show 0 ≤ t^2*p^2*(h*w)^2 by positivity]
  · have s₂ : 0 ≤ t^2 * t * x * d^2 * (24*p+20*d) := by positivity
    have s₅ : 0 ≤ 4 * (2*p+d) * x * x^2 * t := by positivity
    linarith only [v₁,v₃,v₄,v₆,s₂,s₅,show 0 ≤ t^2*p^2*(h*w)^2 by positivity]

lemma approximation {t p d x m a h w : ℝ}
    (ht : 1 ≤ t) (hd0 : 0 < d) (hw : 1 ≤ w) (hd : t ≤ d*w) (hdp : d ≤ p) (h2 : d^2 ≤ h)
    (hx : 0 ≤ x) (hxh : x ≤ h) (hh : h ≤ p)
    (hm : m ≤ a*(p+d)^2) (ha : a*(p+d)^2 ≤ m+h) (hm0 : 0 ≤ m)
    (eq : t*p^2 = a*d^3+(2*p-d)*x) :
    |2*m^(1/4:ℝ)*d^(3/4:ℝ)*t^(3/4:ℝ) - (t*(2*p+d)-x)| ≤ 144*(h*w)^2/(t*p) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hp0 := hd0.trans_le hdp
  let z := t*(2*p+d)-x
  let y := 2*m^(1/4:ℝ)*d^(3/4:ℝ)*t^(3/4:ℝ)
  have he : y^4 = 16*m*d^3*t^3 := by
    unfold y
    rw [mul_pow,mul_pow,mul_pow,← Real.rpow_mul_natCast hm0,← Real.rpow_mul_natCast hd0.le,
      ← Real.rpow_mul_natCast ht0.le]
    norm_num
  have zy : |z^4 - y^4| ≤ 144*t^2*p^2*(h*w)^2 := by
    rw [he]
    exact cancellationBound ht hd0 hw hd hdp h2 hx hxh hh hm ha eq
  have tz : t*p ≤ z := by unfold z; nlinarith
  have z0 := (mul_pos ht0 hp0).trans_le tz
  have y0 : 0 ≤ y := by unfold y; positivity
  have prod : (t*p)^3 ≤ z^3 + z^2*y + z*y^2 + y^3 := by
    exact (pow_le_pow_left₀ (by positivity) tz 3).trans
      (by linarith only [show 0 ≤ z^2*y by positivity,show 0 ≤ z*y^2 by positivity,
        show 0 ≤ y^3 by positivity])
  change |y-z| ≤ _
  rw [abs_sub_comm]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (t*p)^3 by positivity)
  calc
    _ ≤ |z-y| * (z^3 + z^2*y + z*y^2 + y^3) := by gcongr
    _ = |z^4-y^4| := by
      rw [← abs_of_nonneg (show 0 ≤ z^3 + z^2*y + z*y^2 + y^3 by positivity),← abs_mul]
      congr 1
      ring
    _ ≤ 144*t^2*p^2*(h*w)^2 := zy
    _ = _ := by field_simp

lemma Cert.near {m h w p d t a e x : ℕ} (u : Cert m h w p d t a e x) (hw : 0 < w) :
    Near (2*(m:ℝ)^(1/4:ℝ)*(d:ℝ)^(3/4:ℝ)*(t:ℝ)^(3/4:ℝ))
      (144*((h:ℝ)*w)^2/((t:ℝ)*p)) := by
  refine ⟨(t:ℤ)*(2*p+d)-x,?_⟩
  push_cast
  have ha : a*(p+d)^2 ≤ m+h := by
    rw [u.quo]
    exact Nat.div_mul_le_self _ _
  have mid := u.two
  have hl : d ≤ 2*p := by have := u.lt; omega
  have mr := congrArg (fun z : ℕ => (z:ℝ)) mid
  push_cast [Nat.cast_sub hl] at mr
  exact approximation (by exact_mod_cast u.ht) (by exact_mod_cast u.dpos)
    (by exact_mod_cast hw) (by exact_mod_cast u.small)
    (by exact_mod_cast u.lt.le) (by exact_mod_cast u.hd) (by positivity)
    (by exact_mod_cast u.hx) (by exact_mod_cast u.hp.le) (by exact_mod_cast u.start)
    (by exact_mod_cast ha) (by positivity) mr

end UpperGaps

namespace UpperGaps
open Filter Real Finset
open scoped Topology

lemma Cert.lower_t {m h w p d t a e x : ℕ} (u : Cert m h w p d t a e x)
    (hm : 0 < m) (hh : h ≤ m) : d^3 ≤ t * (8*h) := by
  apply Nat.le_of_mul_le_mul_left _ hm
  have sm : p+d ≤ 2*p := by have := u.lt; omega
  have sm' : a*d^3 ≤ t*p^2 := by rw [u.two]; omega
  calc
    m*d^3 ≤ a*(p+d)^2*d^3 := by gcongr; exact u.start
    _ ≤ a*(2*p)^2*d^3 := by gcongr
    _ = 4*p^2 * (a*d^3) := by ring
    _ ≤ 4*p^2 * (t*p^2) := by gcongr
    _ = 4*t*p^4 := by ring
    _ ≤ 4*t*((m+h)*h) := Nat.mul_le_mul_left _ u.hi
    _ ≤ 4*t*((m+m)*h) := by gcongr
    _ = m * (t * (8*h)) := by ring

noncomputable def lower (d h : ℕ) := (d:ℝ)^3 / (8*(h:ℝ))
noncomputable def root (m h w : ℕ) := ((m:ℝ)*h/w) ^ (1/4:ℝ)
noncomputable def factor (m d : ℕ) := 2*(m:ℝ)^(1/4:ℝ)*(d:ℝ)^(3/4:ℝ)

lemma near_uniform {m h w p d t : ℕ} (u : Good m h w p d t)
    (hm : 0 < m) (hh : h ≤ m) (hh' : 0 < h) (hw : 0 < w) {η : ℝ}
    (b : 144*((h:ℝ)*w)^2 / (lower d h * root m h w) ≤ η) :
    lower d h ≤ t ∧ Near (factor m d * (t:ℝ)^(3/4:ℝ)) η := by
  obtain ⟨a,e,x,c⟩ := u
  have hd : 0 < d := c.dpos
  have lt : lower d h ≤ t := by
    unfold lower
    apply (div_le_iff₀ (by positivity)).mpr
    exact_mod_cast c.lower_t hm hh
  have lp : root m h w ≤ p := by
    unfold root
    rw [one_div,Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    apply (div_le_iff₀ (by positivity)).mpr
    have h₀ : m * h ≤ p^4*w := (Nat.mul_le_mul_right h (Nat.le_add_right m h)).trans c.low.le
    norm_num
    exact_mod_cast h₀
  obtain ⟨z,hz⟩ := c.near hw
  refine ⟨lt,z,hz.trans (le_trans ?_ b)⟩
  have a0 : 0 < lower d h := by unfold lower; positivity
  have b0 : 0 < root m h w := by unfold root; positivity
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos a0 b0)
    (mul_le_mul lt lp b0.le (by positivity))

variable {s : Scale} {k : ℕ} {m h w D : ℕ → ℕ}

/-- The coefficient set obtained by fixing a frequent gap cannot have
full logarithmic order. -/
lemma sparse_coefficients (hk : 6 ≤ k)
    (mr : Rate s (fun i => (m i : ℝ)) (2*k))
    (hr : Rate s (fun i => (h i : ℝ)) 2)
    (wr : Rate s (fun i => (w i : ℝ)) 0)
    (dr : Rate s (fun i => (D i : ℝ)) 1)
    (hs : ∀ᶠ i in s.l, D i = Nat.sqrt (h i))
    {d : ℕ → ℕ} {T : ℕ → Finset ℕ}
    (tr : Rate s (fun i => ((T i).card : ℝ)) 1)
    (sub : ∀ᶠ i in s.l, T i ⊆ Icc 1 (D i * w i))
    (wit : ∀ᶠ i in s.l, ∀ t ∈ T i, ∃ p, Good (m i) (h i) (w i) p (d i) t) :
    False := by
  have gap : Rate s (fun i => (d i : ℝ)) 1 := by
    apply ((tr.div wr).eq (by norm_num)).squeeze dr
    filter_upwards [wit,natRate tr,hs,wr.pos] with i hi hne he wh
    have bound : T i ⊆ Icc 1 (d i * w i) := by
      intro t ht
      obtain ⟨_,_,_,_,c⟩ := hi t ht
      exact mem_Icc.mpr ⟨c.ht,c.small⟩
    obtain ⟨t,ht⟩ := card_pos.mp hne
    obtain ⟨_,_,_,_,c⟩ := hi t ht
    have c₁ : (T i).card ≤ d i * w i := by simpa [Nat.card_Icc] using card_le_card bound
    have c₂ : d i ≤ D i := by rw [he,Nat.le_sqrt,← sq]; exact c.hd
    exact ⟨(div_le_iff₀ wh).mpr (by exact_mod_cast c₁),by exact_mod_cast c₂⟩
  have coeff : Rate s (fun i => factor (m i) (d i)) (((k:ℝ)*2 + 3) / 4) :=
    (((mr.rpow (1/4)).times (by norm_num : (0:ℝ) < 2)).mul
      (gap.rpow (3/4))).eq (by ring)
  have low : Rate s (fun i => lower (d i) (h i)) 1 :=
    ((gap.pow 3).div (hr.times (by norm_num : (0:ℝ) < 8))).eq
      (by norm_num)
  have rootrate : Rate s (fun i => root (m i) (h i) (w i)) (((k:ℝ)+1)/2) :=
    (((mr.mul hr).div wr).rpow (1/4)).eq (by ring)
  have bound := (((hr.mul wr).pow 2).times (by norm_num : (0:ℝ) < 144)).div (low.mul rootrate)
  have k6 : (6:ℝ) ≤ k := by exact_mod_cast hk
  have err := bound.lt (s.self.rpow (-1/4)) (by push_cast; linarith)
  have cap : Rate s (fun i => ((D i * w i : ℕ):ℝ)) 1 := by
    simpa only [Nat.cast_mul,add_zero] using dr.mul wr
  refine sparse cap low tr coeff sub ?_
  filter_upwards [wit,natRate mr,natRate hr,natRate wr,hr.lt mr (by linarith),err]
    with i hi hm hh hw le he
  intro t ht
  obtain ⟨p,hp⟩ := hi t ht
  exact near_uniform hp hm (by exact_mod_cast le.le) hh hw he.le

lemma no_dense_family (hk : 6 ≤ k)
    (mr : Rate s (fun i => (m i : ℝ)) (2*k))
    (hr : Rate s (fun i => (h i : ℝ)) 2)
    (wr : Rate s (fun i => (w i : ℝ)) 0)
    (dr : Rate s (fun i => (D i : ℝ)) 1)
    (hs : ∀ᶠ i in s.l, D i = Nat.sqrt (h i))
    {S : ℕ → Finset ℕ} {f : ℕ → ℝ} (fr : Rate s f 2)
    (size : ∀ᶠ i in s.l, f i ≤ (S i).card)
    (wit : ∀ᶠ i in s.l, ∀ p ∈ S i, ∃ d t, Good (m i) (h i) (w i) p d t) :
    False := by
  have ex : ∀ᶠ i in s.l, ∃ z : ℕ × Finset ℕ,
      z.2 ⊆ Icc 1 (D i * w i) ∧ (S i).card ≤ D i * ((8*w i ^ 4 + 1) * z.2.card) ∧
      ∀ t ∈ z.2, ∃ p, Good (m i) (h i) (w i) p z.1 t := by
    filter_upwards [wit,size,fr.pos,hs] with i hi hsize hp he
    have hp' : 0 < ((S i).card : ℝ) := hp.trans_le hsize
    obtain ⟨d,T,hT⟩ := many_coefficients he (S i)
      (card_pos.mp (by exact_mod_cast hp')) hi
    exact ⟨(d,T),hT⟩
  obtain ⟨z,hz⟩ := chooseEventually ex
  have sub := hz.mono fun _ h => h.1
  have good := hz.mono fun _ h => h.2.2
  refine sparse_coefficients hk mr hr wr dr hs ?_ sub good
  have den := dr.mul ((wr.pow 4).times (by norm_num : (0:ℝ) < 9))
  apply ((fr.div den).eq (by norm_num)).squeeze ((dr.mul wr).eq (by norm_num))
  filter_upwards [hz,size,den.pos,natRate wr] with i hi hi' hden hw
  have w4 : 0 < w i ^ 4 := by positivity
  have hi₀ : (S i).card ≤ D i * (9 * w i^4 * (z i).2.card) :=
    hi.2.1.trans (by gcongr; omega)
  have hi₁ : (z i).2.card ≤ D i * w i := by simpa [Nat.card_Icc] using card_le_card hi.1
  refine ⟨(div_le_iff₀' hden).mpr (hi'.trans ?_),by exact_mod_cast hi₁⟩
  rw [mul_assoc]
  exact_mod_cast hi₀

end UpperGaps

namespace UpperGaps
open Filter Real Finset
open scoped Topology

lemma sqrt_nat (x : ℕ) : ⌊(x:ℝ)^(1/2:ℝ)⌋₊ = Nat.sqrt x := by
  rw [← Real.sqrt_eq_rpow]
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor
  · rw [Real.le_sqrt (by positivity) (by positivity),sq]
    exact_mod_cast Nat.sqrt_le x
  · rw [Real.sqrt_lt (by positivity) (by positivity),sq]
    exact_mod_cast Nat.lt_succ_sqrt x

lemma limit {k : ℕ} (hk : 6 ≤ k) (U : ℕ → Set ℕ)
    (witness : ∀ m : ℕ, ∀ p ∈ U m, ∃ d t,
      Good m ⌊(m:ℝ)^(1/(k:ℝ))⌋₊ (max 1 ⌊log (m:ℝ)⌋₊) p d t) :
    Tendsto (fun m => ((U m).ncard:ℝ) / (m:ℝ)^(1/(k:ℝ))) atTop (𝓝 0) := by
  classical
  let scale (m : ℕ) := (m:ℝ)^(1/(k:ℝ))
  let h (m : ℕ) := ⌊scale m⌋₊
  let w (m : ℕ) := max 1 ⌊log (m:ℝ)⌋₊
  have fin (m : ℕ) : (U m).Finite := by
    refine (Set.finite_Iic ((m+h m)*h m)).subset ?_
    intro p hp
    obtain ⟨d,t,a,e,x,c⟩ := witness m p hp
    exact (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) p).trans c.hi
  let S (i : ℕ) := (fin i).toFinset
  have wit (i : ℕ) : ∀ p ∈ S i, ∃ d t, Good i (h i) (w i) p d t := by
    intro p hp
    exact witness i p ((fin i).mem_toFinset.mp hp)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  by_contra hn
  let bad (m : ℕ) := ¬ dist (((U m).ncard:ℝ) / scale m) 0 < ε
  have freq : ∃ᶠ i in atTop, bad i := by
    exact not_eventually.mp hn
  let L := (atTop : Filter ℕ) ⊓ principal {i | bad i}
  have top : Tendsto (fun i : ℕ => (i:ℝ)) L atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_left
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let s : Scale := ⟨L,fun i => (i:ℝ)^((2*(k:ℝ))⁻¹),
    (tendsto_rpow_atTop (by positivity)).comp top,frequently_iff_neBot.mp freq⟩
  have mr : Rate s (fun i => (i:ℝ)) (2*k) := by
    refine ((s.self.rpow (2*k)).eq (mul_one _)).congr (Eventually.of_forall fun i => ?_)
    exact Real.rpow_inv_rpow (by positivity) (by positivity)
  have sr : Rate s scale 2 := (mr.rpow (1/(k:ℝ))).eq (by field_simp)
  have hr : Rate s (fun i => (h i:ℝ)) 2 := sr.floor (by norm_num)
  have dr : Rate s (fun i => (Nat.sqrt (h i):ℝ)) 1 := by
    simpa only [sqrt_nat] using
      (((hr.rpow (1/2)).eq (by norm_num : (1/2:ℝ)*2 = 1)).floor zero_lt_one)
  have wr : Rate s (fun i => (w i:ℝ)) 0 := by
    apply (s.const zero_lt_one).squeeze (mr.logarithm (by positivity))
    have ev := (tendsto_log_atTop.comp top).eventually (eventually_ge_atTop (1:ℝ))
    filter_upwards [ev] with i hi
    change 1 ≤ log (i:ℝ) at hi
    refine ⟨by exact_mod_cast le_max_left 1 ⌊log (i:ℝ)⌋₊,?_⟩
    unfold w
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le hi (Nat.floor_le (zero_le_one.trans hi))
  refine no_dense_family hk mr hr wr dr (Eventually.of_forall fun _ => rfl)
    (S := S) (sr.times he) ?_ (Eventually.of_forall wit)
  have boom : ∀ᶠ i in s.l, bad i :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hi => hi)
  filter_upwards [boom,sr.pos] with i hi hs
  unfold bad at hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),not_lt] at hi
  change ε * scale i ≤ ((fin i).toFinset.card:ℝ)
  rw [← Set.ncard_eq_toFinset_card (U i) (fin i)]
  exact (le_div_iff₀ hs).mp hi

end UpperGaps

-- The prime and shift restrictions from @bigdegenenergy's reduction only
-- decrease the number of starting points. Extract the midpoint data.
theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro k hk
  apply UpperGaps.limit hk
  rintro m p ⟨_,low,hi,q,j,t,wit,_,_,cap,_⟩
  let h := ⌊(m:ℝ)^(1/(k:ℝ))⌋₊
  let w := max 1 ⌊Real.log (m:ℝ)⌋₊
  let a := fun u : ℕ => (m+h)/u^2
  obtain ⟨strong,_,_,hd,_,ht,one,two,hx⟩ := wit
  obtain ⟨⟨cp,cq,⟨⟨pq,_⟩,drop,_,_⟩,_⟩,_,gap⟩ := strong.1.2
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le p) pq
  have gap' : Nat.sqrt (h/w^2/w^2) < q-p := gap
  rw [Nat.sqrt_lt,Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul (by positivity)] at gap'
  have mult : (m-1) / q^2 < a q := cq.1.2.2.2.1
  rw [Nat.div_lt_iff_lt_mul (by positivity)] at mult
  have small : t ≤ (q-p) * w := by
    by_contra! hgt
    have low' : (q-p)^3 * w ≤ (t-1)*h := by
      calc
        _ = (q-p)*w * (q-p)^2 := by ring
        _ ≤ _ := Nat.mul_le_mul (by omega) hd
    exact (not_le_of_gt cap) low'
  refine ⟨q-p,t,a q,a p-a q,w*j,cp.1.2.1,hd,?_,hi,low,?_,?_,
    Nat.sub_pos_of_lt drop,ht,small,hx,one,two⟩
  · change h < (q-p)^2*w^4
    convert gap' using 1
    ring
  · rw [Nat.add_sub_of_le pq.le]
    omega
  · rw [Nat.add_sub_of_le pq.le]
