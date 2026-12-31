import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1
import Mathlib
open Filter Finset Real EuclideanGeometry NumberField IsDedekindDomain
open scoped Classical Topology Pointwise ComplexConjugate nonZeroDivisors
/- 依据 Liam Price 的 Planar89 源码改编，Apache-2.0。 -/
namespace Planar89Layout2

/-- 覆盖于 A+(U-U) 的点具有统一选择的整数坐标，坐标幅度至多为两倍边长。 -/
theorem chart_coordinates
    {r : ℕ} (P U A : Finset ℂ) (β : Fin r → ℂ) (M : Fin r → ℕ)
    (hi : (Fintype.piFinset fun i => Icc (-(M i : ℤ)) (M i : ℤ)).image
      (fun z => ∑ i, (z i : ℂ) * β i) = U)
    (hc : P ⊆ A + (U-U)) :
    ∃ (a : ℂ → ℂ) (c : ℂ → Fin r → ℤ),
      (∀ p ∈ P, a p ∈ A) ∧
      (∀ p ∈ P, ∀ i, |(c p i : ℝ)| ≤ 2 * M i) ∧
      (∀ p ∈ P, p = a p + ∑ i, (c p i : ℂ) * β i) := by
  classical
  have h (p : ℂ) (hp : p ∈ P) : ∃ (a : ℂ) (c : Fin r → ℤ),
      a ∈ A ∧ (∀ i, |(c i : ℝ)| ≤ 2 * M i) ∧
      p = a + ∑ i, (c i : ℂ) * β i := by
    obtain ⟨a,ha,y,hy,rfl⟩ := mem_add.mp (hc hp)
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_sub.mp hy
    rw [← hi] at hv hw
    obtain ⟨v,hv0,rfl⟩ := mem_image.mp hv
    obtain ⟨w,hw0,rfl⟩ := mem_image.mp hw
    refine ⟨a,v-w,ha,?_,?_⟩
    · intro i
      have hv' := mem_Icc.mp (Fintype.mem_piFinset.mp hv0 i)
      have hw' := mem_Icc.mp (Fintype.mem_piFinset.mp hw0 i)
      have vl : -(M i : ℝ) ≤ (v i : ℝ) := by exact_mod_cast hv'.1
      have vu : (v i : ℝ) ≤ (M i : ℝ) := by exact_mod_cast hv'.2
      have wl : -(M i : ℝ) ≤ (w i : ℝ) := by exact_mod_cast hw'.1
      have wu : (w i : ℝ) ≤ (M i : ℝ) := by exact_mod_cast hw'.2
      rw [Pi.sub_apply,Int.cast_sub,abs_le]
      constructor <;> linarith
    · simp only [Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  choose! a c ha hc he using h
  exact ⟨a,c,ha,hc,he⟩


end Planar89Layout2

def PrepCover : Prop := ∀ (P:Finset ℂ) (k:ℕ),0<k→ P.Nonempty→((P-P).card:ℝ)≤ exp k*P.card→
    let R:ℕ:=262144*(512*k)^4;
    let E:=64*(↑R:ℝ)^2;
    ∃ (r:ℕ) (β:Fin r→ℂ) (M:Fin r→ℕ) (U A:Finset ℂ),
    let B:=Fintype.piFinset fun i=>Icc (-(M i:ℤ)) (M i:ℤ);
    let v (u:Fin r→ℤ):=∑ i,(u i:ℂ)*β i;
    r≤ R∧(∀ i,0<M i)∧ B.image v=U∧ B.card=U.card∧ U⊆4 • P-4 • P∧ A⊆P∧ P⊆A+(U-U)∧
    (P.card:ℝ)≤ exp E*U.card∧(A.card:ℝ)≤ exp (9*(k:ℝ)+E)
def PrepLow : Prop := let L:=fun n:ℕ=>log (2*(n:ℝ)); let W:=fun n:ℕ=>log (L n); let r:=fun P:Finset ℂ=>(distinctDistances P:ℝ)*√(L P.card)/P.card; ∀ b ρ : ℝ, 0 < b → b < 0.001 → 200*b < ρ → ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset ℂ, P.card = n → r P ≤ 1/4 →
    ∃ Q ⊆ P, n ≤ 4*Q.card ∧ r Q ≤ 4*r P ∧
      ((Q-Q).card:ℝ) ≤ n * exp (exp (b*W n)) ∧
      ∃ (K : Subfield ℂ) (_ : NumberField K) (u v : ℂ), u ≠ 0 ∧
        (∀ z ∈ K, conj z ∈ K) ∧ (Module.finrank ℚ K:ℝ) ≤ 100*W Q.card^2 ∧
        (∀ E : Subfield ℂ, (∃ a c : ℂ, a ≠ 0 ∧ ∀ x ∈ Q, a*x+c ∈ E) → K ≤ E) ∧
        ∀ x ∈ Q, IsIntegral ℤ (u*x+v) ∧ ∃ z : K, (z:ℂ) = u*x+v ∧
          ∀ σ : K →+* ℂ, ‖σ z‖ ≤ exp (exp (exp (ρ*W n)))
noncomputable section
variable [Fact PrepCover] [Fact PrepLow]
section
noncomputable section
open scoped Classical
namespace Erdos89
variable {α β : Type} [DecidableEq β]
-- Comparisons
def comparisons (S : Finset α) (f : α → β) : Finset (α × α) :=
  (S ×ˢ S).filter fun z => f z.1 = f z.2
theorem mem_comparisons {S : Finset α} {f : α → β} {z : α × α} :
    z ∈ comparisons S f ↔ z.1 ∈ S ∧ z.2 ∈ S ∧ f z.1 = f z.2 := by
  simp only [comparisons, mem_filter, mem_product, and_assoc]
section Distances
variable {X : Type} [MetricSpace X]
def lengthOf (p : X × X) : ℝ := dist p.1 p.2
end Distances
end Erdos89
end
end
section
noncomputable section
open scoped Classical ComplexConjugate
namespace Erdos89
-- Motions
abbrev Segment := ℂ × ℂ
abbrev Comparison := Segment × Segment
structure Motion where
  u : ℂ
  v : ℂ
  deriving DecidableEq
end Erdos89
end
end
section
noncomputable section
open Filter Real NumberField
open scoped Classical ComplexConjugate nonZeroDivisors
namespace Erdos89
-- Boxes
def L (n : ℕ) : ℝ := Real.log (2 * (n : ℝ))
def W (n : ℕ) : ℝ := Real.log (L n)
def ratio (P : Finset ℂ) : ℝ :=
  (distinctDistances P : ℝ) * Real.sqrt (L P.card) / P.card
structure StableField where
  K : Subfield ℂ
  [nf : NumberField K]
  stable : ∀ z ∈ K, conj z ∈ K
instance (F : StableField) : NumberField F.K := F.nf
def StableField.degree (F : StableField) : ℕ := Module.finrank ℚ F.K
end Erdos89
end
end
section
noncomputable section
open scoped Classical
namespace Erdos89.Motion
-- MotionCosts
abbrev all (P : Finset ℂ) := comparisons P.offDiag lengthOf
variable {P : Finset ℂ} {S : Finset Comparison} {G : Finset Motion} {C H : ℝ}
end Erdos89.Motion
end
end
section
noncomputable section
open Filter Asymptotics
open scoped Topology Classical
namespace Erdos89
-- Asymptotics
theorem L_pos {n : ℕ} (hn : 1 ≤ n) : 0 < L n := by
  apply Real.log_pos
  have : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  linarith
theorem L_mono {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) : L n ≤ L m := by
  unfold L
  apply Real.log_le_log (by positivity)
  gcongr
theorem tendsto_L : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
theorem tendsto_W : Tendsto W atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_L
end Erdos89
end
end
section
noncomputable section
open Real
namespace Erdos89
-- Cap
structure Cap (x a : ℝ) : Prop where
  nonneg : 0 ≤ x
  le : x ≤ exp a
namespace Cap
variable {x y a b c : ℝ}
theorem mono (h : Cap x a) (ha : a ≤ b) : Cap x b := ⟨h.nonneg,h.le.trans (exp_le_exp.mpr ha)⟩
theorem lt (h : Cap x a) (ha : a < b) : x < exp b := h.le.trans_lt (exp_lt_exp.mpr ha)
theorem out (h : Cap x a) (ha : a ≤ b) : x ≤ exp b := (h.mono ha).le
theorem unit (x : ℝ) : Cap (exp x) x := ⟨(exp_pos x).le,le_rfl⟩
theorem one : Cap 1 0 := ⟨zero_le_one,by simp⟩
theorem small (hx : 0 ≤ x) (hx' : x ≤ 10^24) : Cap x 100 := by
  refine ⟨hx,hx'.trans ?_⟩
  calc
    (10:ℝ)^24 ≤ 2^100 := by norm_num
    _ ≤ exp 1 ^ 100 := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.exp_one_gt_d9]) _
    _ = exp 100 := by rw [← Real.exp_nat_mul];norm_num
theorem mul (hx : Cap x a) (hy : Cap y b) : Cap (x*y) (a+b) :=
  ⟨mul_nonneg hx.nonneg hy.nonneg, (mul_le_mul hx.le hy.le hy.nonneg (exp_pos _).le).trans_eq
    (exp_add _ _).symm⟩
theorem pow (hx : Cap x a) (n : ℕ) : Cap (x^n) (n*a) :=
  ⟨pow_nonneg hx.nonneg _, (pow_le_pow_left₀ hx.nonneg hx.le n).trans_eq (exp_nat_mul _ _).symm⟩
theorem neg (a : ℝ) : Cap (exp a)⁻¹ (-a) := by rw [← exp_neg];exact unit _
theorem div (hx : Cap x a) (b : ℝ) : Cap (x / exp b) (a-b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact hx.mul (neg b)
theorem div_pow (hx : Cap x a) (b : ℝ) (n : ℕ) : Cap (x / exp b ^ n) (a-n*b) := by
  rw [← Real.exp_nat_mul]
  exact hx.div _
theorem sqrt (hx : Cap x a) : Cap (√x) (a/2) :=
  ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hx.le).trans_eq (Real.exp_half _).symm⟩
theorem add (hx : Cap x a) (hy : Cap y b) : Cap (x+y) (max a b+1) := by
  refine ⟨add_nonneg hx.nonneg hy.nonneg,?_⟩
  apply (add_le_add (hx.mono (le_max_left a b)).le (hy.mono (le_max_right a b)).le).trans
  rw [← mul_two,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_gt_d9]) (exp_pos _).le
theorem ceil (hx : Cap x a) (ha : 0 ≤ a) : Cap (⌈x⌉₊:ℝ) (a+1) := by
  have h := hx.add one
  rw [max_eq_left ha] at h
  exact ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one hx.nonneg).le.trans h.le⟩
end Cap
end Erdos89
end
end
section
noncomputable section
open scoped Classical Pointwise
namespace Erdos89.Additive
open Module
variable {G V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Finset G} {f : G → V}
variable [AddCommGroup G] [DecidableEq G]
-- Progression
def interval (m : ℕ) := Icc (-(m:ℤ)) (m:ℤ)
end Erdos89.Additive
end
end
section
noncomputable section
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}
open Real
-- Sanders
structure Small (A : Finset G) (k : ℕ) : Prop where
  pos : 0 < k
  nonempty : A.Nonempty
  diff : ((A-A).card:ℝ) ≤ exp k * A.card
variable {k : ℕ}
theorem Small.growth (h : Small A k) (m n : ℕ) :
    ((m • A - n • A).card:ℝ) ≤ exp (((m:ℝ)+n)*k) * A.card := by
  have ha : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr h.nonempty
  have hh := (NNRat.cast_le (K:=ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub h.nonempty A m n)
  push_cast at hh
  apply hh.trans
  rw [← Nat.cast_add,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ ha).mpr h.diff) _) ha.le
def rankBound (k : ℕ) : ℕ := 262144 * (512*k)^4
def loss (k : ℕ) : ℝ := 64 * (rankBound k:ℝ)^2
end Erdos89.Additive
end
end
section
noncomputable section
open scoped Classical ComplexConjugate
namespace Erdos89
-- FieldProjection
def Over (P : Finset ℂ) (E : Subfield ℂ) : Prop :=
  ∃ u v : ℂ, u ≠ 0 ∧ ∀ x ∈ P, u * x + v ∈ E
end Erdos89
end
end
section
noncomputable section
open Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
-- UniformPlaces
def Rate (f : ℝ → ℝ) (a : ℝ) :=
  ∀ b : ℝ, a < b → ∀ᶠ x in atTop, |f x| ≤ exp (b*x)
theorem grows (ha : 0 < a) (t : ℝ) :
    ∀ᶠ x in atTop, t ≤ exp (a*x) :=
  (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop t)
set_option maxHeartbeats 1600000 in
theorem Rate.lt (h : Rate f a) (hb : a < b) :
    ∀ᶠ x in atTop, f x < exp (b*x) := by
  obtain ⟨c,ha,hc⟩ := exists_between hb
  filter_upwards [h c ha, eventually_gt_atTop 0] with x hx hx'
  exact ((le_abs_self _).trans hx).trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc hx'))
set_option maxHeartbeats 1600000 in
theorem Rate.le (h : Rate f a) (hb : a < b) :
    ∀ᶠ x in atTop, f x ≤ exp (b*x) := (h.lt hb).mono fun _ h => h.le
set_option maxHeartbeats 1600000 in
theorem Rate.const (t : ℝ) : Rate (fun _ => t) 0 := fun _ h => grows h |t|
set_option maxHeartbeats 1600000 in
theorem Rate.self : Rate (fun x => x) 0 := by
  intro b hb
  filter_upwards [grows (half_pos hb) (2/b),eventually_ge_atTop 0] with x hx hx'
  rw [abs_of_nonneg hx', show b*x = b/2*x + b/2*x by ring,exp_add]
  have ht : b/2*x ≤ exp (b/2*x) := by linarith [add_one_le_exp (b/2*x)]
  exact le_trans (le_of_eq (show x = 2/b*(b/2*x) by field_simp))
    (mul_le_mul hx ht (by positivity) (exp_pos _).le)
set_option maxHeartbeats 1600000 in
theorem Rate.power (a : ℝ) : Rate (fun x => exp (a*x)) a := by
  intro b hb
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le hx)
set_option maxHeartbeats 1600000 in
theorem Rate.mul (h : Rate f a) (k : Rate g b) : Rate (fun x => f x * g x) (a+b) := by
  intro c hc
  obtain ⟨u,hu,hv⟩ := exists_between (show a < c-b by linarith)
  filter_upwards [h u hu,k (c-u) (by linarith)] with x hx hy
  rw [abs_mul,show c*x = u*x+(c-u)*x by ring,exp_add]
  exact mul_le_mul hx hy (abs_nonneg _) (exp_pos _).le
set_option maxHeartbeats 1600000 in
theorem Rate.div (h : Rate f a) (b : ℝ) : Rate (fun x => f x / exp (b*x)) (a-b) := by
  simpa only [neg_mul,exp_neg,sub_eq_add_neg,div_eq_mul_inv] using h.mul (Rate.power (-b))
set_option maxHeartbeats 1600000 in
theorem Rate.pow (h : Rate f a) (n : ℕ) : Rate (fun x => f x ^ n) (n*a) := by
  induction n with
  | zero => simpa using Rate.const 1
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ,add_mul,one_mul] using ih.mul h
set_option maxHeartbeats 1600000 in
theorem Rate.add (h : Rate f a) (k : Rate g b) : Rate (fun x => f x + g x) (max a b) := by
  intro c hc
  obtain ⟨u,hu,hv⟩ := exists_between hc
  filter_upwards [h u ((le_max_left _ _).trans_lt hu),k u ((le_max_right _ _).trans_lt hu),
    grows (sub_pos.mpr hv) 2] with x hx hy hz
  calc
    _ ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ exp (u*x) + exp (u*x) := add_le_add hx hy
    _ ≤ exp (c*x) := by
      rw [← two_mul,show c*x = (c-u)*x+u*x by ring,exp_add]
      exact mul_le_mul_of_nonneg_right hz (exp_pos _).le
set_option maxHeartbeats 1600000 in
theorem Rate.mono (h : Rate f a) (hb : a ≤ b) : Rate f b :=
  fun c hc => h c (hb.trans_lt hc)
set_option maxHeartbeats 1600000 in
theorem Rate.ceil (h : Rate f 0) : Rate (fun x => (⌈f x⌉₊ : ℝ)) 0 := by
  intro c hc
  filter_upwards [h c hc, (Rate.const 2 |>.mul h).le (b := c) (by simpa),
    grows hc 2] with x hx hy hz
  rw [abs_of_nonneg (by positivity)]
  by_cases hf : f x ≤ 0
  · simp [Nat.ceil_eq_zero.mpr hf,(exp_pos _).le]
  · linarith [Nat.ceil_lt_add_one (not_le.mp hf).le]
end Erdos89.Growth
end
noncomputable section
open Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
set_option maxHeartbeats 1600000 in
theorem Rate.small (h : Rate f a) (ha : a < 0) (ht : 0 < b) :
    ∀ᶠ x in atTop, f x ≤ b := by
  obtain ⟨c,ha,hc⟩ := exists_between ha
  filter_upwards [h.le ha,grows (neg_pos.mpr hc) b⁻¹] with x hx hy
  rw [neg_mul,exp_neg, inv_le_inv₀ ht (exp_pos _)] at hy
  exact hx.trans hy
set_option maxHeartbeats 1600000 in
theorem Rate.subpower (h : Rate f a) (hb : 0 < b) :
    ∀ᶠ x in atTop, f x ≤ exp (exp (b*x)) := by
  filter_upwards [h.le (lt_add_one a),((Rate.const (a+1)).mul Rate.self).le (b := b) (by simpa)]
    with x hx hy
  exact hx.trans (exp_le_exp.mpr hy)
end Erdos89.Growth
end
noncomputable section
open Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
open Motion NumberField
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {I O : Finset ι}
def big (δ x : ℝ) := exp (exp (δ*x))
end Erdos89.Growth
end
end
section
noncomputable section
open Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
-- FractionalModel
def sides (M : ι → ℕ) : Finset (ι → ℤ) := Fintype.piFinset fun i => interval (M i)
def form (β : ι → ℂ) (u : ι → ℤ) : ℂ := ∑ i, (u i : ℂ) * β i
structure Proper (B : Finset ℂ) (β : ι → ℂ) (M : ι → ℕ) : Prop where
  positive : ∀ i, 0 < M i
  image : (sides M).image (form β) = B
  size : (sides M).card = B.card
end Erdos89.Progress
end
noncomputable section
open Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
structure Chart (P : Finset ℂ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  β : ι → ℂ
  M : ι → ℕ
  U : Finset ℂ
  A : Finset ℂ
  proper : Proper U β M
  inside : U ⊆ 4 • P - 4 • P
  offsets : A ⊆ P
  label : ℂ → ℂ
  coeff : ℂ → ι → ℤ
  mem : ∀ p ∈ P, label p ∈ A
  bound : ∀ p ∈ P, ∀ i, |(coeff p i:ℝ)| ≤ 2 * M i
  value : ∀ p ∈ P, p = label p + form β (coeff p)
theorem proper_cover (h : Additive.Small P k) :
    ∃ r ≤ rankBound k, ∃ a : Chart P (Fin r), (P.card:ℝ) ≤ exp (Additive.loss k)*a.U.card ∧
      (a.A.card:ℝ) ≤ exp (9*k+Additive.loss k)  := by
  obtain ⟨r,β,M,U,A,hr,hM,hi,hsize,hU,hA,hcover,hs,hA'⟩ :=
    (Fact.out : PrepCover) P k h.pos h.nonempty h.diff
  obtain ⟨a,c,ha,hc,hp⟩ := Planar89Layout2.chart_coordinates P U A β M hi hcover
  exact ⟨r,hr,⟨β,M,U,A,⟨hM,hi,hsize⟩,hU,hA,a,c,ha,hc,hp⟩,hs,hA'⟩
end Erdos89.Progress
end
end
section
noncomputable section
open Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open scoped Topology
namespace Model
variable {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}
-- LocalCountable
def Preserves (Q : Finset ℂ) (f : ℂ → ℂ) :=
  ∀ c ∈ Motion.all Q, dist (f c.1.1) (f c.1.2) = dist (f c.2.1) (f c.2.2)
set_option maxHeartbeats 1600000 in
theorem not_more (he : Preserves Q y₀) :
    distinctDistances (Q.image y₀) ≤ distinctDistances Q := by
  let f := fun s : Segment => dist (y₀ s.1) (y₀ s.2)
  have h : distanceSet (Q.image y₀) ⊆ Q.offDiag.image f := by
    intro t ht
    obtain ⟨⟨z,w⟩,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hz,hw,hne⟩ := mem_offDiag.mp hs
    obtain ⟨x,hx,hz⟩ := mem_image.mp hz
    obtain ⟨y,hy,hw⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,fun h => hne
      (hz.symm.trans ((congrArg _ h).trans hw))⟩,by simp [f,hz,hw]⟩
  apply le_trans (card_le_card h)
  have hs (s) (hs : s ∈ Q.offDiag.image f) : ∃ p ∈ Q.offDiag, f p = s := mem_image.mp hs
  choose! g hg hf using hs
  apply card_le_card_of_injOn (fun s => lengthOf (g s))
  · exact fun s h => mem_image.mpr ⟨_,hg s h,rfl⟩
  · intro x hx y hy he'
    have e : (g x,g y) ∈ Motion.all Q := mem_comparisons.mpr ⟨hg _ hx,hg _ hy,he'⟩
    exact (hf x hx).symm.trans ((he _ e).trans (hf y hy))
end Model
end Erdos89.Progress
end
end
section
noncomputable section
open Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Polynomial
variable {a : ℝ} {P₀ : ℤ[X]}
-- ScaleTuple
def Capped (F : StableField) (x : ℂ) (H : ℝ) :=
  ∃ z : F.K, (z:ℂ) = x ∧ ∀ σ : F.K →+* ℂ, ‖σ z‖ ≤ H
end Erdos89.Progress
end
noncomputable section
open Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Polynomial
variable {a : ℝ} {P₀ : ℤ[X]}
theorem Capped.mono (h : Capped F x H) (he : H ≤ J) : Capped F x J := by
  obtain ⟨z,rfl,hz⟩ := h
  exact ⟨_,rfl,fun σ => (hz σ).trans he⟩
end Erdos89.Progress
end
end
section
noncomputable section
open Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
-- IntegralImage
def Whole (F : StableField) (x : ℂ) (H : ℝ) : Prop :=
  IsIntegral ℤ x ∧ Capped F x H
theorem Whole.mono (h : Whole F x H) (he : H ≤ J) : Whole F x J :=
  ⟨h.1,h.2.mono he⟩
end Erdos89.Progress
end
noncomputable section
open Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
def Minimal (P : Finset ℂ) (F : StableField) : Prop :=
  ∀ E : Subfield ℂ, Over P E → F.K ≤ E
theorem affine_dist (u v x y : ℂ) : dist (u*x+v) (u*y+v) = ‖u‖ * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub,← mul_sub,norm_mul]
theorem affine_preserves (u v : ℂ) : Model.Preserves P (fun x => u*x + v) := by
  intro c hc
  rw [affine_dist,affine_dist,show dist c.1.1 c.1.2 = dist c.2.1 c.2.2 from
    (mem_comparisons.mp hc).2.2]
theorem affine_inj (h : x ≠ 0) (v : ℂ) : Function.Injective (fun p => x*p+v) := by
  exact fun _ _ he => mul_left_cancel₀ h (add_right_cancel he)
theorem Minimal.affine (h : Minimal P F) (hu : x ≠ 0) (v : ℂ) :
    Minimal (P.image fun p => x*p + v) F := by
  rintro E ⟨a,b,ha,he⟩
  refine h E ⟨a*x,a*v+b,mul_ne_zero ha hu,fun p hp => ?_⟩
  simpa [mul_add,mul_assoc,add_assoc] using he _ (mem_image_of_mem _ hp)
end Erdos89.Progress
end
noncomputable section
open Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
def Low (P : Finset ℂ) (B : ℝ) :=
  ∃ (F : StableField) (u v : ℂ), u ≠ 0 ∧ (F.degree:ℝ) ≤ 100 * W P.card^2 ∧ Minimal P F ∧
    ∀ x ∈ P, Whole F (u*x+v) B
theorem image_difference (P : Finset ℂ) (u v : ℂ) :
    let V := P.image (fun x => u*x+v)
    V - V = (P-P).image (fun x => u*x) := by
  ext y
  constructor
  · intro hy
    obtain ⟨_,ha,_,hb,rfl⟩ := mem_sub.mp hy
    obtain ⟨a,h₁,rfl⟩ := mem_image.mp ha
    obtain ⟨b,h₂,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨_,mem_sub.mpr ⟨a,h₁,b,h₂,rfl⟩,by ring⟩
  · intro hy
    obtain ⟨_,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
    exact mem_sub.mpr ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,by ring⟩
theorem scaled_ratio (P : Finset ℂ) {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    ratio (P.image fun x => u*x + v) ≤ ratio P := by
  rw [ratio,ratio,card_image_of_injective _ (affine_inj hu v)]
  gcongr
  exact Model.not_more (affine_preserves _ _)
end Erdos89.Progress
end
end
section
noncomputable section
open Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
-- HeightPass
def spreadIndex (b x : ℝ) := ⌈exp (b*x)+2⌉₊
theorem spread_pos (b x : ℝ) : 0 < spreadIndex b x := Nat.ceil_pos.mpr (by positivity)
set_option maxHeartbeats 1600000 in
theorem spread_rate (hb : 0 < b) : Rate (fun x => (spreadIndex b x:ℝ)) b := by
  intro c hc
  have hx : ∀ᶠ x in atTop, exp (b*x)+2+1 ≤ exp (c*x) := by
    ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
    all_goals simp [hc,hb.trans hc]
  filter_upwards [hx] with x hx
  rw [abs_of_nonneg (by positivity)]
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans hx
set_option maxHeartbeats 1600000 in
theorem rank_rate (hb : 0 < b) :
    Rate (fun x => (rankBound (spreadIndex b x):ℝ)) (4*b) := by
  unfold rankBound
  push_cast
  apply Rate.mono
  · exact (Rate.const _).mul (((Rate.const _).mul (spread_rate hb)).pow 4)
  simp
set_option maxHeartbeats 1600000 in
theorem loss_rate (hb : 0 < b) :
    Rate (fun x => 9*spreadIndex b x + Additive.loss (spreadIndex b x)) (8*b) := by
  unfold Additive.loss
  apply Rate.mono
  · exact ((Rate.const _).mul (spread_rate hb)).add ((Rate.const _).mul ((rank_rate hb).pow 2))
  push_cast
  exact max_le (by linarith) (by linarith)
end Erdos89.Progress
end
noncomputable section
open Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
theorem large_fraction {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) (l : ℕ) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ l*m → p m := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop (l*M)] with n hn m hm
  exact hM _ (le_of_not_gt fun hc => (hn.trans_le hm).not_ge (Nat.mul_le_mul_left _ hc.le))
theorem W_fraction (l : ℕ) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ l*m → W n ≤ W m + 1 := by
  have hu := large_fraction (tendsto_L.eventually (eventually_ge_atTop (log (l:ℝ)))) l
  filter_upwards [hu,eventually_gt_atTop 0] with n hn hp m hm
  have hm' := Nat.pos_of_mul_pos_left (hp.trans_le hm)
  have hl := Nat.pos_of_mul_pos_right (hp.trans_le hm)
  have h₁ := L_mono hp hm
  change L n ≤ log (2*↑(l*m)) at h₁
  rw [Nat.cast_mul,mul_left_comm (2:ℝ),log_mul (by positivity) (by positivity)] at h₁
  change L n ≤ log (l:ℝ) + L m at h₁
  have h₂ : L n ≤ 2 * L m := by linarith [hn m hm]
  have h₃ := Real.log_le_log (L_pos hp) h₂
  rw [log_mul (by norm_num) (L_pos hm').ne'] at h₃
  unfold W
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
end Erdos89.Progress
end
noncomputable section
open Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
theorem height_reduction (hb : 0 < b) (hb' : b < 0.001) (hρ : 200*b < ρ) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1/4 →
      ∃ Q ⊆ P, n ≤ 4*Q.card ∧ ratio Q ≤ 4*ratio P ∧
        ((Q-Q).card:ℝ) ≤ n*big b (W n) ∧ Low Q (exp (big ρ (W n)))  := by
  filter_upwards [(Fact.out : PrepLow) b ρ hb hb' hρ] with n hn P hp hr
  obtain ⟨Q,hQ,hc,hr',hd,K,nf,u,v,hu,hst,hdeg,hmin,hw⟩ := hn P hp hr
  let F : StableField := { K:=K, nf:=nf, stable:=hst }
  exact ⟨Q,hQ,hc,hr',hd,F,u,v,hu,hdeg,hmin,hw⟩
end Erdos89.Progress
end
end
section
noncomputable section
open Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
-- WideField
structure Layout (P : Finset ℂ) (Y : ℝ) where
  k : ℕ
  r : ℕ
  chart : Chart P (Fin r)
  small : Additive.Small P k
  doubling : (k:ℝ) ≤ Y
  rank : (r:ℝ) ≤ Y
  cover : (chart.A.card:ℝ) ≤ exp Y
  size : (P.card:ℝ) ≤ exp Y * chart.U.card
  upper : (chart.U.card:ℝ) ≤ exp Y * P.card
theorem layout (h : Additive.Small P k) (hs : 9*k+Additive.loss k ≤ Y)
    (hr : (rankBound k:ℝ) ≤ Y) : Nonempty (Layout P Y) := by
  obtain ⟨r,hr',a,ht,ha⟩ := proper_cover h
  have hh : 0 ≤ Additive.loss k := by unfold Additive.loss; positivity
  refine ⟨k,r,a,h,by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)],
    (Nat.cast_le.mpr hr').trans hr,ha.trans (exp_le_exp.mpr hs),
    ht.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith
      [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])) (by positivity)),?_⟩
  refine (Nat.cast_le.mpr (card_le_card a.inside)).trans ((h.growth 4 4).trans ?_)
  gcongr
  push_cast
  linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
structure Prepared (P : Finset ℂ) (F : StableField) (Y : ℝ) extends Layout P Y where
  degree : (F.degree:ℝ) ≤ 100 * W P.card ^ 2
  minimal : Minimal P F
  whole : ∀ x ∈ P, Whole F x (exp (exp Y))
end Erdos89.Progress
end
noncomputable section
open Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
theorem spread_four (b x : ℝ) : 4*big b x ≤ exp (spreadIndex b x) := by
  have h : 4 ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [add_one_le_exp 1]
  rw [big,mul_comm]
  exact (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
    ((exp_add ..).symm.le.trans (exp_le_exp.mpr (Nat.le_ceil _)))
theorem spread_small_four (h : 0 < P.card) (hn : n ≤ 4*P.card)
    (hp : ((P-P).card:ℝ) ≤ n * big b W₀) :
    Additive.Small P (spreadIndex b W₀) := by
  refine ⟨spread_pos .., card_pos.mp h,hp.trans ?_⟩
  have ht : (n:ℝ) ≤ 4*P.card := by exact_mod_cast hn
  calc
    _ ≤ 4 * P.card * big b W₀ := mul_le_mul_of_nonneg_right ht (exp_pos _).le
    _ = 4 * big b W₀ * P.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (spread_four ..) (by positivity)
theorem fresh_layout (hb : 0 < b) (hρ : 20*b < ρ) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, n ≤ 4*P.card → ((P-P).card:ℝ) ≤ n*big b (W n) →
      Nonempty (Layout P (exp (ρ * W P.card))) := by
  filter_upwards [eventually_gt_atTop 0,W_fraction 4,tendsto_W.eventually (eventually_ge_atTop 2),
    tendsto_W.eventually ((loss_rate hb).le (b := 10*b) (by linarith)),
    tendsto_W.eventually ((rank_rate hb).le (b := 10*b) (by linarith))]
    with n hn hw hm hs ht P hp hd
  have hu : exp (10*b*W n) ≤ exp (ρ * W P.card) := by
    rw [exp_le_exp]
    nlinarith [hw _ hp]
  exact layout (spread_small_four (by omega) hp hd) (hs.trans hu) (ht.trans hu)
def copy (P : Finset ℂ) (u v : ℂ) := P.image fun x => u*x+v
theorem copy_card (P : Finset ℂ) (hu : x ≠ 0) (y : ℂ) : (copy P x y).card = P.card :=
  card_image_of_injective _ (affine_inj hu y)
theorem copy_diff (P : Finset ℂ) (x y : ℂ) : (copy P x y - copy P x y).card ≤ (P-P).card := by
  unfold copy
  rw [image_difference]
  exact card_image_le
theorem fresh_model (hb : 0 < b) (hd : 0 < d) (hρ : 20*b < ρ) (hρ' : 2*d ≤ ρ) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, n ≤ 4*P.card → ((P-P).card:ℝ) ≤ n*big b (W n) →
      Low P (exp (big d (W n))) →
      ∃ (u v : ℂ) (F : StableField), u ≠ 0 ∧
        Nonempty (Prepared (copy P u v) F (exp (ρ * W P.card))) := by
  filter_upwards [fresh_layout hb hρ,W_fraction 4,tendsto_W.eventually (eventually_ge_atTop 2)]
    with n hn hw hm P hp ht hh
  obtain ⟨F,u,v,hu,hf,hmin,hwhole⟩ := hh
  have he := copy_card P hu v
  obtain ⟨a⟩ := hn (copy P u v) (by rwa [he]) ((Nat.cast_le.mpr (copy_diff P u v)).trans ht)
  have hl : big d (W n) ≤ big ρ (W P.card) :=
    exp_le_exp.mpr (exp_le_exp.mpr (by nlinarith [hw _ hp]))
  rw [he] at a
  refine ⟨u,v,F,hu,⟨a,by rwa [he],hmin.affine hu v,?_⟩⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact (hwhole _ hz).mono (exp_le_exp.mpr hl)
end Erdos89.Progress
end
noncomputable section
open Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
theorem compress (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1/4 →
      ∃ Q ⊆ P, n ≤ 4*Q.card ∧ ∃ (u v : ℂ) (F : StableField), u ≠ 0 ∧
        ratio (copy Q u v) ≤ 4*ratio P ∧
        Nonempty (Prepared (copy Q u v) F (exp (ρ * W (copy Q u v).card))) := by
  let b := min (ρ/1000) 0.0001
  have hb : 0 < b := by unfold b; positivity
  have hb₁ : b ≤ ρ/1000 := min_le_left ..
  have hb₂ : b ≤ 0.0001 := min_le_right ..
  filter_upwards [height_reduction hb (by linarith) (show 200*b < ρ/2 by linarith),
    fresh_model hb (half_pos hρ) (show 20*b < ρ by linarith) (by linarith)]
    with n hn hf P he hp
  obtain ⟨Q,hq,hm,ht,hu,hv⟩ := hn P he hp
  obtain ⟨u,v,F,h,u'⟩ := hf Q hm hu hv
  refine ⟨Q,hq,hm,u,v,F,h,(scaled_ratio Q h v).trans ht,?_⟩
  rwa [copy_card Q h v]
end Erdos89.Progress
end
end

end
open Erdos89 Erdos89.Progress
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1_H3_R1.H1
  dsimp only
  intro hc hl
  letI : Fact PrepCover := ⟨hc⟩
  letI : Fact PrepLow := ⟨hl⟩
  intro ρ hρ
  filter_upwards [compress hρ] with n hn P he hr
  obtain ⟨Q,hQ,hm,u,v,F,hu,hs,⟨a⟩⟩ := hn P he hr
  refine ⟨Q,hQ,hm,u,v,hu,hs,F.K,F.nf,?_,F.stable,a.degree,a.minimal,a.whole⟩
  exact ⟨a.k,a.r,a.chart.β,a.chart.M,a.chart.U,a.chart.A,a.chart.label,a.chart.coeff,
    a.small.pos,a.small.nonempty,a.small.diff,a.doubling,a.rank,
    a.chart.proper.positive,a.chart.proper.image,a.chart.proper.size,a.chart.inside,
    a.chart.offsets,a.chart.mem,a.chart.bound,a.chart.value,a.cover,a.size,a.upper⟩
